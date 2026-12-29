import Std

/-!
# Aion–Kairos　再質問で誤った代表を区別する

最初の節は保存済み AionIntervention.lean の Original 節。
ファイル全体の SHA-256 は 386a38f00839835e5f90711bf5939c68673c8011f1fa04eacfffecc9a2263fc9。
対象型の略称を Object に変更した。v0.7 の棄却と一致箇所の指摘を使うモデル。
第2節は今回追加した v0.6。質問番号を一つずつ渡し、答えの列を観測する。
対となる回路の識別と任意の適応的な再質問を扱い、学習方策自体の成功率は扱わない。

https://github.com/boijaaa/Aion-Kairos
* v0.6/questions/verify.py 4581bd652b64c5fc702fac76a8079a65aff93afa
* v0.6/questions/results/cases.csv 4cce8b3773c3737e1fd7c858b2977934421d8a1a
* experiments/three-abilities/circuit.py 8abd7a31b53f767b6a3ac226b2ff0c55676015d3
* v0.7/mixed-reference/distillation/README.md e8e4aa4e44bb2f60927a8cc871d6d09b182f590f
-/

section Original
set_option autoImplicit false
namespace AionKairos
universe u v

/-- 各世界で、対象を認める条件と、質問に対する観測を指定する。 -/
structure Species where
  Data : Type u
  Question : Type
  formula : Data → Prop
  observe : Data → Question → Bool

abbrev Object (s : Species.{u}) := { x : s.Data // s.formula x }

def ans {s : Species.{u}} (x : Object s) (q : s.Question) : Bool :=
  s.observe x.val q

/-- 翻訳案。対象の変換と質問番号の対応を分ける。保存性の証明はまだ持たない。 -/
structure Mutation (s : Species.{u}) (t : Species.{v}) where
  reconstruct : Object s → Object t
  rename : s.Question → t.Question
  back : t.Question → s.Question

variable {s : Species.{u}} {t : Species.{v}}

/-- どの質問も取り落とさず、実際の観測が一致するという検査条件。
    元の回路番号そのものを復元できるとは要求しない。 -/
structure Preserves (m : Mutation s t) : Prop where
  left : ∀ q, m.back (m.rename q) = q
  right : ∀ r, m.rename (m.back r) = r
  observations : ∀ (x : Object s) q,
    ans (m.reconstruct x) (m.rename q) = ans x q

/-- 観測が異なる二対象を、一つのものへ潰した変換は不合格。 -/
theorem cannot_collapse {m : Mutation s t} (h : Preserves m)
    {x y : Object s} {q : s.Question} (diff : ans x q ≠ ans y q) :
    m.reconstruct x ≠ m.reconstruct y := by
  intro eq
  apply diff
  rw [← h.observations x q, ← h.observations y q, eq]

/-- 棄却案と「ここは合っている」と指摘された位置。 -/
structure Clue (s : Species.{u}) where
  rejected : Object s
  place : s.Question

def send (m : Mutation s t) (e : Clue s) : Clue t :=
  ⟨m.reconstruct e.rejected, m.rename e.place⟩

/-- 公開母集団の頻度。同じ応答語に移る回路も一つずつ数える。 -/
def freq (pop : List (Object s)) (q : s.Question) (b : Bool) : Nat :=
  pop.countP fun x => ans x q == b

def agrees (x p : Object s) (q : s.Question) : Prop := ans x q = ans p q

/-- match は指摘の一致と、棄却案とはどこかで違うことを両方要求する。 -/
def matchesClue (x : Object s) (e : Clue s) : Prop :=
  agrees x e.rejected e.place ∧ ¬ (∀ q, agrees x e.rejected q)

/-- 定数の質問を除外し、候補と棄却案が一致する場所を取る。 -/
def eligible (pop : List (Object s)) (x p : Object s) (q : s.Question) : Prop :=
  agrees x p q ∧ 0 < freq pop q false ∧ 0 < freq pop q true

/-- 未使用の質問を優先する。使用状況が同じなら、同じ答えを出す回路数が
    少ない方を優先する。同率はすべて認める。 -/
def atLeastAsGood (pop : List (Object s)) (used : List s.Question)
    (x : Object s) (q j : s.Question) : Prop :=
  (q ∉ used ∧ j ∈ used) ∨
  ((q ∈ used ↔ j ∈ used) ∧ freq pop q (ans x q) ≤ freq pop j (ans x j))

def selectable (pop : List (Object s)) (used : List s.Question)
    (x : Object s) (e : Clue s) : Prop :=
  eligible pop x e.rejected e.place ∧
  ∀ j, eligible pop x e.rejected j → atLeastAsGood pop used x e.place j

inductive Mode where
  | matchOnly
  | replay

def accepts (mode : Mode) (pop : List (Object s)) (used : List s.Question)
    (x : Object s) (e : Clue s) : Prop :=
  matchesClue x e ∧ (mode = .replay → selectable pop used x e)

/-- 全手に一つの x を使う。各手の選択可否はその手より前の履歴だけから判定する。 -/
def survives (mode : Mode) (pop : List (Object s)) (x : Object s)
    (used : List s.Question) : List (Clue s) → Prop
  | [] => True
  | e :: es => accepts mode pop used x e ∧ survives mode pop x (e.place :: used) es

/-- どの履歴でも同じ候補が残るための必要十分条件。任意の過去を起点にできる
    条件下では、候補ごとの一手の受理判定が一致すればよく、かつそれが必要。
    二つの母集団を独立に与えられる。 -/
theorem history_iff_step (m : Mutation s t) (mode : Mode)
    (pa : List (Object s)) (pb : List (Object t)) :
    (∀ x used es, survives mode pb (m.reconstruct x) (used.map m.rename)
        (es.map (send m)) ↔ survives mode pa x used es) ↔
    (∀ x used e, accepts mode pb (used.map m.rename) (m.reconstruct x)
        (send m e) ↔ accepts mode pa used x e) := by
  constructor
  · intro h x used e
    simpa [survives] using h x used [e]
  · intro step x used es
    induction es generalizing used with
    | nil => simp [survives]
    | cons e es ih =>
      simp only [List.map_cons, survives, step]
      exact and_congr Iff.rfl (ih (e.place :: used))

/-- 同じ世界内で公開度数を変えた場合。情報を持つ質問と、同率を含む希少度の
    順序が同じなら、母集団の大きさが異なっても判定は保存される。十分条件。 -/
theorem same_order_suffices (pa pb : List (Object s))
    (support : ∀ q b, 0 < freq pa q b ↔ 0 < freq pb q b)
    (order : ∀ q b j c, freq pa q b ≤ freq pa j c ↔ freq pb q b ≤ freq pb j c)
    (mode : Mode) (x : Object s) (used : List s.Question) (es : List (Clue s)) :
    survives mode pa x used es ↔ survives mode pb x used es := by
  induction es generalizing used with
  | nil => simp [survives]
  | cons e es ih =>
    simp only [survives, accepts, selectable, eligible, atLeastAsGood, support, order, ih]

namespace Preserves
variable {m : Mutation s t} (h : Preserves m)
include h

theorem all_questions (P : t.Question → Prop) :
    (∀ b, P b) ↔ ∀ a, P (m.rename a) := by
  constructor
  · intro f a
    exact f _
  · intro f b
    simpa only [h.right] using f (m.back b)

theorem seen (q : s.Question) (used : List s.Question) :
    m.rename q ∈ used.map m.rename ↔ q ∈ used := by
  rw [List.mem_map]
  constructor
  · rintro ⟨u, hu, eq⟩
    have e : u = q := by simpa only [h.left] using congrArg m.back eq
    exact e ▸ hu
  · exact fun hq => ⟨q, hq, rfl⟩

theorem frequencies (pop : List (Object s)) (q : s.Question) (b : Bool) :
    freq (pop.map m.reconstruct) (m.rename q) b = freq pop q b := by
  unfold freq
  rw [List.countP_map]
  apply List.countP_congr
  intro x _
  simp only [Function.comp_apply, h.observations]

theorem agreement (x p : Object s) (q : s.Question) :
    agrees (m.reconstruct x) (m.reconstruct p) (m.rename q) ↔ agrees x p q := by
  simp only [agrees, h.observations]

theorem matching (x : Object s) (e : Clue s) :
    matchesClue (m.reconstruct x) (send m e) ↔ matchesClue x e := by
  unfold matchesClue
  rw [h.all_questions]
  simp only [send, h.agreement]

theorem eligibility (pop : List (Object s)) (x p : Object s) (q : s.Question) :
    eligible (pop.map m.reconstruct) (m.reconstruct x) (m.reconstruct p) (m.rename q)
      ↔ eligible pop x p q := by
  simp only [eligible, h.agreement, h.frequencies]

theorem ranking (pop : List (Object s)) (used : List s.Question)
    (x : Object s) (q j : s.Question) :
    atLeastAsGood (pop.map m.reconstruct) (used.map m.rename) (m.reconstruct x)
      (m.rename q) (m.rename j) ↔ atLeastAsGood pop used x q j := by
  simp only [atLeastAsGood, h.seen, h.observations, h.frequencies]

theorem selection (pop : List (Object s)) (used : List s.Question)
    (x : Object s) (e : Clue s) :
    selectable (pop.map m.reconstruct) (used.map m.rename) (m.reconstruct x) (send m e)
      ↔ selectable pop used x e := by
  unfold selectable
  rw [h.all_questions]
  simp only [send, h.eligibility, h.ranking]

/-- 任意長の履歴で、翻訳の前後に同じ判定が出る。 -/
theorem history (mode : Mode) (pop : List (Object s)) (x : Object s)
    (used : List s.Question) (es : List (Clue s)) :
    survives mode (pop.map m.reconstruct) (m.reconstruct x) (used.map m.rename)
      (es.map (send m)) ↔ survives mode pop x used es := by
  induction es generalizing used with
  | nil => simp [survives]
  | cons e es ih =>
    simp only [List.map_cons, survives, accepts, h.matching, h.selection]
    exact and_congr Iff.rfl (ih (e.place :: used))

/-- すべてのB対象がA由来なら、残存集合そのものがAの残存集合の像になる。
    毎回違う証人に差し替えることはできない。 -/
theorem image_exact (cover : ∀ y, ∃ x, m.reconstruct x = y)
    (mode : Mode) (pop : List (Object s)) (es : List (Clue s)) (y : Object t) :
    survives mode (pop.map m.reconstruct) y [] (es.map (send m)) ↔
      ∃ x, m.reconstruct x = y ∧ survives mode pop x [] es := by
  constructor
  · intro hy
    obtain ⟨x, rfl⟩ := cover y
    exact ⟨x, rfl, (h.history mode pop x [] es).mp hy⟩
  · rintro ⟨x, rfl, hx⟩
    exact (h.history mode pop x [] es).mpr hx

end Preserves
end AionKairos

namespace AionKairos
namespace MixedReference

/-- A の質問番号は 0..31。B は下位から番号を付けたビットを使う。 -/
structure Slot where
  bit : Fin 32
  deriving DecidableEq, Repr

def flip (q : Fin 32) : Fin 32 := ⟨31 - q.val, by omega⟩

theorem flip_twice (q : Fin 32) : flip (flip q) = q := by
  apply Fin.ext
  simp only [flip]
  omega

/-- 2入力のゲート。偽で AND、真で OR を選ぶ。 -/
def gate (isOr a b : Bool) := if isOr then a || b else a && b

def firstPairs := #[(0,1), (0,2), (0,3), (1,2), (1,3), (2,3)]
def secondPairs := #[(0,1), (0,2), (0,3), (0,4), (1,2), (1,3), (1,4), (2,3), (2,4), (3,4)]

/-- 回路番号は組み合わせの辞書順。flipGate は 0 が通常、1 と 2 が各内部ゲート反転。 -/
def output (c input flipGate : Nat) : Bool :=
  let a := firstPairs[(c / 80) % 6]!
  let b := secondPairs[(c / 8) % 10]!
  let atPin := fun i => Nat.testBit input (3 - i)
  let z := gate (c.testBit 2) (atPin a.1) (atPin a.2) != (flipGate == 1)
  let read := fun i => if i == 4 then z else atPin i
  let y := gate (c.testBit 1) (read b.1) (read b.2) != (flipGate == 2)
  gate (c.testBit 0) z y

/-- 最初の16問は通常出力、後の16問は内部のどちらかを反転して出力を変えられるか。 -/
def answer (c q : Nat) : Bool :=
  let i := q % 16
  let v := output c i 0
  if q < 16 then v else v != output c i 1 || v != output c i 2

/-- f の先頭 n ビットを下位から順に詰める。 -/
def pack (f : Nat → Bool) : Nat → Nat
  | 0 => 0
  | n+1 => 2 * pack (fun i => f (i+1)) n + (f 0).toNat

theorem unpack (f : Nat → Bool) (n i : Nat) (hi : i < n) :
    (pack f n).testBit i = f i := by
  induction n generalizing f i with
  | zero => omega
  | succ n ih =>
    rw [pack]
    cases i with
    | zero =>
      rw [Nat.testBit_zero]
      cases f 0 <;> simp <;> omega
    | succ i =>
      rw [Nat.testBit_succ]
      have half (a : Nat) (b : Bool) : (2*a + b.toNat) / 2 = a := by
        cases b <;> simp <;> omega
      rw [half]
      exact ih (fun j => f (j+1)) i (by omega)

def encode (c : Nat) : Nat := pack (fun b => answer c (31-b)) 32

def A : Species where
  Data := Nat
  Question := Fin 32
  formula := fun c => c < 480
  observe := fun c q => answer c q.val

structure Response where
  bits : Nat
  deriving DecidableEq, Repr

/-- B の要素は応答語。存在証明は Prop であり、計算時に回路番号を取り出して使えない。 -/
def B : Species where
  Data := Response
  Question := Slot
  formula := fun w => ∃ c : Object A, encode c.val = w.bits
  observe := fun w j => w.bits.testBit j.bit.val

def bridge : Mutation A B where
  reconstruct := fun c => ⟨⟨encode c.val⟩, c, rfl⟩
  rename := fun q => ⟨flip q⟩
  back := fun j => flip j.bit

theorem bridge_ok : Preserves bridge := by
  constructor
  · exact flip_twice
  · intro j
    cases j with
    | mk b => exact congrArg Slot.mk (flip_twice b)
  · intro x q
    change (encode x.val).testBit (flip q).val = answer x.val q.val
    unfold encode
    rw [unpack _ _ _ (flip q).isLt]
    change answer x.val (flip (flip q)).val = _
    rw [flip_twice]

theorem all_from_A (y : Object B) : ∃ x, bridge.reconstruct x = y := by
  obtain ⟨x, hx⟩ := y.property
  exact ⟨x, Subtype.ext (congrArg Response.mk hx)⟩

def catalogue : List (Object A) :=
  (List.range 480).attach.map fun i => ⟨i.val, List.mem_range.mp i.property⟩

/-- 主定理。全480回路を母集団とし、重複を重みとして引き継ぐ。
    任意の手数で、Bの許容候補はAの許容候補の像にちょうど一致する。 -/
theorem mutation_consistency (mode : Mode) (es : List (Clue A)) (y : Object B) :
    survives mode (catalogue.map bridge.reconstruct) y [] (es.map (send bridge)) ↔
      ∃ x, bridge.reconstruct x = y ∧ survives mode catalogue x [] es :=
  bridge_ok.image_exact all_from_A mode catalogue es y

/-- 翻訳後も同じ正解を残せるか。元で規則と整合した履歴が前提。 -/
theorem target_survives (mode : Mode) (target : Object A) (es : List (Clue A))
    (valid : survives mode catalogue target [] es) :
    survives mode (catalogue.map bridge.reconstruct) (bridge.reconstruct target) []
      (es.map (send bridge)) :=
  (mutation_consistency mode es _).mpr ⟨target, rfl, valid⟩

set_option maxRecDepth 4096
set_option maxHeartbeats 1600000

/-- 質問の読み替えを外す。座標は全単射でも観測が変わる。 -/
def untranslated : Mutation A B :=
  { bridge with rename := fun q => ⟨q⟩, back := fun j => j.bit }

theorem untranslated_fails : ¬ Preserves untranslated := by
  intro ok
  have h := ok.observations ⟨(0 : Nat), by simp [A]⟩ (0 : Fin 32)
  exact (by decide : (encode 0).testBit 0 ≠ answer 0 0) h

/-- 回路 2 と 4 は異なるが、介入の16問も含めた応答語が同じになる。 -/
theorem no_id_decoder :
    ¬ ∃ decode : Object B → Object A, ∀ x, decode (bridge.reconstruct x) = x := by
  rintro ⟨decode, h⟩
  let a : Object A := ⟨(2 : Nat), by simp [A]⟩
  let b : Object A := ⟨(4 : Nat), by simp [A]⟩
  have same : bridge.reconstruct a = bridge.reconstruct b :=
    Subtype.ext (congrArg Response.mk (by decide : encode 2 = encode 4))
  have eq : a = b := by rw [← h a, ← h b, same]
  exact (by decide : (2 : Nat) ≠ 4) (congrArg Subtype.val eq)

/-- 通常16問だけにすると、介入の成否を判別できない反例がある。 -/
theorem output_only_fails :
    pack (answer 0) 16 = pack (answer 1) 16 ∧ answer 0 16 ≠ answer 1 16 := by
  decide

end MixedReference
end AionKairos
end Original

set_option autoImplicit false
namespace AionKairos.Audit
open MixedReference
abbrev Circuit := Fin 480
abbrev Question := Fin 32
def tell (c : Circuit) (q : Question) := answer c.val q.val
def responses (qs : List Question) (c : Circuit) := qs.map (tell c)

/-- 指摘の選択規則を使わない通常の再質問。 -/
theorem same_iff (qs : List Question) (a b : Circuit) :
    responses qs a = responses qs b ↔ ∀ q ∈ qs, tell a q = tell b q := by
  unfold responses
  induction qs with
  | nil => simp
  | cons q qs ih => simp only [List.map_cons, List.cons.injEq, ih, List.forall_mem_cons]

/-- どの問いで予測が割れ、記録に加えるべきか。 -/
theorem one_more (qs : List Question) (a b : Circuit) (q : Question)
    (same : responses qs a = responses qs b) :
    responses (qs ++ [q]) a ≠ responses (qs ++ [q]) b ↔ tell a q ≠ tell b q := by
  have agree := (same_iff qs a b).mp same
  constructor
  · intro h e
    apply h
    apply (same_iff _ _ _).mpr
    intro r hr
    rcases List.mem_append.mp hr with hr | hr
    · exact agree r hr
    · have t : r = q := by simpa using hr
      exact t.symm ▸ e
  · intro neq eq
    exact neq ((same_iff _ _ _).mp eq q (by simp))

def firstSix : List Question := [3,7,11,19,12,16]
def oldTen : List Question := [17,0,18,1,20,2,4,21,5,22]
def old := responses (firstSix ++ oldTen)

set_option maxRecDepth 4096
set_option maxHeartbeats 2400000

/-- 回路1の旧ログで代表25との誤りが見えなかった。 -/
theorem blind : old 1 = old 25 := by decide

/-- この二候補を分ける質問は正確に28から31。番号は0始まり。 -/
theorem four_questions : ∀ q : Question, tell 1 q ≠ tell 25 q ↔ 28 ≤ q.val := by decide

theorem repaired : responses (firstSix ++ [28]) 1 ≠ responses (firstSix ++ [28]) 25 := by
  exact (one_more firstSix 1 25 28 (by decide)).mpr ((four_questions 28).mpr (by decide))

/-- 他方、回路2と4は質問集合内のどの問いにも同じ答えを返す。 -/
theorem always_same : ∀ q : Question, tell 2 q = tell 4 q := by decide

def changed (c : Circuit) (g : Bool) : Bool :=
  output c.val 4 0 != output c.val 4 (if g then 2 else 1)

theorem reverse_choice :
    changed 2 false = true ∧ changed 2 true = false ∧
    changed 4 false = false ∧ changed 4 true = true := by decide

/-- 候補が残る限り、意見が割れる質問をすれば、少なくとも一つは落ちる。
    誤報のない回答が前提。 -/
def keep (pool : Circuit → Prop) (truth : Circuit) (q : Question) (x : Circuit) :=
  pool x ∧ tell x q = tell truth q

theorem split_progress (pool : Circuit → Prop) (truth a b : Circuit) (q : Question)
    (real : pool truth) (ha : pool a) (hb : pool b) (split : tell a q ≠ tell b q) :
    keep pool truth q truth ∧ (∃ x, pool x ∧ ¬ keep pool truth q x) := by
  refine ⟨⟨real,rfl⟩, ?_⟩
  by_cases h : tell a q = tell truth q
  · exact ⟨b,hb,fun k => split (h.trans k.2.symm)⟩
  · exact ⟨a,ha,fun k => h k.2⟩

end AionKairos.Audit
