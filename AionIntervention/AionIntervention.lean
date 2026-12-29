import Std

/-!
# Aion–Kairos　どの質問をいつ選ぶか
Lean 4.13.0 標準ライブラリのみ。検査コマンドは lean AionIntervention.lean

元の AionKairos.lean の対象・質問・翻訳・回路の各定義と証明を第1部に収録。
以降は今回の追加。元ファイルで後続する別実験と実行用 main は含めない。

最初に読む箇所
  Choice.solves_iff_common       共通の成功手があれば記録から方針を選べる
  Control.same_survival          回路2と4では任意の棄却履歴で残留判定が等しい
  Control.no_plan_from_record    それでも同じ介入は常に成功するとは限らない
  Control.adaptive_minimum       記録を見て選ぶと追加の最大1問が必要十分
  Control.fixed_minimum          記録に依存しない固定質問なら最小5問
  Control.stop_iff_ready         追加質問を省いてよい必要十分条件
  SelfWorld.no_universal_naming  内外の名前を決める根拠がない対称な二例
  SelfWorld.clamp_iff            二時点での固定操作に差が出る必要十分条件

一部の有限全数検査は native_decide を使い Lean.ofReduceBool に依存する。
一般定理と小さい反例は別々に #print axioms で依存を表示する。
実験から採用した定義が現実を表すか、学習がこの方針を発見するかは対象外。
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

abbrev IUTObject (s : Species.{u}) := { x : s.Data // s.formula x }

def ans {s : Species.{u}} (x : IUTObject s) (q : s.Question) : Bool :=
  s.observe x.val q

/-- 翻訳案。対象の変換と質問番号の対応を分ける。保存性の証明はまだ持たない。 -/
structure Mutation (s : Species.{u}) (t : Species.{v}) where
  reconstruct : IUTObject s → IUTObject t
  rename : s.Question → t.Question
  back : t.Question → s.Question

variable {s : Species.{u}} {t : Species.{v}}

/-- どの質問も取り落とさず、実際の観測が一致するという検査条件。
    元の回路番号そのものを復元できるとは要求しない。 -/
structure Preserves (m : Mutation s t) : Prop where
  left : ∀ q, m.back (m.rename q) = q
  right : ∀ r, m.rename (m.back r) = r
  observations : ∀ (x : IUTObject s) q,
    ans (m.reconstruct x) (m.rename q) = ans x q

/-- 観測が異なる二対象を、一つのものへ潰した変換は不合格。 -/
theorem cannot_collapse {m : Mutation s t} (h : Preserves m)
    {x y : IUTObject s} {q : s.Question} (diff : ans x q ≠ ans y q) :
    m.reconstruct x ≠ m.reconstruct y := by
  intro eq
  apply diff
  rw [← h.observations x q, ← h.observations y q, eq]

/-- 棄却案と「ここは合っている」と指摘された位置。 -/
structure Clue (s : Species.{u}) where
  rejected : IUTObject s
  place : s.Question

def send (m : Mutation s t) (e : Clue s) : Clue t :=
  ⟨m.reconstruct e.rejected, m.rename e.place⟩

/-- 公開母集団の頻度。同じ応答語に移る回路も一つずつ数える。 -/
def freq (pop : List (IUTObject s)) (q : s.Question) (b : Bool) : Nat :=
  pop.countP fun x => ans x q == b

def agrees (x p : IUTObject s) (q : s.Question) : Prop := ans x q = ans p q

/-- match は指摘の一致と、棄却案とはどこかで違うことを両方要求する。 -/
def matchesClue (x : IUTObject s) (e : Clue s) : Prop :=
  agrees x e.rejected e.place ∧ ¬ (∀ q, agrees x e.rejected q)

/-- 定数の質問を除外し、候補と棄却案が一致する場所を取る。 -/
def eligible (pop : List (IUTObject s)) (x p : IUTObject s) (q : s.Question) : Prop :=
  agrees x p q ∧ 0 < freq pop q false ∧ 0 < freq pop q true

/-- 未使用の質問を優先する。使用状況が同じなら、同じ答えを出す回路数が
    少ない方を優先する。同率はすべて認める。 -/
def atLeastAsGood (pop : List (IUTObject s)) (used : List s.Question)
    (x : IUTObject s) (q j : s.Question) : Prop :=
  (q ∉ used ∧ j ∈ used) ∨
  ((q ∈ used ↔ j ∈ used) ∧ freq pop q (ans x q) ≤ freq pop j (ans x j))

def selectable (pop : List (IUTObject s)) (used : List s.Question)
    (x : IUTObject s) (e : Clue s) : Prop :=
  eligible pop x e.rejected e.place ∧
  ∀ j, eligible pop x e.rejected j → atLeastAsGood pop used x e.place j

inductive Mode where
  | matchOnly
  | replay

def accepts (mode : Mode) (pop : List (IUTObject s)) (used : List s.Question)
    (x : IUTObject s) (e : Clue s) : Prop :=
  matchesClue x e ∧ (mode = .replay → selectable pop used x e)

/-- 全手に一つの x を使う。各手の選択可否はその手より前の履歴だけから判定する。 -/
def survives (mode : Mode) (pop : List (IUTObject s)) (x : IUTObject s)
    (used : List s.Question) : List (Clue s) → Prop
  | [] => True
  | e :: es => accepts mode pop used x e ∧ survives mode pop x (e.place :: used) es

/-- どの履歴でも同じ候補が残るための必要十分条件。任意の過去を起点にできる
    条件下では、候補ごとの一手の受理判定が一致すればよく、かつそれが必要。
    二つの母集団を独立に与えられる。 -/
theorem history_iff_step (m : Mutation s t) (mode : Mode)
    (pa : List (IUTObject s)) (pb : List (IUTObject t)) :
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
theorem same_order_suffices (pa pb : List (IUTObject s))
    (support : ∀ q b, 0 < freq pa q b ↔ 0 < freq pb q b)
    (order : ∀ q b j c, freq pa q b ≤ freq pa j c ↔ freq pb q b ≤ freq pb j c)
    (mode : Mode) (x : IUTObject s) (used : List s.Question) (es : List (Clue s)) :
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

theorem frequencies (pop : List (IUTObject s)) (q : s.Question) (b : Bool) :
    freq (pop.map m.reconstruct) (m.rename q) b = freq pop q b := by
  unfold freq
  rw [List.countP_map]
  apply List.countP_congr
  intro x _
  simp only [Function.comp_apply, h.observations]

theorem agreement (x p : IUTObject s) (q : s.Question) :
    agrees (m.reconstruct x) (m.reconstruct p) (m.rename q) ↔ agrees x p q := by
  simp only [agrees, h.observations]

theorem matching (x : IUTObject s) (e : Clue s) :
    matchesClue (m.reconstruct x) (send m e) ↔ matchesClue x e := by
  unfold matchesClue
  rw [h.all_questions]
  simp only [send, h.agreement]

theorem eligibility (pop : List (IUTObject s)) (x p : IUTObject s) (q : s.Question) :
    eligible (pop.map m.reconstruct) (m.reconstruct x) (m.reconstruct p) (m.rename q)
      ↔ eligible pop x p q := by
  simp only [eligible, h.agreement, h.frequencies]

theorem ranking (pop : List (IUTObject s)) (used : List s.Question)
    (x : IUTObject s) (q j : s.Question) :
    atLeastAsGood (pop.map m.reconstruct) (used.map m.rename) (m.reconstruct x)
      (m.rename q) (m.rename j) ↔ atLeastAsGood pop used x q j := by
  simp only [atLeastAsGood, h.seen, h.observations, h.frequencies]

theorem selection (pop : List (IUTObject s)) (used : List s.Question)
    (x : IUTObject s) (e : Clue s) :
    selectable (pop.map m.reconstruct) (used.map m.rename) (m.reconstruct x) (send m e)
      ↔ selectable pop used x e := by
  unfold selectable
  rw [h.all_questions]
  simp only [send, h.eligibility, h.ranking]

/-- 任意長の履歴で、翻訳の前後に同じ判定が出る。 -/
theorem history (mode : Mode) (pop : List (IUTObject s)) (x : IUTObject s)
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
    (mode : Mode) (pop : List (IUTObject s)) (es : List (Clue s)) (y : IUTObject t) :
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
  formula := fun w => ∃ c : IUTObject A, encode c.val = w.bits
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

theorem all_from_A (y : IUTObject B) : ∃ x, bridge.reconstruct x = y := by
  obtain ⟨x, hx⟩ := y.property
  exact ⟨x, Subtype.ext (congrArg Response.mk hx)⟩

def catalogue : List (IUTObject A) :=
  (List.range 480).attach.map fun i => ⟨i.val, List.mem_range.mp i.property⟩

/-- 主定理。全480回路を母集団とし、重複を重みとして引き継ぐ。
    任意の手数で、Bの許容候補はAの許容候補の像にちょうど一致する。 -/
theorem mutation_consistency (mode : Mode) (es : List (Clue A)) (y : IUTObject B) :
    survives mode (catalogue.map bridge.reconstruct) y [] (es.map (send bridge)) ↔
      ∃ x, bridge.reconstruct x = y ∧ survives mode catalogue x [] es :=
  bridge_ok.image_exact all_from_A mode catalogue es y

/-- 翻訳後も同じ正解を残せるか。元で規則と整合した履歴が前提。 -/
theorem target_survives (mode : Mode) (target : IUTObject A) (es : List (Clue A))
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
    ¬ ∃ decode : IUTObject B → IUTObject A, ∀ x, decode (bridge.reconstruct x) = x := by
  rintro ⟨decode, h⟩
  let a : IUTObject A := ⟨(2 : Nat), by simp [A]⟩
  let b : IUTObject A := ⟨(4 : Nat), by simp [A]⟩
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

section PartChoice
/-!
# 観測から行動を選んでよい条件
同じ記録を与える候補すべてを相手にする。識別したい対象、許される操作、記録の型は任意。
-/
set_option autoImplicit false

namespace Choice
universe u v w z
variable {State : Type u} {Info : Type v} {Act : Type w}

/-- 記録を見て一つの行動を決め、どの状態でも成功する。 -/
def Solves (see : State → Info) (ok : State → Act → Prop) : Prop :=
  ∃ policy : Info → Act, ∀ x, ok x (policy (see x))

/-- 一つの記録に対して、それと整合する全候補に通用する共通の行動がある。 -/
def Common (see : State → Info) (ok : State → Act → Prop) : Prop :=
  ∀ r, ∃ a, ∀ x, see x = r → ok x a

/-- どの記録にも共通の成功手があることが、記録だけで行動を決められる必要十分条件。
    記録の型に未使用の値がある場合も、方針はそこに何らかの行動を割り当てる。
    右から左の一般的な存在証明は選択公理を使用する。 -/
theorem solves_iff_common (see : State → Info) (ok : State → Act → Prop) :
    Solves see ok ↔ Common see ok := by
  constructor
  · rintro ⟨f, hf⟩ r
    refine ⟨f r, ?_⟩
    rintro x rfl
    exact hf x
  · intro h
    obtain ⟨f, hf⟩ := Classical.axiomOfChoice h
    exact ⟨f, fun x => hf (see x) x rfl⟩

/-- 同一記録で正しい手が両立しない二例は、あらゆる決定的方針への反例になる。 -/
theorem obstruction {see : State → Info} {ok : State → Act → Prop}
    {x y : State} (eq : see x = see y) (bad : ∀ a, ok x a → ok y a → False) :
    ¬ Solves see ok := by
  rintro ⟨f, hf⟩
  exact bad (f (see y)) (by rw [← eq]; exact hf x) (hf y)

/-- 追加情報を無視できるなら、元の方針をそのまま使える。 -/
theorem refine_info {Info' : Type z} {see : State → Info} {ok : State → Act → Prop}
    {more : State → Info'} (forget : Info' → Info) (restore : ∀ x, forget (more x) = see x)
    (old : Solves see ok) : Solves more ok := by
  obtain ⟨f, hf⟩ := old
  exact ⟨fun r => f (forget r), fun x => by simpa only [restore] using hf x⟩

#print axioms solves_iff_common
#print axioms obstruction
end Choice
end PartChoice

section PartControl
/-!
# 回答の保存から介入の選択へ
既存の AionKairos.MixedReference.output、encode、bridge をそのまま呼ぶ。
入力は上位ビットから A B C D。質問が終わった後、16入力のどれを指定されても
実現可能な反転を一手で行いたい。効く手がなければ成功要件を課さない。
-/
set_option autoImplicit false
namespace Control
open AionKairos AionKairos.MixedReference Choice

abbrev Circuit := Fin 480
abbrev Input := Fin 16
abbrev Plan := Input → Bool
abbrev Probe := Input × Bool

def asA (c : Circuit) : IUTObject A := ⟨c.val, c.isLt⟩

/-- 以前の証明の B 側のビット列そのもの。 -/
def record (c : Circuit) : Nat := encode c.val

theorem same_record (c : Circuit) :
    (bridge.reconstruct (asA c)).val.bits = record c := rfl

/-- false は第1、true は第2ゲート。その出力を反転して下流も再計算する。 -/
def hits (c : Circuit) (i : Input) (g : Bool) : Bool :=
  output c.val i.val 0 != output c.val i.val (if g then 2 else 1)

def feasible (c : Circuit) (i : Input) : Bool := hits c i false || hits c i true

def correct (c : Circuit) (p : Plan) : Prop :=
  ∀ i : Input, feasible c i = true → hits c i (p i) = true

/-- 通常出力と介入可否が一致しても、この入力で必要な操作は正反対。 -/
structure Opposite (x y : Circuit) (i : Input) : Prop where
  same : record x = record y
  x1 : hits x i false = true
  x2 : hits x i true = false
  y1 : hits y i false = false
  y2 : hits y i true = true

theorem Opposite.impossible {x y : Circuit} {i : Input} (h : Opposite x y i) (p : Plan) :
    correct x p → correct y p → False := by
  intro goodX goodY
  have hx := goodX i (by simp [feasible, h.x1])
  have hy := goodY i (by simp [feasible, h.y2])
  cases hp : p i with
  | false => simp [hp, h.y1] at hy
  | true => simp [hp, h.x2] at hx

set_option maxRecDepth 4096
set_option maxHeartbeats 1800000

theorem two_four : Opposite 2 4 4 := by
  constructor <;> decide

/-- 不可能性は観測を処理するアルゴリズムの性能に依存しない。 -/
theorem no_plan_from_record : ¬ Solves record correct :=
  obstruction two_four.same two_four.impossible

/-- 32問の表現に変換した後、どんな棄却履歴・選択方式でも、2と4の残留判定は同じ。
    この文は両方が残ることを主張しない。 -/
theorem same_survival (mode : Mode) (es : List (Clue A)) :
    survives mode catalogue (asA 2) [] es ↔ survives mode catalogue (asA 4) [] es := by
  have eq : bridge.reconstruct (asA 2) = bridge.reconstruct (asA 4) :=
    Subtype.ext (congrArg Response.mk two_four.same)
  rw [← bridge_ok.history mode catalogue (asA 2) [] es,
      ← bridge_ok.history mode catalogue (asA 4) [] es, eq]

/-- 制御に十分な観測でも配線の識別ができない例。3列は無介入、第1、第2。 -/
theorem same_effects_distinct :
    (25 : Circuit) ≠ 49 ∧
    ∀ i : Input, ∀ k : Fin 3, output 25 i.val k.val = output 49 i.val k.val := by
  decide

def inputs : List Input := (List.range 16).attach.map fun i => ⟨i.val, List.mem_range.mp i.property⟩
def circuits : List Circuit := (List.range 480).attach.map fun i => ⟨i.val, List.mem_range.mp i.property⟩
def index : List (Circuit × Nat) := circuits.map fun c => (c, record c)

def candidates (r : Nat) : List Circuit :=
  (index.filter fun z => z.2 == r).map Prod.fst

/-- 第1が全候補に対して安全ならそれを選び、それ以外は第2を選ぶ。 -/
def pick (xs : List Circuit) : Plan := fun i => !(xs.all fun x => hits x i false)

def checkPlan (xs : List Circuit) : Bool :=
  let f := pick xs
  inputs.all fun i => xs.all fun c => !feasible c i || hits c i (f i)

/-- 追加質問はすべて、指定した入力で第1ゲートが効くかを一ビットで尋ねる。 -/
def five : List Probe := [((3 : Input),false),(5,false),(6,false),(9,false),(10,false)]

def ask (p : Probe) (c : Circuit) : Bool := hits c p.1 p.2

def fixedRead (ps : List Probe) (c : Circuit) : Nat × List Bool :=
  (record c, ps.map fun p => ask p c)

def fixedPolicy (ps : List Probe) (r : Nat × List Bool) : Plan :=
  pick ((candidates r.1).filter fun c => (ps.map fun p => ask p c) == r.2)

/-- 記録から質問を選ぶ。一手が既に共通なら問い合わせない。 -/
def nextProbe (r : Nat) : Option Probe :=
  let xs := candidates r
  if checkPlan xs then none
  else five.find? fun p => xs.any (ask p) && !xs.all (ask p)

def adaptiveRead (c : Circuit) : Nat × Option Bool :=
  (record c, (nextProbe (record c)).map fun p => ask p c)

def adaptivePolicy (r : Nat × Option Bool) : Plan :=
  let q := nextProbe r.1
  pick ((candidates r.1).filter fun c => (q.map fun p => ask p c) == r.2)

/-- 正解回路を方針に渡さず、与えられた記録と追加の返答だけで全入力に対処できる。 -/
theorem fixed_verified : ∀ c : Circuit, ∀ i : Input, feasible c i = true →
    hits c i (fixedPolicy five (fixedRead five c) i) = true := by native_decide

theorem adaptive_verified : ∀ c : Circuit, ∀ i : Input, feasible c i = true →
    hits c i (adaptivePolicy (adaptiveRead c) i) = true := by native_decide

theorem fixed_five : Solves (fixedRead five) correct := ⟨fixedPolicy five, fixed_verified⟩

theorem adaptive_one : Solves adaptiveRead correct := ⟨adaptivePolicy, adaptive_verified⟩

/-- この方針が追加質問をする回路数、および実現できる入力の総数。 -/
theorem totals :
    (circuits.filter (fun c => (nextProbe (record c)).isSome)).length = 264 ∧
    (circuits.map (fun c => (inputs.filter (feasible c)).length)).foldl (· + ·) 0 = 5760 := by
  native_decide

#print axioms same_survival
#print axioms same_effects_distinct
#print axioms no_plan_from_record
#print axioms adaptive_one
#print axioms fixed_five
#print axioms totals

end Control
end PartControl

section PartThreshold
/-!
# 質問を事前に固定するときの下限

4個の入力をどう選んでも、そこで両ゲートを調べても区別できないのに
別の入力で正解のゲートが反対になる回路対が一組以上ある。
下の30組は証明のための例。全回路対を網羅する必要はない。
-/
set_option autoImplicit false
namespace Control
open Choice

structure Witness where
  x : Circuit
  y : Circuit
  target : Input
  mask : Nat
  deriving Repr

/-- mask は入力別の相違。下位から i 番目がゼロなら、その入力では両ゲートの効果が一致する。 -/
def witnesses : List Witness := [
  ⟨ 81,   9, 10, 0x3C00⟩,
  ⟨ 87,  15,  2, 0x003C⟩,
  ⟨161,  17,  9, 0x5A00⟩,
  ⟨167,  23,  1, 0x005A⟩,
  ⟨241,  33,  6, 0x30C0⟩,
  ⟨247,  39,  2, 0x030C⟩,
  ⟨321,  41,  5, 0x50A0⟩,
  ⟨327,  47,  1, 0x050A⟩,
  ⟨401,  57,  3, 0x7888⟩,
  ⟨407,  63,  1, 0x111E⟩,
  ⟨169,  97,  9, 0x6600⟩,
  ⟨175, 103,  1, 0x0066⟩,
  ⟨249, 113,  6, 0x0CC0⟩,
  ⟨255, 119,  4, 0x0330⟩,
  ⟨329, 121,  5, 0x6CA0⟩,
  ⟨335, 127,  1, 0x0536⟩,
  ⟨409, 137,  3, 0x4488⟩,
  ⟨415, 143,  1, 0x1122⟩,
  ⟨257, 193,  6, 0x6AC0⟩,
  ⟨199, 263,  1, 0x0356⟩,
  ⟨337, 201,  5, 0x0AA0⟩,
  ⟨343, 207,  4, 0x0550⟩,
  ⟨417, 217,  3, 0x2288⟩,
  ⟨423, 223,  2, 0x1144⟩,
  ⟨353, 281,  5, 0x6060⟩,
  ⟨359, 287,  1, 0x0606⟩,
  ⟨433, 297,  3, 0x4848⟩,
  ⟨439, 303,  1, 0x1212⟩,
  ⟨441, 377,  3, 0x2828⟩,
  ⟨447, 383,  2, 0x1414⟩]

def blank (w : Witness) (i : Input) : Bool := !(w.mask.testBit i.val)

def valid (w : Witness) : Prop :=
  record w.x = record w.y ∧
  hits w.x w.target false = true ∧ hits w.x w.target true = false ∧
  hits w.y w.target false = false ∧ hits w.y w.target true = true ∧
  ∀ i : Input, blank w i = true → ∀ g : Bool, hits w.x i g = hits w.y i g

instance (w : Witness) : Decidable (valid w) := by unfold valid; infer_instance

/-- 30組の回路番号・反転目標・マスクを実際の回路定義から検査。 -/
theorem valid_witnesses : ∀ w ∈ witnesses, valid w := by
  have h : (witnesses.all (fun w => decide (valid w))) = true := by native_decide
  intro w hw
  exact of_decide_eq_true (List.all_eq_true.mp h w hw)

/-- 重複も含めた16^4通り。入力だけで反例が得られ、ゲート番号はどちらでもよい。 -/
theorem four_miss : ∀ a b c d : Input, witnesses.any
    (fun w => blank w a && blank w b && blank w c && blank w d) = true := by
  native_decide

/-- 4問より短ければゼロで埋める。実際に含まれる質問についてだけ一致を使う。 -/
theorem missed_pair (ps : List Probe) (hl : ps.length ≤ 4) :
    ∃ w ∈ witnesses, ∀ p ∈ ps, blank w p.1 = true := by
  let atPos := fun n => (ps.getD n (0,false)).1
  obtain ⟨w, hw, eq⟩ := List.any_eq_true.mp (four_miss (atPos 0) (atPos 1) (atPos 2) (atPos 3))
  simp only [Bool.and_eq_true] at eq
  refine ⟨w, hw, ?_⟩
  intro p hp
  obtain ⟨n, hn, rfl⟩ := List.mem_iff_getElem.mp hp
  have atN : atPos n = ps[n].1 := by
    simp [atPos, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hn]
  rw [← atN]
  have h : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 := by omega
  rcases h with rfl | rfl | rfl | rfl
  · exact eq.1.1.1
  · exact eq.1.1.2
  · exact eq.1.2
  · exact eq.2

/-- 同じ質問列を全回路に課す。答えの処理方法は任意。 -/
theorem fixed_four_impossible (ps : List Probe) (hl : ps.length ≤ 4) :
    ¬ Solves (fixedRead ps) correct := by
  obtain ⟨w, hw, missed⟩ := missed_pair ps hl
  obtain ⟨s, a, b, c, d, eq⟩ := valid_witnesses w hw
  have conflict : Opposite w.x w.y w.target := ⟨s,a,b,c,d⟩
  have same : fixedRead ps w.x = fixedRead ps w.y := by
    unfold fixedRead
    rw [s]
    exact congrArg (Prod.mk (record w.y))
      (List.map_congr_left fun p hp => eq p.1 (missed p hp) p.2)
  exact obstruction same conflict.impossible

/-- 事前固定で必要な最小の追加質問数は厳密に5。 -/
theorem fixed_minimum :
    (∃ ps : List Probe, ps.length = 5 ∧ Solves (fixedRead ps) correct) ∧
    (∀ ps : List Probe, Solves (fixedRead ps) correct → 5 ≤ ps.length) := by
  refine ⟨⟨five, rfl, fixed_five⟩, ?_⟩
  intro ps ok
  have h : ¬ ps.length ≤ 4 := fun small => fixed_four_impossible ps small ok
  omega

/-- 32問の記録の後に選べば追加は最大1問。追加なしでは不可能。 -/
theorem adaptive_minimum :
    Solves adaptiveRead correct ∧ ¬ Solves record correct :=
  ⟨adaptive_one, no_plan_from_record⟩

#print axioms valid_witnesses
#print axioms four_miss
#print axioms fixed_minimum
#print axioms adaptive_minimum
end Control
end PartThreshold

section PartSelfWorld
/-!
# 自分と世界を区別するには何が必要か

Aion-Epistemic-Intervention の lab.py / readouts を一つの計器に射影する。
各質問は、複製二つ、二時点、同一の操作、同一の計器に対応する。
計器のビットでの初期値 B、マスク G、課題 T は二時点で固定する。
変化は一方だけに生じる。D はその時点までの累積反転の一ビットである。
各群の失敗数が 0 または 4 になることは benchmark.py に由来するモデルの前提とする。

ここでの「内」「外」は実験装置の二つの側の名前である。
任意の有限長で成立する識別限界と、条件付きで識別できる十分な情報を扱う。
装置の構成、学習、発見率、実際の自己認識についての証明は含まない。
-/

set_option autoImplicit false

namespace SelfWorld

inductive Side where
  | inside
  | outside
  deriving DecidableEq, Repr

def other : Side → Side
  | .inside => .outside
  | .outside => .inside

theorem other_ne (s : Side) : other s ≠ s := by cases s <;> decide

/-- 違う位置への操作は、この計器にとっては何もしないのと同じ。
    反転はどちらを反転しても XOR が反転する。 -/
inductive Op where
  | idle
  | toggle
  | clamp (s : Side) (value : Bool)
  deriving Repr

def mirrorOp : Op → Op
  | .clamp s c => .clamp (other s) c
  | .idle => .idle
  | .toggle => .toggle

/-- 内部と外部の状態。Bool の != は排他的論理和。 -/
def bits (cause : Side) (b g d : Bool) : Bool × Bool :=
  match cause with
  | .inside  => ((b != g) != d, g)
  | .outside => (b != g, g != d)

def channel (op : Op) (x y : Bool) : Bool :=
  match op with
  | .idle => x != y
  | .toggle => (!x) != y
  | .clamp .inside c => c != y
  | .clamp .outside c => x != c

def loss (cause : Side) (b g t d : Bool) (op : Op) : Nat :=
  let xy := bits cause b g d
  if channel op xy.1 xy.2 != t then 4 else 0

/-- 同じマスク・同じ反転履歴で原因だけを入れ替えても、通常観測と反転は不変。 -/
theorem no_clamp (b g t d : Bool) :
    (loss .inside b g t d .idle = loss .outside b g t d .idle) ∧
    (loss .inside b g t d .toggle = loss .outside b g t d .toggle) := by
  cases b <;> cases g <;> cases t <;> cases d <;> decide

/-- G を G XOR B に替え、内部と外部の役割を交換できる。 -/
theorem swap_bits (s : Side) (b g d : Bool) :
    bits (other s) b (g != b) d = ((bits s b g d).2, (bits s b g d).1) := by
  cases s <;> cases b <;> cases g <;> cases d <;> rfl

theorem swap_channel (op : Op) (x y : Bool) :
    channel (mirrorOp op) y x = channel op x y := by
  cases op with
  | idle => cases x <;> cases y <;> rfl
  | toggle => cases x <;> cases y <;> rfl
  | clamp s c => cases s <;> cases x <;> cases y <;> cases c <;> rfl

/-- 操作先も入れ替えるなら、固定操作を含めても失敗数は変わらない。 -/
theorem mirror_loss (s : Side) (b g t d : Bool) (op : Op) :
    loss (other s) b (g != b) t d (mirrorOp op) = loss s b g t d op := by
  unfold loss
  simp only [swap_bits, swap_channel]

/-- 質問の番号から実際の配線やビットがどう決まるかは、質問者には見えない。 -/
structure Probe where
  b : Bool
  g : Bool
  t : Bool
  d₁ : Bool
  d₂ : Bool
  op : Op

def mirror (p : Probe) : Probe :=
  {p with g := p.g != p.b, op := mirrorOp p.op}

abbrev Reply := Nat × Nat

def reply (s : Side) (p : Probe) : Reply :=
  (loss s p.b p.g p.t p.d₁ p.op, loss s p.b p.g p.t p.d₂ p.op)

theorem mirror_reply (s : Side) (p : Probe) :
    reply (other s) (mirror p) = reply s p := by
  simp only [reply, mirror, mirror_loss]

variable {Q : Type}

abbrev History (Q : Type) := List (Q × Reply)

/-- 方針は過去の質問番号と回答から次の質問を自由に選ぶ。最新の記録が先頭。
    乱数を使うなら、同じ乱数列を両側の方針に固定した一回分に対応する。 -/
def run (ask : History Q → Q) (answer : Q → Reply) : Nat → History Q
  | 0 => []
  | n+1 =>
    let h := run ask answer n
    let q := ask h
    (q, answer q) :: h

/-- 何も固定せずに通常観測と反転だけを使う場合は、配線を交換する必要もない。 -/
theorem ordinary_history (ask : History Q → Q) (wire : Q → Probe)
    (noFixed : ∀ q, (wire q).op = .idle ∨ (wire q).op = .toggle) (n : Nat) :
    run ask (fun q => reply .inside (wire q)) n =
    run ask (fun q => reply .outside (wire q)) n := by
  have same (q : Q) : reply .inside (wire q) = reply .outside (wire q) := by
    unfold reply
    rcases noFixed q with h | h
    · rw [h]
      apply Prod.ext <;> exact (no_clamp _ _ _ _).1
    · rw [h]
      apply Prod.ext <;> exact (no_clamp _ _ _ _).2
  induction n with
  | zero => rfl
  | succ n ih => simp only [run, ih, same]

/-- 匿名の操作・観測を何回適応的に選んでも、鏡像の履歴は一致する。 -/
theorem mirror_history (ask : History Q → Q) (wire : Q → Probe) (s : Side) (n : Nat) :
    run ask (fun q => reply (other s) (mirror (wire q))) n =
    run ask (fun q => reply s (wire q)) n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [run, ih, mirror_reply]

/-- 二択で必ず答える判定器は、鏡像の二例のちょうど一方にしか正解できない。
    したがって、この二例を等しく採点した場合の正答率は 1/2 となる。 -/
theorem exactly_one_correct (ask : History Q → Q) (wire : Q → Probe)
    (guess : History Q → Side) (s : Side) (n : Nat) :
    (guess (run ask (fun q => reply s (wire q)) n) = s) ↔
    (guess (run ask (fun q => reply (other s) (mirror (wire q))) n) ≠ other s) := by
  rw [mirror_history]
  generalize guess _ = r
  cases s <;> cases r <;> decide

set_option maxHeartbeats 1200000 in
/-- 有効な位置を同じ値に固定して二回測る。差が出ることの必要十分条件は、
    二時点で累積反転が異なり、かつ変化の起きた側が固定した側の反対であること。 -/
theorem clamp_iff (s fixed : Side) (b g t c d₁ d₂ : Bool) :
    (loss s b g t d₁ (.clamp fixed c) ≠ loss s b g t d₂ (.clamp fixed c)) ↔
    (d₁ ≠ d₂ ∧ s = other fixed) := by
  cases s <;> cases fixed <;> cases b <;> cases g <;> cases t <;>
    cases c <;> cases d₁ <;> cases d₂ <;> decide

/-- 固定した側の名前さえ分かれば、差が出たときは原因を特定できる。
    差が出ないときに逆側との結論を出す規則はここには含めない。 -/
theorem named_clamp (s fixed : Side) (b g t c d₁ d₂ : Bool)
    (seen : loss s b g t d₁ (.clamp fixed c) ≠ loss s b g t d₂ (.clamp fixed c)) :
    s = other fixed :=
  ((clamp_iff s fixed b g t c d₁ d₂).mp seen).2

/-- 反応があった二例では、操作先が同じ側かどうかと、原因が同じ側かどうかが
    一致する。従って操作先を左右の二群に正しく分けてあれば、原因名の分かる
    反応例一つから他の反応例の向きが決まる。二群の学習そのものは仮定。 -/
theorem one_anchor (s₀ s f₀ f : Side) (b₀ g₀ t₀ c₀ x₀ y₀ b g t c x y : Bool)
    (anchor : loss s₀ b₀ g₀ t₀ x₀ (.clamp f₀ c₀) ≠ loss s₀ b₀ g₀ t₀ y₀ (.clamp f₀ c₀))
    (seen : loss s b g t x (.clamp f c) ≠ loss s b g t y (.clamp f c)) :
    s = s₀ ↔ f = f₀ := by
  rw [named_clamp _ _ _ _ _ _ _ _ anchor, named_clamp _ _ _ _ _ _ _ _ seen]
  cases f <;> cases f₀ <;> decide

#print axioms ordinary_history
#print axioms mirror_history
#print axioms exactly_one_correct
#print axioms clamp_iff
#print axioms named_clamp
#print axioms one_anchor

end SelfWorld
end PartSelfWorld

section PartStopping
/-!
# もう一問聞く必要があるのはいつか
実際の質問方針の停止条件を、候補全体に対する共通の成功手と結び付ける。
-/
set_option autoImplicit false
namespace Control
open AionKairos AionKairos.MixedReference Choice

/-- 旧ファイルの「質問の保存」から、出力を反転できるかどうかも一致する。 -/
theorem same_feasibility (i : Input) (c d : Circuit) (same : record c = record d) :
    feasible c i = feasible d i := by
  have eq : bridge.reconstruct (asA c) = bridge.reconstruct (asA d) :=
    Subtype.ext (congrArg Response.mk same)
  let q : Fin 32 := ⟨i.val + 16, by omega⟩
  have h : ans (asA c) q = ans (asA d) q := by
    rw [← bridge_ok.observations (asA c) q, ← bridge_ok.observations (asA d) q, eq]
  change answer c.val (i.val + 16) = answer d.val (i.val + 16) at h
  have ha : ¬ i.val + 16 < 16 := by omega
  have hb : (i.val + 16) % 16 = i.val := by omega
  simp only [answer, ha, hb, if_false] at h
  exact h

/-- 記録に整合する候補すべてを残せている場合が、ここで扱う停止問題。 -/
def ready (r : Nat) : Prop :=
  ∃ p : Plan, ∀ x : Circuit, record x = r → correct x p

theorem compatible {x : Circuit} {r : Nat} (h : x ∈ candidates r) : record x = r := by
  obtain ⟨pair, hp, rfl⟩ := List.mem_map.mp h
  obtain ⟨hi, he⟩ := List.mem_filter.mp hp
  obtain ⟨c, _, rfl⟩ := List.mem_map.mp hi
  exact beq_iff_eq.mp he

/-- もし共通手が存在すれば、全員に第1が効けば第1、そうでなければ第2という方針で足りる。 -/
theorem check_of_ready (r : Nat) (h : ready r) : checkPlan (candidates r) = true := by
  obtain ⟨p, good⟩ := h
  apply List.all_eq_true.mpr
  intro i _
  apply List.all_eq_true.mpr
  intro c hc
  have ec := compatible hc
  cases hf : feasible c i with
  | false => simp
  | true =>
    apply (Bool.or_eq_true _ _).mpr
    right
    unfold pick
    cases ha : (candidates r).all (fun x => hits x i false) with
    | true => exact List.all_eq_true.mp ha c hc
    | false =>
      have hp : p i = true := by
        cases he : p i with
        | true => rfl
        | false =>
          obtain ⟨d, hd, bad⟩ := List.all_eq_false.mp ha
          have ed := compatible hd
          have fd := (same_feasibility i d c (ed.trans ec.symm)).trans hf
          have hit := good d ed i fd
          rw [he] at hit
          exact False.elim (bad hit)
      have hit := good c ec i hf
      rw [hp] at hit
      exact hit

/-- この方針は、追加情報なしで全候補を制御できる場合、かつその場合に限り停止する。 -/
theorem stop_iff_ready (r : Nat) : nextProbe r = none ↔ ready r := by
  constructor
  · intro stopped
    refine ⟨adaptivePolicy (r, none), ?_⟩
    intro x eq
    have read : adaptiveRead x = (r, none) := by simp [adaptiveRead, eq, stopped]
    rw [← read]
    exact adaptive_verified x
  · intro h
    simp [nextProbe, check_of_ready r h]

/-- 216回路で停止、264回路で追加が必要。回路数を数え、記録の種類数とは区別する。 -/
theorem necessary_count :
    (circuits.filter (fun c => (nextProbe (record c)).isSome)).length = 264 ∧
    (∀ c : Circuit, (nextProbe (record c)).isSome = true ↔ ¬ ready (record c)) := by
  refine ⟨totals.1, ?_⟩
  intro c
  rw [← stop_iff_ready]
  cases nextProbe (record c) <;> simp

#print axioms same_feasibility
#print axioms stop_iff_ready
#print axioms necessary_count
end Control

namespace SelfWorld
open Choice

/-- 同じ一般定理を、匿名の計器で原因を判定する問題にも適用する。
    状態には原因と配線の両方を含める。二つの鏡像が許される設定が前提。 -/
theorem no_universal_naming {Q : Type} (ask : History Q → Q) (wire : Q → Probe) (n : Nat) :
    ¬ Solves
        (fun z : Side × (Q → Probe) => run ask (fun q => reply z.1 (z.2 q)) n)
        (fun z name => z.1 = name) := by
  apply obstruction (x := (other Side.inside, fun q => mirror (wire q)))
      (y := (Side.inside, wire)) (mirror_history ask wire Side.inside n)
  intro a hx hy
  exact other_ne Side.inside (hx.trans hy.symm)

#print axioms no_universal_naming
end SelfWorld
end PartStopping

#print axioms AionKairos.MixedReference.mutation_consistency
#print axioms AionKairos.MixedReference.output_only_fails
#print axioms Control.two_four
