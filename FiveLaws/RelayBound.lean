import Shanti
import Common

/-!
# Yada-Relay　全機械の識別には実演が最少で何例要るか

Shanti.lean の Machine と、Yada-Relay/relay.rs の respond の入出力を使う。
1回に質問者が指定できるのは8ビット記号一つと13点の環一つ。
返信は同じ未知の機械が一歩進めた8ビット記号と13点の環。雑音はなく、全履歴を使える。
質問は履歴で決める。機械の番号や、規則を知る第三者からのヒントは受け取らない。

目標はクラス内のどの機械も正確に復元できること。特定の一台を合格させる
最小例数、平均的な例数や、学習プログラムの収束に関する主張は含まない。
-/

set_option autoImplicit false
namespace RelayBound
open Shanti

abbrev Frame := Word × Ring
abbrev History := List (Frame × Frame)
abbrev Policy := History → Frame

def respond (m : Machine) (q : Frame) : Frame :=
  (predict m q.1, fun i => m.rule (window q.2 i))

def logbook (ask : Policy) (n : Nat) (m : Machine) : History :=
  Common.transcript respond ask m n

/-- 識別対象の部分族。出力の第0ビットだけ18通りに変える。
    規則254と、残りの7桁の恒等変換はすべての機械で同じ。 -/
def family (f : Feature) : Machine :=
  ⟨fun k => k.val != 0, fun j => if j = 0 then f else identityBit j⟩

private instance : Nonempty Machine := ⟨family 0⟩

theorem family_injective (f g : Feature) (h : family f = family g) : f = g :=
  congrArg (fun m => m.word 0) h

/-- 18機械は表記だけでなく、全入力での応答を比較しても区別できる。 -/
theorem family_separates (f g : Feature)
    (h : ∀ q, respond (family f) q = respond (family g) q) : f = g := by
  apply distinct_columns f g
  apply List.map_congr_left
  intro x _
  exact congrArg (fun a : Frame => a.1 0) (h (x, seed))

/-- 同じ質問をしたときに変わり得る返信は、21ビット中の1ビットだけ。 -/
theorem one_bit (q : Frame) (f g : Feature) (h : evalFeature f q.1 = evalFeature g q.1) :
    respond (family f) q = respond (family g) q := by
  apply Prod.ext
  · funext j
    change predict (family f) q.1 j = predict (family g) q.1 j
    by_cases hj : j = 0
    · subst j
      exact h
    · simp only [predict, family, if_neg hj]
  · rfl

private def push {n : Nat} (p : Fin (2^n)) (b : Bool) : Fin (2^(n+1)) :=
  ⟨2 * p.val + b.toNat, by rw [Nat.pow_succ]; have := b.toNat_le; omega⟩

private theorem split_push {n : Nat} {p q : Fin (2^n)} {a b : Bool}
    (h : push p a = push q b) : p = q ∧ a = b := by
  have e := congrArg Fin.val h
  simp only [push] at e
  cases a <;> cases b <;> simp at * <;> omega

/-- 直前までの全履歴を見て次の入力を選ぶ場合も、質問者が知る必要のある
    未知の情報を、時刻順に1ビットずつ保存できる。 -/
def compressed (ask : Policy) (f : Feature) : (n : Nat) → Fin (2^n)
  | 0 => ⟨0, by decide⟩
  | n+1 => push (compressed ask f n)
      (evalFeature f (ask (logbook ask n (family f))).1)

theorem same_history (ask : Policy) (f g : Feature) (n : Nat)
    (h : compressed ask f n = compressed ask g n) :
    logbook ask n (family f) = logbook ask n (family g) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [compressed] at h
    obtain ⟨older, latest⟩ := split_push h
    have equal := ih older
    rw [equal] at latest
    have one := one_bit (ask (logbook ask n (family g))) f g latest
    unfold logbook at *
    simp only [Common.transcript, equal, one]

/-- 決定的な質問者が全機械を復元できるなら、18 ≤ 2^n が必要。 -/
theorem adaptive_lower (ask : Policy) (n : Nat)
    (h : Common.Recovers (logbook ask n) id) : 5 ≤ n := by
  have recover : Common.Recovers (fun f => compressed ask f n) family := by
    apply (Common.factor _ _).mpr
    intro f g same
    exact (Common.factor _ _).mp h _ _ (same_history ask f g n same)
  have bound : 18 ≤ 2^n :=
    Common.distinct_bound (fun i : Fin 18 => i) family_injective recover
  apply Classical.byContradiction
  intro lt
  have top : 2^n ≤ 2^4 := Nat.pow_le_pow_right (by decide) (by omega)
  omega

/-- 順に5記号を送る固定方針。実演ごとに環を異なる量だけ回転してよい。
    6問目以降の既定値は、5問での識別には使わない。 -/
def compact (r : Bit) (mask : Word) (shift : Nat → Fin 13) : Policy :=
  fun h => (mix r mask (keys.getD h.length (fun _ => false)), shifted (shift h.length))

/-- 全返信から記号を送信した順に取り出す。 -/
def wordLog (h : History) : List Word := h.reverse.map (fun a => a.2.1)

/-- 履歴は最新のものが先頭なので、5問目の点灯状況を使う。 -/
def lastRing (h : History) : Ring :=
  match h with
  | [] => fun _ => false
  | a :: _ => a.2.2

private theorem five_words (m : Machine) (r : Bit) (mask : Word) (shift : Nat → Fin 13) :
    wordLog (logbook (compact r mask shift) 5 m) =
    keys.map (fun x => predict m (mix r mask x)) := by rfl

private theorem fifth_ring (m : Machine) (r : Bit) (mask : Word) (shift : Nat → Fin 13) :
    lastRing (logbook (compact r mask shift) 5 m) =
    (fun i => m.rule (window (shifted (shift 4)) i)) := by rfl

/-- 5問で規則と8個の特徴量をすべて復元できる。復号関数の存在を主張する。
    Common.factor の十分性の向きは古典的な選択を使う。 -/
theorem compact5_recovers (r : Bit) (mask : Word) (shift : Nat → Fin 13) :
    Common.Recovers (logbook (compact r mask shift) 5) id := by
  apply (Common.factor _ _).mpr
  intro a b same
  apply compact5_exact a b r mask (shift 4)
  constructor
  · have hr := congrArg lastRing same
    rw [fifth_ring, fifth_ring] at hr
    exact congrFun hr
  · have hw := congrArg wordLog same
    rw [five_words, five_words] at hw
    exact List.map_inj_left.mp hw

/-- 5回の固定実演で達成でき、適応的に質問しても最悪時に5回は必要。 -/
theorem exact_minimum :
    (∃ ask : Policy, Common.Recovers (logbook ask 5) id) ∧
    (∀ ask : Policy, ∀ n, Common.Recovers (logbook ask n) id → 5 ≤ n) :=
  ⟨⟨_, compact5_recovers 0 (fun _ => false) (fun _ => 0)⟩, adaptive_lower⟩

#print axioms family_separates
#print axioms same_history
#print axioms adaptive_lower
#print axioms compact5_recovers
#print axioms exact_minimum

end RelayBound
