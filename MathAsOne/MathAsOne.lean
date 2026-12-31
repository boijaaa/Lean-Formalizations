import AnyBase
/-
  Math as One　Lean が通した定義の間違いを、人が答えられる質問で見つける

  ■ 監査する定義
     AnyBase.lean の times、EnoughByAnswer、Shortest。
     Epistemic-Exoskeleton v0.14 の any_base.lean と同じ内容。

  ■ 仕込んだ間違い
     A 筆算 9個、B「例題が足りる」 5個、C「最短」 3個。どれも Lean は定義として受け入れる。

  ■ 確かめ方
       lean -o AnyBase.olean AnyBase.lean
       LEAN_PATH=. lean MathAsOne.lean
     Lean 4.13.0。外部パッケージなし。#guard は、式が成り立たなければエラーになる。

  Lean のコードは Claude が書いた。
-/
open Multiplication
namespace MathAsOne

/-! ## A  ×3 の筆算 -/
abbrev Mch := Machine (Fin 3) (Fin 10) (Fin 10)
def good : Mch := times 10 3 (by decide) (by decide)
def dropInAnswer : Mch := { good with out := fun _ d => ⟨(3*d.val)%10, by omega⟩ }
def dropInCarry  : Mch := { good with next := fun _ d => ⟨(3*d.val)/10, by omega⟩ }
def neverCarry   : Mch := { good with next := fun _ _ => 0 }
def addInstead   : Mch := { good with out := fun c d => ⟨(3+d.val+c.val)%10, by omega⟩ }
def carryAtMost1 : Mch := { good with next := fun c d => ⟨min ((3*d.val+c.val)/10) 1, by omega⟩ }
def carryTooEarly: Mch := { good with out := fun c d => ⟨(3*(d.val+c.val))%10, by omega⟩ }
def missExactTen : Mch := { good with next := fun c d => ⟨(3*d.val+c.val-1)/10, by omega⟩ }

def digits : Nat → Nat → List (Fin 10)
  | 0, _ => []
  | k+1, n => ⟨n%10, by omega⟩ :: digits k (n/10)
def use (M : Mch) (s : Fin 3) (n : Nat) : Nat := value (answer M s (digits 3 n))

def wrong : List (String × (Nat → Nat)) := [
  ("答えを書くとき繰り上がりを足し忘れる", use dropInAnswer 0),
  ("次へ渡すとき前の繰り上がりを忘れる", use dropInCarry 0),
  ("一度も繰り上げない", use neverCarry 0),
  ("かけ算が足し算になっている", use addInstead 0),
  ("繰り上がりが1までしか渡らない", use carryAtMost1 0),
  ("かける前に繰り上がりを足す", use carryTooEarly 0),
  ("ちょうど10、20のとき繰り上げない", use missExactTen 0),
  ("最初から1繰り上がっている", use good 1),
  ("数字を逆の順に読む", fun n => value (answer good 0 (digits 3 n)).reverse)]

def qs := List.range 334     -- 3倍が3桁までに収まる 0〜333
def hits (n : Nat) : Nat := (wrong.filter fun p => p.2 n != 3*n).length

-- 正しい定義は 0〜333 の全部で合う
#guard qs.all fun n => use good 0 n == 3*n
-- 間違いごとの、答えが外れる質問の数(334問中)。並びは wrong と同じ
#guard (wrong.map fun p => (qs.filter fun n => p.2 n != 3*n).length)
  == [270, 27, 270, 334, 162, 270, 18, 334, 300]
-- 1問で9個とも見つかる質問は、この9つだけ
#guard (qs.filter fun n => hits n == 9) == [67, 68, 69, 167, 168, 169, 267, 268, 269]
-- 67×3 への答え。正しくは 201
#guard (wrong.map fun p => p.2 67) == [81, 101, 81, 510, 191, 641, 101, 202, 102]
-- 12×3 で見つかるのは3個
#guard hits 12 == 3

/-! ## B  「例題が足りる」 -/
section
variable {S Q D : Type}
def workingShown (A : Machine S Q D) (s0 : S) (w : List Q) : Prop := EnoughWithWorking A s0 w
def noCondition (A : Machine S Q D) (s0 : S) (_ : List Q) : Prop :=
  ∀ M : Machine S Q D, ∀ v, answer M s0 v = answer A s0 v
def backwards (A : Machine S Q D) (s0 : S) (w : List Q) : Prop :=
  ∀ M : Machine S Q D, (∀ v, answer M s0 v = answer A s0 v) → answer M s0 w = answer A s0 w
def sameLength (A : Machine S Q D) (s0 : S) (w : List Q) : Prop :=
  ∀ M : Machine S Q D, answer M s0 w = answer A s0 w →
    ∀ v, v.length = w.length → answer M s0 v = answer A s0 v
def someone (A : Machine S Q D) (s0 : S) (w : List Q) : Prop :=
  ∃ M : Machine S Q D, answer M s0 w = answer A s0 w ∧ ∀ v, answer M s0 v = answer A s0 v
end
def silly : Mch := ⟨fun _ _ => 0, fun _ _ => 0⟩
theorem silly_ne : answer silly 0 [1] ≠ answer good 0 [1] := by decide

/-- 質問1  何も見せなくても足りるか。人の答えは「いいえ」 -/
theorem q1_good : ¬ EnoughByAnswer good 0 [] := fun h => silly_ne (h silly rfl [1])
theorem q1_working : ¬ workingShown good 0 [] := fun h => silly_ne (h silly rfl rfl [1])
theorem q1_noCondition : ¬ noCondition good 0 [] := fun h => silly_ne (h silly [1])
theorem q1_backwards : backwards good 0 [] := fun _ _ => rfl
theorem q1_sameLength : sameLength good 0 [] := by
  intro M _ v hv
  cases v with
  | nil => rfl
  | cons a t => simp at hv
theorem q1_someone : someone good 0 [] := ⟨good, rfl, fun _ => rfl⟩

/-- 質問2  うまく選べば足りる例題はあるか。答えは「はい」(times3 が証明済み)。
    workingShown は質問1でも2でも正しい定義と同じ答えになり、見つからない。 -/
theorem q2_good : ∃ w, EnoughByAnswer good 0 w := by
  obtain ⟨_, w, _, h⟩ := times3 10 (by decide)
  exact ⟨w, h⟩
theorem q2_working : ∃ w, workingShown good 0 w := by
  obtain ⟨w, h⟩ := q2_good
  exact ⟨w, fun M a _ => h M a⟩
theorem q2_noCondition : ¬ ∃ w, noCondition good 0 w := fun ⟨_, h⟩ => silly_ne (h silly [1])

/-! ## C  「最短」 -/
section
variable {Q : Type}
def onlyExists (E : List Q → Prop) (n : Nat) : Prop := ∃ w, w.length = n ∧ E w
def onlyLower (E : List Q → Prop) (n : Nat) : Prop := ∀ w, E w → n ≤ w.length
def strict (E : List Q → Prop) (n : Nat) : Prop := (∀ w, E w → n < w.length) ∧ ∃ w, w.length = n ∧ E w
end
/-- 3桁以上なら何でも足りる、という世界 -/
def three (w : List Unit) : Prop := 3 ≤ w.length
-- 質問は「最短は5桁か」「2桁か」「3桁か」。人の答えは順に いいえ、いいえ、はい
theorem c3_good : Shortest three 3 := ⟨fun _ h => h, [(),(),()], rfl, Nat.le_refl 3⟩
theorem c5_good : ¬ Shortest three 5 := fun h => absurd (h.1 [(),(),()] (Nat.le_refl 3)) (by decide)
theorem c2_good : ¬ Shortest three 2 := by
  rintro ⟨_, w, hl, h⟩; unfold three at h; omega
theorem c5_onlyExists : onlyExists three 5 := ⟨[(),(),(),(),()], rfl, by unfold three; decide⟩
theorem c2_onlyLower : onlyLower three 2 := fun _ h => Nat.le_trans (by decide) h
theorem c3_strict : ¬ strict three 3 := fun h => absurd (h.1 [(),(),()] (Nat.le_refl 3)) (by decide)
#print axioms silly_ne
#print axioms q1_good
#print axioms q1_working
#print axioms q1_noCondition
#print axioms q1_backwards
#print axioms q1_sameLength
#print axioms q1_someone
#print axioms q2_good
#print axioms q2_working
#print axioms q2_noCondition
#print axioms c3_good
#print axioms c5_good
#print axioms c2_good
#print axioms c5_onlyExists
#print axioms c2_onlyLower
#print axioms c3_strict
end MathAsOne
