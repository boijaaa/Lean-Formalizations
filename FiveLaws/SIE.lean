import Std

/-!
# SIE — 次の手を選ぶ情報と、探索を止める情報

参照した https://github.com/boijaaa/Structural-Intervention-Engine の Git blob
* README.md (f949f7bdc62bcd7153be3b5d86020a9a2e31455b), 296–298 行
* sie/sesm.py (80a93d2a3dd353c6e4b00c66338f8917846a60ab), 41–44, 103–136 行

対象は run の候補評価後から、停止・保留・実行の分岐まで。候補は毎回 1 件以上。
base は好みの学習を加える前の値で、構造的新規性・恐れ・反転ボーナス等の計算後。
通常の全順序では、全候補の base < θ は最大値 < θ と同値。
構造的新規性が正かどうかは計算済みのビットを受け取る。
候補生成、Jaccard 値や浮動小数点の計算、選んだ操作の物理的効果は対象外。
候補なし・予算切れ・手動終了を探索飽和と混同しない。
-/

namespace SIE

structure Candidate (α : Type) where
  base : α
  score : α        -- 学習補正後。選択順位には使うが飽和判定からは外れる。
  novel : Bool     -- structural > 0
  fear : α

structure Round (α : Type) where
  first : Candidate α
  rest : List (Candidate α)

structure Record where
  below : Bool     -- 全候補が基準値の閾値を下回る
  eligible : Bool  -- 猶予中に実行できる候補が少なくとも 1 件ある
  deriving DecidableEq, Repr

inductive Outcome where
  | stop | hold | execute
  deriving DecidableEq, Repr

section Observe

variable {α : Type} [LT α] [DecidableRel (fun a b : α => a < b)] [OfNat α 0] [DecidableEq α]

def observe (θ : α) (r : Round α) : Record :=
  let cs := r.first :: r.rest
  ⟨cs.all (fun c => decide (c.base < θ)),
   cs.any (fun c => c.novel && decide (c.fear = 0 ∨ c.fear < θ))⟩

end Observe

def advance (k : Nat) (b : Bool) : Nat := if b then k+1 else 0

/-- k は前回までの連続低迷回数。p は patience（実装では 1 以上）。 -/
def step (p k : Nat) (r : Record) : Outcome :=
  let next := advance k r.below
  if p ≤ next then .stop
  else if next = 0 ∨ r.eligible = true then .execute
  else .hold

/-- 保留した回も数える。停止と同時に、残りの列は読まなくなる。 -/
def replay (p k : Nat) : List Record → Bool
  | [] => false
  | r :: rs =>
    if step p k r = .stop then true else replay p (advance k r.below) rs

/-- 低迷の有無だけから、与えられた期間内の探索飽和を判定する。 -/
def saturates (p k : Nat) : List Bool → Bool
  | [] => false
  | b :: bs =>
    if p ≤ advance k b then true else saturates p (advance k b) bs

theorem stop_iff (p k : Nat) (r : Record) :
    step p k r = .stop ↔ p ≤ advance k r.below := by
  unfold step
  dsimp
  split
  · simp [*]
  · split <;> simp [*]

/-- 実行と保留を区別しなくても、探索飽和は判定できる。 -/
theorem replay_projection (p k : Nat) (rs : List Record) :
    replay p k rs = saturates p k (rs.map Record.below) := by
  induction rs generalizing k with
  | nil => rfl
  | cons r rs ih =>
    simp only [replay, List.map_cons, saturates, stop_iff, ih]

/-- 同じ低迷列が与えられれば、任意の期間内の飽和判定は一致する。
    実行した手が違うと次回の候補が変わり得るので、低迷列の一致は明示的な仮定。 -/
theorem same_below_same_stop (p k : Nat) (xs ys : List Record)
    (h : xs.map Record.below = ys.map Record.below) :
    replay p k xs = replay p k ys := by
  rw [replay_projection, replay_projection, h]

/-- n 回連続で低迷したときの厳密な停止条件。空列では新たな停止は起きない。 -/
theorem low_run (p k n : Nat) :
    saturates p k (List.replicate n true) = true ↔ 0 < n ∧ p ≤ k + n := by
  induction n generalizing k with
  | zero => simp [saturates]
  | succ n ih =>
    rw [List.replicate_succ, saturates]
    simp only [advance, if_true]
    split
    · simp
      omega
    · rw [ih]
      omega

/-- 固定の p に対し、未停止の k = 0,…,p−1 はすべて異なる未来を持つ。
    どの低迷列についても停止を正しく答えたいなら、これらの状態は区別が必要。 -/
theorem low_is_minimal {p k l : Nat} (hk : k < p) (hl : l < p) :
    (∀ bs : List Bool, saturates p k bs = saturates p l bs) ↔ k = l := by
  constructor
  · intro h
    have h₁ : saturates p l (List.replicate (p - k) true) = true := by
      rw [← h, low_run]
      omega
    have h₂ : saturates p k (List.replicate (p - l) true) = true := by
      rw [h, low_run]
      omega
    rw [low_run] at h₁ h₂
    omega
  · intro h bs
    rw [h]

/-- 任意の符号化について、未来の飽和判定を復元できれば未停止域で単射。 -/
theorem encoding_injective {Code : Type} (p : Nat) (encode : Nat → Code)
    (predict : Code → List Bool → Bool)
    (correct : ∀ k, k < p → ∀ bs, predict (encode k) bs = saturates p k bs)
    {k l : Nat} (hk : k < p) (hl : l < p) (same : encode k = encode l) :
    k = l := by
  apply (low_is_minimal hk hl).mp
  intro bs
  rw [← correct k hk, ← correct l hl, same]

/-- p ≥ 2 の最初の猶予では、低迷ビットだけで保留と実行を決められない。 -/
theorem no_decision_from_below {p : Nat} (hp : 2 ≤ p) :
    ¬ ∃ f : Bool → Outcome, ∀ r : Record, f r.below = step p 0 r := by
  rintro ⟨f, h⟩
  have h₁ := h ⟨true, false⟩
  have h₂ := h ⟨true, true⟩
  have hlt : ¬ p ≤ 1 := by omega
  simp [step, advance, hlt] at h₁ h₂
  exact Outcome.noConfusion (h₁.symm.trans h₂)

/-- 境界 p = 1 には猶予がないので、低迷ビットで今回の分岐も復元できる。 -/
theorem immediate (r : Record) :
    step 1 0 r = if r.below then .stop else .execute := by
  cases r with
  | mk b e => cases b <;> rfl

/- 整数の 1 単位を 0.01 とした判定層の例。θ=0.15。両候補とも新規性 1。
   学習補正前は A が 0.12、B が 0.10。B の補正が 0.05 なら順位が逆転する。
   A を実行した次の回は 0.14、B の後は 0.15 と仮定。
   候補表が変わる場合の例で、特定の実グラフでこの表が生じるとは主張しない。 -/
def firstRound (bonus : Int) : Round Int :=
  ⟨⟨12, 12, true, 0⟩, [⟨10, 10 + bonus, true, 0⟩]⟩

def following (bonus : Int) : Round Int :=
  let r := firstRound bonus
  let bWins := r.rest.any (fun c => decide (r.first.score < c.score))
  let base := if bWins then (15 : Int) else 14
  ⟨⟨base, base, true, 0⟩, []⟩

def sample (bonus : Int) : List Record :=
  [observe 15 (firstRound bonus), observe 15 (following bonus)]

theorem different_futures :
    observe 15 (firstRound 0) = observe 15 (firstRound 5) ∧
    step 2 0 (observe 15 (firstRound 0)) = .execute ∧
    replay 2 0 (sample 0) = true ∧ replay 2 0 (sample 5) = false := by
  decide

end SIE
