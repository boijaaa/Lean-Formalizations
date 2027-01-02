import OneLevel
noncomputable section
namespace Family.Split
open Family.Balance
set_option maxHeartbeats 64000000
set_option maxRecDepth 15000
local instance : Fact (Nat.Prime 230814193) := ⟨by norm_num⟩
local instance : NeZero (2 : ZMod 230814193) := ⟨by decide⟩

theorem no686947 {j : ℕ} (hj : 0 < j) (hc : j.Coprime 6) : ¬ PowerAt 686947 j := by
  refine single_table (p:=230814193) (c:=336) (k:=31)
    (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ?_ hj hc
  intro i hi hn
  interval_cases i <;> decide +kernel

theorem noBlock686947 {j : ℕ} (hj : 0 < j) (hc : j.Coprime 6) :
    ¬ (∀ i : ℕ, i < 20 → PowerAt 686947 (13^i*j)) := by
  intro h
  exact no686947 hj hc (by simpa using h 0 (by decide))

theorem prime686947 {m : ℕ} (hm : 0 < m) (hc : m.Coprime 6)
    (hw : 5 ≤ padicValNat 13 m) :
    ∃ r : ℕ, r.Prime ∧ 5 ≤ r ∧ r ≠ 13 ∧
      padicValRat r (J (T ℚ m)) < 0 ∧ ¬ (686947:ℤ) ∣ padicValRat r (J (T ℚ m)) ∧
      (2:ℤ) ∣ padicValRat r (J (T ℚ m)) ∧ 13^(padicValNat 13 m-4) ≤ 8*r := by
  obtain ⟨j,hj,hcj,he⟩ := decompose hm hc hw
  refine block (l:=686947) (by norm_num) (by decide) hm hc he ?_
  intro all
  exact no686947 hj hcj (by simpa using all 0 (by decide))
#print axioms no686947
#print axioms noBlock686947
#print axioms prime686947
end Family.Split
