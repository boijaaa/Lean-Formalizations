import OneLevel
noncomputable section
namespace Family.Split
open Family.Balance
set_option maxHeartbeats 24000000
set_option maxRecDepth 15000
local instance : Fact (Nat.Prime 116387) := ⟨by norm_num⟩
local instance : NeZero (2 : ZMod 116387) := ⟨by decide⟩

theorem no58193 {j : ℕ} (hj : 0 < j) (hc : j.Coprime 6) : ¬ PowerAt 58193 j := by
  refine single_table (p:=116387) (c:=2) (k:=53)
    (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ?_ hj hc
  intro i hi hn
  interval_cases i <;> decide +kernel

theorem noBlock58193 {j : ℕ} (hj : 0 < j) (hc : j.Coprime 6) :
    ¬ (∀ i : ℕ, i < 20 → PowerAt 58193 (13^i*j)) := by
  intro h
  exact no58193 hj hc (by simpa using h 0 (by decide))

theorem prime58193 {m : ℕ} (hm : 0 < m) (hc : m.Coprime 6)
    (hw : 5 ≤ padicValNat 13 m) :
    ∃ r : ℕ, r.Prime ∧ 5 ≤ r ∧ r ≠ 13 ∧
      padicValRat r (J (T ℚ m)) < 0 ∧ ¬ (58193:ℤ) ∣ padicValRat r (J (T ℚ m)) ∧
      (2:ℤ) ∣ padicValRat r (J (T ℚ m)) ∧ 13^(padicValNat 13 m-4) ≤ 8*r := by
  obtain ⟨j,hj,hcj,he⟩ := decompose hm hc hw
  refine block (l:=58193) (by norm_num) (by decide) hm hc he ?_
  intro all
  exact no58193 hj hcj (by simpa using all 0 (by decide))
#print axioms no58193
#print axioms noBlock58193
#print axioms prime58193
end Family.Split
