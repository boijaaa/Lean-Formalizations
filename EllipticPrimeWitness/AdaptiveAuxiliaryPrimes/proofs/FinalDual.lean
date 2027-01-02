import Coverage
import Numeric
open AdaptiveAuxiliaryPrimes.Numeric
noncomputable section
namespace AdaptiveAuxiliaryPrimes.Dual
open Family Family.Split Family.Balance WeierstrassCurve
set_option maxHeartbeats 6000000
set_option maxRecDepth 3000
local instance : Fact (Nat.Prime 10991153) := ⟨by norm_num⟩
local instance : NeZero (2 : ZMod 10991153) := ⟨by decide⟩
private abbrev M := ZMod 10991153
theorem period : B M 10991154 = 0 := by
  rw [b_eq,bval,values.2.2.2]; simp

theorem old : B M 1831859 ≠ 0 ∧ T M 1831859 = 2 := by
  have hb : B M 1831859 ≠ 0 := by
    rw [b_eq,bval,values.2.1]; decide +kernel
  refine ⟨hb, ?_⟩
  rw [T,div_eq_iff hb]
  rw [c_eq (by decide),cval,b_eq,bval,values.2.1,
    show 1831859+1=1831860 by rfl,show 1831859-1=1831858 by rfl,values.1,values.2.2.1]
  decide +kernel

abbrev sample : ℕ := 274103038745861

theorem stationary (i : ℕ) : 13^i*sample % 10991154 = 1831859 := by
  induction i with
  | zero => decide
  | succ i ih =>
    rw [pow_succ',mul_assoc,←Nat.mul_mod_mod,ih]

theorem identical (i : ℕ) :
    B M (13^i*sample) ≠ 0 ∧ T M (13^i*sample) = 2 ∧
      ¬Hit 10991153 16 (13^i*sample) := by
  have h := per (j:=13^i*sample) period (by rw [stationary]; exact old.1)
  have t := h.2
  rw [stationary,old.2] at t
  refine ⟨h.1,t,?_⟩
  unfold Hit
  rw [ratio_reject h.1]
  change ¬ rejects 16 (T M (13^i*sample)) 1
  rw [t]
  decide +kernel

theorem one : Split.g (2:M) 1 ≠ 0 ∧ Split.h (2:M) 1 = Split.g (2:M) 1 ^ 6 := by
  decide +kernel

local instance : Fact (Nat.Prime 230814193) := ⟨by norm_num⟩
local instance : NeZero (2 : ZMod 230814193) := ⟨by decide⟩

theorem changed : Seen 686947 15 sample ∧
    ∀ i : ℕ, ¬Hit 10991153 16 (13^i*sample) ∧
      Hit 230814193 336 (13^i*sample) ∧ ¬PowerAt 686947 (13^i*sample) := by
  constructor
  · exact passes_at (a:=6) (by norm_num) budget15 (by decide) (by decide)
      (by decide) (by decide)
  intro i
  refine ⟨(identical i).2.2,?_⟩
  refine kill (k:=31) (by norm_num) (by decide) (by decide) ?_
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide) i
  rw [b_eq]; decide +kernel

set_option maxHeartbeats 48000000 in
set_option maxRecDepth 15000 in
theorem new_all {j : ℕ} (hj : 0 < j) : Hit 230814193 336 j := by
  let K := ZMod 230814193
  have per31 : B K 31 = 0 := by rw [b_eq]; decide +kernel
  have bad : (13:K)^(6*336) ≠ 1 := by decide +kernel
  by_cases hz : j % 31 = 0
  · exact (at_infty hj (period_zero per31 (Nat.dvd_of_mod_eq_zero hz)) (by decide)).mpr bad
  have table : ∀ i : ℕ, 0 < i → i < 31 → bval K i ≠ 0 ∧ rejects 336 (cval K i) (bval K i) := by
    intro i hi hn
    interval_cases i <;> decide +kernel
  obtain ⟨h1,h2⟩ := table (j%31) (by omega) (Nat.mod_lt _ (by decide))
  rw [← b_eq] at h1 h2
  rw [← c_eq (by omega)] at h2
  obtain ⟨nz,t⟩ := per (j:=j) per31 h1
  unfold Hit
  rw [ratio_reject nz]
  rw [ratio_reject h1] at h2
  change rejects 336 (T K j) 1
  rw [t]
  exact h2

#print axioms new_all
#print axioms changed
#print axioms identical
#print axioms one
end AdaptiveAuxiliaryPrimes.Dual
