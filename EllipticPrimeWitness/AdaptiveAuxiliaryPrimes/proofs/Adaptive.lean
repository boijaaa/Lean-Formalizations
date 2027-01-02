import Pass
import Level686947
noncomputable section
namespace AdaptiveAuxiliaryPrimes
open Family Family.Split Family.Balance
set_option maxHeartbeats 6000000
set_option maxRecDepth 10000
variable {l K q c k j : ℕ}
section
variable [Fact (Nat.Prime q)] [NeZero (2 : ZMod q)]

def Hit (q c n : ℕ) [Fact q.Prime] : Prop :=
  rejects c (Family.C (ZMod q) n) (B (ZMod q) n)

/-- All multiples of the new period fail at every stage. -/
theorem kill (hl : l.Prime) (h5 : 5 ≤ l) (eq : l*c = q-1)
    (period : B (ZMod q) k = 0) (u : (13:ZMod q) ≠ 0)
    (bad : (13:ZMod q)^(6*c) ≠ 1) (hj : 0 < j) (hc : j.Coprime 6) (hd : k ∣ j) :
    ∀ i : ℕ, Hit q c (13^i*j) ∧ ¬PowerAt l (13^i*j) := by
  intro i
  have hn : 0 < 13^i*j := by positivity
  have cn := ((show Nat.Coprime 13 6 by decide).pow_left i).mul_left hc
  have h := period_zero period (dvd_mul_of_dvd_right hd (13^i))
  have hit : Hit q c (13^i*j) := by
    unfold Hit
    rw [h]
    exact infinity _ (B_C_ne hn h) u bad
  exact ⟨hit,exclude hn cn hl h5 eq hit⟩

/-- The same j passes all old tests and fails every new one.
Extra divisibility constraints can be imposed beforehand. -/
theorem split_observers (hl : l.Prime) (h5 : 5 ≤ l) (blind : Blind l K)
    (eq : l*c = q-1) (period : B (ZMod q) k = 0)
    (hk : 0 < k) (ck : k.Coprime 6) (u : (13:ZMod q) ≠ 0)
    (bad : (13:ZMod q)^(6*c) ≠ 1)
    {d : ℕ} (hd : 0 < d) (cd : d.Coprime 6) :
    l*K+1 < q ∧ ∃ j : ℕ, 0 < j ∧ j.Coprime 6 ∧ d ∣ j ∧ Seen l K j ∧
      ∀ i : ℕ, Hit q c (13^i*j) ∧ ¬PowerAt l (13^i*j) := by
  constructor
  · by_contra! le
    have hcop := blind q (Fact.out : Nat.Prime q) le
    exact (hl.coprime_iff_not_dvd.mp hcop) ⟨c,eq.symm⟩
  let a := 2*(l*K+1)+1
  let j := 13^a*(k*d)
  have hj : 0 < j := by unfold j; positivity
  have hc : j.Coprime 6 :=
    ((show Nat.Coprime 13 6 by decide).pow_left a).mul_left (ck.mul_left cd)
  exact ⟨j,hj,hc,dvd_mul_of_dvd_right (dvd_mul_left _ _) _,
    passes hl blind hj hc (dvd_mul_right _ _),
    kill hl h5 eq period u bad hj hc (dvd_mul_of_dvd_right (dvd_mul_right _ _) _)⟩
end

theorem budget15 : Blind 686947 15 := by
  apply blind (by norm_num)
  intro c hc hk
  interval_cases c <;> norm_num

section
local instance : Fact (Nat.Prime 230814193) := ⟨by norm_num⟩
local instance : NeZero (2 : ZMod 230814193) := ⟨by decide⟩

theorem real_survivor {d : ℕ} (hd : 0 < d) (cd : d.Coprime 6) :
    686947*15+1 < 230814193 ∧
      ∃ j : ℕ, 0 < j ∧ j.Coprime 6 ∧ d ∣ j ∧ Seen 686947 15 j ∧
        ∀ i : ℕ, Hit 230814193 336 (13^i*j) ∧ ¬PowerAt 686947 (13^i*j) := by
  refine split_observers (k:=31) (by norm_num) (by decide) budget15 (by decide)
    ?_ (by decide) (by decide) (by decide) (by decide +kernel) hd cd
  rw [b_eq]; decide +kernel

theorem explicit_example : Seen 686947 15 149631079 ∧
    ∀ i : ℕ, Hit 230814193 336 (13^i*149631079) ∧ ¬PowerAt 686947 (13^i*149631079) := by
  constructor
  · exact passes_at (a:=6) (by norm_num) budget15 (by decide) (by decide)
      (by decide) (by decide)
  · refine kill (k:=31) (by norm_num) (by decide) (by decide) ?_
      (by decide) (by decide +kernel) (by decide) (by decide) (by decide)
    rw [b_eq]; decide +kernel
end
#print axioms explicit_example
#print axioms split_observers
#print axioms real_survivor
end AdaptiveAuxiliaryPrimes
