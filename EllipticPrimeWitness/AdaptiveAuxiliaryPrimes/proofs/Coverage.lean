import Adaptive
noncomputable section
namespace AdaptiveAuxiliaryPrimes
open scoped Classical
open Family Family.Split Family.Balance
set_option maxHeartbeats 3000000
variable {l q k c j a b d : ℕ}
section
variable [Fact q.Prime] [NeZero (2 : ZMod q)]

lemma at_infty {n : ℕ} (hn : 0 < n) (h : B (ZMod q) n = 0)
    (hu : (13:ZMod q) ≠ 0) : Hit q c n ↔ (13:ZMod q)^(6*c) ≠ 1 := by
  unfold Hit
  rw [h]
  have hx := B_C_ne hn h
  refine ⟨?_,infinity _ hx hu⟩
  intro t he
  apply t.2.2
  let x := Family.C (ZMod q) n
  change Split.h x 0 ^ c = g x 0 ^ (6*c)
  rw [show Split.h x 0 = x^72 by simp [Split.h],
    show Split.g x 0 = 13*x^12 by simp [Split.g],mul_pow,he,one_mul,←pow_mul,←pow_mul,
    show 12*(6*c) = 72*c by omega]

lemma per_zero {n : ℕ} (period : B (ZMod q) k = 0) (h : B (ZMod q) (n%k) = 0) :
    B (ZMod q) n = 0 := by
  let L := AlgebraicClosure (ZMod q)
  haveI : NeZero (2:L) := NeZero.nat_of_injective (algebraMap (ZMod q) L).injective (n:=2)
  obtain ⟨y,hy⟩ := base_exists L
  have hp := (mul_zero_B hy k).mpr ((B_map_iff (K:=ZMod q) k).mpr period)
  have hn := (mul_zero_B hy _).mpr ((B_map_iff (K:=ZMod q) _).mpr h)
  apply (B_map_iff n).mp
  apply (mul_zero_B hy _).mp
  apply addOrderOf_dvd_iff_nsmul_eq_zero.mp
  have ha := addOrderOf_dvd_iff_nsmul_eq_zero.mpr hp
  have hb := addOrderOf_dvd_iff_nsmul_eq_zero.mpr hn
  exact (Nat.mod_modEq n k).dvd_iff ha |>.mp hb

theorem same_hit (period : B (ZMod q) k = 0) (hu : (13:ZMod q) ≠ 0)
    (ha : 0 < a) (hb : 0 < b) (same : a ≡ b [MOD k]) : Hit q c a ↔ Hit q c b := by
  change a%k=b%k at same
  by_cases hz : B (ZMod q) (a%k) = 0
  · have hbz := per_zero (n:=b) period (by rw [←same]; exact hz)
    rw [at_infty ha (per_zero period hz) hu, at_infty hb hbz hu]
  obtain ⟨na,ta⟩ := per (j:=a) period hz
  obtain ⟨nb,tb⟩ := per (j:=b) period (by rw [←same]; exact hz)
  unfold Hit
  rw [ratio_reject na,ratio_reject nb]
  change rejects c (T (ZMod q) a) 1 ↔ rejects c (T (ZMod q) b) 1
  rw [ta,tb,same]

def Detected (q c d j : ℕ) [Fact q.Prime] : Prop := ∃ i : ℕ, i < d ∧ Hit q c (13^i*j)

/-- An exact finite criterion. Modulus 6*k keeps the coprimality condition. -/
theorem finite_iff (period : B (ZMod q) k = 0) (hk : 0 < k) (hu : (13:ZMod q) ≠ 0) :
    (∀ j : ℕ, 0 < j → j.Coprime 6 → Detected q c d j) ↔
    (∀ r : ℕ, 0 < r → r < 6*k → r.Coprime 6 → Detected q c d r) := by
  refine ⟨fun all r h _ hc => all r h hc,?_⟩
  intro table j hj hc
  let r := j%(6*k)
  have same : j ≡ r [MOD 6*k] := (Nat.mod_modEq _ _).symm
  have h6 : j ≡ r [MOD 6] := same.of_dvd (dvd_mul_right _ _)
  have cr : r.Coprime 6 := Nat.coprime_iff_gcd_eq_one.mpr
    (h6.gcd_eq.symm.trans (Nat.coprime_iff_gcd_eq_one.mp hc))
  have hr : 0 < r := by
    by_contra! hz
    rw [show r=0 by omega] at cr
    exact (by decide : ¬ Nat.Coprime 0 6) cr
  obtain ⟨i,hi,hit⟩ := table r hr (Nat.mod_lt _ (by positivity)) cr
  refine ⟨i,hi,?_⟩
  exact (same_hit period hu (by positivity) (by positivity)
    ((same.of_dvd (dvd_mul_left _ _)).mul_left (13^i))).mpr hit

theorem no_block (hl : l.Prime) (h5 : 5 ≤ l) (eq : l*c = q-1)
    (period : B (ZMod q) k = 0) (hk : 0 < k) (hu : (13:ZMod q) ≠ 0)
    (table : ∀ r : ℕ, 0 < r → r < 6*k → r.Coprime 6 → Detected q c d r)
    (hj : 0 < j) (hc : j.Coprime 6) :
    ¬(∀ i : ℕ, i < d → PowerAt l (13^i*j)) := by
  obtain ⟨i,hi,h⟩ := (finite_iff period hk hu).mpr table j hj hc
  have cn := ((show Nat.Coprime 13 6 by decide).pow_left i).mul_left hc
  exact fun all => exclude (by positivity) cn hl h5 eq h (all i hi)
end
#print axioms finite_iff
#print axioms no_block
end AdaptiveAuxiliaryPrimes
