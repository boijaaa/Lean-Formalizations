import Family
/-!
# Additional intermediate statements in the manuscript
These statements make the signed-power calculation at ±C and the relation
between the rational and homogenized certificates explicit.
-/
noncomputable section
namespace Family
open WeierstrassCurve WeierstrassCurve.Affine
open scoped Classical
set_option maxHeartbeats 1000000

def atC (s : ℤ) (n : ℕ) := normEDS (2*s) 0 (-16) n

theorem atC_map (K : Type) [Field K] (s : ℤ) (n : ℕ) :
    (atC s n : K) = Iut.Torsion.eds (curve K).toAffine 0 s n := by
  change Int.castRingHom K _ = _
  rw [atC, map_normEDS, Iut.Torsion.eds, Iut.Torsion.Ψ₃_eval rfl rfl,
    Iut.Torsion.preΨ₄_eval rfl rfl]
  simp [Iut.Torsion.Ident.Ψ₃v, Iut.Torsion.Ident.preΨ₄v, curve]

theorem atC_polynomial (K : Type) [Field K] (s : ℤ) (n : ℕ) :
    (atC s n : K) = ((curve K).ψ n).evalEval 0 (s:K) := by
  rw [atC_map]
  exact Iut.Torsion.eds_eq_evalEval (curve K).toAffine _ _ rfl rfl _

theorem atC_char (K : Type) [Field K] [NeZero (2:K)] {s : ℤ} (hs : s = 1 ∨ s = -1)
    (n : ℕ) : (atC s n : K) = 0 ↔ 3 ∣ n := by
  have hn : (curve K).toAffine.Nonsingular 0 s := by
    rw [nonsingular_iff', Iut.Torsion.equation_iff₀ rfl rfl]
    rcases hs with rfl|rfl <;> simp [curve, two_ne_zero]
  let P := Point.some 0 (s:K) hn
  have h3 : addOrderOf P ∣ 3 := by
    rw [addOrderOf_dvd_iff_nsmul_eq_zero]
    apply (Iut.Torsion.smul_eq_zero_iff_eds rfl rfl hn 3).mpr
    rw [← atC_map, atC, show ((3:ℕ):ℤ) = 3 by rfl, normEDS_three, Int.cast_zero]
  have hP : addOrderOf P = 3 := by
    rcases (Nat.dvd_prime (by decide : Nat.Prime 3)).mp h3 with he | he
    · have hh := addOrderOf_nsmul_eq_zero P
      rw [he, one_smul] at hh
      exact False.elim (Point.some_ne_zero hn hh)
    · exact he
  rw [atC_map, ← Iut.Torsion.smul_eq_zero_iff_eds rfl rfl hn,
    ← addOrderOf_dvd_iff_nsmul_eq_zero, hP]

/-- Absolute value 2^k means a signed power of two. -/
theorem signed_power_at_C {s : ℤ} (hs : s = 1 ∨ s = -1) (n : ℕ) :
    (3 ∣ n → atC s n = 0) ∧ (¬ 3 ∣ n → ∃ k : ℕ, (atC s n).natAbs = 2^k) := by
  have hi : atC s n = 0 ↔ 3 ∣ n := by
    rw [← atC_char ℚ hs n, Int.cast_eq_zero]
  refine ⟨hi.mpr, fun h => ⟨_, Nat.eq_prime_pow_of_unique_prime_dvd
    (Int.natAbs_ne_zero.mpr (mt hi.mp h)) ?_⟩⟩
  intro p hp hd
  by_contra h2
  haveI : Fact p.Prime := ⟨hp⟩
  haveI : NeZero (2:ZMod p) := ⟨by
    have hx : ¬p ∣ 2 := mt (Nat.prime_dvd_prime_iff_eq hp (by decide)).mp h2
    simpa using (mt (CharP.cast_eq_zero_iff (ZMod p) p 2).mp hx)⟩
  exact h ((atC_char (ZMod p) hs n).mp
    ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (Int.natCast_dvd.mpr hd)))

end Family
end
#print axioms Family.atC_polynomial
#print axioms Family.signed_power_at_C

namespace Family
open WeierstrassCurve WeierstrassCurve.Affine
open scoped Classical
set_option maxHeartbeats 1200000
variable {r j : ℕ} [hr : Fact r.Prime]

lemma denom_unit (hj : 0 < j) (h2 : r ≠ 2) (h13 : r ≠ 13)
    (ha : (A j : ZMod r) = 0) : (xDen j : ZMod r) ≠ 0 := by
  have h2' : ¬r ∣ 2 := mt (Nat.prime_dvd_prime_iff_eq hr.out (by decide)).mp h2
  haveI : NeZero (2:ZMod r) := ⟨by
    simpa using (mt (CharP.cast_eq_zero_iff (ZMod r) r 2).mp h2')⟩
  rw [cast_den]
  intro hb0
  have h13' : ¬ r ∣ 13 := mt (Nat.prime_dvd_prime_iff_eq hr.out (by decide)).mp h13
  have h169 : (169:ZMod r) ≠ 0 := by
    have hn : ¬ r ∣ 169 := fun he => h13' (hr.out.dvd_of_dvd_pow (n:=2) he)
    simpa using (mt (CharP.cast_eq_zero_iff (ZMod r) r 169).mp hn)
  rw [A_infty hb0] at ha
  exact mul_ne_zero h169 (pow_ne_zero _ (B_C_ne hj hb0)) ha

lemma coord_val (hj : 0 < j) (hx : xNum j ≠ 0) :
    padicValRat r (T ℚ j) = (padicValNat r (xNum j).natAbs : ℤ) -
      (padicValNat r (xDen j).natAbs : ℤ) := by
  have hz : (xDen j : ℚ) ≠ 0 := by rw [cast_den]; exact nontorsion _ hj
  have hn : (xNum j : ℚ) ≠ 0 := by exact_mod_cast hx
  rw [T, ← cast_num, ← cast_den, padicValRat.div hn hz,
    padicValRat.of_int, padicValRat.of_int]
  rfl

lemma negative_input (hj : 0 < j) (hc : j.Coprime 6) (h2 : r ≠ 2) (h13 : r ≠ 13)
    (ht : padicValRat r (T ℚ j) < 0) :
    padicValRat r (rawA j) = 14280 * padicValRat r (T ℚ j) := by
  have h2' : ¬r ∣ 2 := mt (Nat.prime_dvd_prime_iff_eq hr.out (by decide)).mp h2
  haveI : NeZero (2:ZMod r) := ⟨by
    simpa using (mt (CharP.cast_eq_zero_iff (ZMod r) r 2).mp h2')⟩
  have hx : xNum j ≠ 0 := by
    intro e
    rw [T,← cast_num,e,Int.cast_zero,zero_div,padicValRat.zero] at ht
    exact lt_irrefl _ ht
  have hn : (xDen j : ZMod r) = 0 := by
    by_contra hh
    rw [coord_val hj hx, val_zero hh] at ht
    omega
  have hu : (A j : ZMod r) ≠ 0 := fun ha => denom_unit hj h2 h13 ha hn
  have hxx : (xNum j : ZMod r) ≠ 0 := by
    rw [cast_num]
    rw [cast_den] at hn
    exact B_C_ne hj hn
  have hh := rawA_val (r:=r) hj hc
  rw [val_zero hu, padicValRat.of_int,padicValInt] at hh
  rw [coord_val hj hx,val_zero hxx]
  omega

/-- The prime in the theorem is a zero of the original rational A, with
positive order and no contribution from the old denominator. -/
theorem raw_chain {j : ℕ} (hj : 0 < j) (hc : j.Coprime 6) :
    ∃ r : ℕ, Simultaneous (169*j) r ∧
      0 ≤ padicValRat r (T ℚ j) ∧
      0 < padicValRat r (rawA j) ∧
      ¬ (5:ℤ) ∣ padicValRat r (rawA j) ∧
      padicValRat r (T ℚ (169*j)) = -2 * padicValRat r (rawA j) := by
  obtain ⟨r,hpr,h2,h3,h13,he⟩ := prime_step hc
  haveI : Fact r.Prime := ⟨hpr⟩
  have ha : (A j : ZMod r) = 0 := by
    by_contra h; exact he (by rw [val_zero h]; exact dvd_zero _)
  have hz := denom_unit hj h2 h13 ha
  have hn : A j ≠ 0 := by
    intro e; exact he (by rw [e,Int.natAbs_zero,padicValNat_zero_right]; exact dvd_zero _)
  have ht := (at_root h2 h13 hj hn ha).1
  have hv := rawA_val (r:=r) hj hc
  rw [padicValRat.of_int,padicValInt,val_zero hz] at hv
  refine ⟨r,simultaneous_of_factor hj hpr h2 h3 h13 he,?_,by omega,by omega,by omega⟩
  by_contra! h
  have hh := negative_input hj hc h2 h13 h
  omega

end Family
#print axioms Family.negative_input
#print axioms Family.raw_chain
