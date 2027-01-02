import Forms
noncomputable section
namespace Family.Split
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192
variable {R : Type} [CommRing R]

def g2 (x z : R) :=
    (1) * x^0 * z^12 +
    (32) * x^3 * z^9 +
    (384) * x^6 * z^6 +
    (104) * x^9 * z^3 +
    (208) * x^12 * z^0
lemma castg2 (x z : ℤ) : ((g2 x z : ℤ) : R) = g2 (x:R) (z:R) := by
  unfold g2
  push_cast
  rfl
lemma g2_eq (x z : ℤ) : g (2*x) z = 2^8 * g2 x z := by
  unfold g g2
  ring
lemma g_both (x z : ℤ) : g (2*x) (2*z) = 2^12 * g x z := by
  unfold g
  ring

def h2 (x z : R) :=
    (1) * x^0 * z^72 +
    (-708) * x^3 * z^69 +
    (-68988) * x^6 * z^66 +
    (739360) * x^9 * z^63 +
    (-100230672) * x^12 * z^60 +
    (-2932191168) * x^15 * z^57 +
    (-26498479040) * x^18 * z^54 +
    (-80856321408) * x^21 * z^51 +
    (920707158528) * x^24 * z^48 +
    (22076680689664) * x^27 * z^45 +
    (221150725856256) * x^30 * z^42 +
    (1092938808348672) * x^33 * z^39 +
    (2386871997042688) * x^36 * z^36 +
    (2327501321797632) * x^39 * z^33 +
    (7387951518253056) * x^42 * z^30 +
    (43047559819165696) * x^45 * z^27 +
    (121029686398550016) * x^48 * z^24 +
    (52884256136232960) * x^51 * z^21 +
    (-68972962991833088) * x^54 * z^18 +
    (-11814705666981888) * x^57 * z^15 +
    (718712799756288) * x^60 * z^12 +
    (-233911913283584) * x^63 * z^9 +
    (-3348891697152) * x^66 * z^6 +
    (48217718784) * x^69 * z^3 +
    (16777216) * x^72 * z^0
lemma casth2 (x z : ℤ) : ((h2 x z : ℤ) : R) = h2 (x:R) (z:R) := by
  unfold h2
  push_cast
  rfl
lemma h2_eq (x z : ℤ) : h (2*x) z = 2^48 * h2 x z := by
  unfold h h2
  ring
lemma h_both (x z : ℤ) : h (2*x) (2*z) = 2^72 * h x z := by
  unfold h
  ring

lemma parityX : ∀ x z : ZMod 2, x ≠ 0 → g x z ≠ 0 ∧ h x z ≠ 0 := by decide +kernel
lemma parityZ : ∀ x z : ZMod 2, z ≠ 0 → g2 x z ≠ 0 ∧ h2 x z ≠ 0 := by decide +kernel

lemma takeTwo (x z : ℤ) (hz : z ≠ 0) :
    ∃ (e : ℕ) (a b : ℤ), g x z = 2^e*a ∧ h x z = 2^(6*e)*b ∧
      (a : ZMod 2) ≠ 0 ∧ (b : ZMod 2) ≠ 0 := by
  by_cases ex : (x : ZMod 2) = 0
  · obtain ⟨X, rfl⟩ := (CharP.intCast_eq_zero_iff (ZMod 2) 2 _).mp ex
    norm_num only [Nat.cast_ofNat]
    by_cases ez : (z : ZMod 2) = 0
    · obtain ⟨Z, eq⟩ := (CharP.intCast_eq_zero_iff (ZMod 2) 2 _).mp ez
      norm_num at eq
      have hZ : Z ≠ 0 := by intro a; simp [a] at eq; contradiction
      obtain ⟨e,a,b,ag,bh,ao,bo⟩ := takeTwo X Z hZ
      refine ⟨12+e,a,b,?_,?_,ao,bo⟩
      · rw [eq,g_both,ag,pow_add,mul_assoc]
      · rw [eq,h_both,bh,Nat.mul_add,pow_add,mul_assoc]
    · refine ⟨8,g2 X z,h2 X z,g2_eq X z,h2_eq X z,?_⟩
      rw [castg2,casth2]
      exact parityZ _ _ ez
  · refine ⟨0,g x z,h x z,by simp,by simp,?_⟩
    rw [castG,castH]
    exact parityX _ _ ex
termination_by z.natAbs
decreasing_by rw [eq,Int.natAbs_mul]; simp; omega

lemma balancedTwo (x z : ℤ) (hz : z ≠ 0) :
    padicValNat 2 (h x z).natAbs = 6 * padicValNat 2 (g x z).natAbs := by
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨e,a,b,ag,bh,ao,bo⟩ := takeTwo x z hz
  have an : a ≠ 0 := by exact_mod_cast noZeroCast ao
  have bn : b ≠ 0 := by exact_mod_cast noZeroCast bo
  rw [ag,bh,Int.natAbs_mul,Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_pow,
      padicValNat.mul (by simp) (Int.natAbs_ne_zero.mpr bn),
      padicValNat.mul (by simp) (Int.natAbs_ne_zero.mpr an),
      padicValNat.pow,padicValNat.pow,val_zero ao,val_zero bo]
  ring
#print axioms balancedTwo
end Family.Split

