import Family
import ThetaVolume

/-! From a rational pole to a LANA certificate. The places are those of the
field of moduli. We prove directly that their normalized valuations restrict
to the usual rational valuations when the j-invariant is rational. -/

noncomputable section
namespace Family

open Iut NumberField Iut.LocalTheory IsDedekindDomain HeightOneSpectrum WithZero
open scoped WithZero
open Iut.Wall Iut.WallEquiv

variable {K : Type*} [Field K] [NumberField K]

private theorem int_value (w : FinitePlace K) (hw : ramIdx K w = 1)
    (z : ℤ) (hz : z ≠ 0) :
    w.maximalIdeal.valuation K (z : K) = exp (-(padicValInt (residueChar w) z : ℤ)) := by
  let p := residueChar w
  letI : Fact p.Prime := ⟨residueChar_prime w⟩
  let v := padicValInt p z
  obtain ⟨k,hk⟩ := padicValInt_dvd (p := p) z
  have hk' : ¬ (p : ℤ) ∣ k := by
    rintro ⟨u,hu⟩
    have h : (p : ℤ)^(v+1) ∣ z := by
      refine ⟨u, ?_⟩
      rw [pow_succ, mul_assoc, ← hu]
      exact hk
    have h' : v+1 ≤ v := ((padicValInt_dvd_iff _ _).mp h).resolve_left hz
    omega
  have hunit : w.maximalIdeal.valuation K (k : K) = 1 := by
    rw [← map_intCast (algebraMap (𝓞 K) K), valuation_of_algebraMap, intValuation_eq_one_iff]
    intro hmem
    apply hk'
    haveI : CharP (𝓞 K ⧸ w.maximalIdeal.asIdeal) (residueChar w) := ringChar.charP _
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_intCast,
      CharP.intCast_eq_zero_iff _ (residueChar w)] at hmem
    exact hmem
  have hprime : w.maximalIdeal.valuation K (p : K) = exp (-1 : ℤ) := by
    rw [← map_natCast (algebraMap (𝓞 K) K), valuation_of_algebraMap,
      LocalConstruct.intValuation_residueChar, hw, Nat.cast_one]
  conv_lhs => rw [hk]
  rw [Int.cast_mul, Int.cast_pow, Int.cast_natCast, map_mul, map_pow, hunit, hprime,
    mul_one, ← exp_nsmul, nsmul_eq_mul, mul_neg, mul_one]

private theorem rat_value (w : FinitePlace K) (hw : ramIdx K w = 1)
    (x : ℚ) (hx : x ≠ 0) :
    w.maximalIdeal.valuation K (x : K) = exp (-padicValRat (residueChar w) x) := by
  have hn := int_value w hw x.num (Rat.num_ne_zero.mpr hx)
  have hd := int_value w hw (x.den : ℤ) (by exact_mod_cast x.den_nz)
  rw [Int.cast_natCast, padicValInt.of_nat] at hd
  rw [Rat.cast_def, map_div₀, hn, hd, ← exp_sub, padicValRat_def, neg_sub, neg_sub_neg]

variable {D : InitialThetaData.{0}} {x : ℚ}

theorem finrank_of_jmod (hj : D.jmod = (x : D.Fmod)) : Module.finrank ℚ D.Fmod = 1 := by
  have hj' : D.E.j = (x : D.F) := by
    have e := congrArg (algebraMap D.Fmod D.F) hj
    rw [map_ratCast] at e
    exact e
  have hbot : fieldOfModuli D.F D.E = ⊥ := by
    unfold fieldOfModuli
    apply IntermediateField.adjoin_simple_eq_bot_iff.mpr
    rw [hj']
    exact SubfieldClass.ratCast_mem _ _
  unfold InitialThetaData.Fmod
  rw [hbot]
  exact IntermediateField.finrank_bot

theorem witness (hj : D.jmod = (x : D.Fmod)) {r : ℕ} (hr : r.Prime)
    (h2 : r ≠ 2) (h3 : r ≠ 3) (h13 : r ≠ 13)
    (hv : padicValRat r x < 0) (hd : ¬ (5:ℤ) ∣ padicValRat r x) :
    Shift20.Witness D ⟨r,hr⟩ := by
  have hx : x ≠ 0 := by rintro rfl; simp at hv
  have hl : 5 ≤ r := by
    by_contra! h
    interval_cases r <;> contradiction
  have he (w : EE.loc D ⟨r,hr⟩) :
      (fiberPlace D.Fmod w).maximalIdeal.valuation D.Fmod D.jmod =
        exp (-padicValRat r x) := by
    have h₁ := ramIdx_le_finrank (fiberPlace D.Fmod w)
    rw [finrank_of_jmod hj] at h₁
    have h₂ := LocalConstruct.ramIdx_pos (fiberPlace D.Fmod w)
    have hram : ramIdx D.Fmod (fiberPlace D.Fmod w) = 1 := by omega
    rw [hj, rat_value _ hram _ hx, residueChar_fiberPlace]
  refine ⟨hl, fun e => h13 (congrArg Subtype.val e), ?_, ?_⟩
  · intro w
    rw [he, ← WithZero.exp_zero, exp_lt_exp]
    omega
  · intro w
    rw [Scout18.ordAt, he, log_exp, neg_neg]
    exact hd

theorem volume {n : ℕ} (hp : Shift20.Profile D (3*n)) (hj : D.jmod = (x : D.Fmod))
    (wit : n ≠ 0 → ∃ r : ℕ, r.Prime ∧ r ≠ 2 ∧ r ≠ 3 ∧ r ≠ 13 ∧
      13^(5*n-1) ≤ 2*r+1 ∧ padicValRat r x < 0 ∧ ¬(5:ℤ) ∣ padicValRat r x) :
    Corollary312Variant (concreteVariantData D) ∧
    Corollary312Variant (concreteVariantDataLit D) := by
  apply Global21.family D hp
  intro hn
  obtain ⟨r,hr,h2,h3,h13,hle,hv,hd⟩ := wit hn
  exact ⟨⟨r,hr⟩, witness hj hr h2 h3 h13 hv hd, hle⟩

#print axioms witness
#print axioms volume
open Iut.Origin Iut.BlindA Iut.BlindB Iut.Joint Iut.Scope17 Iut.Scout18 Iut.Bridge19
open Iut.Shift20

/-- The explicit lower bound and strict surplus in §1 for positive shifts. -/
theorem volume_bound {n : ℕ} (hp : Profile D (3*n)) (hn : n ≠ 0)
    {r : Nat.Primes} (hw : Witness D r) (hr : 13^(5*n-1) ≤ 2*r.val+1) :
    (3*((3*n : ℕ):ℝ)/2 + 2/5) * Real.log 13 < Real.log 13 + 3/2 * Real.log r.val ∧
    Real.log 13 + 3/2 * Real.log r.val ≤ logVol D (hullOf D (vcI D)) := by
  have h13 : 13^(3*n+1) ≤ (13:ℕ)^(5*n-1) :=
    Nat.pow_le_pow_right (by omega) (by omega)
  rw [pow_succ] at h13
  have hpos : 0 < (13:ℕ)^(3*n) := pow_pos (by decide) _
  have hr' : 13^(3*n) < r.val := by omega
  constructor
  · have hl : ((3*n : ℕ):ℝ) * Real.log 13 < Real.log r.val := by
      rw [← Real.log_pow]
      exact Real.log_lt_log (by positivity) (by exact_mod_cast hr')
    linarith only [hl, Real.log_pos (show (1:ℝ) < 13 by norm_num)]
  · refine le_trans ?_ (budget_le D)
    have hi := improved_ge D
    rw [jointBudget, mass_eq hp, size hp] at hi
    rw [budget, meanLabels, size hp]
    have hpole := poles hp {r} (by simpa using hw)
    rw [Finset.prod_singleton] at hpole
    norm_num at hi ⊢
    have hpi := Real.log_pos (show (1:ℝ) < Real.pi by linarith only [Real.pi_gt_three])
    linarith only [hi, hpole, hpi, Real.log_pos (show (1:ℝ) < 2 by norm_num)]

#print axioms volume_bound

end Family
end

/-! ## Application to the specified LANA data

There is no hypothesis asserting a prime or a volume estimate.
The hypotheses on D are precisely the profile and its j-invariant.
-/
noncomputable section
namespace Family

open Iut NumberField Iut.LocalTheory Iut.Wall Iut.WallEquiv
open Iut.Shift20
variable {D : InitialThetaData.{0}} {n b : ℕ}

/-- The two formulations from §1, including the initial shift n=0. -/
theorem family_volume (hb : 0 < b) (h18 : b % 18 = 1) (h13 : ¬ 13 ∣ b)
    (hp : Profile D (3*n)) (hj : D.jmod = (J (T ℚ (mIndex n b)) : D.Fmod)) :
    Corollary312Variant (concreteVariantData D) ∧
    Corollary312Variant (concreteVariantDataLit D) := by
  apply volume hp hj
  intro hn
  obtain ⟨r,hr,-⟩ := progression hn hb h18 h13
  obtain ⟨hpr,h2,h3,hout,hsize,_,_,hval,hdiv⟩ := hr
  rw [index_val n h13] at hsize
  exact ⟨r,hpr,h2,h3,hout,hsize,hval,hdiv⟩

/-- A single prime suffices for every positive shift. -/
theorem family_surplus (hn : n ≠ 0) (hb : 0 < b) (h18 : b % 18 = 1) (h13 : ¬ 13 ∣ b)
    (hp : Profile D (3*n)) (hj : D.jmod = (J (T ℚ (mIndex n b)) : D.Fmod)) :
    ∃ r : Nat.Primes, Witness D r ∧ 13^(3*n) < r.val ∧
      (3*((3*n : ℕ):ℝ)/2 + 2/5) * Real.log 13 < Real.log 13 + 3/2 * Real.log r.val ∧
      Real.log 13 + 3/2 * Real.log r.val ≤ logVol D (hullOf D (vcI D)) := by
  obtain ⟨r,hr,hlo⟩ := progression hn hb h18 h13
  obtain ⟨hpr,h2,h3,hout,hsize,_,_,hval,hdiv⟩ := hr
  rw [index_val n h13] at hsize
  have hw := witness hj hpr h2 h3 hout hval hdiv
  exact ⟨⟨r,hpr⟩,hw,hlo,volume_bound hp hn hw hsize⟩

end Family
end

#print axioms Family.family_volume
#print axioms Family.family_surplus
