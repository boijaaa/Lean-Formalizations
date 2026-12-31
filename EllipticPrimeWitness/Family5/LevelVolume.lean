import FamilyVolume
import OddPoles
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Family §5: a uniform reduction at every level

All results concern LANA's concrete variant and its literal formulation.
In particular the single-prime implication does not assert that the prime exists.
-/
noncomputable section
namespace Family.Level
open Iut NumberField Iut.LocalTheory IsDedekindDomain HeightOneSpectrum WithZero
open Iut.Wall Iut.WallEquiv Iut.Global21 Iut.BlindA Iut.BlindB Iut.Origin
open scoped Classical
set_option maxHeartbeats 1800000

/-- The normalized coefficient paid by a ramified odd prime. -/
def beta (D : InitialThetaData.{0}) : ℝ := 1 - 1/(D.ℓ:ℝ)

variable {D : InitialThetaData.{0}} {w r : ℕ} {x : ℚ}

theorem beta_bounds (D : InitialThetaData.{0}) : 0 < beta D ∧ beta D ≤ 1 := by
  have h : (5 : ℝ) ≤ D.ℓ := by exact_mod_cast D.prime.five_le
  have hp := ep D
  unfold beta
  constructor
  · exact sub_pos.mpr ((div_lt_one hp).mpr (by linarith))
  · exact sub_le_self _ (by positivity)

theorem factor (D : InitialThetaData.{0}) : 6 * Global21.C D < beta D := by
  have hp := ep D
  rw [C_eq, beta]
  field_simp
  linarith only [hp]

/-- B and the archimedean term pay for the factor lost when
    13^(w-1) is replaced by a prime r with 2r+1 ≥ 13^(w-1). -/
theorem offset (D : InitialThetaData.{0}) :
    Real.log (131/5) ≤ Global21.B + R D := by
  have hn : 5/2 ≤ meanLabels D := by
    have hl : (5 : ℝ) ≤ D.ℓ := by exact_mod_cast D.prime.five_le
    rw [meanLabels]
    linarith only [ell D, hl]
  have hm : 3/10 ≤ (meanLabels D - 1)/(2*meanLabels D) := by
    rw [le_div_iff₀ (by linarith only [hn])]
    linarith only [hn]
  have hlog : 10 * Real.log (131/5) ≤
      23 * Real.log 2 + 5 * Real.log 3 + 10 * Real.log Real.pi := by
    have ht : (131/5 : ℝ)^10 ≤ 2^23 * 3^5 * Real.pi^10 := by
      have h1 : (131/5 : ℝ)^10 ≤ 2^23 * 3^5 * (3.14 : ℝ)^10 := by norm_num
      exact h1.trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by norm_num) Real.pi_gt_d2.le 10) (by positivity))
    have ht' := Real.log_le_log (by positivity) ht
    rw [Real.log_mul (by norm_num) (by positivity),
        Real.log_mul (by norm_num) (by norm_num),
        Real.log_pow, Real.log_pow, Real.log_pow, Real.log_pow] at ht'
    norm_num at ht'
    exact ht'
  have hg : 0 ≤ gap D / meanLabels D := div_nonneg (gap_pos D).le (lp D).le
  rw [Global21.B, arch_exact, archRate]
  linarith only [mul_le_mul_of_nonneg_right hm (Real.log_pos (by norm_num : (1:ℝ) < 2)).le,
    hlog,hg]

theorem arith_cut (hw : 2 ≤ w) (hp : r.Prime)
    (h : 13^(w-1) ≤ 2*r+1) : 5*13^w ≤ 131*r := by
  have hn : r ≠ 6 := fun e => (by decide : ¬ Nat.Prime 6) (e ▸ hp)
  by_cases hw2 : w = 2
  · subst w
    norm_num at h ⊢
    omega
  have hlo : 13^2 ≤ 13^(w-1) := Nat.pow_le_pow_right (by omega) (by omega)
  have hp : (13 : ℕ)^w = 13^(w-1)*13 := by
    rw [←pow_succ, Nat.sub_add_cancel (by omega)]
  rw [hp]
  norm_num at hlo
  omega

theorem log_cut (h : 5*13^w ≤ 131*r) :
    (w:ℝ) * Real.log 13 ≤ Real.log (131/5) + Real.log r := by
  have hp : 0 < r := by
    by_contra! hf
    have h0 := pow_pos (by decide : 0 < (13:ℕ)) w
    omega
  have h' : (13 : ℝ)^w ≤ (131/5) * (r:ℝ) := by
    have h'' : (5:ℝ)*13^w ≤ 131*r := by exact_mod_cast h
    linarith only [h'']
  have hh := Real.log_le_log (by positivity) h'
  rwa [Real.log_pow, Real.log_mul (by norm_num) (by positivity)] at hh

theorem of_cost (hH : D.qPilot.logQ = 6*(1+(w:ℝ))*Real.log 13)
    (gain : ℝ) (hM : Global21.B + beta D * (Real.log 13 + gain) ≤ finiteMass D)
    (hcut : (w:ℝ) * Real.log 13 ≤ Real.log (131/5) + gain) :
    Corollary312Variant (concreteVariantData D) ∧
    Corollary312Variant (concreteVariantDataLit D) := by
  suffices ht : Corollary312Variant (concreteVariantData D) from
    ⟨ht, Shift20.to_literal ht⟩
  apply (exact_criterion D).2
  rw [hH]
  have hp := Real.log_pos (by norm_num : (1:ℝ) < 13)
  have hq := Real.log_pos (by norm_num : (1:ℝ) < 131/5)
  have hf := mul_le_mul_of_nonneg_right (factor D).le
    (show 0 ≤ (1+(w:ℝ))*Real.log 13 by positivity)
  obtain ⟨hb,hb'⟩ := beta_bounds D
  linarith only [hf, hM, mul_le_mul_of_nonneg_left hcut hb.le,
    mul_le_mul_of_nonneg_right hb' hq.le, offset D]

/-- Any single place has full weight when the invariant is rational. -/
theorem weight_ge_one (hj : D.jmod = (x : D.Fmod)) {p : Nat.Primes}
    (v : EE.loc D p) : 1 ≤ weight D.Fmod (.finite p) v := by
  rw [weight_finite_eq,placeWeight, Family.finrank_of_jmod hj, Nat.cast_one, div_one]
  exact_mod_cast (show 1 ≤ localDeg D.Fmod (fiberPlace D.Fmod v) from localDeg_pos _ _)

/-- For one forced lift no restriction p ≥ ℓ+2 is needed. -/
theorem row_credit (hj : D.jmod = (x : D.Fmod)) {p : Nat.Primes}
    (ho : Odd p.val) (v : EE.loc D p)
    (he : D.ℓ ∣ ramIdx D.Kt (sectPlace D.placeSect v)) :
    beta D * Real.log p ≤ finiteRow D (.finite p) ∧
    Real.log D.ℓ / 2 < finiteRow D (.finite p) := by
  have hv := residueChar_sectPlace D.placeSect v
  have h := Local21.credit hv ho D.prime.ℓ_prime D.prime.five_le he
  have hlog := Real.log_natCast_nonneg p.val
  have hle : LocalConstruct.logShellRadius (sectPlace D.placeSect v) p * Real.log p ≤
      finiteRow D (.finite p) := by
    rw [finiteRow, primeMean]
    refine le_trans ?_ (Finset.single_le_sum (f := fun u : EE.loc D p =>
        weight D.Fmod (.finite p) u *
          (LocalConstruct.logShellRadius (sectPlace D.placeSect u) p * Real.log p))
      (fun u _ => mul_nonneg (weight_pos _ _ _).le
        (mul_nonneg (Origin.radius_nonneg (residueChar_sectPlace D.placeSect u)) hlog))
      (Finset.mem_univ v))
    exact le_mul_of_one_le_left (mul_nonneg (Origin.radius_nonneg hv) hlog)
      (weight_ge_one hj v)
  exact ⟨(mul_le_mul_of_nonneg_right h.1 hlog).trans hle, h.2.trans_le hle⟩

theorem selected_credit (hj : D.jmod = (x : D.Fmod)) (hs : D.badChars = {13}) :
    beta D * Real.log 13 ≤ finiteRow D (.finite Shift20.P) ∧
    Real.log D.ℓ / 2 < finiteRow D (.finite Shift20.P) := by
  obtain ⟨u, hu⟩ := D.global.bad_nonempty
  let p : Nat.Primes := ⟨residueChar u, Iut.residueChar_prime u⟩
  let v : EE.loc D p := ⟨Place.finite u,rfl⟩
  have hb : IsBadK D (sectPlace D.placeSect v) := ⟨u,hu,D.V.sectFin_liesOver u⟩
  have hp : p = Shift20.P := by
    obtain ⟨z,hz,hl⟩ := EE.above_bad D p v hb
    have hm := D.bad_residueChar_mem z hz
    rw [hs, Finset.mem_singleton] at hm
    apply Subtype.ext
    change p.val = 13
    rw [← residueChar_sectPlace D.placeSect v,residueChar_eq_of_liesOver hl]
    exact hm
  have h := row_credit hj (p := p) (D.global.bad_odd u hu) v (bad_ramification D _ hb)
  rw [hp] at h
  simpa [Shift20.P] using h

/- The following two elementary valuation computations reproduce the private
   helpers in FamilyVolume.lean. -/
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

theorem force (hj : D.jmod = (x : D.Fmod)) (hp : r.Prime)
    (hr : 5 ≤ r) (hv : padicValRat r x < 0)
    {q : ℕ} (hq : q.Prime) (hc : q ∣ 6 ∨ q = D.ℓ)
    (hd : ¬ (q:ℤ) ∣ padicValRat r x) :
    ∃ v : EE.loc D ⟨r,hp⟩, q ∣ ramIdx D.Kt (sectPlace D.placeSect v) := by
  have hx : x ≠ 0 := by rintro rfl; simp at hv
  let p : Nat.Primes := ⟨r,hp⟩
  have hne : Nonempty (EE.loc D p) := by
    by_contra hn
    haveI : IsEmpty (Fiber D.Fmod (.finite p)) := not_nonempty_iff.mp hn
    have h := weight_sum_one D.Fmod (.finite p)
    simp at h
  obtain ⟨v⟩ := hne
  have h₁ := ramIdx_le_finrank (fiberPlace D.Fmod v)
  rw [Family.finrank_of_jmod hj] at h₁
  have h₂ := LocalConstruct.ramIdx_pos (fiberPlace D.Fmod v)
  have hram : ramIdx D.Fmod (fiberPlace D.Fmod v) = 1 := by omega
  have hval : (fiberPlace D.Fmod v).maximalIdeal.valuation D.Fmod D.jmod =
      exp (-padicValRat r x) := by
    rw [hj,rat_value _ hram _ hx,residueChar_fiberPlace]
  refine ⟨v, Bridge19.forced D (a := fiberPlace D.Fmod v) ?_ ?_ q hq hc ?_⟩
  · rw [residueChar_fiberPlace]; exact (show r ≠ 2 by omega)
  · rw [not_le,hval,← WithZero.exp_zero,exp_lt_exp]; omega
  · rw [Scout18.ordAt,hval,log_exp,neg_neg]; exact hd

/-- Convert the rational pole directly to its shell contribution. -/
theorem rational_credit (hj : D.jmod = (x : D.Fmod)) (hp : r.Prime)
    (hr : 5 ≤ r) (hv : padicValRat r x < 0)
    (hd : ¬ (D.ℓ:ℤ) ∣ padicValRat r x) :
    beta D * Real.log r ≤ finiteRow D (.finite ⟨r,hp⟩) ∧
    Real.log D.ℓ / 2 < finiteRow D (.finite ⟨r,hp⟩) := by
  obtain ⟨v, he⟩ := force hj hp hr hv D.prime.ℓ_prime (Or.inr rfl) hd
  exact row_credit hj (p := ⟨r,hp⟩) (hp.odd_of_ne_two (by omega)) v he

/-- The basic contributions suffice for both w=0 and w=1, without any
    extra prime and at every permitted level. -/
theorem small_shift (hj : D.jmod = (x : D.Fmod)) (hs : D.badChars = {13})
    (hH : D.qPilot.logQ = 6*(1+(w:ℝ))*Real.log 13) (hw : w ≤ 1) :
    Corollary312Variant (concreteVariantData D) ∧
    Corollary312Variant (concreteVariantDataLit D) := by
  apply of_cost hH 0
  · have h := rows D {Shift20.P} (by simp [Shift20.P])
    rw [Finset.sum_singleton] at h
    rw [add_zero]
    exact (add_le_add (le_refl _) (selected_credit hj hs).1).trans h
  · rw [add_zero]
    refine le_trans (b := Real.log 13) ?_ (Real.log_le_log (by norm_num) (by norm_num))
    exact mul_le_of_le_one_left (Real.log_pos (by norm_num : (1:ℝ)<13)).le (by exact_mod_cast hw)

/-- A bound valid even if the pole prime is smaller than the level. -/
theorem pole (hj : D.jmod = (x : D.Fmod)) (hs : D.badChars = {13})
    (hH : D.qPilot.logQ = 6*(1+(w:ℝ))*Real.log 13) (hp : r.Prime)
    (hr : 5 ≤ r) (hn : r ≠ 13) (hv : padicValRat r x < 0)
    (hd : ¬ (D.ℓ:ℤ) ∣ padicValRat r x) (hcut : 5*13^w ≤ 131*r) :
    Corollary312Variant (concreteVariantData D) ∧
    Corollary312Variant (concreteVariantDataLit D) := by
  apply of_cost hH (Real.log r) _ (log_cut hcut)
  let p : Nat.Primes := ⟨r,hp⟩
  have hne : Shift20.P ≠ p := fun h => hn (congrArg Subtype.val h.symm)
  have h := rows D {Shift20.P,p} (by simp [Shift20.P,p,hr])
  rw [Finset.sum_pair hne] at h
  rw [mul_add]
  exact (add_le_add le_rfl
    (add_le_add (selected_credit hj hs).1 (rational_credit hj hp hr hv hd).1)).trans h

/-- The original 13²-block size bound suffices uniformly in the level. -/
theorem single_prime (hj : D.jmod = (x : D.Fmod)) (hs : D.badChars = {13})
    (hH : D.qPilot.logQ = 6*(1+(w:ℝ))*Real.log 13) (hp : r.Prime)
    (hr : 5 ≤ r) (hn : r ≠ 13) (hv : padicValRat r x < 0)
    (hd : ¬ (D.ℓ:ℤ) ∣ padicValRat r x) (hcut : 13^(w-1) ≤ 2*r+1) :
    Corollary312Variant (concreteVariantData D) ∧
    Corollary312Variant (concreteVariantDataLit D) := by
  by_cases hw : w ≤ 1
  · exact small_shift hj hs hH hw
  exact pole hj hs hH hp hr hn hv hd (arith_cut (by omega) hp hcut)

/-- A failed concrete inequality imposes a finite upper bound on the
    prime level when w is fixed. -/
theorem level_cap (hj : D.jmod = (x : D.Fmod)) (hs : D.badChars = {13})
    (hH : D.qPilot.logQ = 6*(1+(w:ℝ))*Real.log 13)
    (hf : ¬ Corollary312Variant (concreteVariantData D)) :
    2 ≤ w ∧ 131^2 * D.ℓ < 5^2 * 13^(2*(w+1)) := by
  refine ⟨by by_contra! h; exact hf (small_shift hj hs hH (by omega)).1,?_⟩
  have h := rows D {Shift20.P} (by simp [Shift20.P])
  rw [Finset.sum_singleton] at h
  have hf' := hf
  rw [exact_criterion,not_le,hH] at hf'
  have hlt : Real.log (131/5) + Real.log D.ℓ / 2 < (1+(w:ℝ))*Real.log 13 := by
    have h0 := Real.log_pos (by norm_num : (1:ℝ) < 13)
    have hc := mul_le_mul_of_nonneg_right (C_lt D).le
      (show 0 ≤ 6*(1+(w:ℝ))*Real.log 13 by positivity)
    linarith only [hc, h, hf', offset D, (selected_credit hj hs).2]
  have hpos := ep D
  have hn : (131/5:ℝ)^2 * (D.ℓ:ℝ) < 13^(2*(w+1)) := by
    apply (Real.log_lt_log_iff (by positivity) (by positivity)).mp
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow, Real.log_pow]
    push_cast
    linarith only [hlt]
  have hh : (131:ℝ)^2 * D.ℓ < 5^2 * (13:ℝ)^(2*(w+1)) := by linarith only [hn]
  exact_mod_cast hh

theorem at_level_five {m : ℕ} (hm : 0 < m) (hc : m.Coprime 6)
    (hj : D.jmod = (Family.J (Family.T ℚ m) : D.Fmod)) (hs : D.badChars = {13})
    (hH : D.qPilot.logQ = 6*(1+(padicValNat 13 m:ℝ))*Real.log 13)
    (he : D.ℓ = 5) :
    Corollary312Variant (concreteVariantData D) ∧
    Corollary312Variant (concreteVariantDataLit D) := by
  by_cases hw : padicValNat 13 m ≤ 1
  · exact small_shift hj hs hH hw
  obtain ⟨r,hp,h2,h3,h13,hsize,_,_,hv,hd⟩ :=
    Family.family_explicit m hm hc (by omega)
  have h5 : 5 ≤ r := by by_contra! h; interval_cases r <;> contradiction
  exact single_prime hj hs hH hp h5 h13 hv (by simpa [he] using hd) hsize


/-- An odd pole order forces a factor of 2 in the ramification index,
    independently of the level. -/
theorem odd_row (hj : D.jmod = (x : D.Fmod)) (hp : r.Prime)
    (hr : 5 ≤ r) (hv : padicValRat r x < 0)
    (hd : ¬ (2:ℤ) ∣ padicValRat r x) :
    Real.log r / 2 ≤ finiteRow D (.finite ⟨r,hp⟩) := by
  let p : Nat.Primes := ⟨r,hp⟩
  have ha : active D p := by
    obtain ⟨v,hv'⟩ := force hj hp hr hv Nat.prime_two (Or.inl (by decide)) hd
    exact ⟨hr,v,Nat.le_of_dvd (ramIdx_pos' _) hv'⟩
  have hl := row_lower D p ha
  rw [Global21.d,Family.finrank_of_jmod hj,Nat.cast_one,one_mul] at hl
  exact hl

theorem selected_peak (hj : D.jmod = (x : D.Fmod)) (hs : D.badChars = {13}) :
    (2 - 13/(D.ℓ:ℝ)) * Real.log 13 ≤ finiteRow D (.finite Shift20.P) := by
  obtain ⟨u, hu⟩ := D.global.bad_nonempty
  let p : Nat.Primes := ⟨residueChar u, Iut.residueChar_prime u⟩
  let v : EE.loc D p := ⟨Place.finite u,rfl⟩
  have hb : IsBadK D (sectPlace D.placeSect v) := ⟨u,hu,D.V.sectFin_liesOver u⟩
  have hp : p = Shift20.P := by
    obtain ⟨z,hz,hl⟩ := EE.above_bad D p v hb
    have hm := D.bad_residueChar_mem z hz
    rw [hs, Finset.mem_singleton] at hm
    apply Subtype.ext
    change p.val = 13
    rw [← residueChar_sectPlace D.placeSect v,residueChar_eq_of_liesOver hl]
    exact hm

  have hv := residueChar_sectPlace D.placeSect v
  have ho : Odd p.val := D.global.bad_odd u hu
  obtain ⟨i,hi⟩ := Local21.peak_exists p.2 ho D.prime.ℓ_prime D.prime.five_le
  have hpk := Local21.shell_peak hv ho D.prime.ℓ_prime.pos (bad_ramification D _ hb) hi
  have hmin : Local21.score p D.ℓ i ≤ Local21.score p D.ℓ 1 := by
    by_cases he : 1 = i
    · rw [he]
    exact (Local21.min_score p.2 hi he).le
  have hcost : 2 - (p.val:ℝ) / D.ℓ ≤
      LocalConstruct.logShellRadius (sectPlace D.placeSect v) p := by
    refine le_trans ?_ hpk
    change 2 - (p.val:ℝ)/D.ℓ ≤ 1 + (i:ℝ) - (p.val:ℝ)^i/D.ℓ
    have hl := ep D
    have hm : (p.val:ℝ)^i - i*(D.ℓ:ℝ) ≤ p.val - (D.ℓ:ℝ) := by
      simp only [Local21.score,pow_one,Nat.cast_one,one_mul] at hmin
      exact_mod_cast hmin
    field_simp
    linarith only [hm]
  have hlog := Real.log_natCast_nonneg p.val
  have hle : LocalConstruct.logShellRadius (sectPlace D.placeSect v) p * Real.log p ≤
      finiteRow D (.finite p) := by
    rw [finiteRow, primeMean]
    refine le_trans ?_ (Finset.single_le_sum (f := fun u : EE.loc D p =>
        weight D.Fmod (.finite p) u *
          (LocalConstruct.logShellRadius (sectPlace D.placeSect u) p * Real.log p))
      (fun u _ => mul_nonneg (weight_pos _ _ _).le
        (mul_nonneg (Origin.radius_nonneg (residueChar_sectPlace D.placeSect u)) hlog))
      (Finset.mem_univ v))
    exact le_mul_of_one_le_left (mul_nonneg (Origin.radius_nonneg hv) hlog)
      (weight_ge_one hj v)

  have hh := (mul_le_mul_of_nonneg_right hcost hlog).trans hle
  rw [hp] at hh
  simpa [Shift20.P] using hh

theorem four_factor (D : InitialThetaData.{0}) :
    5 * (6 * Global21.C D) ≤ 3 + (2 - 13/(D.ℓ:ℝ)) := by
  have hp := ep D
  have h5 : (5:ℝ) ≤ D.ℓ := by exact_mod_cast D.prime.five_le
  rw [C_eq]
  field_simp
  linarith only [h5]

def p79 : Nat.Primes := ⟨79,by norm_num⟩
def p6007 : Nat.Primes := ⟨6007,by norm_num⟩

theorem four_cost (hj : D.jmod = (x : D.Fmod)) (hs : D.badChars = {13})
    (v79 : padicValRat 79 x < 0) (o79 : ¬ (2:ℤ) ∣ padicValRat 79 x)
    (v6007 : padicValRat 6007 x < 0) (o6007 : ¬ (2:ℤ) ∣ padicValRat 6007 x) :
    5 * (6 * Global21.C D) * Real.log 13 + Real.log 8 ≤
      Global21.B + R D + finiteRow D (.finite Shift20.P) +
        finiteRow D (.finite p79) + finiteRow D (.finite p6007) := by
  have hp : Real.log 79/2 ≤ finiteRow D (.finite p79) := by
    simpa [p79] using odd_row hj p79.2 (by decide) v79 o79
  have hq : Real.log 6007/2 ≤ finiteRow D (.finite p6007) := by
    simpa [p6007] using odd_row hj p6007.2 (by decide) v6007 o6007
  have h := Real.log_le_log (by positivity)
    (show (13:ℝ)^6 * 8^2 ≤ (131/5)^2 * (79*6007) by norm_num)
  rw [Real.log_mul (by norm_num) (by norm_num),Real.log_mul (by norm_num) (by norm_num),
      Real.log_mul (by norm_num) (by norm_num),Real.log_pow,Real.log_pow,Real.log_pow] at h
  push_cast at h
  have hf := mul_le_mul_of_nonneg_right (four_factor D)
    (Real.log_pos (by norm_num : (1:ℝ)<13)).le
  linarith only [hp,hq,h,offset D,hf,selected_peak hj hs]

theorem small_four (hj : D.jmod = (x : D.Fmod)) (hs : D.badChars = {13})
    (hH : D.qPilot.logQ = 6*(1+(w:ℝ))*Real.log 13) (hw : w ≤ 4)
    (v79 : padicValRat 79 x < 0) (o79 : ¬ (2:ℤ) ∣ padicValRat 79 x)
    (v6007 : padicValRat 6007 x < 0) (o6007 : ¬ (2:ℤ) ∣ padicValRat 6007 x) :
    Corollary312Variant (concreteVariantData D) ∧
    Corollary312Variant (concreteVariantDataLit D) := by
  suffices ht : Corollary312Variant (concreteVariantData D) from
    ⟨ht, Shift20.to_literal ht⟩
  apply (exact_criterion D).2
  rw [hH]
  have h := rows D {Shift20.P,p79,p6007} (by simp [Shift20.P,p79,p6007])
  have hne : Shift20.P ∉ ({p79,p6007} : Finset Nat.Primes) := by decide +kernel
  have hne' : p79 ≠ p6007 := by decide +kernel
  rw [Finset.sum_insert hne, Finset.sum_pair hne'] at h
  have hn : (w:ℝ) ≤ 4 := by exact_mod_cast hw
  have hc := mul_le_mul_of_nonneg_right hn
    (mul_pos (C_pos D) (Real.log_pos (by norm_num : (1:ℝ)<13))).le
  linarith only [hc, h, four_cost hj hs v79 o79 v6007 o6007,Real.log_pos (by norm_num : (1:ℝ)<8)]


/-- The odd poles and the marked place cut the remaining threshold down
    to 13^(w-4)/8 at any other pole. -/
theorem fourth_block (hj : D.jmod = (x : D.Fmod)) (hs : D.badChars = {13})
    (hH : D.qPilot.logQ = 6*(1+(w:ℝ))*Real.log 13)
    (v79 : padicValRat 79 x < 0) (o79 : ¬ (2:ℤ) ∣ padicValRat 79 x)
    (v6007 : padicValRat 6007 x < 0) (o6007 : ¬ (2:ℤ) ∣ padicValRat 6007 x)
    (hp : r.Prime) (hr : 5 ≤ r) (hn : r ≠ 13) (h79 : r ≠ 79) (h6007 : r ≠ 6007)
    (hv : padicValRat r x < 0) (hd : ¬ (D.ℓ:ℤ) ∣ padicValRat r x) (hcut : 13^(w-4) ≤ 8*r) :
    Corollary312Variant (concreteVariantData D) ∧
    Corollary312Variant (concreteVariantDataLit D) := by
  by_cases hw : w ≤ 4
  · exact small_four hj hs hH hw v79 o79 v6007 o6007
  suffices ht : Corollary312Variant (concreteVariantData D) from
    ⟨ht, Shift20.to_literal ht⟩
  apply (exact_criterion D).2
  rw [hH]
  let p : Nat.Primes := ⟨r,hp⟩
  have h := rows D {p,Shift20.P,p79,p6007} (by simp [p,hr,Shift20.P,p79,p6007])
  have hne : Shift20.P ∉ ({p79,p6007} : Finset Nat.Primes) := by decide +kernel
  have hne' : p79 ≠ p6007 := by decide +kernel
  have hn' : p ∉ ({Shift20.P,p79,p6007} : Finset Nat.Primes) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨fun e => hn (congrArg Subtype.val e), fun e => h79 (congrArg Subtype.val e),
      fun e => h6007 (congrArg Subtype.val e)⟩
  rw [Finset.sum_insert hn', Finset.sum_insert hne, Finset.sum_pair hne'] at h
  have hnr : 0 < r := hp.pos
  have hlog := Real.log_le_log (by positivity)
    (show (13:ℝ)^(w-4) ≤ 8 * (r:ℝ) by exact_mod_cast hcut)
  rw [Real.log_pow, Nat.cast_sub (by omega : 4 ≤ w), Real.log_mul (by norm_num) (by positivity)] at hlog
  push_cast at hlog
  have ht := mul_le_mul_of_nonneg_left hlog (mul_pos (by norm_num : (0:ℝ)<6) (C_pos D)).le
  have ht' := mul_le_mul_of_nonneg_right (factor D).le (Real.log_natCast_nonneg r)
  have ht'' := mul_le_mul_of_nonneg_right ((factor D).le.trans (beta_bounds D).2)
    (Real.log_pos (by norm_num : (1:ℝ)<8)).le
  have he : beta D * Real.log r ≤ finiteRow D (.finite p) := (rational_credit hj hp hr hv hd).1
  linarith only [ht,ht',ht'',he,h,four_cost hj hs v79 o79 v6007 o6007]

end Family.Level
end

#print axioms Family.Level.small_shift
#print axioms Family.Level.pole
#print axioms Family.Level.single_prime
#print axioms Family.Level.level_cap
#print axioms Family.Level.at_level_five
#print axioms Family.Level.small_four
#print axioms Family.Level.fourth_block

noncomputable section
namespace Family.Level
open Iut

/-- All the indices with v₁₃(m) ≤ 4 at all permitted levels, with exactly
    the prescribed invariant, marking and logQ from Family §5. -/
theorem through_four {D : InitialThetaData.{0}} {m : ℕ} (hm : 0 < m) (hc : m.Coprime 6)
    (hj : D.jmod = (J (T ℚ m) : D.Fmod)) (hs : D.badChars = {13})
    (hH : D.qPilot.logQ = 6*(1+(padicValNat 13 m:ℝ))*Real.log 13)
    (hw : padicValNat 13 m ≤ 4) :
    Corollary312Variant (concreteVariantData D) ∧
    Corollary312Variant (concreteVariantDataLit D) := by
  haveI : Fact (Nat.Prime 79) := ⟨by norm_num⟩
  haveI : Fact (Nat.Prime 6007) := ⟨by norm_num⟩
  obtain ⟨v₁,o₁⟩ := pole79 hm hc
  obtain ⟨v₂,o₂⟩ := pole6007 hm hc
  exact small_four hj hs hH hw v₁ o₁ v₂ o₂

end Family.Level
end
#print axioms Family.Level.through_four
