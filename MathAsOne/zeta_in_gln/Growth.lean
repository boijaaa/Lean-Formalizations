import Riemann
/-! ## 4 質問9の準備。(s−1)ζ(s) の大きさ -/
open Complex Filter MeasureTheory Set
open scoped ComplexConjugate Topology

namespace Ask

/-- 小数部分にマイナスをつけたもの(1より先だけ) -/
noncomputable def frac : ℝ → ℂ := indicator (Ioi 1) fun t => (((⌊t⌋₊ : ℝ) - t : ℝ) : ℂ)

theorem frac_le (t : ℝ) : ‖frac t‖ ≤ 1 := by
  by_cases h : t ∈ Ioi (1:ℝ)
  · rw [frac, indicator_of_mem h, Complex.norm_real, Real.norm_eq_abs, abs_le]
    have h0 : (0:ℝ) ≤ t := le_trans zero_le_one (le_of_lt h)
    have h1 := Nat.floor_le h0
    have h2 := Nat.lt_floor_add_one t
    constructor <;> linarith
  · rw [frac, indicator_of_notMem h]; simp

theorem frac_meas : Measurable frac := by
  unfold frac
  refine Measurable.indicator ?_ measurableSet_Ioi
  exact Complex.measurable_ofReal.comp ((measurable_from_nat.comp Nat.measurable_floor).sub measurable_id)

noncomputable def M (s : ℂ) : ℂ := mellin frac (-s)

theorem M_eq (s : ℂ) : M s = ∫ t in Ioi (1:ℝ), (t : ℂ) ^ (-s - 1) * (((⌊t⌋₊ : ℝ) - t : ℝ) : ℂ) := by
  have h : ∀ t : ℝ, (t : ℂ) ^ (-s - 1) • frac t = indicator (Ioi 1) (fun t : ℝ => (t : ℂ) ^ (-s - 1) * (((⌊t⌋₊ : ℝ) - t : ℝ) : ℂ)) t := by
    intro t
    by_cases ht : t ∈ Ioi (1:ℝ)
    · simp only [frac, indicator_of_mem ht, smul_eq_mul]
    · simp only [frac, indicator_of_notMem ht, smul_zero]
  rw [M, mellin]
  simp_rw [h]
  rw [setIntegral_indicator measurableSet_Ioi, inter_eq_self_of_subset_right (Ioi_subset_Ioi zero_le_one)]

theorem norm_M_le {s : ℂ} (hs : 0 < s.re) : ‖M s‖ ≤ 1 / s.re := by
  rw [M_eq]
  have hi : IntegrableOn (fun t : ℝ => t ^ (-s.re - 1)) (Ioi 1) := integrableOn_Ioi_rpow_of_lt (by linarith) one_pos
  refine (norm_integral_le_of_norm_le hi ?_).trans ?_
  · refine (ae_restrict_iff' measurableSet_Ioi).2 (.of_forall fun t ht => ?_)
    have h0 : 0 < t := lt_trans one_pos ht
    have h := frac_le t
    rw [frac, indicator_of_mem ht] at h
    rw [norm_mul, norm_cpow_eq_rpow_re_of_pos h0]
    simp only [sub_re, neg_re, one_re]
    exact mul_le_of_le_one_right (by positivity) h
  · rw [integral_Ioi_rpow_of_lt (by linarith) one_pos]
    simp only [Real.one_rpow]
    rw [show -s.re - 1 + 1 = -s.re by ring, div_neg, neg_div, neg_neg]

theorem differentiableAt_M {s : ℂ} (hs : 0 < s.re) : DifferentiableAt ℂ M s := by
  have hl : LocallyIntegrableOn frac (Ioi 0) := by
    refine LocallyIntegrable.locallyIntegrableOn ?_ _
    exact (locallyIntegrable_const (1:ℝ)).mono frac_meas.aestronglyMeasurable (.of_forall fun t => by simpa using frac_le t)
  have h : DifferentiableAt ℂ (mellin frac) (-s) := by
    refine mellin_differentiableAt_of_isBigO_rpow (a := 0) (b := (-s).re - 1) hl ?_ (by simpa using hs) ?_ (by linarith)
    · refine Asymptotics.IsBigO.of_bound 1 (.of_forall fun t => ?_)
      simpa using frac_le t
    · refine Asymptotics.IsBigO.of_bound 1 ?_
      have : Iio (1:ℝ) ∈ 𝓝[>] (0:ℝ) := nhdsWithin_le_nhds (Iio_mem_nhds one_pos)
      filter_upwards [this] with t ht
      rw [frac, indicator_of_notMem (by simpa using le_of_lt ht)]
      simp only [norm_zero, one_mul]; positivity
  exact h.comp s differentiable_neg.differentiableAt

/-- 実部が1より大きい所での公式 -/
theorem Z_formula₁ {s : ℂ} (hs : 1 < s.re) : Z s = s + s * (s - 1) * M s := by
  have hs1 : s ≠ 1 := by rintro rfl; simp at hs
  have hs1' : s - 1 ≠ 0 := sub_ne_zero.2 hs1
  have h1 : LSeries 1 s = s * ∫ t in Ioi (1 : ℝ), (∑ k ∈ Finset.Icc 1 ⌊t⌋₊, (1 : ℕ → ℂ) k) * (t : ℂ) ^ (-(s + 1)) := by
    refine LSeries_eq_mul_integral 1 zero_le_one hs (LSeriesSummable_one_iff.2 hs) ?_
    refine Asymptotics.IsBigO.of_bound 1 (.of_forall fun n => ?_)
    simp
  have h2 : ∫ t in Ioi (1 : ℝ), (∑ k ∈ Finset.Icc 1 ⌊t⌋₊, (1 : ℕ → ℂ) k) * (t : ℂ) ^ (-(s + 1)) = 1 / (s - 1) + M s := by
    have hc : -(1:ℂ) ^ (-s + 1) / (-s + 1) = 1 / (s - 1) := by
      rw [one_cpow, show -s + 1 = -(s - 1) by ring, div_neg, neg_div, neg_neg]
    have hi := integral_Ioi_cpow_of_lt (a := -s) (by simpa using hs) one_pos
    rw [ofReal_one, hc] at hi
    rw [M_eq, ← hi, ← integral_add]
    · refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
      have h0 : (t : ℂ) ≠ 0 := by exact_mod_cast (lt_trans one_pos ht).ne'
      have e : (t : ℂ) ^ (-s) = (t : ℂ) ^ (-s - 1) * t := by
        rw [cpow_sub _ _ h0, cpow_one, div_mul_cancel₀ _ h0]
      simp only [Pi.one_apply, Finset.sum_const, Nat.card_Icc, add_tsub_cancel_right, nsmul_eq_mul, mul_one]
      rw [e, show -(s + 1) = -s - 1 by ring]
      push_cast; ring
    · exact integrableOn_Ioi_cpow_of_lt (by simpa using hs) one_pos
    · have hi : IntegrableOn (fun t : ℝ => t ^ (-s.re - 1)) (Ioi 1) := integrableOn_Ioi_rpow_of_lt (by linarith) one_pos
      refine Integrable.mono' hi ?_ ?_
      · refine AEStronglyMeasurable.mul ?_ ?_
        · refine ContinuousOn.aestronglyMeasurable (fun t ht => ?_) measurableSet_Ioi
          exact (continuousAt_ofReal_cpow_const _ _ (.inr (lt_trans one_pos ht).ne')).continuousWithinAt
        · exact (Complex.measurable_ofReal.comp ((measurable_from_nat.comp Nat.measurable_floor).sub measurable_id)).aestronglyMeasurable
      · refine (ae_restrict_iff' measurableSet_Ioi).2 (.of_forall fun t ht => ?_)
        have h0 : 0 < t := lt_trans one_pos ht
        have h := frac_le t
        rw [frac, indicator_of_mem ht] at h
        rw [norm_mul, norm_cpow_eq_rpow_re_of_pos h0]
        simp only [sub_re, neg_re, one_re]
        exact mul_le_of_le_one_right (by positivity) h
  rw [Z_of_ne hs1, ← LSeries_one_eq_riemannZeta hs, h1, h2]
  field_simp

/-- 同じ公式が、実部が正の所まで成り立つ -/
theorem Z_formula {s : ℂ} (hs : 0 < s.re) : Z s = s + s * (s - 1) * M s := by
  have ho : IsOpen {s : ℂ | 0 < s.re} := isOpen_lt continuous_const Complex.continuous_re
  have hZ : AnalyticOnNhd ℂ Z {s : ℂ | 0 < s.re} := differentiable_Z.differentiableOn.analyticOnNhd ho
  have hR : AnalyticOnNhd ℂ (fun s => s + s * (s - 1) * M s) {s : ℂ | 0 < s.re} := by
    refine DifferentiableOn.analyticOnNhd (fun s hs => ?_) ho
    exact (differentiableAt_id.add ((differentiableAt_id.mul (differentiableAt_id.sub_const 1)).mul (differentiableAt_M hs))).differentiableWithinAt
  have hc : IsPreconnected {s : ℂ | 0 < s.re} := (convex_halfSpace_re_gt 0).isPreconnected
  refine hZ.eqOn_of_preconnected_of_eventuallyEq hR hc (z₀ := 2) (by simp) ?_ hs
  have h1 : {s : ℂ | 1 < s.re} ∈ 𝓝 (2 : ℂ) := (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by simp)
  filter_upwards [h1] with s hs using Z_formula₁ hs

theorem Z_right {s : ℂ} (hs : 1 / 2 ≤ s.re) : ‖Z s‖ ≤ ‖s‖ + 2 * ‖s‖ * (‖s‖ + 1) := by
  have h0 : 0 < s.re := by linarith
  rw [Z_formula h0]
  have h1 : ‖M s‖ ≤ 2 := (norm_M_le h0).trans (by rw [div_le_iff₀ h0]; linarith)
  have h2 : ‖s - 1‖ ≤ ‖s‖ + 1 := (norm_sub_le _ _).trans (by simp)
  calc ‖s + s * (s - 1) * M s‖ ≤ ‖s‖ + ‖s‖ * ‖s - 1‖ * ‖M s‖ := (norm_add_le _ _).trans (by rw [norm_mul, norm_mul])
    _ ≤ ‖s‖ + ‖s‖ * (‖s‖ + 1) * 2 := by gcongr
    _ = _ := by ring

theorem norm_Gamma_le {z : ℂ} (hz : 0 < z.re) : ‖Complex.Gamma z‖ ≤ Real.Gamma z.re := by
  rw [Complex.Gamma_eq_integral hz, Complex.GammaIntegral, Real.Gamma_eq_integral hz]
  refine norm_integral_le_of_norm_le (Real.GammaIntegral_convergent hz) ?_
  refine (ae_restrict_iff' measurableSet_Ioi).2 (.of_forall fun t ht => ?_)
  rw [norm_mul, norm_cpow_eq_rpow_re_of_pos ht, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
  simp

theorem real_Gamma_le {x : ℝ} (hx : 1 / 2 ≤ x) : Real.Gamma x ≤ 2 * Real.exp ((x + 2) ^ 2) := by
  have h0 : 0 < x := by linarith
  have e : Real.Gamma (x + 2) = (x + 1) * (x * Real.Gamma x) := by
    rw [show x + 2 = (x + 1) + 1 by ring, Real.Gamma_add_one (by linarith), Real.Gamma_add_one h0.ne']
  have hG := Real.Gamma_pos_of_pos h0
  have h1 : Real.Gamma x ≤ 2 * Real.Gamma (x + 2) := by
    rw [e]
    have : 1 ≤ 2 * ((x + 1) * x) := by nlinarith
    nlinarith
  set N := ⌈x + 1⌉₊
  have hN : x + 1 ≤ N := Nat.le_ceil _
  have hN' : (N : ℝ) < x + 2 := by have := Nat.ceil_lt_add_one (show 0 ≤ x + 1 by linarith); linarith
  have h2 : Real.Gamma (x + 2) ≤ Real.Gamma (N + 1) :=
    Real.Gamma_strictMonoOn_Ici.monotoneOn (mem_Ici.2 (by linarith)) (mem_Ici.2 (by linarith)) (by linarith)
  rw [Real.Gamma_nat_eq_factorial] at h2
  have h3 : (N.factorial : ℝ) ≤ (N : ℝ) ^ N := by exact_mod_cast Nat.factorial_le_pow N
  have h4 : (N : ℝ) ^ N ≤ Real.exp ((x + 2) ^ 2) := by
    have h5 : (N : ℝ) ≤ Real.exp N := (by linarith [Real.add_one_le_exp (N : ℝ)])
    calc (N : ℝ) ^ N ≤ Real.exp N ^ N := by gcongr
      _ = Real.exp (N * N) := by rw [← Real.exp_nat_mul]
      _ ≤ _ := by
        refine Real.exp_le_exp.2 ?_
        rw [sq]
        have : (0:ℝ) ≤ N := N.cast_nonneg
        nlinarith
  linarith

theorem norm_cos_le (z : ℂ) : ‖Complex.cos z‖ ≤ Real.exp ‖z‖ := by
  rw [Complex.cos]
  have h1 : ‖Complex.exp (z * I)‖ ≤ Real.exp ‖z‖ := (norm_exp_le_exp_norm _).trans (by simp)
  have h2 : ‖Complex.exp (-z * I)‖ ≤ Real.exp ‖z‖ := (norm_exp_le_exp_norm _).trans (by simp)
  rw [norm_div, Complex.norm_ofNat, div_le_iff₀ two_pos]
  linarith [norm_add_le (Complex.exp (z * I)) (Complex.exp (-z * I))]

theorem Z_left {s : ℂ} (hs : s.re < 1 / 2) (h1 : 1 ≤ ‖s‖) :
    ‖Z s‖ ≤ 4 * Real.exp (‖s‖ ^ 2 + 13 * ‖s‖ + 14) := by
  set R := ‖s‖
  have hs1 : s ≠ 1 := by rintro rfl; norm_num at hs
  have hs0 : s ≠ 0 := by rintro rfl; simp [R] at h1; linarith
  set z := 1 - s with hz
  have hzr : 1 / 2 < z.re := by simp [hz]; linarith
  have hz1 : z ≠ 1 := by intro h; apply hs0; have : s = 1 - z := by simp [hz]
                         rw [this, h, sub_self]
  have hzn : ∀ n : ℕ, z ≠ -n := by
    intro n h; have := congrArg Complex.re h; simp at this
    have h4 : (0:ℝ) ≤ n := n.cast_nonneg
    linarith
  have hzR : ‖z‖ ≤ R + 1 := (norm_sub_le _ _).trans (by simp [R, add_comm])
  have hzre : z.re ≤ R + 1 := (Complex.re_le_norm z).trans hzR
  have e1 : riemannZeta z = -Z z / s := by
    rw [Z_of_ne hz1, show z - 1 = -s by simp [hz]]; field_simp
  have e : Z s = z * (2 * (2 * Real.pi) ^ (-z) * Complex.Gamma z * Complex.cos (Real.pi * z / 2)) * Z z / s := by
    rw [Z_of_ne hs1, show s = 1 - z by simp [hz], riemannZeta_one_sub hzn hz1, e1, show 1 - z = s by simp [hz]]
    ring
  have b1 : ‖((2 * Real.pi : ℂ)) ^ (-z)‖ ≤ 1 := by
    have hp : (0:ℝ) < 2 * Real.pi := by positivity
    have : ((2 * Real.pi : ℂ)) = ((2 * Real.pi : ℝ) : ℂ) := by push_cast; rfl
    rw [this, norm_cpow_eq_rpow_re_of_pos hp]
    exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith [Real.two_le_pi]) (by simp; linarith)
  have b2 : ‖Complex.Gamma z‖ ≤ 2 * Real.exp ((R + 3) ^ 2) := by
    refine (norm_Gamma_le (by linarith)).trans ((real_Gamma_le hzr.le).trans ?_)
    have h5 : (z.re + 2) ^ 2 ≤ (R + 3) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 h5) zero_le_two
  have b3 : ‖Complex.cos (Real.pi * z / 2)‖ ≤ Real.exp (2 * (R + 1)) := by
    refine (norm_cos_le _).trans (Real.exp_le_exp.2 ?_)
    rw [norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_ofNat]
    have := Real.pi_le_four
    have : Real.pi * ‖z‖ ≤ 4 * (R + 1) := by gcongr
    linarith
  have b4 : ‖Z z‖ ≤ (R + 1) * (2 * R + 5) := by
    refine (Z_right hzr.le).trans ?_
    have h0 := norm_nonneg z
    nlinarith
  have b5 : (R + 1) * ((R + 1) * (2 * R + 5)) ≤ Real.exp (4 * R + 3) := by
    have hR : 0 ≤ R := norm_nonneg s
    have c1 : R + 1 ≤ Real.exp R := Real.add_one_le_exp R
    have c2 : 2 * R + 5 ≤ Real.exp (2 * R + 3) := by
      have := Real.add_one_le_exp (2 * R)
      have h3 : (4:ℝ) ≤ Real.exp 3 := by linarith [Real.add_one_le_exp (3:ℝ)]
      rw [Real.exp_add]; nlinarith [Real.exp_pos (2 * R)]
    calc _ ≤ Real.exp R * (Real.exp R * Real.exp (2 * R + 3)) := by gcongr
      _ = _ := by rw [← Real.exp_add, ← Real.exp_add]; ring_nf
  rw [e, norm_div, norm_mul, norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_ofNat]
  refine (div_le_self (by positivity) h1).trans ?_
  calc ‖z‖ * (2 * ‖((2 * Real.pi : ℂ)) ^ (-z)‖ * ‖Complex.Gamma z‖ * ‖Complex.cos (Real.pi * z / 2)‖) * ‖Z z‖
      ≤ (R + 1) * (2 * 1 * (2 * Real.exp ((R + 3) ^ 2)) * Real.exp (2 * (R + 1))) * ((R + 1) * (2 * R + 5)) := by gcongr
    _ = 4 * (Real.exp ((R + 3) ^ 2) * Real.exp (2 * (R + 1)) * ((R + 1) * ((R + 1) * (2 * R + 5)))) := by ring
    _ ≤ 4 * (Real.exp ((R + 3) ^ 2) * Real.exp (2 * (R + 1)) * Real.exp (4 * R + 3)) := by gcongr
    _ = 4 * Real.exp (R ^ 2 + 12 * R + 14) := by rw [← Real.exp_add, ← Real.exp_add]; ring_nf
    _ ≤ _ := by gcongr; linarith [norm_nonneg s]

/-- (s−1)ζ(s) は、exp(|s|³) の定数倍より大きくならない -/
theorem growth : ∃ ρ K : ℝ, 0 < ρ ∧ ∀ s, ‖Z s‖ ≤ K * Real.exp (‖s‖ ^ ρ) := by
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0:ℂ) 1).exists_bound_of_continuousOn differentiable_Z.continuous.continuousOn
  have key : ∀ R : ℝ, 0 ≤ R → R ^ 2 + 13 * R + 14 ≤ 60 + R ^ 3 := by
    intro R hR; nlinarith [sq_nonneg (R - 2), sq_nonneg (R - 3), mul_nonneg hR (sq_nonneg (R - 2)), mul_nonneg hR (sq_nonneg (R - 3))]
  refine ⟨3, 4 * Real.exp 60 + |C|, by norm_num, fun s => ?_⟩
  have hp : ‖s‖ ^ (3:ℝ) = ‖s‖ ^ 3 := by norm_cast
  rw [hp]
  have h0 := norm_nonneg s
  have hexp : 1 ≤ Real.exp (‖s‖ ^ 3) := Real.one_le_exp (by positivity)
  have hbig : 4 * Real.exp (‖s‖ ^ 2 + 13 * ‖s‖ + 14) ≤ (4 * Real.exp 60 + |C|) * Real.exp (‖s‖ ^ 3) := by
    have : Real.exp (‖s‖ ^ 2 + 13 * ‖s‖ + 14) ≤ Real.exp 60 * Real.exp (‖s‖ ^ 3) := by
      rw [← Real.exp_add]; exact Real.exp_le_exp.2 (key _ h0)
    nlinarith [abs_nonneg C, Real.exp_pos (‖s‖ ^ 3), mul_nonneg (abs_nonneg C) (Real.exp_pos (‖s‖ ^ 3)).le]
  by_cases hr : 1 / 2 ≤ s.re
  · refine (Z_right hr).trans (le_trans ?_ hbig)
    have c1 := Real.add_one_le_exp (‖s‖ ^ 2 + 13 * ‖s‖ + 14)
    nlinarith
  · by_cases h1 : 1 ≤ ‖s‖
    · exact (Z_left (not_le.1 hr) h1).trans hbig
    · have := hC s (by simpa using (not_le.1 h1).le)
      have h2 := le_abs_self C
      have h3 : 0 < 4 * Real.exp 60 := by positivity
      nlinarith [abs_nonneg C]

end Ask
