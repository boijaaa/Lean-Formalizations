import Growth
import Mathlib.Analysis.Calculus.Deriv.Star
/-! ## 5 質問9。ゼータ関数は、本当にこの仲間に入る -/
open MainClauses.ArithmeticGeometry Complex Filter
open scoped ComplexConjugate Topology

namespace Ask

theorem natCast_cpow_conj' (n : ℕ) (s : ℂ) : (n : ℂ) ^ conj s = conj ((n : ℂ) ^ s) := by
  rw [Complex.cpow_conj _ _ (by rw [Complex.natCast_arg]; exact Real.pi_pos.ne), Complex.conj_natCast]

theorem Z_conj (s : ℂ) : Z (conj s) = conj (Z s) := by
  have hd : Differentiable ℂ (fun s => conj (Z (conj s))) := fun s => differentiableAt_conj_conj_iff.2 (differentiable_Z (conj s))
  have h : (fun s => conj (Z (conj s))) = Z := by
    refine funext fun s => (hd.differentiableOn.analyticOnNhd isOpen_univ).eqOn_of_preconnected_of_eventuallyEq
      (differentiable_Z.differentiableOn.analyticOnNhd isOpen_univ) isPreconnected_univ (Set.mem_univ 2) ?_ (Set.mem_univ s)
    have h1 : {s : ℂ | 1 < s.re} ∈ 𝓝 (2 : ℂ) := (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by simp)
    filter_upwards [h1] with s hs
    have hs' : 1 < (conj s).re := by simpa using hs
    have n1 : s ≠ 1 := by rintro rfl; simp at hs
    have n2 : conj s ≠ 1 := by intro h; rw [h] at hs'; simp at hs'
    rw [Z_of_ne n1, Z_of_ne n2, map_mul, zeta_eq_tsum_one_div_nat_cpow hs, zeta_eq_tsum_one_div_nat_cpow hs', Complex.conj_tsum]
    simp [natCast_cpow_conj']
  have := congrFun h s
  rw [← this]
  simp

/-- 素数べき p^k で 1/k、ほかは0 -/
noncomputable def b (n : ℕ) : ℂ := open Classical in if IsPrimePow n then 1 / (n.factorization n.minFac : ℂ) else 0

theorem b_le (n : ℕ) : ‖b n‖ ≤ 1 := by
  unfold b
  split_ifs with h
  · have h1 : 1 ≤ n.factorization n.minFac := Nat.one_le_iff_ne_zero.2 (Nat.factorization_minFac_ne_zero h.one_lt)
    rw [norm_div, norm_one, Complex.norm_natCast]
    exact div_le_one_of_le₀ (by exact_mod_cast h1) (Nat.cast_nonneg _)
  · simp

theorem b_pow (p : Nat.Primes) (k : ℕ) : b ((p : ℕ) ^ (k + 1)) = 1 / ((k : ℂ) + 1) := by
  have hp : IsPrimePow ((p : ℕ) ^ (k + 1)) := p.2.isPrimePow.pow k.succ_ne_zero
  rw [b, ite_eq_left hp, p.2.pow_minFac k.succ_ne_zero, p.2.factorization_pow, Finsupp.single_eq_same]
  push_cast; rfl

theorem b_summable {s : ℂ} (hs : 1 < s.re) : LSeriesSummable b s := LSeriesSummable_of_bounded_of_one_lt_re (m := 1) (fun n _ => b_le n) hs

set_option maxHeartbeats 1000000 in
theorem b_series {s : ℂ} (hs : 1 < s.re) : LSeries b s = ∑' p : Nat.Primes, -Complex.log (1 - (p : ℂ) ^ (-s)) := by
  have hsum := b_summable hs
  have hsupp : Function.support (LSeries.term b s) ⊆ {n | IsPrimePow n} := by
    intro n hn
    by_contra h
    refine hn ?_
    rcases eq_or_ne n 0 with rfl | h0
    · simp
    · have h' : ¬ IsPrimePow n := h
      rw [LSeries.term_of_ne_zero h0, b, ite_eq_right h', zero_div]
  have h1 : LSeries b s = ∑' x : {n : ℕ // IsPrimePow n}, LSeries.term b s x := (tsum_subtype_eq_of_support_subset hsupp).symm
  have hs' : Summable fun pk : Nat.Primes × ℕ => LSeries.term b s ((pk.1 : ℕ) ^ (pk.2 + 1)) :=
    (hsum.comp_injective Subtype.val_injective).comp_injective Nat.Primes.prodNatEquiv.injective
  rw [h1, ← Nat.Primes.prodNatEquiv.tsum_eq]
  have h2 : ∑' pk : Nat.Primes × ℕ, LSeries.term b s ((Nat.Primes.prodNatEquiv pk : {n : ℕ // IsPrimePow n}) : ℕ) =
      ∑' pk : Nat.Primes × ℕ, LSeries.term b s ((pk.1 : ℕ) ^ (pk.2 + 1)) := rfl
  rw [h2, hs'.tsum_prod]
  refine tsum_congr fun p => ?_
  have hp0 : (p : ℕ) ≠ 0 := p.2.ne_zero
  have hz : ‖(p : ℂ) ^ (-s)‖ < 1 := by
    rw [Complex.norm_natCast_cpow_of_pos p.2.pos]
    exact Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast p.2.one_lt) (by simp; linarith)
  have h3 := (hasSum_nat_add_iff' 1).2 (Complex.hasSum_taylorSeries_neg_log hz)
  simp only [Finset.range_one, Finset.sum_singleton, pow_zero, Nat.cast_zero, div_zero, sub_zero] at h3
  rw [← h3.tsum_eq]
  refine tsum_congr fun k => ?_
  rw [LSeries.term_of_ne_zero (pow_ne_zero _ hp0), b_pow]
  have h4 : ((((p : ℕ) ^ (k + 1) : ℕ)) : ℂ) ^ s = (((p : ℂ) ^ s)) ^ (k + 1) := by
    push_cast
    rw [← Complex.natCast_cpow_natCast_mul, ← Complex.cpow_nat_mul]
  rw [h4, Complex.cpow_neg, inv_pow]
  push_cast
  field_simp

theorem Q_pow (s : ℂ) : (((1 / Real.pi) ^ (1/2 : ℝ) : ℝ) : ℂ) ^ s = (Real.pi : ℂ) ^ (-s / 2) := by
  have hπ := Real.pi_pos
  have h1 : (((1 / Real.pi) ^ (1/2 : ℝ) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (by positivity : (0:ℝ) < (1 / Real.pi) ^ (1/2 : ℝ)).ne'
  have h2 : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast hπ.ne'
  rw [Complex.cpow_def_of_ne_zero h1, Complex.cpow_def_of_ne_zero h2, ← Complex.ofReal_log (by positivity), ← Complex.ofReal_log hπ.le,
    Real.log_rpow (by positivity), one_div Real.pi, Real.log_inv]
  push_cast
  ring_nf

theorem conj_two : conj (2 : ℂ) = 2 := Complex.conj_ofNat 2

theorem two_pow (t : ℂ) : (((2 : ℝ) ^ (1/2 : ℝ) : ℝ) : ℂ) ^ t = (2 : ℂ) ^ (t / 2) := by
  have h1 : (((2 : ℝ) ^ (1/2 : ℝ) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (by positivity : (0:ℝ) < (2 : ℝ) ^ (1/2 : ℝ)).ne'
  have h2 : (2 : ℂ) = ((2 : ℝ) : ℂ) := by norm_num
  rw [h2, Complex.cpow_def_of_ne_zero h1, Complex.cpow_def_of_ne_zero (by norm_num), ← Complex.ofReal_log (by positivity),
    ← Complex.ofReal_log (by norm_num), Real.log_rpow (by norm_num)]
  push_cast
  ring_nf

theorem Gammaℝ_conj (s : ℂ) : Gammaℝ (conj s) = conj (Gammaℝ s) := by
  have h2 : (Real.pi : ℂ).arg ≠ Real.pi := by rw [Complex.arg_ofReal_of_nonneg Real.pi_pos.le]; exact Real.pi_pos.ne
  rw [Gammaℝ_def, Gammaℝ_def, map_mul, ← Complex.Gamma_conj]
  congr 1
  · rw [show -conj s / 2 = conj (-s / 2) by rw [map_div₀, map_neg, conj_two], Complex.cpow_conj _ _ h2, Complex.conj_ofReal]
  · rw [map_div₀, conj_two]

/-- まん中の帯では、gln の式はリーマンの Λ(s) と同じ -/
theorem completed {s : ℂ} (h0 : 0 < s.re) (h1 : s.re < 1) :
    (((1 / Real.pi) ^ (1/2 : ℝ) : ℝ) : ℂ) ^ s * Complex.Gamma ((1/2 : ℝ) * s + 0) * (Z s / (s - 1) ^ 1) = completedRiemannZeta s := by
  have n0 : s ≠ 0 := by rintro rfl; simp at h0
  have n1 : s ≠ 1 := by rintro rfl; simp at h1
  have n2 := sub_ne_zero.2 n1
  have hG : Gammaℝ s ≠ 0 := Gammaℝ_ne_zero_of_re_pos h0
  rw [Q_pow, Z_of_ne n1, riemannZeta_def_of_ne_zero n0]
  have : (Real.pi : ℂ) ^ (-s / 2) * Complex.Gamma ((1/2 : ℝ) * s + 0) = Gammaℝ s := by
    rw [Gammaℝ_def]; congr 2; push_cast; ring
  rw [this]
  field_simp

theorem completed_conj {s : ℂ} (h0 : 0 < s.re) (h1 : s.re < 1) : completedRiemannZeta (conj s) = conj (completedRiemannZeta s) := by
  have n0 : s ≠ 0 := by rintro rfl; simp at h0
  have n1 : s ≠ 1 := by rintro rfl; simp at h1
  have m0 : conj s ≠ 0 := by simpa using n0
  have m1 : conj s ≠ 1 := by intro h; apply n1; simpa using congrArg conj h
  have hG : Gammaℝ s ≠ 0 := Gammaℝ_ne_zero_of_re_pos h0
  have hG' : Gammaℝ (conj s) ≠ 0 := Gammaℝ_ne_zero_of_re_pos (by simpa using h0)
  have e : ∀ {t : ℂ}, t ≠ 0 → t ≠ 1 → Gammaℝ t ≠ 0 → completedRiemannZeta t = Gammaℝ t * (Z t / (t - 1)) := by
    intro t t0 t1 tG
    have := sub_ne_zero.2 t1
    rw [Z_of_ne t1, riemannZeta_def_of_ne_zero t0]
    field_simp
  rw [e n0 n1 hG, e m0 m1 hG', Gammaℝ_conj, Z_conj]
  simp

/-- 質問9。ゼータ関数を gln の `Selberg` に入れる。求められている条件を全部確かめる -/
noncomputable def zeta : Selberg where
  a := 1
  m := 1
  entire := Z
  Q := (1 / Real.pi) ^ (1/2 : ℝ)
  gamma := {(1/2, 0)}
  ω := 1
  one := rfl
  series s hs := by
    have h1 : s ≠ 1 := by rintro rfl; simp at hs
    exact ⟨LSeriesSummable_one_iff.2 hs, by rw [LSeries_one_eq_riemannZeta hs, Z_of_ne h1, pow_one]⟩
  continuation := ⟨differentiable_Z, growth⟩
  data := ⟨by have := Real.pi_pos; positivity, by simp, by simp⟩
  equation Φ hΦ s h0 h1 := by
    have h0' : 0 < (1 - conj s).re := by simp; linarith
    have h1' : (1 - conj s).re < 1 := by simp; linarith
    have e : ∀ {t : ℂ}, 0 < t.re → t.re < 1 → Φ t = completedRiemannZeta t := by
      intro t t0 t1
      rw [hΦ, Multiset.map_singleton, Multiset.prod_singleton]
      exact completed t0 t1
    rw [e h0 h1, e h0' h1', completedRiemannZeta_one_sub, completed_conj h0 h1, one_mul, Complex.conj_conj]
  ramanujan ε hε := by
    refine Asymptotics.IsBigO.of_bound 1 ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have h1 : (1:ℝ) ≤ n := by exact_mod_cast hn
    have := Real.one_le_rpow h1 hε.le
    simpa [Real.norm_of_nonneg (zero_le_one.trans this)] using this
  euler := by
    refine ⟨b, 0, by norm_num, fun n hn => by rw [b, ite_eq_right hn], ?_, fun s hs => ⟨b_summable hs, ?_⟩⟩
    · exact Asymptotics.IsBigO.of_bound 1 (.of_forall fun n => by simpa using b_le n)
    · rw [b_series hs, ArithmeticFunction.LSeries_zeta_eulerProduct_exp_log hs]

/-- 質問1、2の答え -/
theorem zeta_degree : zeta.degree = 1 ∧ zeta.conductor = 1 := degree_one zeta 0 one_pos rfl rfl

/-- 質問6の答え -/
theorem zeta_riemann : zeta.RiemannHypothesis ↔ _root_.RiemannHypothesis := riemann_iff zeta (fun _ _ => rfl) rfl rfl

/-- 書きかえても仲間に入り、次数も導手も「リーマン予想」も変わらない(質問5) -/
noncomputable def zeta' : Selberg := { zeta with
  Q := (2 / Real.pi) ^ (1/2 : ℝ)
  gamma := {(1/4, 0), (1/4, 1/2)}
  data := ⟨by have := Real.pi_pos; positivity, by simp [zeta], by simp⟩
  equation := by
    intro Φ hΦ s h0 h1
    have hπ := Real.pi_pos
    have key : ∀ t : ℂ, Φ t = ((2 * Real.pi ^ (1/2 : ℝ) : ℝ) : ℂ) * ((((1 / Real.pi) ^ (1/2 : ℝ) : ℝ) : ℂ) ^ t * Complex.Gamma ((1/2 : ℝ) * t + 0) * (Z t / (t - 1) ^ 1)) := by
      intro t
      have hd := Complex.Gamma_mul_Gamma_add_half (t / 4)
      have q1 : (((2 / Real.pi) ^ (1/2 : ℝ) : ℝ) : ℂ) ^ t = (2 : ℂ) ^ (t / 2) * (((1 / Real.pi) ^ (1/2 : ℝ) : ℝ) : ℂ) ^ t := by
        rw [show (2 / Real.pi : ℝ) = 2 * (1 / Real.pi) by ring, Real.mul_rpow (by norm_num) (by positivity), Complex.ofReal_mul,
          Complex.mul_cpow_ofReal_nonneg (by positivity) (by positivity)]
        congr 1
        exact two_pow t
      have q2 : Complex.Gamma ((1/4 : ℝ) * t + 0) * Complex.Gamma ((1/4 : ℝ) * t + 1/2) = Complex.Gamma (t / 2) * 2 ^ (1 - t / 2) * (Real.pi ^ (1/2 : ℝ) : ℝ) := by
        rw [← Real.sqrt_eq_rpow, show ((1/4 : ℝ) : ℂ) * t + 0 = t / 4 by push_cast; ring, show ((1/4 : ℝ) : ℂ) * t + 1/2 = t / 4 + 1/2 by push_cast; ring, hd]
        congr 2
        · congr 1; ring
        · congr 1; ring
      have q3 : (2 : ℂ) ^ (t / 2) * 2 ^ (1 - t / 2) = 2 := by
        rw [← Complex.cpow_add _ _ two_ne_zero]; simp
      rw [hΦ, Multiset.insert_eq_cons, Multiset.map_cons, Multiset.prod_cons, Multiset.map_singleton, Multiset.prod_singleton, q1]
      simp only [q2, zeta]
      rw [show ((1/2 : ℝ) : ℂ) * t + 0 = t / 2 by push_cast; ring]
      push_cast
      linear_combination ((((1 / Real.pi) ^ (1/2 : ℝ) : ℝ) : ℂ) ^ t * Complex.Gamma (t / 2) * ((Real.pi ^ (1/2 : ℝ) : ℝ) : ℂ) * (Z t / (t - 1) ^ 1)) * q3
    have h0' : 0 < (1 - conj s).re := by simp; linarith
    have h1' : (1 - conj s).re < 1 := by simp; linarith
    rw [key, key, completed h0 h1, completed h0' h1', completedRiemannZeta_one_sub, completed_conj h0 h1, map_mul, Complex.conj_ofReal, Complex.conj_conj]
    exact (one_mul _).symm }

theorem zeta'_degree : zeta'.degree = 1 ∧ zeta'.conductor = 1 := rewritten zeta' rfl rfl

theorem zeta'_riemann : zeta'.RiemannHypothesis ↔ zeta.RiemannHypothesis := by
  refine forall_congr' fun s => imp_congr_right fun _ => or_congr_right ?_
  rw [allowed zeta rfl s]
  simp only [zeta', Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton, exists_eq_or_imp, exists_eq_left]
  constructor
  · rintro (⟨n, h⟩ | ⟨n, h⟩)
    · exact ⟨2 * n, by push_cast at h ⊢; linear_combination 4 * h⟩
    · exact ⟨2 * n + 1, by push_cast at h ⊢; linear_combination 4 * h⟩
  · rintro ⟨n, rfl⟩
    rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
    · exact .inl ⟨k, by push_cast; ring⟩
    · exact .inr ⟨k, by push_cast; ring⟩

end Ask

#print axioms Ask.zeta
#print axioms Ask.zeta_degree
#print axioms Ask.zeta_riemann
#print axioms Ask.zeta'
#print axioms Ask.zeta'_degree
#print axioms Ask.zeta'_riemann
#print axioms Ask.degree_one
#print axioms Ask.degree_two
#print axioms Ask.no_escape
#print axioms Ask.zero_at_zero
#print axioms Ask.without_exception
