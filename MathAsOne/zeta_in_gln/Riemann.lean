import Questions
/-! ## 3 質問6 -/
open MainClauses.ArithmeticGeometry Complex Filter
open scoped ComplexConjugate Topology

namespace Ask

/-- (s−1)ζ(s)。s=1 では、極をつぶした値の1 -/
noncomputable def Z : ℂ → ℂ := Function.update (fun s => (s - 1) * riemannZeta s) 1 1

theorem Z_one : Z 1 = 1 := by simp [Z]
theorem Z_of_ne {s : ℂ} (hs : s ≠ 1) : Z s = (s - 1) * riemannZeta s := by simp [Z, hs]

theorem differentiable_Z : Differentiable ℂ Z := by
  rw [← differentiableOn_univ, ← Complex.differentiableOn_compl_singleton_and_continuousAt_iff (c := 1) Filter.univ_mem]
  refine ⟨fun s hs => ?_, ?_⟩
  · have hs' : s ≠ 1 := by simpa using hs
    have h : DifferentiableAt ℂ (fun s => (s - 1) * riemannZeta s) s :=
      ((differentiableAt_id.sub_const 1).mul (differentiableAt_riemannZeta hs'))
    refine (h.congr_of_eventuallyEq ?_).differentiableWithinAt
    filter_upwards [isOpen_ne.mem_nhds hs'] with t ht using Z_of_ne ht
  · exact continuousAt_update_same.2 riemannZeta_residue_one

/-- 1+1/2^s+1/3^s+… から作ったものは、どれも同じ (s−1)ζ(s) になる -/
theorem entire_eq (F : Selberg) (ha : ∀ n, n ≠ 0 → F.a n = 1) (hm : F.m = 1) : F.entire = Z := by
  have hF := F.continuation.1.differentiableOn.analyticOnNhd isOpen_univ
  have hZ := differentiable_Z.differentiableOn.analyticOnNhd isOpen_univ
  have h : F.entire =ᶠ[𝓝 2] Z := by
    have h1 : {s : ℂ | 1 < s.re} ∈ 𝓝 (2 : ℂ) := (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by simp)
    filter_upwards [h1] with s hs
    have hs1 : s ≠ 1 := by rintro rfl; simp at hs
    rw [(F.series s hs).2, hm, pow_one, Z_of_ne hs1, ← LSeries_one_eq_riemannZeta hs]
    congr 1
    exact LSeries_congr (fun {n} hn => by simp [ha n hn]) s
  exact funext fun s => hF.eqOn_of_preconnected_of_eventuallyEq hZ isPreconnected_univ (Set.mem_univ 2) h (Set.mem_univ s)

/-- 質問6。gln の「リーマン予想」にゼータ関数を入れると、Mathlib に前からあるリーマン予想と同じ意味になる -/
theorem riemann_iff (F : Selberg) (ha : ∀ n, n ≠ 0 → F.a n = 1) (hm : F.m = 1) (hg : F.gamma = {(1/2, 0)}) :
    F.RiemannHypothesis ↔ _root_.RiemannHypothesis := by
  have hE := entire_eq F ha hm
  unfold Selberg.RiemannHypothesis _root_.RiemannHypothesis
  constructor
  · intro h s h0 ht h1
    rcases h s (by rw [hE, Z_of_ne h1, h0, mul_zero]) with h | h
    · exact h
    · obtain ⟨n, hn⟩ := (allowed F hg s).1 h
      cases n with
      | zero => simp at hn; subst hn; rw [riemannZeta_zero] at h0; norm_num at h0
      | succ n => exact absurd ⟨n, by rw [hn]; push_cast; ring⟩ ht
  · intro h s h0
    rw [hE] at h0
    have h1 : s ≠ 1 := by rintro rfl; rw [Z_one] at h0; exact one_ne_zero h0
    rw [Z_of_ne h1] at h0
    have hz := (mul_eq_zero.1 h0).resolve_left (sub_ne_zero.2 h1)
    by_cases ht : ∃ n : ℕ, s = -2 * (n + 1)
    · obtain ⟨n, hn⟩ := ht
      exact .inr ((allowed F hg s).2 ⟨n + 1, by rw [hn]; push_cast; ring⟩)
    · exact .inl (h s hz ht h1)

/-- よくある書き間違いの1つ。「当たり前の零点」の例外を書き忘れると、ゼータ関数で必ず偽になる -/
theorem without_exception (F : Selberg) (ha : ∀ n, n ≠ 0 → F.a n = 1) (hm : F.m = 1) : ¬ ∀ s, F.entire s = 0 → s.re = 1 / 2 := by
  intro h
  have h2 := h (-2) (by
    rw [entire_eq F ha hm, Z_of_ne (by norm_num)]
    have := riemannZeta_neg_two_mul_nat_add_one 0
    simp at this
    simp [this])
  norm_num at h2

end Ask
