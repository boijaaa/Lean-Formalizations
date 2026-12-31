import Selberg
/-! ## 2 質問1〜5、7、8 -/
open MainClauses.ArithmeticGeometry Complex Filter
open scoped ComplexConjugate Topology

namespace Ask

/-- 質問1、2、3。ガンマ関数が Γ(s/2+μ) 1個で、Q が √(N/π) なら、次数は1、導手は N。
    ゼータ関数は μ=0、N=1。1−1/3+1/5−… は μ=1/2、N=4 -/
theorem degree_one (F : Selberg) (μ : ℂ) {N : ℝ} (hN : 0 < N) (hg : F.gamma = {(1/2, μ)}) (hQ : F.Q = (N / Real.pi) ^ (1/2 : ℝ)) :
    F.degree = 1 ∧ F.conductor = N := by
  have hπ := Real.pi_pos
  have hd : F.degree = 1 := by simp [Selberg.degree, hg]
  refine ⟨hd, ?_⟩
  have h2 : ((N / Real.pi) ^ (1/2 : ℝ)) ^ 2 = N / Real.pi := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
  rw [Selberg.conductor, hd, hg, hQ, h2]
  norm_num
  field_simp

/-- 質問4。ラマヌジャンのΔ(実部1/2にそろえたもの)は、Γ(s+11/2) 1個で、Q=1/2π -/
theorem degree_two (F : Selberg) (hg : F.gamma = {(1, 11/2)}) (hQ : F.Q = 1 / (2 * Real.pi)) :
    F.degree = 2 ∧ F.conductor = 1 := by
  have hπ := Real.pi_pos
  have hd : F.degree = 2 := by simp [Selberg.degree, hg]
  refine ⟨hd, ?_⟩
  rw [Selberg.conductor, hd, hg, hQ]
  norm_num
  field_simp

/-- 質問5。同じゼータ関数を Γ(s/4)Γ(s/4+1/2) で書いたとき -/
theorem rewritten (F : Selberg) (hg : F.gamma = {(1/4, 0), (1/4, 1/2)}) (hQ : F.Q = (2 / Real.pi) ^ (1/2 : ℝ)) :
    F.degree = 1 ∧ F.conductor = 1 := by
  have hπ := Real.pi_pos
  have hd : F.degree = 1 := by simp [Selberg.degree, hg]; norm_num
  refine ⟨hd, ?_⟩
  have h2 : ((2 / Real.pi) ^ (1/2 : ℝ)) ^ 2 = 2 / Real.pi := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
  have h4 : ((1/4 : ℝ)) ^ (2 * (1/4 : ℝ)) = 1 / 2 := by
    rw [show (1/4 : ℝ) = (1/2) ^ (2:ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]; norm_num
  rw [Selberg.conductor, hd, hg, hQ, h2]
  simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton, Multiset.prod_cons, Multiset.prod_singleton, h4, Real.rpow_one]
  field_simp

/-- 質問7。まん中の帯(実部が正の所)では、言い逃れできない。零点は実部1/2になるしかない -/
theorem no_escape (F : Selberg) (h : F.RiemannHypothesis) (s : ℂ) (h0 : F.entire s = 0) (hs : 0 < s.re) : s.re = 1 / 2 := by
  rcases h s h0 with h | ⟨g, hg, n, hn⟩
  · exact h
  · obtain ⟨h1, h2⟩ := F.data.2.2 g hg
    have := congrArg Complex.re hn
    simp at this
    have h3 : 0 < g.1 * s.re := mul_pos h1 hs
    have h4 : (0:ℝ) ≤ n := n.cast_nonneg
    linarith

/-- 質問8。Γ(s/2) をもつL関数では、s=0 の零点は違反に数えない -/
theorem zero_at_zero (F : Selberg) (hg : F.gamma = {(1/2, 0)}) : ∃ g ∈ F.gamma, ∃ n : ℕ, (g.1 : ℂ) * 0 + g.2 = -n :=
  ⟨(1/2, 0), by simp [hg], 0, by simp⟩

/-- 質問8の対になるもの。Γ(s/2) をもつL関数で許されるのは 0、−2、−4、… だけ -/
theorem allowed (F : Selberg) (hg : F.gamma = {(1/2, 0)}) (s : ℂ) :
    (∃ g ∈ F.gamma, ∃ n : ℕ, (g.1 : ℂ) * s + g.2 = -n) ↔ ∃ n : ℕ, s = -2 * n := by
  simp only [hg, Multiset.mem_singleton, exists_eq_left]
  refine exists_congr fun n => ?_
  push_cast
  constructor <;> intro h
  · linear_combination 2 * h
  · rw [h]; ring

end Ask
