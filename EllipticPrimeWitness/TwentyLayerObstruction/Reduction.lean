import Range
noncomputable section
namespace Family.Split
open Family.Balance WitnessBounds Real

-- The precise hypotheses still needed for the comparison in this family.
-- 'table' is the finite, externally checked result; it is NOT a Lean axiom.
-- 'small' comes from the earlier finite-level argument through w = 6.
theorem reduce_failure {l b w : ℕ} {A beta T : ℝ}
    (hl : l.Prime) (h5 : 5 ≤ l) (h13 : l ≠ 13)
    (hb : 0 < b) (hc : b.Coprime 6)
    (hA : A ≤ 1) (hbeta : 4/5 ≤ beta)
    (small : w ≤ 6 → Goal A T w)
    (table : ∀ n : ℕ, n.Prime → 5 ≤ n → n ≠ 13 → n ≤ 464116 → pairFree n)
    (sum : ∀ U : Finset ℕ, (∀ r ∈ U, usable l (13^w*b) r) →
      beta * (∑ r ∈ U, log (r:ℝ)) ≤ T)
    (large : 464116 < l → LocalBounds l b w A beta T)
    (sharp : ∀ t : ℕ, t < w → ¬ PowerAt l (13^t*b) →
      ∃ r, usable l (13^w*b) r ∧ 13^(t+1) ≤ r)
    (fail : ¬ Goal A T w) :
    24 ≤ w ∧ 464116 < l ∧ 4*l < 5*13^(w/4) ∧
      ∀ i : ℕ, i < 24 → ∃ x : ℚ,
        (H (13^(w-24+i)*b):ℚ) / (G (13^(w-24+i)*b):ℚ)^6 = x^l := by
  have hw : 7 ≤ w := by by_contra! h; exact fail (small (by omega))
  have hlg : 464116 < l := by
    by_contra! h
    exact fail (via_pairs hl h5 hb hc hA hbeta sum (table _ hl h5 h13 h) hw)
  have input := large hlg
  obtain ⟨hw24,all⟩ := obstruction24 hb hc hl hlg input sharp fail
  refine ⟨hw24,hlg,?_,?_⟩
  · by_contra! h
    have e : 5*(13:ℝ)^(w/4) ≤ 4*(l:ℝ) := by exact_mod_cast h
    exact fail (variable_range (k:=w/4) (by omega) e input.rows hA (by omega))
  · intro i hi
    have hpos : 0 < 13^(w-24+i)*b := by positivity
    have co := Nat.Coprime.mul_left ((by decide : Nat.Coprime 13 6).pow_left (w-24+i)) hc
    exact (rational_test hpos co hl h5).mp (backward hpos co hl h5 (all i hi))
#print axioms reduce_failure
end Family.Split
