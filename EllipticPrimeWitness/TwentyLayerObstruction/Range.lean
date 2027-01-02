import CountPairs
import Witness
noncomputable section
namespace Family.Split
open Family.Balance WitnessBounds Real
set_option maxHeartbeats 1500000
variable {l j : ℕ}

theorem rational_test (hj : 0 < j) (hc : j.Coprime 6) (hl : l.Prime) (hl5 : 5 ≤ l) :
    PowerAt l j ↔ ∃ x : ℚ, (H j:ℚ) / (G j:ℚ)^6 = x^l := by
  have ng : (G j:ℚ) ≠ 0 := by exact_mod_cast (inputs hj hc).1
  rw [exact_test hj hc hl hl5]
  constructor
  · rintro ⟨a,b,hb,eq⟩
    refine ⟨(a:ℚ)/b,?_⟩
    rw [div_pow,div_eq_div_iff (pow_ne_zero _ ng)
      (pow_ne_zero _ (show (b:ℚ) ≠ 0 by exact_mod_cast hb)),mul_comm ((a:ℚ)^l)]
    exact_mod_cast eq
  · rintro ⟨x,hx⟩
    refine ⟨x.num,(x.den:ℤ),by exact_mod_cast x.den_ne_zero,?_⟩
    have he : (H j:ℚ)/(G j:ℚ)^6 = ((x.num:ℚ)/x.den)^l := by rwa [Rat.num_div_den]
    rw [div_pow,div_eq_div_iff (pow_ne_zero _ ng)
      (pow_ne_zero _ (show (x.den:ℚ) ≠ 0 by exact_mod_cast x.den_ne_zero)),mul_comm ((x.num:ℚ)^l)] at he
    exact_mod_cast he

-- The following section separates the analytic inputs from the arithmetic sieve.
-- deposit states the usable-row bound AFTER removing the row (also at p=l).
structure LocalBounds (l b w : ℕ) (A beta T : ℝ) where
  nonneg : 0 ≤ A
  cap : A ≤ 1
  compare : A ≤ beta
  beta0 : 4/5 ≤ beta
  rows : LargeRows l T
  deposit : ∀ r, usable l (13^w*b) r →
    Nonempty (LargeRows l (T - beta * log (r:ℝ)))
  rowSum : ∀ U : Finset ℕ, (∀ r ∈ U, usable l (13^w*b) r) →
    beta * (∑ r ∈ U, log (r:ℝ)) ≤ T

theorem via_pairs {b w : ℕ} {A beta T : ℝ}
    (hl : l.Prime) (hl5 : 5 ≤ l) (hb : 0 < b) (hc : b.Coprime 6)
    (hA : A ≤ 1) (hbeta : 4/5 ≤ beta)
    (sum : ∀ U : Finset ℕ, (∀ r ∈ U, usable l (13^w*b) r) →
      beta * (∑ r ∈ U, log (r:ℝ)) ≤ T)
    (pairs : pairFree l) (hw : 7 ≤ w) : Goal A T w := by
  obtain ⟨U,_,good,h⟩ := count_pairs hl hl5 pairs w hb hc
  have hw' : 7 ≤ (w:ℝ) := by exact_mod_cast hw
  refine le_trans ?_ (sum _ good)
  have hn : 0 ≤ (w:ℝ)*((w:ℝ)-1)/4 * log 13 :=
    mul_nonneg (div_nonneg (mul_nonneg (Nat.cast_nonneg _) (by linarith)) (by norm_num))
      (log_pos (by norm_num : (1:ℝ)<13)).le
  refine le_trans ?_ (mul_le_mul hbeta h hn (by linarith))
  rw [←mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (log_pos (by norm_num : (1:ℝ)<13)).le
  nlinarith only [hw',sq_nonneg ((w:ℝ)-7),mul_le_mul_of_nonneg_right hA
    (by positivity : (0:ℝ) ≤ 1+(w:ℝ))]

theorem through23 {A T : ℝ} {w : ℕ} (ha : A ≤ 1) (hw : w ≤ 23)
    (short : l ≤ 464116 → Goal A T w)
    (large : 464116 < l → LargeRows l T) : Goal A T w := by
  rcases le_or_gt l 464116 with h|h
  · exact short h
  have hh : (464117:ℝ) ≤ l := by exact_mod_cast (show 464117 ≤ l by omega)
  exact variable_range (k:=5) (by decide) (by norm_num; linarith) (large h) ha hw

-- With the sharper 13^(t+1) ≤ r input, 24 steps work.
theorem obstruction24 {b w : ℕ} {A beta T : ℝ}
    (hb : 0 < b) (hc : b.Coprime 6) (hl : l.Prime) (hlg : 464116 < l)
    (bounds : LocalBounds l b w A beta T)
    (sharp : ∀ t : ℕ, t < w → ¬ PowerAt l (13^t*b) →
      ∃ r, usable l (13^w*b) r ∧ 13^(t+1) ≤ r)
    (fail : ¬ Goal A T w) :
    24 ≤ w ∧ ∀ i : ℕ, i < 24 → obs l (13^(w-24+i)*b) := by
  have hh : (464117:ℝ) ≤ l := by exact_mod_cast (show 464117 ≤ l by omega)
  have e : 5*(13:ℝ)^5 ≤ 4*(l:ℝ) := by norm_num; linarith
  have hw : 24 ≤ w := by
    by_contra! hn
    exact fail (variable_range (k:=5) (by decide) e bounds.rows bounds.cap (by omega))
  refine ⟨hw,?_⟩
  intro i hi
  apply forward (by positivity) (Nat.Coprime.mul_left ((by decide :
    Nat.Coprime 13 6).pow_left _) hc) hl (by omega)
  by_contra h
  obtain ⟨r,good,size⟩ := sharp (w-24+i) (by omega) h
  obtain ⟨d⟩ := bounds.deposit _ good
  exact fail (last_block (k:=5) (by decide) e bounds.cap bounds.compare bounds.nonneg
    (by omega) size d)
#print axioms rational_test
#print axioms via_pairs
#print axioms through23
#print axioms obstruction24
end Family.Split
