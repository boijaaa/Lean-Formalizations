import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/- Conditional assembly. The hypotheses of quadratic come from the
   residue sieve, persistence, and local volume estimates. -/
noncomputable section
open Real
namespace WitnessBounds
def starts (pole : ℕ → ℕ → Prop) (p i : ℕ) := ¬ pole p i ∧ pole p (i+1)

lemma disjoint_starts {pole : ℕ → ℕ → Prop}
    (hold : ∀ p i, pole p i → pole p (i+1)) {p i j : ℕ}
    (a : starts pole p i) (b : starts pole p j) (lt : i < j) : False := by
  have grow : ∀ t, i+1 ≤ t → pole p t := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base => exact a.2
    | succ t _ ih => exact hold p t ih
  exact b.1 (grow j lt)

-- A rational point of order two on the twist doubles the lower
-- bound on the cardinality of the finite group (see README).
lemma root_size {r h n : ℕ} (a : 13^(n+1) ∣ h) (b : 2 ∣ h)
    (hp : 0 < h) (hc : h ≤ 2*r+1) : 13^(n+1) ≤ r := by
  have co : Nat.Coprime 2 (13^(n+1)) := (by decide : Nat.Coprime 2 13).pow_right _
  have le := Nat.le_of_dvd hp (co.mul_dvd_of_dvd_of_dvd b a)
  omega

lemma row_size {p i : ℕ} (h : 13^(i+1) ≤ p) :
    ((i:ℝ)+1) * log 13 ≤ log (p:ℝ) := by
  have h1 : (13:ℝ)^(i+1) ≤ p := by exact_mod_cast h
  simpa [log_pow] using log_le_log (by positivity) h1

lemma staircase (s k N : ℕ) :
    (∑ i ∈ Finset.range N, ((s:ℝ) + k * (i:ℝ) + 1)) =
    N * (2*(s:ℝ)+2+k*((N:ℝ)-1))/2 := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

-- total = finiteMass + R. fixed = B+R+L13+L79+L6007.
theorem quadratic
    (s k N : ℕ) (pole : ℕ → ℕ → Prop) (usable : ℕ → Prop)
    (row : ℕ → ℝ) (beta fixed total : ℝ) (hb : 0 ≤ beta)
    (hold : ∀ p i, pole p i → pole p (i+1))
    (hit : ∀ i : Fin N, ∃ t p : ℕ, s+k*i.val ≤ t ∧ t < s+k*(i.val+1) ∧
      starts pole p t ∧ usable p ∧ 13^(t+1) ≤ p)
    (credit : ∀ p, usable p → beta * log (p:ℝ) ≤ row p)
    (rows : ∀ U : Finset ℕ, (∀ p ∈ U, usable p) → fixed + ∑ p ∈ U, row p ≤ total) :
    ∃ U : Finset ℕ, U.card = N ∧ (∀ p ∈ U, usable p) ∧
      beta * log 13 * (N * (2*(s:ℝ)+2+k*((N:ℝ)-1))/2) ≤ ∑ p ∈ U, row p ∧
      fixed + beta * log 13 * (N * (2*(s:ℝ)+2+k*((N:ℝ)-1))/2) ≤ total := by
  classical
  choose t p h₁ h₂ h₃ h₄ h₅ using hit
  have diff (i j : Fin N) (lt : i < j) (eq : p i = p j) : False := by
    apply disjoint_starts hold (h₃ i) (show starts pole (p i) (t j) by rw [eq]; exact h₃ j)
    exact lt_of_lt_of_le (h₂ i) (le_trans (Nat.add_le_add_left
      (Nat.mul_le_mul_left k (show i.val + 1 ≤ j.val from lt)) s) (h₁ j))
  have inj : Function.Injective p := by
    intro i j e
    rcases lt_trichotomy i j with h | h | h
    · exact (diff i j h e).elim
    · exact h
    · exact (diff j i h e.symm).elim
  let U := Finset.univ.image p
  have good : ∀ a ∈ U, usable a := by
    intro a ha
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ha
    exact h₄ i
  have count : U.card = N := by simp [U,Finset.card_image_of_injective _ inj]
  have fee : beta * log 13 * (N * (2*(s:ℝ)+2+k*((N:ℝ)-1))/2) ≤ ∑ a ∈ U, row a := by
    unfold U
    rw [← staircase, ← Fin.sum_univ_eq_sum_range (fun i : ℕ => ((s:ℝ)+k*(i:ℝ)+1)) N,
      Finset.mul_sum, Finset.sum_image (f := row) inj.injOn]
    apply Finset.sum_le_sum
    intro i _
    have he : (s:ℝ) + k * (i.val:ℝ) ≤ t i := by exact_mod_cast h₁ i
    have hh := mul_le_mul_of_nonneg_right (add_le_add_left he (1 : ℝ))
      (log_pos (by norm_num : (1:ℝ)<13)).le
    have H := mul_le_mul_of_nonneg_left (hh.trans (row_size (h₅ i))) hb
    exact (le_of_eq (by ring)).trans (H.trans (credit _ (h₄ i)))
  exact ⟨U,count,good,fee,(add_le_add_right fee fixed).trans (rows U good)⟩

lemma chord (p u : ℝ) (hp : 1 < p) (hu : 1 ≤ u) (hup : u ≤ p) :
    (u-1) * log p ≤ (p-1) * log u := by
  have pp : 0 < p := by linarith
  have up : 0 < u := by linarith
  have h := log_le_sub_one_of_pos (div_pos pp up)
  rw [log_div pp.ne' up.ne'] at h
  have g := log_le_sub_one_of_pos (inv_pos.mpr up)
  rw [log_inv] at g
  have ha : (log p - log u + 1)*u ≤ p := (le_div_iff₀ up).mp (by linarith)
  have hb : (-log u + 1)*u ≤ 1 := (le_div_iff₀ up).mp (by rw [one_div]; linarith)
  have hc := mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr hu)
  have hd := mul_le_mul_of_nonneg_left hb (sub_nonneg.mpr hup)
  apply le_of_mul_le_mul_right _ up
  linarith only [hc,hd]

-- Input: unique dominant p^k term for a subindex q | e.
lemma peak_floor (p q rho base : ℝ) (k : ℕ) (hp : 1 < p) (hq : 0 < q)
    (hlo : 1 ≤ (p-1)*p^k/q) (hhi : (p-1)*p^k/q ≤ p)
    (peak : base + k - p^k/q ≤ rho) :
    (base - 1/(p-1))*log p + log (q/(p-1)) ≤ rho*log p := by
  have pp : 0 < p := by linarith
  have dp : 0 < p-1 := by linarith
  have h := chord _ _ hp hlo hhi
  rw [log_div (by positivity) hq.ne', log_mul dp.ne' (by positivity), log_pow] at h
  have h' := mul_le_mul_of_nonneg_right peak (log_pos hp).le
  rw [log_div hq.ne' dp.ne']
  apply le_of_mul_le_mul_right _ dp
  have z := mul_le_mul_of_nonneg_right h' dp.le
  field_simp at h z ⊢
  apply le_of_mul_le_mul_right _ hq
  linarith only [h,mul_le_mul_of_nonneg_right z dp.le]

-- If l ≥ (5/4)13^k then log l ≥ (k + 1/12) log 13.
lemma log_level {l : ℝ} {k : ℕ} (h : 5*13^k ≤ 4*l) :
    ((k:ℝ)+1/12)*log 13 ≤ log l := by
  have ht := log_le_log (by norm_num : (0:ℝ)<13)
    (by norm_num : (13:ℝ) ≤ (5/4)^12)
  rw [log_pow] at ht
  norm_num at ht
  have hx := log_le_log (by positivity : (0:ℝ)<5/4*13^k)
    (show (5:ℝ)/4*13^k ≤ l by linarith)
  rw [log_mul (by norm_num) (by positivity),log_pow] at hx
  linarith

lemma lin_level {l : ℝ} {k : ℕ} (hk : 4 ≤ k) (h : 5*13^k ≤ 4*l) :
    24 * (k:ℝ) + 3 ≤ l := by
  suffices hh : 4 * (24*(k:ℝ)+3) ≤ 5*(13:ℝ)^k by linarith
  clear h
  induction k,hk using Nat.le_induction with
  | base => norm_num
  | succ a ha ih =>
    rw [pow_succ, Nat.cast_succ]
    have hx : 4 ≤ (a:ℝ) := by exact_mod_cast ha
    linarith

lemma cyclo {l : ℝ} {k : ℕ} (hk : 4 ≤ k) (h : 5*13^k ≤ 4*l) :
    k * log 13 ≤ (1-2/(l-1)) * log l := by
  have ha := lin_level hk h
  have hp : 0 < l - 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
  have hl : 0 ≤ 1-2/(l-1) := by
    apply sub_nonneg.mpr
    rw [div_le_iff₀ hp]
    linarith [Nat.cast_nonneg (α := ℝ) k]
  apply le_trans _ (mul_le_mul_of_nonneg_left (log_level h) hl)
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (log_pos (by norm_num : (1:ℝ)<13)).le
  field_simp
  linarith

def Peak (p q base rho : ℝ) : Prop :=
  ∃ i : ℕ, 1 ≤ (p-1)*p^i/q ∧ (p-1)*p^i/q ≤ p ∧ base + i - p^i/q ≤ rho

theorem small_rows {l r₂ r₃ : ℝ} (hl : 0 < l)
    (two : Peak 2 (2*l) 2 r₂) (three : Peak 3 (2*l) 1 r₃) :
    2*log 2 + log 3/2 + 2*log l ≤ r₂*log 2 + r₃*log 3 := by
  obtain ⟨i,ha,hb,hc⟩ := two
  obtain ⟨j,hd,he,hf⟩ := three
  have h₂ := peak_floor 2 _ _ _ i (by norm_num) (by positivity) ha hb hc
  have h₃ := peak_floor 3 _ _ _ j (by norm_num) (by positivity) hd he hf
  rw [show 2*l/(2-1) = 2*l by ring,log_mul (by norm_num) hl.ne'] at h₂
  rw [show 2*l/(3-1) = l by ring] at h₃
  linarith

-- The rows are separate: the 2 and 3 estimates REPLACE the respective
-- terms of the old constant. No prime witness is counted a second time.
structure LargeRows (l T : ℝ) where
  r₂ : ℝ
  r₃ : ℝ
  L₁₃ : ℝ
  Lell : ℝ
  two : Peak 2 (2*l) 2 r₂
  three : Peak 3 (2*l) 1 r₃
  selected : ∀ k : ℕ, (1 + k - 13^k/l)*log 13 ≤ L₁₃
  level : (1 - 2/(l-1))*log l ≤ Lell
  -- R + L79 + L6007 plus all the indicated rows
  add : 19/5*log 13 + (r₂*log 2 + r₃*log 3 - (2*log 2 + log 3/2)) +
    L₁₃ + Lell ≤ T

theorem large {l T : ℝ} {k : ℕ} (hk : 4 ≤ k) (hl : 5*13^k ≤ 4*l)
    (r : LargeRows l T) :
    (4*(k:ℝ)+4+1/6)*log 13 ≤ T := by
  have hpos : 0 < l := by linarith [lin_level hk hl, Nat.cast_nonneg (α := ℝ) k]
  have hr : (13:ℝ)^k/l ≤ 4/5 := by rw [div_le_iff₀ hpos]; linarith
  have hs := mul_le_mul_of_nonneg_right hr (log_pos (by norm_num : (1:ℝ)<13)).le
  linarith only [hs, small_rows hpos r.two r.three, r.add, r.selected k,
    r.level, cyclo hk hl, log_level hl]

def Goal (A T : ℝ) (w : ℕ) : Prop := A * (1+(w:ℝ)) * log 13 ≤ T

theorem variable_range {l T A : ℝ} {w k : ℕ} (hk : 4 ≤ k)
    (hl : 5*13^k ≤ 4*l) (r : LargeRows l T) (ha : A ≤ 1) (hw : w ≤ 4*k+3) :
    Goal A T w := by
  have h1 : (w:ℝ) ≤ 4*(k:ℝ)+3 := by exact_mod_cast hw
  refine le_trans (mul_le_mul_of_nonneg_right ?_ (log_pos (by norm_num : (1:ℝ)<13)).le)
    (large hk hl r)
  linarith only [mul_le_mul_of_nonneg_right ha (by positivity : (0:ℝ) ≤ 1+(w:ℝ)),h1]

-- External certificate premise below is the existing Family5 result.
theorem through_nineteen {l : ℕ} {T A : ℝ} {w : ℕ}
    (cert : l ≤ 35701 → Goal A T w)
    (rows : 35701 < l → LargeRows l T) (ha : A ≤ 1) (hw : w ≤ 19) :
    Goal A T w := by
  rcases le_or_gt l 35701 with h | h
  · exact cert h
  · have he : (35702:ℝ) ≤ l := by exact_mod_cast (show 35702 ≤ l by omega)
    exact variable_range (k:=4) (by decide) (by norm_num; linarith) (rows h) ha hw

#print axioms quadratic
#print axioms peak_floor
#print axioms small_rows
#print axioms large
#print axioms variable_range
#print axioms through_nineteen
end WitnessBounds

namespace WitnessBounds
open Real

-- After substituting p = 15227 for level 331, all k are at most 3.
lemma universal_three {s N : ℕ} (hs : s < 3) {beta : ℝ} (hb : 4/5 ≤ beta) :
    let w : ℝ := s+3*(N:ℝ)
    (2/15)*(w*(w-1)-2) * log 13 ≤
      beta * log 13 * ((N:ℝ)*(2*s+2+3*((N:ℝ)-1))/2) := by
  dsimp
  have h₀ : 0 ≤ (s:ℝ) := Nat.cast_nonneg s
  have h₂ : (s:ℝ) ≤ 2 := by exact_mod_cast (show s ≤ 2 by omega)
  have hn : 0 ≤ (N:ℝ)*(2*s+2+3*((N:ℝ)-1))/2 := by
    by_cases hN : N = 0
    · simp [hN]
    have hN' : 1 ≤ (N:ℝ) := Nat.one_le_cast.mpr (by omega)
    have h : 0 ≤ (N:ℝ)-1 := by linarith
    positivity
  rw [mul_right_comm beta]
  apply mul_le_mul_of_nonneg_right _ (log_pos (by norm_num : (1:ℝ)<13)).le
  linarith only [mul_le_mul_of_nonneg_right hb hn,
    mul_nonneg (show 0 ≤ (s:ℝ)+1 by positivity) (sub_nonneg.mpr h₂)]

theorem sufficient_alone {w : ℕ} (hw : 10 ≤ w) {A : ℝ} (ha : A ≤ 1) :
    Goal A (2/15*((w:ℝ)*(w-1:ℝ)-2) * log 13) w := by
  unfold Goal
  apply mul_le_mul_of_nonneg_right _ (log_pos (by norm_num : (1:ℝ)<13)).le
  have h : (10:ℝ) ≤ w := by exact_mod_cast hw
  nlinarith only [h, sq_nonneg ((w:ℝ)-10),
    mul_le_mul_of_nonneg_right ha (by positivity : (0:ℝ) ≤ 1+(w:ℝ))]

-- A witness in the last 4*k+4 layers is enough for large levels.
-- For a witness equal to l, surplus uses the joint ramification bound.
theorem last_block {l T A beta : ℝ} {w t k p : ℕ} (hk : 4 ≤ k)
    (hl : 5*13^k ≤ 4*l) (ha : A ≤ 1) (hab : A ≤ beta) (hA : 0 ≤ A)
    (ht : w ≤ t+4*k+4) (hp : 13^(t+1) ≤ p)
    (r : LargeRows l (T - beta * log (p:ℝ))) :
    Goal A T w := by
  have h := large hk hl r
  have add := mul_le_mul_of_nonneg_left (row_size hp) (hA.trans hab)
  have hle : (w:ℝ) ≤ t+4*(k:ℝ)+4 := by exact_mod_cast ht
  unfold Goal
  refine le_trans ?_ (show (4*(k:ℝ)+4+1/6)*log 13 +
    beta*((t:ℝ)+1)*log 13 ≤ T by linarith only [add,h])
  rw [← add_mul]
  apply mul_le_mul_of_nonneg_right _ (log_pos (by norm_num : (1:ℝ)<13)).le
  linarith only [mul_le_mul_of_nonneg_right hab (by positivity : (0:ℝ) ≤ (t:ℝ)+1),
    mul_le_mul_of_nonneg_right ha (by positivity : (0:ℝ) ≤ 4*(k:ℝ)+4),
    mul_le_mul_of_nonneg_left hle hA]

-- If the comparison fails, all the last 20 layers have to be powers.
theorem twenty_obstruction {l T A beta : ℝ} {w : ℕ} (hl : 35702 ≤ l)
    (ha : A ≤ 1) (hab : A ≤ beta) (hA : 0 ≤ A) (r : LargeRows l T)
    (power : ℕ → Prop)
    (obtainRow : ∀ t, t < w → ¬ power t → ∃ p : ℕ, 13^(t+1) ≤ p ∧
      Nonempty (LargeRows l (T - beta * log (p:ℝ))))
    (fail : ¬ Goal A T w) : 20 ≤ w ∧ ∀ i : ℕ, i < 20 → power (w-20+i) := by
  have e : 5*(13:ℝ)^4 ≤ 4*l := by norm_num; linarith
  have hw : 20 ≤ w := by
    by_contra! h
    exact fail (variable_range (k:=4) (by decide) e r ha (by omega))
  refine ⟨hw,?_⟩
  intro i hi
  by_contra nn
  obtain ⟨p,hp,⟨rows⟩⟩ := obtainRow (w-20+i) (by omega) nn
  exact fail (last_block (k:=4) (by decide) e ha hab hA (by omega) hp rows)

#print axioms root_size
#print axioms universal_three
#print axioms sufficient_alone
#print axioms last_block
#print axioms twenty_obstruction
end WitnessBounds

namespace WitnessBounds
open Real
-- A single call assembles the uniform result at all certified levels.
theorem triple_bound (w : ℕ) (pole : ℕ → ℕ → Prop) (usable : ℕ → Prop)
    (row : ℕ → ℝ) (beta fixed total : ℝ) (hb : 4/5 ≤ beta)
    (hold : ∀ p i, pole p i → pole p (i+1))
    (hit : ∀ i : Fin (w/3), ∃ t p : ℕ, w%3+3*i.val ≤ t ∧ t < w%3+3*(i.val+1) ∧
      starts pole p t ∧ usable p ∧ 13^(t+1) ≤ p)
    (credit : ∀ p, usable p → beta * log (p:ℝ) ≤ row p)
    (rows : ∀ U : Finset ℕ, (∀ p ∈ U, usable p) → fixed + ∑ p ∈ U, row p ≤ total) :
    ∃ U : Finset ℕ, U.card = w/3 ∧ (∀ p ∈ U, usable p) ∧
      2/15*((w:ℝ)*(w-1:ℝ)-2) * log 13 ≤ ∑ p ∈ U, row p ∧
      fixed + ∑ p ∈ U, row p ≤ total ∧
      (10 ≤ w → ∀ A : ℝ, A ≤ 1 → Goal A (∑ p ∈ U, row p) w) := by
  obtain ⟨U,ct,ok,bnd,_⟩ := quadratic (w%3) 3 (w/3) pole usable row
    beta fixed total (by linarith) hold hit credit rows
  have b := universal_three (s:=w%3) (N:=w/3) (by omega) hb
  have eq : ((w%3:ℕ):ℝ) + 3*((w/3:ℕ):ℝ) = (w:ℝ) := by
    exact_mod_cast Nat.mod_add_div w 3
  dsimp only at b
  rw [eq] at b
  refine ⟨U,ct,ok,b.trans bnd,rows U ok,?_⟩
  intro hw A ha
  exact le_trans (sufficient_alone hw ha) (b.trans bnd)
#print axioms triple_bound
end WitnessBounds
