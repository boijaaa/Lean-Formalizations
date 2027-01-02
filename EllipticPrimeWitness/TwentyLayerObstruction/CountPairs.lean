import Minimal23
import Exact58193
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/- Sum of the logarithms of distinct prime witnesses, using the
    formalized 2r+1 bound. No hypothesis about volumes or initial data. -/
noncomputable section
open Real
namespace Family.Split
open Family.Balance
set_option maxHeartbeats 4000000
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

lemma row_size {p i : ℕ} (hp : 5 ≤ p) (h : 13^(i+1) ≤ 2*p+1) :
    ((i:ℝ)+1/2) * log 13 ≤ log (p:ℝ) := by
  have hpos : (0:ℝ) < p := by exact_mod_cast (show 0 < p by omega)
  have h1 : (13:ℝ)^(i+1) ≤ 3*p := by exact_mod_cast (show 13^(i+1) ≤ 3*p by omega)
  have t := log_le_log (by positivity) h1
  rw [log_pow, log_mul (by norm_num) hpos.ne', Nat.cast_succ] at t
  have r := log_le_log (by norm_num : (0:ℝ) < 3^2) (by norm_num : (3:ℝ)^2 ≤ 13)
  rw [log_pow] at r
  norm_num at r
  linarith

lemma staircase (s k N : ℕ) :
    (∑ i ∈ Finset.range N, ((s:ℝ) + k * (i:ℝ) + 1/2)) =
    N * (2*(s:ℝ)+1+k*((N:ℝ)-1))/2 := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring


theorem quadratic
    (s k N : ℕ) (pole : ℕ → ℕ → Prop) (usable : ℕ → Prop)
    (row : ℕ → ℝ) (beta : ℝ) (hb : 0 ≤ beta)
    (hold : ∀ p i, pole p i → pole p (i+1))
    (hit : ∀ i : Fin N, ∃ t p : ℕ, s+k*i.val ≤ t ∧ t < s+k*(i.val+1) ∧
      starts pole p t ∧ usable p ∧ 5 ≤ p ∧ 13^(t+1) ≤ 2*p+1)
    (credit : ∀ p, usable p → beta * log (p:ℝ) ≤ row p) :
    ∃ U : Finset ℕ, U.card = N ∧ (∀ p ∈ U, usable p) ∧
      beta * log 13 * (N * (2*(s:ℝ)+1+k*((N:ℝ)-1))/2) ≤ ∑ p ∈ U, row p := by
  classical
  choose t p h₁ h₂ h₃ h₄ h₅ h₆ using hit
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
  have fee : beta * log 13 * (N * (2*(s:ℝ)+1+k*((N:ℝ)-1))/2) ≤ ∑ a ∈ U, row a := by
    unfold U
    rw [← staircase, ← Fin.sum_univ_eq_sum_range (fun i : ℕ => ((s:ℝ)+k*(i:ℝ)+1/2)) N,
      Finset.mul_sum, Finset.sum_image (f := row) inj.injOn]
    apply Finset.sum_le_sum
    intro i _
    have he : (s:ℝ) + k * (i.val:ℝ) ≤ t i := by exact_mod_cast h₁ i
    have hh := mul_le_mul_of_nonneg_right (add_le_add_left he (1/2 : ℝ))
      (log_pos (by norm_num : (1:ℝ)<13)).le
    have H := mul_le_mul_of_nonneg_left (hh.trans (row_size (h₅ i) (h₆ i))) hb
    exact (le_of_eq (by ring)).trans (H.trans (credit _ (h₄ i)))
  exact ⟨U,count,good,fee⟩

-- Parts adapted from Chain.earlier and Layer.persist.
variable {l j k m r b : ℕ}
lemma integral_before [hr : Fact r.Prime] (h2 : r ≠ 2) (h13 : r ≠ 13)
    (hj : 0 < j) (ht : padicValRat r (T ℚ j) < 0) : (Layer.A j : ZMod r) ≠ 0 := by
  have h2' : ¬r ∣ 2 := mt (Nat.prime_dvd_prime_iff_eq hr.out (by decide)).mp h2
  haveI : NeZero (2:ZMod r) := ⟨by
    simpa using (mt (CharP.cast_eq_zero_iff (ZMod r) r 2).mp h2')⟩
  have hx : xNum j ≠ 0 := by
    intro e
    rw [T,← cast_num,e,Int.cast_zero,zero_div,padicValRat.zero] at ht
    exact lt_irrefl _ ht
  have hd : (xDen j : ℚ) ≠ 0 := by rw [cast_den]; exact nontorsion _ hj
  have hn : (xNum j : ℚ) ≠ 0 := by exact_mod_cast hx
  have hv : padicValRat r (T ℚ j) = (padicValNat r (xNum j).natAbs : ℤ) -
      (padicValNat r (xDen j).natAbs : ℤ) := by
    rw [T, ← cast_num, ← cast_den, padicValRat.div hn hd, padicValRat.of_int, padicValRat.of_int]
    rfl
  have hz : (xDen j : ZMod r) = 0 := by
    by_contra hh
    rw [hv, val_zero hh] at ht
    omega
  have hb := hz
  rw [cast_den] at hb
  have hc := B_C_ne hj hb
  rw [Layer.A_infty hb]
  exact mul_ne_zero (by simpa using nonzero_num (by decide : Nat.Prime 13) h13)
    (pow_ne_zero _ hc)

def usable (l m r : ℕ) := r.Prime ∧ 5 ≤ r ∧ r ≠ 13 ∧
  padicValRat r (J (T ℚ m)) < 0 ∧ ¬ (l:ℤ) ∣ padicValRat r (J (T ℚ m)) ∧
    (2:ℤ) ∣ padicValRat r (J (T ℚ m))

lemma root_step (hl : l.Prime) (hl5 : 5 ≤ l) (hj : 0 < j) (hc : j.Coprime 6)
    (hn : ¬PowerAt l j) (he : m = 13^k*(13*j)) :
    ∃ r : ℕ, usable l m r ∧ ¬padicValRat r (T ℚ j) < 0 ∧
      padicValRat r (T ℚ (13*j)) < 0 ∧ 13^(padicValNat 13 j+1) ≤ 2*r+1 := by
  haveI : Fact (Nat.Prime 13) := ⟨by decide⟩
  have ha : Layer.A j ≠ 0 := by exact_mod_cast noZeroCast (units hc).1
  have hex : ∃ r : ℕ, r.Prime ∧ r ≠ 2 ∧ ¬ l ∣ padicValNat r (Layer.A j).natAbs := by
    by_contra! h
    obtain ⟨a,z,ha',e⟩ := signed_class (hl.odd_of_ne_two (by omega)) ha h
    exact hn ⟨a,ha',z,e⟩
  obtain ⟨r,hr,h2,hd⟩ := hex
  haveI : Fact r.Prime := ⟨hr⟩
  have h3 : r ≠ 3 := by rintro rfl; exact hd (by rw [val_zero (units hc).1]; exact dvd_zero _)
  have h13 : r ≠ 13 := by rintro rfl; exact hd (by rw [val_zero (units hc).2]; exact dvd_zero _)
  have h5 : 5 ≤ r := by by_contra! h; interval_cases r <;> contradiction
  have hz : (Layer.A j : ZMod r) = 0 := by
    by_contra h0
    exact hd (by rw [val_zero h0]; exact dvd_zero _)
  have hpos : padicValNat r (Layer.A j).natAbs ≠ 0 := fun e => hd (by rw [e]; exact dvd_zero _)
  obtain ⟨hv,lo⟩ := Layer.at_root h2 h13 hj ha hz
  let e := padicValNat r (Layer.A j).natAbs
  have ht : padicValRat r (T ℚ m) = -2*(e:ℤ) := by
    rw [he, repeat_pole hr h2 h13 (by omega) (hv.trans_lt (by omega)) k, hv]
  have he0 : e ≠ 0 := hpos
  have hJ := jval h2 _ (ht.trans_lt (by omega))
  rw [ht,show (3:ℤ)*(-2*e) = -((↑(6*e:ℕ)):ℤ) by push_cast; ring] at hJ
  refine ⟨r,⟨hr,h5,h13,by omega,?_,by omega⟩,
    fun ha => integral_before h2 h13 hj ha hz,hv.trans_lt (by omega),lo⟩
  · rw [hJ,dvd_neg,Int.natCast_dvd_natCast,hl.dvd_mul]
    have h6' : ¬ l ∣ 6 := by
      intro hh
      have := Nat.le_of_dvd (by decide : 0 < 6) hh
      interval_cases l <;> contradiction
    exact not_or.mpr ⟨h6',hd⟩

def pole (b r i : ℕ) := r.Prime ∧ 5 ≤ r ∧ r ≠ 13 ∧ padicValRat r (T ℚ (13^i*b)) < 0

def pairFree (l : ℕ) := ∀ j : ℕ, 0 < j → j.Coprime 6 →
    ¬(PowerAt l j ∧ PowerAt l (13*j))

theorem count_pairs (hl : l.Prime) (hl5 : 5 ≤ l) (ok : pairFree l)
    (w : ℕ) (hb : 0 < b) (hc : b.Coprime 6) :
    ∃ U : Finset ℕ, U.card = w/2 ∧ (∀ r ∈ U, usable l (13^w*b) r) ∧
      (w:ℝ)*(w-1:ℝ)/4 * log 13 ≤ ∑ r ∈ U, log (r:ℝ) := by
  haveI : Fact (Nat.Prime 13) := ⟨by decide⟩
  have hold (p i : ℕ) (h : pole b p i) : pole b p (i+1) := by
    obtain ⟨hp,h5,h13,ht⟩ := h
    haveI : Fact p.Prime := ⟨hp⟩
    refine ⟨hp,h5,h13,?_⟩
    rw [pow_succ',mul_assoc,Layer.persist (by omega) h13 (by positivity) ht]
    exact ht
  have coop (a : ℕ) : (13^a*b).Coprime 6 :=
    Nat.Coprime.mul_left ((by decide : Nat.Coprime 13 6).pow_left _) hc
  let s := w%2
  let N := w/2
  have step (i : Fin N) : ∃ t p : ℕ, s+2*i.val ≤ t ∧ t < s+2*(i.val+1) ∧
      starts (pole b) p t ∧ usable l (13^w*b) p ∧ 5 ≤ p ∧ 13^(t+1) ≤ 2*p+1 := by
    let a := s+2*i.val
    have ha : a+2 ≤ w := by have hi := i.isLt; unfold a s; unfold N at hi; omega
    obtain ⟨t,htt,lt,nt⟩ : ∃ t, a ≤ t ∧ t < a+2 ∧ ¬PowerAt l (13^t*b) := by
      by_cases hh : PowerAt l (13^a*b)
      · refine ⟨a+1,by omega,by omega,?_⟩
        rw [pow_succ',mul_assoc]
        exact fun h => ok _ (by positivity) (coop a) ⟨hh,h⟩
      · exact ⟨a,le_rfl,by omega,hh⟩
    have he : 13^w*b = 13^(w-(t+1))*(13*(13^t*b)) := by
      rw [←mul_assoc 13 (13^t),←pow_succ',←mul_assoc,←pow_add,Nat.sub_add_cancel (by omega)]
    obtain ⟨p,good,h0,h1,h2⟩ := root_step hl hl5 (by positivity) (coop t) nt he
    have hg := good
    obtain ⟨hp,h5,h13,_⟩ := hg
    refine ⟨t,p,htt,by unfold a at lt; omega,⟨fun e => h0 e.2.2.2,⟨hp,h5,h13,?_⟩⟩,
      good,h5,?_⟩
    · rwa [pow_succ',mul_assoc]
    · rw [padicValNat.mul (by positivity) hb.ne',padicValNat.prime_pow] at h2
      exact le_trans (Nat.pow_le_pow_right (by decide : 0 < 13) (by omega)) h2
  obtain ⟨U,card,hs,lb⟩ := quadratic s 2 N (pole b) (usable l (13^w*b))
    (fun r => log (r:ℝ)) 1 (by norm_num) hold step (by simp)
  refine ⟨U,card,hs,?_⟩
  have hw : (w:ℝ) = (s:ℝ)+2*(N:ℝ) := by exact_mod_cast (Nat.mod_add_div w 2).symm
  have hs0 : s = 0 ∨ s = 1 := by unfold s; omega
  apply le_trans _ lb
  rw [hw]
  rcases hs0 with h|h <;> rw [h] <;> push_cast <;> exact le_of_eq (by ring)

theorem unconditional23 (w b : ℕ) (hb : 0 < b) (hc : b.Coprime 6) :
    ∃ U : Finset ℕ, U.card = w/2 ∧ (∀ r ∈ U, usable 23 (13^w*b) r) ∧
      (w:ℝ)*(w-1:ℝ)/4 * log 13 ≤ ∑ r ∈ U, log (r:ℝ) :=
  count_pairs (by decide) (by decide) (fun _ hj h => no_pair23 hj h) w hb hc
#print axioms root_step
#print axioms count_pairs
#print axioms unconditional23
end Family.Split
