/- ThetaVolume.lean | Lean 4.32.0 | LANA 684d7466511692c69f7c5fe4e5a206d55c694320.
   Conditional results and unconditional bounds. The unrestricted conjecture
   is not asserted here. See Open.tail for the outstanding comparison. -/
import ThetaShift

noncomputable section
namespace Iut.Local21
open NumberField Wall WallEquiv LocalTheory Origin LocalConstruct PadicLogVolume
open scoped Classical
set_option maxHeartbeats 1100000

section Dominance
variable {p l r : ℕ}

def peak (p l r : ℕ) : Prop := l < (p-1)*p^r ∧ ∀ i < r, (p-1)*p^i < l

theorem peak_exists (hp : Nat.Prime p) (ho : Odd p) (hl : Nat.Prime l) (h5 : 5 ≤ l) :
    ∃ r, peak p l r := by
  have ex : ∃ k : ℕ, l < (p-1)*p^k := by
    refine ⟨l,lt_of_lt_of_le (Nat.lt_two_pow_self) ?_⟩
    have ht := hp.two_le
    exact le_trans (Nat.pow_le_pow_left ht l) (Nat.le_mul_of_pos_left _ (by omega))
  refine ⟨Nat.find ex,Nat.find_spec ex,fun i hi => ?_⟩
  have h := le_of_not_gt (Nat.find_min ex hi)
  have hodd := hl.odd_of_ne_two (by omega)
  have hev : Even (p-1) := by
    obtain ⟨a,ha⟩ := ho
    exact ⟨a,by omega⟩
  exact lt_of_le_of_ne h (fun he => Nat.not_even_iff_odd.mpr hodd (he ▸ hev.mul_right _))

def score (p l i : ℕ) : ℤ := (p:ℤ)^i - i*(l:ℤ)

lemma next (hp : Nat.Prime p) (l i : ℕ) :
    score p l (i+1) - score p l i = (((p-1)*p^i:ℕ):ℤ) - l := by
  have ht := hp.two_le
  unfold score
  rw [Nat.cast_mul,Nat.cast_sub (by omega : 1 ≤ p)]
  push_cast
  ring

lemma min_score (hp : Nat.Prime p) (h : peak p l r) {i : ℕ} (hi : i ≠ r) :
    score p l r < score p l i := by
  rcases lt_or_gt_of_ne hi with hi|hi
  · suffices ∀ k : ℕ, i < k → k ≤ r → score p l k < score p l i from this r hi le_rfl
    intro k
    induction k with
    | zero => omega
    | succ k ih =>
      intro h1 h2
      have h3 : (((p-1)*p^k:ℕ):ℤ) < l := by exact_mod_cast h.2 k (by omega)
      have h4 := next hp l k
      rcases eq_or_lt_of_le (show i ≤ k by omega) with he|he
      · subst k; omega
      · have := ih he (by omega); omega
  · induction i with
    | zero => omega
    | succ i ih =>
      have ht := hp.one_le
      have h3 : (l:ℤ) < (((p-1)*p^i:ℕ):ℤ) := by
        exact_mod_cast h.1.trans_le (Nat.mul_le_mul_left (p-1)
          (Nat.pow_le_pow_right ht (show r ≤ i by omega)))
      have h4 := next hp l i
      rcases eq_or_lt_of_le (show r ≤ i by omega) with he|he
      · subst i; omega
      · have := ih he.ne' he; omega

def price (p l n : ℕ) : ℤ := (n:ℤ) - (n.factorization p:ℤ)*l

lemma unique (hp : Nat.Prime p) (h : peak p l r) {n : ℕ} (hn : 0 < n) (hne : n ≠ p^r) :
    score p l r + 1 ≤ price p l n := by
  have he := Nat.le_of_dvd hn (Nat.ordProj_dvd n p)
  have hi : (p:ℤ)^(n.factorization p) ≤ (n:ℤ) := by exact_mod_cast he
  unfold price
  by_cases hx : n.factorization p = r
  · rw [hx] at hi ⊢
    have hx' : (n:ℤ) ≠ (p:ℤ)^r := by exact_mod_cast hne
    unfold score
    omega
  · have hh := min_score hp h hx
    unfold score at hh ⊢
    omega
end Dominance

section Series
variable {K : Type} [Field K] [NumberField K] {v : FinitePlace K} {p : Nat.Primes}
    {l r : ℕ} {x : completionAt K v}

lemma term (hv : residueChar v = p) (hl : 0 < l)
    (hx : ‖x-1‖ = ‖(p.val : completionAt K v)‖ ^ (1/(l:ℝ))) (n : ℕ) :
    ‖logTerm x n‖ = ‖(p.val : completionAt K v)‖ ^ ((price p l (n+1):ℝ)/l) := by
  have hpk := norm_natCast_lt_one_completion hv
  have hP : (0:ℝ) < ‖(p.val : completionAt K v)‖ := norm_pos_iff.mpr (by exact_mod_cast p.2.ne_zero)
  rw [norm_logTerm,hx,norm_natCast_eq_pow p.2 hpk (Nat.succ_ne_zero n),
     ← Real.rpow_mul_natCast hP.le, ← Real.rpow_natCast, ← Real.rpow_neg hP.le,
     ← Real.rpow_add hP]
  congr 1
  unfold price
  push_cast
  field_simp
  ring

lemma dominant (hv : residueChar v = p) (hl : 0 < l) (h : peak p l r)
    (hx : ‖x-1‖ = ‖(p.val : completionAt K v)‖ ^ (1/(l:ℝ))) :
    ‖padicLog x‖ = ‖(p.val : completionAt K v)‖ ^ ((score p l r:ℝ)/l) := by
  have hpk := norm_natCast_lt_one_completion hv
  let b := ‖(p.val : completionAt K v)‖
  have hb : 0 < b := norm_pos_iff.mpr (by exact_mod_cast p.2.ne_zero)
  have hlt : ‖x-1‖ < 1 := hx.trans_lt (Real.rpow_lt_one hb.le hpk (by positivity))
  let k := p.val^r - 1
  have hk : k + 1 = p.val^r := Nat.sub_add_cancel (Nat.one_le_pow _ _ p.2.pos)
  let z := (score p l r:ℝ)/l
  have ht : ‖logTerm x k‖ = b ^ z := by
    rw [term hv hl hx, hk]
    simp [b,z,price,score,p.2.factorization_pow]
  let t := ∑' n, if n = k then 0 else logTerm x n
  have hsmall : ‖t‖ < b ^ z := by
    have hcut : b ^ (((score p l r:ℝ)+1)/l) < b ^ z :=
      Real.rpow_lt_rpow_of_exponent_gt hb hpk
        (div_lt_div_of_pos_right (by linarith) (by positivity))
    refine lt_of_le_of_lt (IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg
      (by positivity) ?_) hcut
    intro n
    split
    · rw [norm_zero]; positivity
    · rename_i hn
      rw [term hv hl hx]
      apply Real.rpow_le_rpow_of_exponent_ge hb hpk.le
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact_mod_cast unique p.2 h (Nat.succ_pos n) (by omega : n + 1 ≠ p.val^r)
  have heq : padicLog x = logTerm x k + t :=
    (summable_logTerm p.2 hpk hlt).tsum_eq_add_tsum_ite k
  refine le_antisymm ?_ ?_
  · rw [heq]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ht.le hsmall.le)
  · have h' := IsUltrametricDist.norm_add_le_max (padicLog x) (-t)
    rw [show padicLog x + -t = logTerm x k by rw [heq]; abel, ht, norm_neg] at h'
    exact (le_max_iff.mp h').resolve_right hsmall.not_ge


theorem shell_peak (hv : residueChar v = p) (ho : Odd p.val) (hl : 0 < l)
    (he : l ∣ ramIdx K v) (h : peak p l r) :
    1 + (r:ℝ) - (p.val:ℝ)^r / l ≤ logShellRadius v p := by
  obtain ⟨k,hk⟩ := he
  have hl' : (0:ℝ) < l := by exact_mod_cast hl
  let y := unif v ^ k
  have hy : y ≠ 0 := pow_ne_zero _ (unif_ne_zero v)
  have hyv : ordp K v y = 1 / (l:ℝ) := by
    have hk' : 0 < k := Nat.pos_of_ne_zero (by
      intro hh
      have := ramIdx_pos' v
      rw [hk,hh,mul_zero] at this
      omega)
    rw [show y = unif v ^ k from rfl, ordp_pow', ordp_unif, hk, Nat.cast_mul]
    field_simp
  let x := 1+y
  have hx : ‖x-1‖ = ‖(p.val : completionAt K v)‖ ^ (1/(l:ℝ)) := by
    rw [show x-1 = y from add_sub_cancel_left 1 y,norm_eq_rpow_ordp v hy,hv,hyv]
  have hp := norm_natCast_lt_one_completion hv
  have hp0 : 0 < ‖(p.val : completionAt K v)‖ := norm_pos_iff.mpr (by exact_mod_cast p.2.ne_zero)
  have hlt : ‖x-1‖ < 1 := hx.trans_lt (Real.rpow_lt_one hp0.le hp (by positivity))
  have hu := dominant hv hl h hx
  have hne : padicLog x ≠ 0 := norm_pos_iff.mp (by rw [hu]; exact Real.rpow_pos_of_pos hp0 _)
  have hor := norm_eq_rpow_ordp v hne
  rw [hv,hu] at hor
  have hr : (score p l r : ℝ)/l = ordp K v (padicLog x) :=
    (Real.strictAnti_rpow_of_base_lt_one hp0 hp).injective hor
  let P : completionAt K v := p.val
  have hP : P ≠ 0 := by unfold P; exact_mod_cast p.2.ne_zero
  have hPv : ordp K v P = 1 := by unfold P; rw [← hv, ordp_residueChar]
  have h2 : ordp K v 2 = 0 := by
    unfold ordp
    rw [norm_two_eq_one p.2 hp ho, Real.log_one, neg_zero, zero_div]
  have h2P : 2 * P ≠ 0 := mul_ne_zero two_ne_zero hP
  have hm : (2 * P)⁻¹ * padicLog x ∈ Iut.logShell (completionAt K v) p := ⟨x,hlt,rfl⟩
  have hlow := radius_ge_mem hv hm (mul_ne_zero (inv_ne_zero h2P) hne)
  rw [LocalConstruct.ordp_mul _ _ _ (inv_ne_zero h2P) hne, ordp_inv,
    LocalConstruct.ordp_mul _ _ _ two_ne_zero hP,h2,hPv,← hr,score] at hlow
  push_cast at hlow
  refine le_trans (le_of_eq ?_) hlow
  field_simp
  ring
end Series


lemma half_peak {p l r : ℕ} (hp : 3 ≤ p) (hl : 5 ≤ l) (h : peak p l r) :
    ((r:ℝ)+1)/2 ≤ 1 + (r:ℝ) - (p:ℝ)^r/l := by
  have hp' : (3:ℝ) ≤ p := by exact_mod_cast hp
  have hl' : (5:ℝ) ≤ l := by exact_mod_cast hl
  have hl0 : (0:ℝ) < l := by linarith
  match r with
  | 0 =>
    rw [Nat.cast_zero,pow_zero]
    linarith only [one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 5) hl']
  | 1 =>
    have hh := h.2 0 (by decide)
    simp only [pow_zero,mul_one] at hh
    have ht : (p:ℝ) ≤ l := by exact_mod_cast (by omega : p ≤ l)
    rw [Nat.cast_one,pow_one]
    linarith only [(div_le_one hl0).mpr ht]
  | k+2 =>
    have him : ((p:ℝ)-1)*(p:ℝ)^(k+1) < l := by
      have hx := h.2 (k+1) (by omega)
      have hh : (((p-1 : ℕ) : ℝ)) * (p:ℝ)^(k+1) < l := by exact_mod_cast hx
      rwa [Nat.cast_sub (by omega : 1 ≤ p),Nat.cast_one] at hh
    have ht : (p:ℝ)^(k+2)/l ≤ 3/2 := by
      rw [div_le_div_iff₀ hl0 (by norm_num),pow_succ _ (k+1)]
      linarith only [him,mul_le_mul_of_nonneg_right hp' (by positivity : (0:ℝ) ≤ (p:ℝ)^(k+1))]
    push_cast
    linarith only [ht,Nat.cast_nonneg (α := ℝ) k]

theorem credit {K : Type} [Field K] [NumberField K] {v : FinitePlace K} {p : Nat.Primes}
    {l : ℕ} (hv : residueChar v = p) (ho : Odd p.val) (hl : Nat.Prime l) (h5 : 5 ≤ l)
    (he : l ∣ ramIdx K v) :
    1 - 1/(l:ℝ) ≤ logShellRadius v p ∧
    Real.log l / 2 < logShellRadius v p * Real.log p := by
  obtain ⟨r,hr⟩ := peak_exists p.2 ho hl h5
  have hp3 : 3 ≤ p.val := by
    have := p.2.two_le
    obtain ⟨a,ha⟩ := ho
    omega
  have hh := shell_peak hv ho hl.pos he hr
  have hl0 : (0:ℝ) < l := by exact_mod_cast hl.pos
  constructor
  · refine le_trans ?_ hh
    have hm : score p l r ≤ score p l 0 := by
      by_cases h : 0 = r
      · rw [h]
      · exact (min_score p.2 hr h).le
    have hm' : (p.val:ℝ)^r - r*(l:ℝ) ≤ 1 := by
      simp only [score,pow_zero,Nat.cast_zero,zero_mul,sub_zero] at hm
      exact_mod_cast hm
    field_simp
    linarith only [hm']
  · have hp : (0:ℝ) < Real.log p := Real.log_pos (by exact_mod_cast p.2.one_lt)
    have hn : l < p.val^(r+1) := hr.1.trans_le (by
      rw [pow_succ,mul_comm]
      exact Nat.mul_le_mul_left _ (Nat.sub_le _ _))
    have hx := Real.log_lt_log hl0 (show (l:ℝ) < (p.val:ℝ)^(r+1) by exact_mod_cast hn)
    rw [Real.log_pow,Nat.cast_add,Nat.cast_one] at hx
    linarith only [hx,mul_le_mul_of_nonneg_right ((half_peak hp3 h5 hr).trans hh) hp.le]

end Iut.Local21
end
#print axioms Iut.Local21.shell_peak
#print axioms Iut.Local21.credit

/-! The rational six-torsion and the third prime. -/
noncomputable section
namespace Iut.Three21
open NumberField WeierstrassCurve WeierstrassCurve.Affine IntegralTorsion
open scoped Classical Valued
set_option maxHeartbeats 2000000

section Flex
variable {F : Type} [Field F] [NumberField F] (E : WeierstrassCurve F)

/-- Every nonzero 3-torsion point has x-coordinate on the third division polynomial.
The completion-of-square argument follows Iut/Tower/IntegralTorsion.lean (LANA Project
2026, Apache-2.0). -/
private lemma flex {x y : F} (h : E.toAffine.Nonsingular x y)
    (hp : (3 : ℕ) • Point.some x y h = 0) :
    3*x^4 + E.b₂*x^3 + 3*E.b₄*x^2 + 3*E.b₆*x + E.b₈ = 0 := by
  let C := completeSquare E
  have h0 : (3 : ℕ) • Anabelian.vcEquiv C E (Point.some x y h) = 0 := by
    rw [← map_nsmul, hp, map_zero]
  rw [Anabelian.vcEquiv_apply, Anabelian.vcPoint_some,
    Torsion.smul_eq_zero_iff_eds (completeSquare_a₁ E) (completeSquare_a₃ E),
    Nat.cast_ofNat, Torsion.eds_three, completeSquare_Ψ₃, vcX_completeSquare] at h0
  simpa [Ψ₃] using h0

/-- Four distinct roots of the division polynomial have equianharmonic cross ratio. -/
private lemma cross {a b c d : F} (hba : b ≠ a) (hca : c ≠ a) (hda : d ≠ a)
    (hcb : c ≠ b) (hdb : d ≠ b) (hdc : d ≠ c)
    (ha : 3*a^4 + E.b₂*a^3 + 3*E.b₄*a^2 + 3*E.b₆*a + E.b₈ = 0)
    (hb : 3*b^4 + E.b₂*b^3 + 3*E.b₄*b^2 + 3*E.b₆*b + E.b₈ = 0)
    (hc : 3*c^4 + E.b₂*c^3 + 3*E.b₄*c^2 + 3*E.b₆*c + E.b₈ = 0)
    (hd : 3*d^4 + E.b₂*d^3 + 3*E.b₄*d^2 + 3*E.b₆*d + E.b₈ = 0) :
    ∃ t : F, t^2 + t + 1 = 0 := by
  let B := E.b₂ + 12*a
  let C := 3*E.b₄ + 3*E.b₂*a + 18*a^2
  let D := 3*E.b₆ + 6*E.b₄*a + 3*E.b₂*a^2 + 12*a^3
  have hi : C^2 - 3*B*D = 0 := by
    unfold B C D
    linear_combination 9 * E.b_relation - 36 * ha
  let f (x : F) := 3*x^3 + B*x^2 + C*x + D
  have hf (x : F) (h : x ≠ a) (hx : 3*x^4 + E.b₂*x^3 + 3*E.b₄*x^2 + 3*E.b₆*x + E.b₈ = 0) :
      f (x-a) = 0 := by
    apply (mul_eq_zero.mp (show (x-a)*f (x-a) = 0 from ?_)).resolve_left (sub_ne_zero.mpr h)
    unfold f B C D
    linear_combination hx - ha
  let u := b-a
  let v := c-a
  let w := d-a
  have hu : f u = 0 := hf b hba hb
  have hv : f v = 0 := hf c hca hc
  have hw : f w = 0 := hf d hda hd
  have g (t : F) (ht : t ≠ u) (he : f t = 0) :
      3*(t^2 + t*u + u^2) + B*(t+u) + C = 0 := by
    apply (mul_eq_zero.mp (show (t-u)*(3*(t^2+t*u+u^2)+B*(t+u)+C) = 0 from ?_)).resolve_left
      (sub_ne_zero.mpr ht)
    unfold f at he hu
    linear_combination he - hu
  have gv := g v (by unfold v u; exact sub_left_injective.ne hcb) hv
  have gw := g w (by unfold w u; exact sub_left_injective.ne hdb) hw
  have hwv : w ≠ v := by unfold w v; exact sub_left_injective.ne hdc
  have hB : B = -3*(u+v+w) := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr hwv)
    linear_combination gw - gv
  have hC : C = 3*(u*v+u*w+v*w) := by
    linear_combination gv - (v+u)*hB
  have hD : D = -3*u*v*w := by
    unfold f at hu
    linear_combination hu - u^2*hB - u*hC
  rw [hB,hC,hD] at hi
  have hvw : v-w ≠ 0 := sub_ne_zero.mpr hwv.symm
  have hu0 : u ≠ 0 := sub_ne_zero.mpr hba
  refine ⟨w*(u-v)/(u*(v-w)), ?_⟩
  field_simp
  linear_combination hi / 9

/-- A fourth distinct x-coordinate exists after excluding any three points and their
negatives. -/
private lemma fourth (h9 : 3*3 ≤ Nat.card ↥(AddSubgroup.torsionBy E.toAffine.Point (3 : ℤ)))
    (P Q R : ↥(AddSubgroup.torsionBy E.toAffine.Point (3 : ℤ))) :
    ∃ (S : ↥(AddSubgroup.torsionBy E.toAffine.Point (3 : ℤ))) (x : F),
      3*x^4 + E.b₂*x^3 + 3*E.b₄*x^2 + 3*E.b₆*x + E.b₈ = 0 ∧
      S.val.xRep = ![x,1] ∧ S.val.xRep ≠ P.val.xRep ∧ S.val.xRep ≠ Q.val.xRep ∧
        S.val.xRep ≠ R.val.xRep := by
  let T := ↥(AddSubgroup.torsionBy E.toAffine.Point (3 : ℤ))
  letI : Finite T := Nat.finite_of_card_ne_zero (by exact (lt_of_lt_of_le (by decide) h9).ne')
  letI : Fintype T := Fintype.ofFinite _
  have hn : 9 ≤ (Finset.univ : Finset T).card := by
    rw [Finset.card_univ, ← Nat.card_eq_fintype_card]
    exact h9
  have h7 : ({0, P, -P, Q, -Q, R, -R} : Finset T).card ≤ 7 := by
    apply (Finset.card_insert_le _ _).trans
    apply Nat.succ_le_succ
    apply (Finset.card_insert_le _ _).trans
    apply Nat.succ_le_succ
    apply (Finset.card_insert_le _ _).trans
    apply Nat.succ_le_succ
    apply (Finset.card_insert_le _ _).trans
    exact Nat.succ_le_succ Finset.card_le_three
  obtain ⟨S, _, hS⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (lt_of_le_of_lt h7 (lt_of_lt_of_le (by decide : 7 < 9) hn))
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hS
  have diff (U : T) (h₁ : S ≠ U) (h₂ : S ≠ -U) : S.val.xRep ≠ U.val.xRep := by
    intro h
    rcases Point.eq_or_eq_neg_of_xRep_eq_xRep h with e | e
    · exact h₁ (Subtype.ext e)
    · exact h₂ (Subtype.ext e)
  have hv : (3 : ℕ) • S.val = 0 := by
    have h := (mem_torsionBy_iff' _ _).mp S.property
    exact h
  have hn0 : S.val ≠ 0 := fun h => hS.1 (Subtype.ext h)
  have hx : ∃ x : F, 3*x^4 + E.b₂*x^3 + 3*E.b₄*x^2 + 3*E.b₆*x + E.b₈ = 0 ∧
      S.val.xRep = ![x,1] := by
    cases hs : S.val with
    | zero => exact False.elim (hn0 hs)
    | some x y h => exact ⟨x, flex E h (hs ▸ hv), rfl⟩
  obtain ⟨x, hx, he⟩ := hx
  exact ⟨S, x, hx, he, diff P hS.2.1 hS.2.2.1, diff Q hS.2.2.2.1 hS.2.2.2.2.1,
    diff R hS.2.2.2.2.2.1 hS.2.2.2.2.2.2⟩

theorem cube_root (h9 : 3*3 ≤ Nat.card ↥(AddSubgroup.torsionBy E.toAffine.Point (3 : ℤ))) :
    ∃ t : F, t^2 + t + 1 = 0 := by
  obtain ⟨P,a,ha,eP,_⟩ := fourth E h9 0 0 0
  obtain ⟨Q,b,hb,eQ,hba,_⟩ := fourth E h9 P P P
  obtain ⟨R,c,hc,eR,hca,hcb,_⟩ := fourth E h9 P Q Q
  obtain ⟨S,d,hd,eS,hda,hdb,hdc⟩ := fourth E h9 P Q R
  simp only [eP,eQ,eR,eS] at hba hca hcb hda hdb hdc
  exact cross E (a := a) (b := b) (c := c) (d := d) (fun h => hba (h ▸ rfl)) (fun h => hca (h ▸ rfl))
    (fun h => hda (h ▸ rfl)) (fun h => hcb (h ▸ rfl)) (fun h => hdb (h ▸ rfl))
    (fun h => hdc (h ▸ rfl)) ha hb hc hd
end Flex

variable (D : InitialThetaData.{0})

theorem unity : ∃ t : D.F, t^2 + t + 1 = 0 := by
  exact cube_root D.E (nine_le_card_torsionBy_three17 D.E D.global.six_torsion_rational)

theorem sqrt_three : ∃ t : D.Kt, t^2 = 3 := by
  obtain ⟨t,ht⟩ := unity D
  obtain ⟨i,hi⟩ := D.global.sqrt_neg_one
  have h : (i*(2*t+1))^2 = 3 := by
    rw [mul_pow, sq i, ← hi]
    linear_combination -4*ht
  exact ⟨algebraMap D.F D.Kt (i * (2*t+1)), by rw [← map_pow, h, map_ofNat]⟩

open LocalConstruct PadicLogVolume LogLink

abbrev threePrime : Nat.Primes := ⟨3,Nat.prime_three⟩

/-- A square root of three realizes the critical valuation. Cubing sends the
principal unit into the domain on which the logarithm preserves the norm. -/
theorem radius_three (v : FinitePlace D.Kt) (hv : residueChar v = threePrime) :
    1 / 2 ≤ logShellRadius v threePrime := by
  obtain ⟨t,ht⟩ := sqrt_three D
  let x := algebraMap D.Kt (completionAt D.Kt v) t
  have hx : x^2 = 3 := by unfold x; rw [← map_pow, ht, map_ofNat]
  have h3 : (3 : completionAt D.Kt v) ≠ 0 := by norm_num
  have hp := norm_natCast_lt_one_completion hv
  have hp' : ‖(3 : completionAt D.Kt v)‖ < 1 := by simpa [threePrime] using hp
  have hx0 : x ≠ 0 := fun h => h3 (by rw [← hx, h]; norm_num)
  have hxl : ‖x‖ < 1 := by
    rw [← hx, norm_pow] at hp'
    nlinarith
  have hu : ‖1 + x - 1‖ < 1 := by simpa using hxl
  have h2 : ‖(2 : completionAt D.Kt v)‖ = 1 :=
    norm_two_eq_one threePrime.2 hp (by decide)
  have h2x : ‖2 + x‖ = 1 := by
    rw [IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by rw [h2]; exact hxl.ne'),
      h2, max_eq_left hxl.le]
  let y := 3 * x * (2+x)
  have hy : (1+x)^3 = 1 + y := by
    unfold y
    linear_combination x * hx
  have hyn : ‖y‖ = ‖(3 : completionAt D.Kt v)‖ * ‖x‖ := by
    unfold y
    rw [norm_mul, norm_mul, h2x, mul_one]
  have hys : ‖y‖ ≤ ‖2 * ((threePrime : ℕ) : completionAt D.Kt v)‖ := by
    rw [hyn,norm_mul,h2,one_mul]
    simpa [threePrime] using mul_le_of_le_one_right (norm_nonneg (3 : completionAt D.Kt v)) hxl.le
  have he := norm_padicLog_one_add threePrime.2 hp hys
  rw [← hy, padicLog_pow threePrime.2 hp hu, norm_mul, Nat.cast_ofNat, hyn] at he
  have hlog : ‖padicLog (1+x)‖ = ‖x‖ := mul_left_cancel₀ (norm_ne_zero_iff.mpr h3) he
  have hn : padicLog (1+x) ≠ 0 := norm_ne_zero_iff.mp (hlog ▸ norm_ne_zero_iff.mpr hx0)
  have hm : (2*((threePrime : ℕ) : completionAt D.Kt v))⁻¹ * padicLog (1+x) ∈
      Iut.logShell (completionAt D.Kt v) threePrime := ⟨1+x, hu, rfl⟩
  have h3v : ordp D.Kt v 3 = 1 := by
    have h := ordp_residueChar v
    rw [hv] at h
    simpa [threePrime] using h
  have h2v : ordp D.Kt v 2 = 0 := by
    unfold ordp
    rw [h2, Real.log_one, neg_zero, zero_div]
  have hxv : ordp D.Kt v x = 1 / 2 := by
    have h := ordp_pow' v x 2
    rw [hx, h3v, Nat.cast_ofNat] at h
    linarith only [h]
  have hlv : ordp D.Kt v (padicLog (1+x)) = ordp D.Kt v x := by
    unfold ordp
    rw [hlog]
  have h23 := mul_ne_zero (two_ne_zero' (completionAt D.Kt v)) h3
  have hm' : (2*3 : completionAt D.Kt v)⁻¹ * padicLog (1+x) ∈
      Iut.logShell (completionAt D.Kt v) threePrime := by simpa [threePrime] using hm
  have h := Origin.radius_ge_mem hv hm' (mul_ne_zero (inv_ne_zero h23) hn)
  rw [LocalConstruct.ordp_mul _ _ _ (inv_ne_zero h23) hn, ordp_inv,
    LocalConstruct.ordp_mul _ _ _ two_ne_zero h3, h2v,h3v,hlv,hxv] at h
  linarith only [h]

/-- A primitive cube root and a square root of -1 supply a dyadic unit whose
logarithm has valuation zero. This improves the shell radius from 1/2 to 2. -/
theorem radius_two (v : FinitePlace D.Kt) (hv : residueChar v = BlindA.twoPrime) :
    2 ≤ logShellRadius v BlindA.twoPrime := by
  obtain ⟨t,ht⟩ := unity D
  obtain ⟨r,hr⟩ := D.global.sqrt_neg_one
  let f := (algebraMap D.Kt (completionAt D.Kt v)).comp (algebraMap D.F D.Kt)
  let i := f r
  let z := f t
  have hi : i^2 = -1 := by
    unfold i
    rw [sq, ← map_mul, ← hr, map_neg, map_one]
  have hz : z^2 + z + 1 = 0 := by
    unfold z
    rw [← map_pow, ← map_add, ← map_one f, ← map_add, ht, map_zero]
  have hz3 : z^3 = 1 := by linear_combination (z-1)*hz
  have hin : ‖i‖ = 1 := by
    have h : ‖i‖^2 = 1 := by rw [← norm_pow,hi,norm_neg,norm_one]
    exact (pow_left_inj₀ (norm_nonneg i) zero_le_one (by decide : 2 ≠ 0)).mp
      (h.trans (one_pow 2).symm)
  have hzn : ‖z‖ = 1 := by
    have h : ‖z‖^3 = 1 := by rw [← norm_pow,hz3,norm_one]
    exact (pow_left_inj₀ (norm_nonneg z) zero_le_one (by decide : 3 ≠ 0)).mp
      (h.trans (one_pow 3).symm)
  have hp := norm_natCast_lt_one_completion hv
  have hp' : ‖(2 : completionAt D.Kt v)‖ < 1 := by simpa [BlindA.twoPrime] using hp
  have hi₁ : ‖1+i‖ < 1 := by
    have h : ‖1+i‖^2 < 1 := by
      rw [← norm_pow,show (1+i)^2 = 2*i by linear_combination hi,
        norm_mul,hin,mul_one]
      exact hp'
    nlinarith
  have hi₂ : ‖1-i‖ < 1 := by
    rw [show 1-i = -(i*(1+i)) by linear_combination hi, norm_neg, norm_mul, hin, one_mul]
    exact hi₁
  let x := (1+i)*z
  have hxl : ‖x‖ < 1 := by unfold x; rw [norm_mul,hzn,mul_one]; exact hi₁
  have hu : ‖1+x-1‖ < 1 := by simpa using hxl
  let y := x + i*z^2
  have he : (1+x)^2 = 1 + 2*y := by
    unfold y x
    linear_combination z^2*hi
  have h2 : y + 1 = z + (1-i) := by
    unfold y x
    linear_combination i*hz
  have hy : ‖y‖ = 1 := by
    have hl : ‖i*z^2‖ = 1 := by rw [norm_mul,norm_pow,hin,hzn,one_pow,mul_one]
    unfold y
    rw [IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by rw [hl]; exact hxl.ne),
      hl, max_eq_right hxl.le]
  have hy' : ‖y+1‖ = 1 := by
    rw [h2, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by rw [hzn]; exact hi₂.ne'),
      hzn, max_eq_left hi₂.le]
  let a := 4 * (y*(y+1))
  have ha : (1+x)^4 = 1 + a := by
    rw [show 4 = 2*2 by rfl, pow_mul, he]
    unfold a
    ring
  have han : ‖a‖ = ‖(4 : completionAt D.Kt v)‖ := by
    unfold a
    rw [norm_mul,norm_mul,hy,hy',mul_one,mul_one]
  have h4 : (4 : completionAt D.Kt v) ≠ 0 := by norm_num
  have has : ‖a‖ ≤ ‖2 * ((BlindA.twoPrime : ℕ) : completionAt D.Kt v)‖ := by
    rw [han]
    norm_num [BlindA.twoPrime]
  have hl := norm_padicLog_one_add BlindA.twoPrime.2 hp has
  rw [← ha, padicLog_pow BlindA.twoPrime.2 hp hu, norm_mul, Nat.cast_ofNat, han] at hl
  have hlog : ‖padicLog (1+x)‖ = 1 :=
    mul_left_cancel₀ (norm_ne_zero_iff.mpr h4) (hl.trans (mul_one _).symm)
  have hn : padicLog (1+x) ≠ 0 := norm_ne_zero_iff.mp (by rw [hlog]; norm_num)
  have hm : (2*((BlindA.twoPrime : ℕ) : completionAt D.Kt v))⁻¹ * padicLog (1+x) ∈
      Iut.logShell (completionAt D.Kt v) BlindA.twoPrime := ⟨1+x, hu, rfl⟩
  have h2v : ordp D.Kt v 2 = 1 := by
    have h := ordp_residueChar v
    rw [hv] at h
    simpa [BlindA.twoPrime] using h
  have hlv : ordp D.Kt v (padicLog (1+x)) = 0 := by
    unfold ordp
    rw [hlog, Real.log_one, neg_zero, zero_div]
  have h22 : (2*2 : completionAt D.Kt v) ≠ 0 := mul_ne_zero two_ne_zero two_ne_zero
  have hm' : (2*2 : completionAt D.Kt v)⁻¹ * padicLog (1+x) ∈
      Iut.logShell (completionAt D.Kt v) BlindA.twoPrime := by simpa [BlindA.twoPrime] using hm
  have h := Origin.radius_ge_mem hv hm' (mul_ne_zero (inv_ne_zero h22) hn)
  rw [LocalConstruct.ordp_mul _ _ _ (inv_ne_zero h22) hn, ordp_inv,
    LocalConstruct.ordp_mul _ _ _ two_ne_zero two_ne_zero, h2v,hlv] at h
  linarith only [h]

open LocalTheory Wall WallEquiv BlindB

private lemma mean_lower (p : Nat.Primes) (r : ℝ)
    (h : ∀ v : FinitePlace D.Kt, residueChar v = p → r ≤ logShellRadius v p) :
    r * Real.log p ≤ primeMean D p := by
  calc
    _ = ∑ w : EE.loc D p, weight D.Fmod (.finite p) w * (r * Real.log p) := by
      rw [← Finset.sum_mul, weight_sum_one, one_mul]
    _ ≤ _ := Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (h _ (residueChar_sectPlace D.placeSect w))
        (Real.log_natCast_nonneg _)) (weight_pos _ _ _).le

theorem mean_three : Real.log 3 / 2 ≤ primeMean D threePrime := by
  have h := mean_lower D threePrime (1/2) (radius_three D)
  norm_num [threePrime] at h ⊢
  linarith only [h]

theorem mean_two : 2 * Real.log 2 ≤ primeMean D BlindA.twoPrime := by
  simpa [BlindA.twoPrime] using mean_lower D BlindA.twoPrime 2 (radius_two D)

end Iut.Three21

#print axioms Iut.Three21.unity
#print axioms Iut.Three21.mean_three
#print axioms Iut.Three21.mean_two
end

/-! Exact archimedean hull volume for packets with complex factors. -/
noncomputable section
namespace Iut.Arch21

open NumberField Wall WallEquiv LocalTheory BlindB
open scoped Classical Pointwise ComplexConjugate
set_option maxHeartbeats 1800000

section Local
open LocalConstruct Module

variable {K : Type} [Field K] [NumberField K] {ι : Type} [Fintype ι] (c : ι → Place K)

private lemma cancel_pair {z w : ℂ} (hz : ‖z‖ = 1) (hw : ‖w‖ = 1)
    (ha : ‖z + w‖ ^ 2 = 2) : z ^ 2 + w ^ 2 = 0 := by
  have hz' : z * conj z = 1 := by rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hz]; norm_num
  have hw' : w * conj w = 1 := by rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hw]; norm_num
  have ha' : (z + w) * (conj z + conj w) = 2 := by
    rw [← map_add, Complex.mul_conj, Complex.normSq_eq_norm_sq, ha]
    norm_num
  linear_combination z*w*ha' - (z*w + w^2)*hz' - (z*w + z^2)*hw'

private lemma factor_cancel {v : Place K} (hv : (archPlace K v).IsComplex)
    (u : ArchFactor K v →ₐ[ℝ] ℂ) (hu : ∀ a, ‖u a‖ = archAbs v a) :
    ∑ i, (u (archFactorBasis v i)) ^ 2 = 0 := by
  let e := finCongr (finrank_archFactorSub_of_isComplex hv).symm
  rw [← Equiv.sum_comp e (fun i => (u (archFactorBasis v i))^2), Fin.sum_univ_two]
  apply cancel_pair
  · rw [hu, archAbs_basis]
  · rw [hu, archAbs_basis]
  · have h := archInner_eq_polarization v (archFactorBasis v (e 0)) (archFactorBasis v (e 1))
    rw [archInner_basis, if_neg (e.injective.ne (by decide : (0 : Fin 2) ≠ 1)),
      archAbs_basis, archAbs_basis] at h
    rw [← map_add, hu, pow_two]
    linarith

variable [Nonempty ι] (hc : ∀ j, (archPlace K (c j)).IsComplex)
    (m : MaximalSpectrum (LocalConstruct.Tensor K .infinite c))

include hc in
private lemma tensor_cancel :
    ∑ p, (archChar c m (archTensorBasis c p)) ^ 2 = 0 := by
  let u (j : ι) := (archChar c m).comp
    (PiTensorProduct.singleAlgHom (R := ℝ) (A := fun j => ArchFactor K (c j)) j)
  let f := fun j i => (u j (archFactorBasis (c j) i)) ^ 2
  calc
    _ = ∑ x : (∀ j, Fin (finrank ℝ (archFactorSub (c j)))), ∏ j, f j (x j) := by
      apply Fintype.sum_equiv (Equiv.refl _)
      intro p
      rw [archTensorBasis, Basis.piTensorProduct_apply, tprod_eq_prod_singleAlgHom,
        map_prod, Finset.prod_pow]
      rfl
    _ = ∏ j, ∑ i, f j i := by
      rw [Subsingleton.elim (instFintypeArchTensorIdx c) Pi.instFintype]
      exact (Fintype.prod_sum f).symm
    _ = 0 := by
      obtain ⟨j⟩ := ‹Nonempty ι›
      exact Finset.prod_eq_zero (Finset.mem_univ j)
        (factor_cancel (hc j) (u j) (norm_archChar_singleAlgHom m j))

include hc in
private lemma row_norm (a : ℂ) :
    ∑ p, ((a * archChar c m (archTensorBasis c p)).re) ^ 2 =
    ‖a‖ ^ 2 * (2 ^ Fintype.card ι / 2 : ℝ) := by
  let z := fun p => archChar c m (archTensorBasis c p)
  have hd : Fintype.card (ArchTensorIdx c) = 2 ^ Fintype.card ι := by
    rw [Fintype.card_eq_nat_card, Nat.card_pi, ← Finset.card_univ, ← Finset.prod_const]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [Nat.card_eq_fintype_card, Fintype.card_fin, finrank_archFactorSub_of_isComplex (hc j)]
  have key (p : ArchTensorIdx c) :
      (a * z p).re ^ 2 = ((a ^ 2 * z p ^ 2).re + ‖a‖ ^ 2) / 2 := by
    have h : ‖a * z p‖ ^ 2 = ‖a‖ ^ 2 := by
      rw [norm_mul, show ‖z p‖ = 1 from norm_archChar_basis c m p, mul_one]
    rw [← h, ← mul_pow, Complex.sq_norm, Complex.normSq_apply, pow_two (a * z p),
      Complex.mul_re (a * z p) (a * z p)]
    ring
  change ∑ p, (a * z p).re ^ 2 = _
  simp_rw [key]
  rw [← Finset.sum_div, Finset.sum_add_distrib, ← Complex.re_sum, ← Finset.mul_sum,
    show ∑ p, z p ^ 2 = 0 from tensor_cancel c hc m, mul_zero, Complex.zero_re,
    Finset.sum_const, Finset.card_univ, hd, nsmul_eq_mul]
  push_cast
  ring

omit [Nonempty ι] in
private lemma expansion (x : LocalConstruct.Tensor K .infinite c) (a : ℂ) :
    ∑ p, (archTensorBasis c).repr x p * (a * archChar c m (archTensorBasis c p)).re =
    (a * archChar c m x).re := by
  conv_rhs => rw [← (archTensorBasis c).sum_repr x]
  rw [map_sum, Finset.mul_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [map_smul, mul_smul_comm, Complex.smul_re, smul_eq_mul]

/-- Radius of the smallest polydisc containing the tensor product log-shell. -/
def radius (n : ℕ) : ℝ := Real.pi ^ n * Real.sqrt (2 ^ n / 2)

theorem radius_pos (n : ℕ) : 0 < radius n := by unfold radius; positivity

include hc in
theorem upper {x : LocalConstruct.Tensor K .infinite c} (hx : x ∈ archLogShell c) :
    ‖archChar c m x‖ ≤ radius (Fintype.card ι) := by
  by_cases h : ‖archChar c m x‖ = 0
  · rw [h]
    exact (radius_pos _).le
  have hp := sq_pos_of_ne_zero h
  let a := conj (archChar c m x)
  have he : (a * archChar c m x).re = ‖archChar c m x‖ ^ 2 := by
    rw [mul_comm, show a = conj (archChar c m x) from rfl, Complex.mul_conj,
      Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun p => (archTensorBasis c).repr x p)
    (fun p => (a * archChar c m (archTensorBasis c p)).re)
  rw [expansion c m x a, he, ← archTensorInner_self, row_norm c hc m a,
    show ‖a‖ = ‖archChar c m x‖ from Complex.norm_conj _] at hcs
  rw [← pow_le_pow_iff_left₀ (norm_nonneg _) (radius_pos _).le two_ne_zero,
    radius, mul_pow, Real.sq_sqrt (by positivity)]
  apply le_of_mul_le_mul_left _ hp
  rw [← pow_two]
  refine hcs.trans ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    ((mem_archLogShell c).mp hx) (by positivity)) hp.le

include hc in
theorem attain :
    ∃ x ∈ archLogShell c, radius (Fintype.card ι) ≤ ‖archChar c m x‖ := by
  let d : ℝ := 2 ^ Fintype.card ι / 2
  let b := archTensorBasis c
  let f := fun p => (archChar c m (b p)).re
  let y := b.equivFun.symm f
  have hy (p : ArchTensorIdx c) : (archTensorBasis c).repr y p = f p :=
    congrFun (b.equivFun.apply_symm_apply f) p
  have hrow : ∑ p, f p ^ 2 = d := by
    simpa only [one_mul, norm_one, one_pow] using row_norm c hc m 1
  have hinner : archTensorInner c y y = d := by
    rw [archTensorInner_self]
    simp_rw [hy]
    exact hrow
  have hre : (archChar c m y).re = d := by
    have h := expansion c m y 1
    simp only [one_mul, hy] at h
    rw [← h]
    simpa only [pow_two] using hrow
  have hd : 0 < d := by unfold d; positivity
  have hs := Real.sq_sqrt hd.le
  let r := Real.pi ^ Fintype.card ι / Real.sqrt d
  refine ⟨r • y, ?_, ?_⟩
  · rw [mem_archLogShell]
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, hinner]
    rw [← mul_assoc, ← pow_two, show r = _ from rfl, div_pow, hs, div_mul_cancel₀ _ hd.ne']
  · apply le_trans _ (Complex.re_le_norm _)
    rw [map_smul, Complex.smul_re, smul_eq_mul, hre]
    change Real.pi ^ Fintype.card ι * Real.sqrt d ≤ Real.pi ^ Fintype.card ι / Real.sqrt d * d
    apply le_of_eq
    field_simp
    rw [hs]

include hc in
theorem hull_eq :
    leastHull .infinite c (archLogShell c) =
    algebraMap ℝ (LocalConstruct.Tensor K .infinite c) (radius (Fintype.card ι)) •
      archIntegral c := by
  have hr := radius_pos (Fintype.card ι)
  have hu : IsUnit (algebraMap ℝ (LocalConstruct.Tensor K .infinite c) (radius (Fintype.card ι))) :=
    (isUnit_iff_ne_zero.mpr hr.ne').map _
  refine leastHull_eq hu ?_ ?_
  · intro x hx
    exact (mem_algebraMap_smul_archIntegral hr).mpr fun m => upper c hc m hx
  · intro b hb hsub x hx
    refine (mem_smul_archIntegral_iff hb).mpr fun m => ?_
    obtain ⟨y, hy, hy'⟩ := attain c hc m
    exact ((mem_algebraMap_smul_archIntegral hr).mp hx m).trans
      (hy'.trans ((mem_smul_archIntegral_iff hb).mp (hsub hy) m))

include hc in
theorem volume_eq :
    LocalConstruct.componentVol .infinite c (leastHull .infinite c (archLogShell c)) =
    Fintype.card ι * Real.log Real.pi + ((Fintype.card ι : ℝ) - 1) / 2 * Real.log 2 := by
  rw [hull_eq c hc]
  refine (LocalConstruct.componentVol_arch_scale (c := c) _ (radius_pos (Fintype.card ι))).trans ?_
  rw [radius,
    Real.log_mul (by positivity) (by positivity), Real.log_sqrt (by positivity),
    Real.log_div (by positivity) (by positivity), Real.log_pow, Real.log_pow]
  ring

end Local

variable (D : InitialThetaData.{0})

theorem packet_eq (i : Fin (nC D)) :
    hullPacket D i .infinite =
    ((i.val : ℝ) + 2) * Real.log Real.pi + ((i.val : ℝ) + 1) / 2 * Real.log 2 := by
  letI : Nonempty (InitialThetaData.Lab (nC D) i) := ⟨InitialThetaData.distinguished _ i⟩
  let r := (Fintype.card (InitialThetaData.Lab (nC D) i) : ℝ)
  calc
    _ = ∑ c : InitialThetaData.Lab (nC D) i → LocalTheory.Fiber D.Fmod .infinite,
        tupleWeight .infinite c * (r * Real.log Real.pi + (r - 1) / 2 * Real.log 2) := by
      rw [hullPacket]
      refine Finset.sum_congr rfl fun c _ => congrArg (tupleWeight .infinite c * ·) ?_
      refine volume_eq (tuple D.placeSect .infinite c) fun j => ?_
      rw [tuple_infinite]
      exact D.isComplex_Kt _
    _ = _ := by
      unfold r
      rw [← Finset.sum_mul, sum_tupleWeight D.placeSect (nC D) i .infinite,
        one_mul, card_labelType]
      push_cast
      ring

theorem archMean_eq :
    archMean D =
    meanLabels D * Real.log Real.pi + (meanLabels D - 1) / 2 * Real.log 2 := by
  have h := sum_affine_quadratic (nC D) (Real.log Real.pi + Real.log 2 / 2) 0 (- Real.log 2 / 2)
  simp only [zero_mul, add_zero] at h
  have hn : (nC D : ℝ) ≠ 0 := by exact_mod_cast (nC_pos D).ne'
  rw [archMean]
  have hi (i : Fin (nC D)) :
      hullPacket D i .infinite = (Real.log Real.pi + Real.log 2 / 2) * ((i.val : ℝ) + 2)
        + - Real.log 2 / 2 := by rw [packet_eq]; ring
  simp_rw [hi]
  rw [h, meanLabels]
  field_simp
  ring

end Iut.Arch21
#print axioms Iut.Arch21.archMean_eq
end

/- Literal label union on finite fibres. After Iut.WallEquiv.ind2Term_exact,
   the loss in the literal reading equals the minimum of the integer depths
   within a tuple. The sparse sufficient condition uses the weight of the
   bad places alone. No unconditional Corollary 3.12 is asserted. -/


noncomputable section
namespace Iut.Sparse21
open NumberField Wall WallEquiv LocalTheory Origin
open scoped Classical Pointwise

section Average
variable {ι E : Type*} [Fintype ι] [Fintype E] [DecidableEq ι] (w : E → ℝ)

/-- Subprobability version of the coordinate average. Adapted from LANA,
    Iut/Concrete/Invariants.lean, Apache-2.0, copyright 2026 LANA Project. -/
lemma sum_coord (f : E → ℝ) (i₀ : ι) :
    ∑ c : ι → E, (∏ i, w (c i)) * f (c i₀) =
      (∑ e, w e * f e) * (∑ e, w e) ^ (Fintype.card ι - 1) := by
  let g : ι → E → ℝ := fun i e => if i = i₀ then w e * f e else w e
  have hg : ∀ c : ι → E, (∏ i, w (c i)) * f (c i₀) = ∏ i, g i (c i) := by
    intro c
    rw [← Finset.mul_prod_erase Finset.univ (fun i => g i (c i)) (Finset.mem_univ i₀),
      ← Finset.mul_prod_erase Finset.univ (fun i => w (c i)) (Finset.mem_univ i₀)]
    have : ∏ i ∈ Finset.univ.erase i₀, g i (c i) = ∏ i ∈ Finset.univ.erase i₀, w (c i) :=
      Finset.prod_congr rfl fun i hi => by simp [g, (Finset.mem_erase.mp hi).1]
    rw [this]
    simp only [g, if_true]
    ring
  simp_rw [hg]
  rw [← Fintype.prod_sum g,
    ← Finset.mul_prod_erase Finset.univ (fun i => ∑ e, g i e) (Finset.mem_univ i₀)]
  have : ∏ i ∈ Finset.univ.erase i₀, ∑ e, g i e =
      ∏ _i ∈ Finset.univ.erase i₀, ∑ e, w e :=
    Finset.prod_congr rfl fun i hi => by simp [g,(Finset.mem_erase.mp hi).1]
  rw [this, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
  simp [g]
end Average

variable (D : InitialThetaData.{0})

def bw (p : Nat.Primes) (w : EE.loc D p) : ℝ :=
  if IsBadK D (sectPlace D.placeSect w) then weight D.Fmod (.finite p) w else 0

def share (p : Nat.Primes) : ℝ := ∑ w, bw D p w
def lit := D.thetaPilotOn (nC D) (InitialThetaData.litLabels _)
    (InitialThetaData.litLabels_nonempty _)

variable (i : Fin (nC D)) (p : Nat.Primes)
abbrev Lab := InitialThetaData.Lab (nC D) i

def packet (t : RationalPlace) :=
  (vol D.placeSect (nC D)).packetVol i t ((hullOf D (lit D) i).region t)

lemma proj_lit (t : RationalPlace)
    (c : Lab D i → Fiber D.Fmod t) :
    LocalTheory.proj D.placeSect t c ((hullOf D (lit D) i).region t) =
      leastHull t (LocalTheory.tuple D.placeSect t c)
        (D.thetaComponentOn (nC D) i (InitialThetaData.litLabels _ i) t c) :=
  proj_hull_productRegion D.placeSect (nC D) i t _
    (fun c => D.thetaComponentOn_admissible _ i _ (InitialThetaData.litLabels_nonempty _ i) t c) c

variable (c : Lab D i → EE.loc D p)
def litVol := componentVol D.Kt (.finite p) (LocalTheory.tuple D.placeSect _ c)
  (leastHull (.finite p) (LocalTheory.tuple D.placeSect _ c)
    (D.thetaComponentOn (nC D) i (InitialThetaData.litLabels _ i) (.finite p) c))

def baseVol := componentVol D.Kt (.finite p) (LocalTheory.tuple D.placeSect _ c)
  (leastHull (.finite p) (LocalTheory.tuple D.placeSect _ c)
    (shell D.Kt p (LocalTheory.tuple D.placeSect _ c)))

lemma label_le (l : Lab D i) :
    componentVol D.Kt (.finite p) (LocalTheory.tuple D.placeSect _ c)
      (D.scaleEltAt (nC D) i p c l • leastHull (.finite p) (LocalTheory.tuple D.placeSect _ c)
        (shell D.Kt p (LocalTheory.tuple D.placeSect _ c))) ≤ litVol D i p c := by
  have hs := D.isUnit_scaleEltAt _ i p c l
  have hsh := shell_admissible p (LocalTheory.tuple D.placeSect _ c)
  have hθ := D.thetaComponentOn_admissible _ i _ (InitialThetaData.litLabels_nonempty _ i)
    (.finite p) c
  unfold litVol
  refine LocalConstruct.componentVol_le_of_subset ?_ ?_ ?_
  · rw [← leastHull_units_smul hs hsh]
    apply leastHull_mono _ hθ
    intro x hx
    exact Set.mem_iUnion₂.mpr ⟨id, LocalTheory.id_mem_indAut D.Kt _ _,
      ⟨x, Set.mem_iUnion₂.mpr ⟨l, Set.mem_univ _, hx⟩, rfl⟩⟩
  · rw [← leastHull_units_smul hs hsh]
    exact LocalConstruct.admissible_haar_pos
      (leastHull_admissible (LocalConstruct.units_smul_mem_admissible hs hsh))
  · exact LocalConstruct.admissible_haar_lt_top (leastHull_admissible hθ)

lemma scale_vol {K : Type*} [Field K] [NumberField K] {ι : Type} [Fintype ι]
    {C : ι → Place K} (hc : ∀ j, LocalConstruct.IsOver K p (C j)) (l : ι)
    (w : FinitePlace K) (hw : C l = Place.finite w) (x : completionAt K w) (hx : x ≠ 0) :
    componentVol K (.finite p) C (incl K p C l w hw x • leastHull (.finite p) C (shell K p C)) =
    componentVol K (.finite p) C (leastHull (.finite p) C (shell K p C)) -
      ordp K w x * Real.log p := by
  obtain rfl : w = LocalConstruct.finPart K (C l) := LocalConstruct.eq_finPart hw
  exact LocalConstruct.vol_shift hc l x hx

lemma loss_le :
    baseVol D i p c - litVol D i p c ≤
    (rootDepth D i p (c (InitialThetaData.distinguished _ i)) : ℝ) * Real.log p := by
  let l := InitialThetaData.distinguished (nC D) i
  have he := ind2Term_exact D i p c
  unfold ind2Term at he
  have hs := scale_vol p (tuple_isOver D.placeSect p c) l _ (tuple_finite D.placeSect c l)
    (D.qroot (sectPlace D.placeSect (c l)) ^ (i.val+1)^2) (pow_ne_zero _ (D.qroot_ne_zero _))
  change componentVol D.Kt (.finite p) _ (D.scaleElt (nC D) i p c • _) =
    baseVol D i p c - rootRate D i p (c l) * Real.log p at hs
  rw [hs] at he
  have hθ := D.thetaComponentOn_admissible _ i _ (InitialThetaData.litLabels_nonempty _ i)
    (.finite p) c
  have hm := LocalConstruct.componentVol_le_of_subset
    (leastHull_mono (D.thetaComponentOn_mono _ i (InitialThetaData.ivLabels_subset_litLabels _ i)
      (.finite p) c) hθ)
    (LocalConstruct.admissible_haar_pos (leastHull_admissible
      (D.thetaComponentOn_admissible _ i _ (InitialThetaData.ivLabels_nonempty _ i) (.finite p) c)))
    (LocalConstruct.admissible_haar_lt_top (leastHull_admissible hθ))
  change componentVol D.Kt (.finite p) (LocalTheory.tuple D.placeSect _ c)
    (leastHull (.finite p) _ (D.thetaComponent (nC D) i (.finite p) c)) ≤ litVol D i p c at hm
  dsimp [l] at he
  linarith only [he, hm]

lemma weighted_loss :
    tupleWeight (.finite p) c * (baseVol D i p c - litVol D i p c) ≤
    (∏ l, bw D p (c l)) *
      ((rootDepth D i p (c (InitialThetaData.distinguished _ i)) : ℝ) * Real.log p) := by
  have hw : 0 ≤ tupleWeight (.finite p) c :=
    Finset.prod_nonneg fun _ _ => (weight_pos _ _ _).le
  by_cases h : ∀ l, IsBadK D (sectPlace D.placeSect (c l))
  · have ha : (∏ l, bw D p (c l)) = tupleWeight (.finite p) c :=
      Finset.prod_congr rfl fun l _ => by simp [bw, h l]
    rw [ha]
    exact mul_le_mul_of_nonneg_left (loss_le D i p c) hw
  · obtain ⟨l, hl⟩ := not_forall.mp h
    have hu : D.scaleEltAt (nC D) i p c l = 1 := by
      have ht : D.qroot (sectPlace D.placeSect (c l)) = 1 := qrootOf_of_not D hl
      simp [InitialThetaData.scaleEltAt, ht]
    have H := label_le D i p c l
    rw [hu, one_smul] at H
    rw [Finset.prod_eq_zero (Finset.mem_univ l) (by simp [bw, hl]), zero_mul]
    exact mul_nonpos_of_nonneg_of_nonpos hw (sub_nonpos.mpr H)

/-- Other positions independently have to be bad to leave any positive loss. -/
theorem packet_loss_le :
    hullPacket D i (.finite p) - packet D i (.finite p) ≤
      depthAt D i (.finite p) * (share D p)^(i.val + 1) := by
  unfold hullPacket packet
  rw [LocalTheory.packetVol_eq, ← Finset.sum_sub_distrib]
  refine le_trans (Finset.sum_le_sum (fun c _ => ?_ :
    ∀ c ∈ Finset.univ, _ ≤ (∏ l, bw D p (c l)) *
      ((rootDepth D i p (c (InitialThetaData.distinguished _ i)) : ℝ) * Real.log p))) ?_
  · rw [← mul_sub, proj_lit]
    exact weighted_loss D i p c
  · rw [sum_coord (bw D p) (fun w => (rootDepth D i p w : ℝ) * Real.log p),
        card_labelType, show i.val + 2 - 1 = i.val + 1 by omega]
    unfold share depthAt
    apply le_of_eq
    congr 1
    refine Finset.sum_congr rfl fun w _ => ?_
    by_cases h : IsBadK D (sectPlace D.placeSect w)
    · simp [bw,h]
    · simp [bw,h,(depth_zero_of_good D i p w h).2]

lemma arch_packet : hullPacket D i .infinite = packet D i .infinite := by
  unfold hullPacket packet
  rw [LocalTheory.packetVol_eq]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [proj_lit]
  have he : D.thetaComponentOn (nC D) i (InitialThetaData.litLabels _ i) .infinite c =
      D.thetaComponent (nC D) i .infinite c := rfl
  rw [he, thetaComponent_infinite]
  rfl

def qCost (t : RationalPlace) : ℝ :=
  -((vol D.placeSect (nC D)).packetVol ⟨0, nC_pos D⟩ t
    ((lgp D (integralRegion D) ⟨0, nC_pos D⟩).region t))

lemma qCost_finite :
    qCost D (.finite p) = (concreteVariantData D).logQAt p / (2*D.ℓ) := by
  rw [qCost, packetVol_lgp_integral_finite]
  simp

lemma qCost_arch : qCost D .infinite = 0 := by
  have h := (vol D.placeSect (nC D)).packetVol_integral ⟨0, nC_pos D⟩ .infinite
  unfold qCost
  exact neg_eq_zero.mpr h

lemma qCost_sum : (∑ᶠ t, qCost D t) = D.qPilot.absLogQ := by
  unfold qCost
  rw [finsum_neg_distrib]
  change -((vol D.placeSect (nC D)).globalVol (lgp D (integralRegion D) ⟨0, nC_pos D⟩)) = _
  rw [globalVol_lgp_integral]
  simp [QPilotData.absLogQ]

lemma qCost_support : Function.HasFiniteSupport (qCost D) :=
  Function.HasFiniteSupport.neg
    ((vol D.placeSect (nC D)).finite_support_packetVol
      (lgp D (integralRegion D) ⟨0, nC_pos D⟩))

lemma charge_le :
    hullPacket D i (.finite p) - packet D i (.finite p) ≤
    (((i.val + 1 : ℕ) : ℝ)^2 * share D p ^ (i.val + 1)) * qCost D (.finite p) := by
  refine (packet_loss_le D i p).trans ?_
  rw [mul_right_comm, qCost_finite]
  have hs : 0 ≤ share D p := by
    refine Finset.sum_nonneg fun w _ => ?_
    unfold bw
    split
    · exact (weight_pos _ _ _).le
    · exact le_rfl
  apply mul_le_mul_of_nonneg_right _ (pow_nonneg hs _)
  rw [depthAt_eq,packetVol_lgp_integral_finite,neg_mul,neg_neg]
  exact sub_le_self _ (gapHullAt_nonneg _ _ _)

lemma packet_support : Function.HasFiniteSupport (packet D i) :=
  (vol D.placeSect (nC D)).finite_support_packetVol (hullOf D (lit D) i)

def factor (n : ℕ) (a : ℝ) :=
  ∑ i : Fin n, ((i.val + 1 : ℕ) : ℝ)^2 * a ^ (i.val + 1)

theorem literal_of_factor
    (h : ∀ p : Nat.Primes, 0 < qCost D (.finite p) →
      factor (nC D) (share D p) ≤ (nC D : ℝ)) :
    Corollary312Variant (concreteVariantDataLit D) := by
  have hp : ∀ t : RationalPlace,
      (∑ i : Fin (nC D), hullPacket D i t) - (∑ i : Fin (nC D), packet D i t) ≤
      (nC D : ℝ) * qCost D t := by
    intro t
    rcases t with p|_
    · rw [← Finset.sum_sub_distrib]
      refine (Finset.sum_le_sum fun i _ => charge_le D i p).trans ?_
      rw [← Finset.sum_mul]
      have ht : 0 ≤ qCost D (.finite p) := by
        rw [qCost_finite]
        exact div_nonneg ((concreteVariantData D).logQAt_nonneg _) (by positivity)
      rcases ht.eq_or_lt with he|he
      · rw [← he, mul_zero, mul_zero]
      exact mul_le_mul_of_nonneg_right (h p he) ht
    · simp only [arch_packet, qCost_arch, sub_self, mul_zero, le_refl]
  have hu := Function.HasFiniteSupport.sum (f := hullPacket D) (finite_support_hullPacket D) Finset.univ
  have hv := Function.HasFiniteSupport.sum (f := packet D) (packet_support D) Finset.univ
  have hq : Function.HasFiniteSupport (fun t => (nC D : ℝ) * qCost D t) := by
    refine (qCost_support D).subset ?_
    intro t ht he
    exact ht (by simp [show qCost D t = 0 from he])
  have htotal := finsum_le_finsum' (hu.sub hv) hq hp
  simp only [Pi.sub_apply] at htotal
  rw [finsum_sub_distrib hu hv, ← mul_finsum, qCost_sum,
      finsum_sum_comm Finset.univ (fun t i => hullPacket D i t)
        (fun i _ => finite_support_hullPacket D i),
      finsum_sum_comm Finset.univ (fun t i => packet D i t) (fun i _ => packet_support D i)] at htotal
  have hbase : 0 ≤ logVol D (hullOf D (vcI D)) :=
    le_trans (mul_nonneg (by positivity) (finsum_nonneg (massAt_nonneg D))) (global_volume_lower D)
  have hpos : (0 : ℝ) < nC D := by exact_mod_cast nC_pos D
  rw [logVol_hull_vcI_eq, le_div_iff₀ hpos, zero_mul] at hbase
  change -D.qPilot.absLogQ ≤ (∑ i : Fin (nC D), ∑ᶠ t, packet D i t) / (nC D : ℝ)
  rw [le_div_iff₀ hpos]
  linarith only [hbase,htotal]

lemma tail (k : ℕ) (h : 4 ≤ k) : (k : ℝ)^2 * (1/2 : ℝ)^k ≤ 1 := by
  have hd : (k : ℝ)^2 ≤ (2:ℝ)^k := by
    induction k, h using Nat.le_induction with
    | base => norm_num
    | succ m hm ih =>
      have h4 : (4:ℝ) ≤ m := by exact_mod_cast hm
      rw [Nat.cast_succ, pow_succ (2:ℝ) m]
      nlinarith
  rw [div_pow, one_pow, ← mul_div_assoc, mul_one, div_le_iff₀ (by positivity), one_mul]
  exact hd

lemma factor_half (n : ℕ) : factor n (1/2) ≤ (n : ℝ) := by
  unfold factor
  rw [Fin.sum_univ_eq_sum_range (fun j => ((j + 1 : ℕ) : ℝ)^2 * (1/2 : ℝ)^(j+1)) n]
  by_cases hn : 3 ≤ n
  · induction n, hn using Nat.le_induction with
    | base => norm_num [Finset.sum_range_succ]
    | succ n hn ih =>
      rw [Finset.sum_range_succ, Nat.cast_succ]
      exact add_le_add ih (by simpa only [Nat.cast_succ] using tail (n+1) (by omega))
  · interval_cases n <;> norm_num [Finset.sum_range_succ]

/-- If each contributing rational prime puts at most half its local weight
    on selected bad places, the literal inequality follows. -/
theorem literal_of_sparse
    (h : ∀ p : Nat.Primes, 0 < qCost D (.finite p) → share D p ≤ 1/2) :
    Corollary312Variant (concreteVariantDataLit D) := by
  apply literal_of_factor D
  intro p hp
  have hs : 0 ≤ share D p := by
    refine Finset.sum_nonneg fun w _ => ?_
    unfold bw
    split
    · exact (weight_pos _ _ _).le
    · exact le_rfl
  refine le_trans (Finset.sum_le_sum fun i _ => ?_) (factor_half (nC D))
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs (h p hp) _) (sq_nonneg _)


/-- A global upper bound on loss from the literal union.
    It retains the integer depths even when some primes are dense. -/
def adjustedAt (t : RationalPlace) : ℝ :=
  depthAt D i t * (match t with
    | .finite q => share D q ^ (i.val + 1)
    | .infinite => 1)

def adjustedDepth : ℝ :=
  (∑ i : Fin (nC D), ∑ᶠ t, adjustedAt D i t) / nC D

lemma adjusted_support : Function.HasFiniteSupport (adjustedAt D i) := by
  refine (finite_support_depthAt D i).subset ?_
  intro t ht he
  exact ht (by simp [adjustedAt, show depthAt D i t = 0 from he])

/-- Unconditional. The right side is the literal reading with all label positions. -/
theorem literal_lower :
    logVol D (hullOf D (vcI D)) - adjustedDepth D ≤
    (concreteVariantDataLit D).rhsData.rhs := by
  rw [logVol_hull_vcI_eq, adjustedDepth, ← sub_div, ← Finset.sum_sub_distrib]
  change _ ≤ (∑ i : Fin (nC D), ∑ᶠ t, packet D i t) / (nC D : ℝ)
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  refine Finset.sum_le_sum fun k _ => ?_
  rw [sub_le_comm, ← finsum_sub_distrib (finite_support_hullPacket D k) (packet_support D k)]
  have hs : Function.HasFiniteSupport (fun t => hullPacket D k t - packet D k t) :=
    Function.HasFiniteSupport.sub (finite_support_hullPacket D k) (packet_support D k)
  refine finsum_le_finsum' hs (adjusted_support D k) ?_
  intro t
  rcases t with p|_
  · exact packet_loss_le D k p
  · simp [arch_packet, adjustedAt, depthAt]

theorem literal_of_adjusted
    (h : adjustedDepth D ≤ logVol D (hullOf D (vcI D)) + D.qPilot.absLogQ) :
    Corollary312Variant (concreteVariantDataLit D) := by
  change -D.qPilot.absLogQ ≤ (concreteVariantDataLit D).rhsData.rhs
  exact le_trans (by linarith only [h]) (literal_lower D)

lemma concentrated (hb : ∀ w : EE.loc D p, IsBadK D (sectPlace D.placeSect w)) :
    share D p = 1 := by
  rw [share, ← weight_sum_one D.Fmod (.finite p)]
  exact Finset.sum_congr rfl fun w _ => by simp [bw,hb w]

/-- A single-place fibre cannot satisfy the factor test when it contributes. -/
theorem single_fibre [Subsingleton (EE.loc D p)] (hp : 0 < qCost D (.finite p)) :
    (nC D : ℝ) < factor (nC D) (share D p) := by
  have h : ∀ w : EE.loc D p, IsBadK D (sectPlace D.placeSect w) := by
    intro w
    by_contra hw
    have hn : D.qroot (sectPlace D.placeSect w) = 1 := qrootOf_of_not D hw
    have hz : (concreteVariantData D).logQAt p = 0 := by
      rw [D.logQAt_eq_sect]
      suffices he : (∑ v : EE.loc D p, weight D.Fmod (.finite p) v *
        ordp D.Kt (sectPlace D.placeSect v) (D.qroot (sectPlace D.placeSect v))) = 0 by
        rw [he, mul_zero]
      exact Finset.sum_eq_zero fun v _ => by rw [Subsingleton.elim v w]; simp [hn, ordp]
    rw [qCost_finite, hz, zero_div] at hp
    exact lt_irrefl _ hp
  rw [concentrated D p h, factor,
      Fin.sum_univ_eq_sum_range (fun j => ((j + 1 : ℕ) : ℝ)^2 * (1:ℝ)^(j+1)) (nC D)]
  have hs : 1 < sFactor (nC D) := D.one_lt_wallS
  rw [sFactor,lt_div_iff₀ (by exact_mod_cast nC_pos D),one_mul] at hs
  simpa only [one_pow,mul_one,Nat.cast_add,Nat.cast_one] using hs

/-- If all contributing residue characteristics are fully selected, this
    bound reduces to the original mean integer depth. -/
theorem concentrated_depth
    (h : ∀ p : Nat.Primes, (p : ℕ) ∈ D.badChars → share D p = 1) :
    adjustedDepth D = meanDepth D := by
  unfold adjustedDepth meanDepth
  refine congrArg₂ (· / ·) (Finset.sum_congr rfl fun k _ => finsum_congr fun t => ?_) rfl
  rcases t with p|_
  · by_cases hp : (p : ℕ) ∈ D.badChars
    · simp [adjustedAt, h p hp]
    · simp [adjustedAt, depthAt_zero D k p hp]
  · simp [adjustedAt]


section Orbit
variable {K : Type*} [Field K] [NumberField K] {ι : Type} [Fintype ι]
  {C : ι → Place K} (hc : ∀ j, LocalConstruct.IsOver K p (C j))

include hc in
lemma orbit_subset (l : ι)
    (w : FinitePlace K) (hw : C l = Place.finite w) (x : completionAt K w)
    (m : ℤ) (hfit : LocalConstruct.fits p w x m) :
    (⋃ φ ∈ indAut K (.finite p) C, φ '' (incl K p C l w hw x • shell K p C)) ⊆
      (LocalConstruct.primeUnit p C ^ m : (LocalTheory.Tensor K (.finite p) C)ˣ).val •
        leastHull (.finite p) C (shell K p C) := by
  obtain rfl : w = LocalConstruct.finPart K (C l) := LocalConstruct.eq_finPart hw
  let t := ((p : ℕ) : ℚ_[p]) ^ m
  have he : (LocalConstruct.primeUnit p C ^ m : (LocalTheory.Tensor K (.finite p) C)ˣ).val =
      algebraMap ℚ_[p] (LocalTheory.Tensor K (.finite p) C) t := by
    rw [← LocalConstruct.incl_natCast_prime_zpow (p:=p) (c:=C) l _ (LocalConstruct.hW hc l),
      ← LocalConstruct.incl_padicEmb hc l t]
    simp only [t, map_zpow₀, map_natCast]
  rw [he]
  refine Set.iUnion₂_subset fun φ hφ => ?_
  have him := Set.image_mono (f:=φ) (LocalConstruct.fit_subset hc l x m hfit)
  rw [LocalConstruct.image_smul_tensorLogShell
    (LocalConstruct.tensorAut_subset_latticeAut p C hφ)] at him
  intro z hz
  obtain ⟨r,hr,rfl⟩ := him hz
  refine ⟨r, subset_leastHull (shell_admissible p C) hr, ?_⟩
  exact (Algebra.smul_def t r).symm

include hc in
lemma orbit_hull (l : ι)
    (w : FinitePlace K) (hw : C l = Place.finite w) (x : completionAt K w)
    (m : ℤ) (hfit : LocalConstruct.fits p w x m)
    (hmax : ∀ n, LocalConstruct.fits p w x n → n ≤ m) :
    leastHull (.finite p) C
      (⋃ φ ∈ indAut K (.finite p) C, φ '' (incl K p C l w hw x • shell K p C)) =
      (LocalConstruct.primeUnit p C ^ m : (LocalTheory.Tensor K (.finite p) C)ˣ).val •
        leastHull (.finite p) C (shell K p C) := by
  rw [← LocalConstruct.incl_natCast_prime_zpow (p:=p) (c:=C) l w hw]
  obtain rfl : w = LocalConstruct.finPart K (C l) := LocalConstruct.eq_finPart hw
  exact LocalConstruct.exact_hull hc l x m hfit hmax
end Orbit

/-- When label L achieves the smallest integer depth, its orbit already
    supplies the whole literal hull. -/
theorem minimum_hull (L : Lab D i)
    (hL : ∀ l, rootDepth D i p (c L) ≤ rootDepth D i p (c l)) :
    leastHull (.finite p) (LocalTheory.tuple D.placeSect _ c)
      (D.thetaComponentOn (nC D) i (InitialThetaData.litLabels _ i) (.finite p) c) =
      (LocalConstruct.primeUnit p (LocalTheory.tuple D.placeSect _ c) ^
        rootDepth D i p (c L)).val •
        leastHull (.finite p) (LocalTheory.tuple D.placeSect _ c)
          (shell D.Kt p (LocalTheory.tuple D.placeSect _ c)) := by
  let C := LocalTheory.tuple D.placeSect (.finite p) c
  let m := rootDepth D i p (c L)
  have hc := tuple_isOver D.placeSect p c
  let x := fun l => D.qroot (sectPlace D.placeSect (c l)) ^ (i.val+1)^2
  have hθ := D.thetaComponentOn_admissible _ i _ (InitialThetaData.litLabels_nonempty _ i)
    (.finite p) c
  apply Set.Subset.antisymm
  · obtain ⟨a,ha,_,he⟩ := exists_leastHull_eq (shell_admissible p C)
    rw [he, smul_smul]
    refine leastHull_subset ((LocalConstruct.primeUnit p C ^ m).isUnit.mul ha) ?_
    rw [← smul_smul, ← he]
    intro z hz
    obtain ⟨φ,hφ,y,hy,rfl⟩ := Set.mem_iUnion₂.mp hz
    obtain ⟨l,_,hl⟩ := Set.mem_iUnion₂.mp hy
    exact orbit_subset p hc l _ (tuple_finite D.placeSect c l) (x l) m
      ((EE.fits_iff D i p (c l) m).mpr (hL l)) (Set.mem_iUnion₂.mpr ⟨φ,hφ,y,hl,rfl⟩)
  · have hs := (rootDepth_exists D i p (c L)).choose_spec
    rw [← orbit_hull p hc L _ (tuple_finite D.placeSect c L) (x L) m hs.1 hs.2]
    apply leastHull_mono _ hθ
    refine Set.iUnion₂_subset fun φ hφ => ?_
    exact Set.subset_iUnion₂_of_subset φ hφ
      (Set.image_mono (Set.subset_iUnion₂_of_subset L (Set.mem_univ _) (Set.Subset.refl _)))

theorem minimum_loss (L : Lab D i)
    (hL : ∀ l, rootDepth D i p (c L) ≤ rootDepth D i p (c l)) :
    baseVol D i p c - litVol D i p c =
      (rootDepth D i p (c L) : ℝ) * Real.log p := by
  let w := sectPlace D.placeSect (c L)
  let m := rootDepth D i p (c L)
  have hp : ordp D.Kt w (((p : ℕ) : completionAt D.Kt w)^m) = m := by
    rw [← residueChar_sectPlace D.placeSect (c L), LocalConstruct.ordp_zpow_residueChar]
  have he := scale_vol p (tuple_isOver D.placeSect p c) L w (tuple_finite D.placeSect c L)
    (((p : ℕ) : completionAt D.Kt w)^m) (zpow_ne_zero _ (by exact_mod_cast p.2.ne_zero))
  rw [hp] at he
  unfold litVol baseVol
  rw [minimum_hull D i p c L hL, ← LocalConstruct.incl_natCast_prime_zpow
    (p:=p) (c:=LocalTheory.tuple D.placeSect (.finite p) c) L w (tuple_finite D.placeSect c L)]
  rw [he]
  ring


/-- The label set is nonempty, so the minimum is attained in every tuple. -/
lemma exists_lowest : ∃ L : Lab D i, ∀ l, rootDepth D i p (c L) ≤ rootDepth D i p (c l) := by
  obtain ⟨L,_,hL⟩ := Finset.exists_min_image (Finset.univ : Finset (Lab D i))
    (fun l => rootDepth D i p (c l)) ⟨InitialThetaData.distinguished _ i, Finset.mem_univ _⟩
  exact ⟨L, fun l => hL l (Finset.mem_univ _)⟩

def lowest : ℤ := rootDepth D i p (c (exists_lowest D i p c).choose)

theorem lowest_le (l : Lab D i) : lowest D i p c ≤ rootDepth D i p (c l) :=
  (exists_lowest D i p c).choose_spec l

def minimumAt : RationalPlace → ℝ
  | .finite p => ∑ c : Lab D i → EE.loc D p,
      tupleWeight (.finite p) c * ((lowest D i p c : ℝ) * Real.log p)
  | .infinite => 0

def meanMinimum : ℝ := (∑ i : Fin (nC D), ∑ᶠ t, minimumAt D i t) / nC D

theorem minimum_packet (t : RationalPlace) :
    hullPacket D i t - packet D i t = minimumAt D i t := by
  rcases t with p|_
  · unfold hullPacket packet
    rw [LocalTheory.packetVol_eq, ← Finset.sum_sub_distrib, minimumAt]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [← mul_sub, proj_lit]
    exact congrArg (tupleWeight (.finite p) c * ·)
      (minimum_loss D i p c _ (exists_lowest D i p c).choose_spec)
  · simp [arch_packet, minimumAt]

/-- An exact formula, with no sparsity or sign hypotheses. -/
theorem literal_exact :
    (concreteVariantDataLit D).rhsData.rhs =
      logVol D (hullOf D (vcI D)) - meanMinimum D := by
  rw [logVol_hull_vcI_eq, meanMinimum, ← sub_div, ← Finset.sum_sub_distrib]
  change (∑ i : Fin (nC D), ∑ᶠ t, packet D i t) / (nC D : ℝ) = _
  refine congrArg₂ (· / ·) (Finset.sum_congr rfl fun k _ => ?_) rfl
  rw [eq_sub_iff_add_eq, add_comm, ← eq_sub_iff_add_eq, ← finsum_sub_distrib (finite_support_hullPacket D k) (packet_support D k)]
  exact finsum_congr fun t => (minimum_packet D k t).symm

theorem literal_iff_minimum :
    Corollary312Variant (concreteVariantDataLit D) ↔
    meanMinimum D ≤ logVol D (hullOf D (vcI D)) + D.qPilot.absLogQ := by
  change -D.qPilot.absLogQ ≤ (concreteVariantDataLit D).rhsData.rhs ↔ _
  rw [literal_exact]
  constructor <;> intro h <;> linarith only [h]

/-- With homogeneous depths within each fibre, a permutation of labels
    cannot supply the lost volume. -/
theorem homogeneous_depth
    (h : ∀ (i : Fin (nC D)) (p : Nat.Primes) (u v : EE.loc D p),
      rootDepth D i p u = rootDepth D i p v) :
    meanMinimum D = meanDepth D := by
  unfold meanMinimum meanDepth
  refine congrArg₂ (· / ·) (Finset.sum_congr rfl fun i _ => finsum_congr fun t => ?_) rfl
  rcases t with p|_
  · let l := InitialThetaData.distinguished (nC D) i
    have he : ∀ c : Lab D i → EE.loc D p, lowest D i p c = rootDepth D i p (c l) :=
      fun c => h i p _ _
    rw [minimumAt,depthAt]
    simp_rw [he]
    exact sum_prod_tuple_mul_coord (weight D.Fmod (.finite p)) (weight_sum_one D.Fmod _)
      (fun w => (rootDepth D i p w : ℝ) * Real.log p) l
  · rfl

theorem literal_iff_variant_of_homogeneous
    (h : ∀ (i : Fin (nC D)) (p : Nat.Primes) (u v : EE.loc D p),
      rootDepth D i p u = rootDepth D i p v) :
    Corollary312Variant (concreteVariantDataLit D) ↔
    Corollary312Variant (concreteVariantData D) := by
  rw [literal_iff_minimum, variant_iff_depth, homogeneous_depth D h]
/-- The exact gain from allowing all label positions in the literal reading. -/
theorem label_gain :
    (concreteVariantDataLit D).rhsData.rhs - (concreteVariantData D).rhsData.rhs =
      meanDepth D - meanMinimum D := by
  rw [literal_exact, rhs_eq_container_sub_meanDepth]
  ring

theorem no_gain_of_single_fibres (h : ∀ p, Subsingleton (EE.loc D p)) :
    (concreteVariantDataLit D).rhsData.rhs = (concreteVariantData D).rhsData.rhs := by
  apply sub_eq_zero.mp
  rw [label_gain, homogeneous_depth D (fun i p u v => congrArg (rootDepth D i p)
    ((h p).elim u v)), sub_self]

#print axioms packet_loss_le
#print axioms literal_lower
#print axioms literal_of_adjusted
#print axioms literal_of_factor
#print axioms literal_of_sparse
#print axioms single_fibre
#print axioms concentrated_depth
#print axioms minimum_hull
#print axioms minimum_loss
#print axioms literal_exact
#print axioms literal_iff_minimum
#print axioms literal_iff_variant_of_homogeneous
#print axioms label_gain
#print axioms no_gain_of_single_fibres
end Iut.Sparse21
end

noncomputable section
namespace Iut.Global21
open NumberField Wall WallEquiv LocalTheory Origin BlindA BlindB Joint Shift20
open scoped Classical
variable (D : InitialThetaData.{0})
set_option maxHeartbeats 1200000

def d : ℝ := Module.finrank ℚ D.Fmod
def T : ℝ := d D * D.qPilot.logQ
def V : ℝ := logVol D (hullOf D (vcI D))
def C : ℝ := (sFactor (nC D) - 1) / (2 * D.ℓ * meanLabels D)
def R : ℝ := (archMean D + gap D) / meanLabels D

theorem dp : 0 < d D := LocalTheory.finrank_pos D.Fmod
theorem lp : 0 < meanLabels D := by unfold meanLabels; positivity
theorem ep : (0:ℝ) < D.ℓ := by exact_mod_cast D.prime.ℓ_prime.pos
theorem pi_pos : 0 < Real.log Real.pi :=
  Real.log_pos (by linarith only [Real.pi_gt_three])

theorem ell : (2:ℝ)*nC D + 1 = D.ℓ := by
  have h5 : 5 ≤ D.ℓ := D.prime.five_le
  have hp : D.ℓ.Prime := D.prime.ℓ_prime
  obtain ⟨r,hr⟩ := hp.odd_of_ne_two (by omega)
  exact_mod_cast (show 2*nC D + 1 = D.ℓ by unfold nC; omega)

theorem H_eq : D.qPilot.logQ = D.qPilot.absLogQ * (2 * (D.ℓ:ℝ)) := by
  have he := ep D
  rw [QPilotData.absLogQ, div_mul_cancel₀ _ (by positivity)]

theorem Hp : 0 < D.qPilot.logQ := by
  rw [H_eq]; exact mul_pos (Wall.absLogQ_pos D) (mul_pos (by norm_num) (ep D))

theorem C_eq :
    C D = ((D.ℓ:ℝ)-3)*(D.ℓ+4)/(6*(D.ℓ:ℝ)*(D.ℓ+5)) := by
  rw [C,meanLabels,sFactor_eq (nC_pos D),←ell D]
  field_simp
  ring

theorem C_pos : 0 < C D := by
  exact div_pos (sub_pos.mpr D.one_lt_wallS)
    (mul_pos (mul_pos (by norm_num) (ep D)) (lp D))

theorem C_lt : C D < 1 / 6 := by
  have he := ep D
  rw [C_eq,div_lt_div_iff₀ (by positivity) (by norm_num)]
  linarith only [he]

theorem exact_criterion :
    Corollary312Variant (concreteVariantData D) ↔
      C D * D.qPilot.logQ ≤ finiteMass D + R D := by
  have hl := lp D
  have he := ep D
  rw [BlindB.variant_iff, C, R, H_eq]
  conv_rhs => rw [← mul_le_mul_iff_right₀ hl]
  have key : meanLabels D * ((sFactor (nC D)-1)/(2 * D.ℓ * meanLabels D) *
      (D.qPilot.absLogQ * (2*(D.ℓ:ℝ)))) = (sFactor (nC D)-1)*D.qPilot.absLogQ := by
    field_simp
  rw [key, mul_add, mul_div_cancel₀ _ hl.ne', add_assoc]

theorem R_lower : Real.log Real.pi < R D := by
  rw [R, lt_div_iff₀ (lp D),mul_comm]
  exact lt_of_le_of_lt (arch_bounds D).1 (lt_add_of_pos_right _ (gap_pos D))

theorem obstruction (h : ¬ Corollary312Variant (concreteVariantData D)) :
    finiteMass D + Real.log Real.pi < C D * D.qPilot.logQ ∧
    C D * D.qPilot.logQ < D.qPilot.logQ / 6 := by
  rw [exact_criterion, not_le] at h
  refine ⟨(add_lt_add_right (R_lower D) _).trans h,?_⟩
  linarith only [mul_lt_mul_of_pos_right (C_lt D) (Hp D)]

theorem exact_vol : V D = meanLabels D * finiteMass D + archMean D :=
  volume_split D

/-- At every ramified lift at p >= 5 the log shell has radius at least one half.
    This uses no assumption of tameness, not even at p = ell. -/
theorem half {K : Type} [Field K] [NumberField K]
    {v : FinitePlace K} {p : Nat.Primes} (hv : residueChar v = p) (hp : 5 ≤ p.val)
    (he : 2 ≤ ramIdx K v) :
    1/2 ≤ LocalConstruct.logShellRadius v p := by
  let k := ramIdx K v / 2
  have hpos : (0:ℝ) < ramIdx K v := by exact_mod_cast ramIdx_pos' v
  have hlo : (1:ℝ)/4 < k / (ramIdx K v:ℝ) := by
    rw [div_lt_div_iff₀ (by norm_num) hpos,one_mul]
    exact_mod_cast (show ramIdx K v < k*4 by unfold k; omega)
  have hhi : (k:ℝ)/(ramIdx K v:ℝ) ≤ 1/2 := by
    rw [div_le_div_iff₀ hpos (by norm_num),one_mul]
    exact_mod_cast (show k*2 ≤ ramIdx K v by unfold k; omega)
  have hp' : (5:ℝ) ≤ p.val := by exact_mod_cast hp
  have cut : 1/((p:ℝ)-1) < k/(ramIdx K v:ℝ) :=
    lt_of_le_of_lt (one_div_le_one_div_of_le (by norm_num) (by linarith)) hlo
  exact le_trans (by linarith only [hhi] : (1:ℝ)/2 ≤ 1-k/(ramIdx K v:ℝ))
    (radius_ge_cut hv (p.2.odd_of_ne_two (by omega)) k cut)

def active (p : Nat.Primes) : Prop :=
  5 ≤ p.val ∧ ∃ w : EE.loc D p, 2 ≤ ramIdx D.Kt (sectPlace D.placeSect w)

theorem row_nn (t : RationalPlace) : 0 ≤ finiteRow D t := by
  cases t with
  | finite p => exact primeMean_nonneg D p
  | infinite => exact le_rfl

theorem row_lower (p : Nat.Primes) (hp : active D p) :
    Real.log p / 2 ≤ d D * finiteRow D (.finite p) := by
  obtain ⟨hp, w, hw⟩ := hp
  have hlog := Real.log_natCast_nonneg p.val
  have hle := half (residueChar_sectPlace D.placeSect w) hp hw
  rw [finiteRow,primeMean,Finset.mul_sum]
  refine le_trans ?_ (Finset.single_le_sum (f := fun u : EE.loc D p =>
    d D * (weight D.Fmod (.finite p) u *
    (LocalConstruct.logShellRadius (sectPlace D.placeSect u) p * Real.log p)))
    (fun u _ => mul_nonneg (dp D).le (mul_nonneg (weight_pos _ _ _).le
      (mul_nonneg (Origin.radius_nonneg (residueChar_sectPlace D.placeSect u)) hlog)))
    (Finset.mem_univ w))
  rw [←mul_assoc,weight_finite_eq,placeWeight,d,mul_div_cancel₀ _ (finrank_pos D.Fmod).ne']
  have hn : (1:ℝ) ≤ localDeg D.Fmod (fiberPlace D.Fmod w) := by
    exact_mod_cast (show 1 ≤ localDeg D.Fmod (fiberPlace D.Fmod w) from localDeg_pos _ _)
  refine le_trans ?_ (le_mul_of_one_le_left (mul_nonneg
    (Origin.radius_nonneg (residueChar_sectPlace D.placeSect w)) hlog) hn)
  linarith only [mul_le_mul_of_nonneg_right hle hlog]

def B : ℝ := 2 * Real.log 2 + Real.log 3 / 2
def archRate : ℝ := Real.log Real.pi + (meanLabels D - 1) / (2 * meanLabels D) * Real.log 2

theorem arch_exact : R D = archRate D + gap D / meanLabels D := by
  have hl := lp D
  rw [R,archRate,Arch21.archMean_eq]
  field_simp

theorem volume_exact : V D = meanLabels D * (finiteMass D + archRate D) := by
  have hl := lp D
  rw [exact_vol,archRate,Arch21.archMean_eq]
  field_simp

theorem B_pos : 0 < B := add_pos (mul_pos (by norm_num) (Real.log_pos (by norm_num)))
    (div_pos (Real.log_pos (by norm_num)) (by norm_num))

open Three21 in
theorem rows (S : Finset Nat.Primes) (h : ∀ p ∈ S, 5 ≤ p.val) :
    B + ∑ p ∈ S, finiteRow D (.finite p) ≤ finiteMass D := by
  let A := S.image RationalPlace.finite
  let A' := insert dyadic A
  let A'' := insert (.finite threePrime) A'
  let U := A'' ∪ (finiteRow_support D).toFinset
  have hs : Function.support (finiteRow D) ⊆ ↑U := fun x hx =>
    Finset.mem_union_right _ ((finiteRow_support D).mem_toFinset.mpr hx)
  have hd : dyadic ∉ A := by
    intro ha
    obtain ⟨p,hp,he⟩ := Finset.mem_image.mp ha
    have ee : p = twoPrime := RationalPlace.finite.inj he
    have hh := h p hp
    rw [ee] at hh
    norm_num [twoPrime] at hh
  have ht : RationalPlace.finite threePrime ∉ A' := by
    intro ha
    rcases Finset.mem_insert.mp ha with he|hb
    · have he' : threePrime = twoPrime := RationalPlace.finite.inj he
      exact (by decide : threePrime ≠ twoPrime) he'
    obtain ⟨p,hp,he⟩ := Finset.mem_image.mp hb
    have hh := h p hp
    rw [RationalPlace.finite.inj he] at hh
    norm_num [threePrime] at hh
  rw [finiteMass, finsum_eq_sum_of_support_subset _ hs]
  refine le_trans (b := ∑ t ∈ A'', finiteRow D t) ?_
    (Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left (fun w _ _ => row_nn D w))
  rw [show A'' = insert (.finite threePrime) A' from rfl, Finset.sum_insert ht,
    show A' = insert dyadic A from rfl, Finset.sum_insert hd,
    show A = S.image RationalPlace.finite from rfl, Finset.sum_image]
  · rw [←add_assoc,add_comm (finiteRow D (.finite threePrime))]
    exact add_le_add (add_le_add (mean_two D) (mean_three D)) le_rfl
  · exact fun _ _ _ _ e => RationalPlace.finite.inj e

def logRad (S : Finset Nat.Primes) := Real.log (∏ p ∈ S, (p.val:ℝ))

theorem radical (S : Finset Nat.Primes) (h : ∀ p ∈ S, active D p) :
    2 * d D * B + logRad S ≤ 2 * d D * finiteMass D := by
  have hs := mul_le_mul_of_nonneg_left (rows D S (fun p hp => (h p hp).1)) (dp D).le
  rw [mul_add,Finset.mul_sum] at hs
  have hsum := Finset.sum_le_sum (s := S) (fun p hp => row_lower D p (h p hp))
  rw [← Finset.sum_div] at hsum
  rw [logRad,Real.log_prod (fun p (_ : p ∈ S) => by exact_mod_cast p.2.ne_zero)]
  linarith only [hs,hsum]

theorem all_row (p : Nat.Primes) (hp : 5 ≤ p.val)
    (he : ∀ w : EE.loc D p, 2 ≤ ramIdx D.Kt (sectPlace D.placeSect w)) :
    Real.log p / 2 ≤ finiteRow D (.finite p) := by
  rw [finiteRow,primeMean]
  calc
    _ = ∑ w : EE.loc D p, weight D.Fmod (.finite p) w *
        ((1:ℝ)/2 * Real.log p) := by rw [← Finset.sum_mul,weight_sum_one,one_mul]; ring
    _ ≤ _ := Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (half (residueChar_sectPlace D.placeSect w) hp (he w))
        (Real.log_natCast_nonneg _)) (weight_pos _ _ _).le

theorem small_primes : B ≤ finiteMass D := by
  simpa using rows D ∅ (by simp)

theorem bound (h : ¬ Corollary312Variant (concreteVariantData D))
    (S : Finset Nat.Primes) (ha : ∀ p ∈ S, active D p) :
    logRad S + d D * (2 * B + 2 * R D) < 2 * C D * T D := by
  rw [exact_criterion, not_le] at h
  rw [T]
  linarith only [mul_lt_mul_of_pos_left h (dp D),radical D S ha]

theorem sufficient (S : Finset Nat.Primes) (ha : ∀ p ∈ S, active D p)
    (h : 2 * C D * T D ≤ logRad S + d D * (2 * B + 2 * R D)) :
    Corollary312Variant (concreteVariantData D) := by
  by_contra hn
  exact (bound D hn S ha).not_ge h

theorem size_bound (h : ¬ Corollary312Variant (concreteVariantData D))
    (S : Finset Nat.Primes) (ha : ∀ p ∈ S, active D p) :
    logRad S + d D * (2 * B + 2 * Real.log Real.pi) < T D / 3 := by
  have ho := (obstruction D h).1.trans (obstruction D h).2
  rw [T]
  linarith only [mul_lt_mul_of_pos_left ho (dp D),radical D S ha]

end Iut.Global21
end

noncomputable section
namespace Iut.Global21
open NumberField Wall WallEquiv LocalTheory Origin BlindA BlindB Joint Shift20
open scoped Classical
variable (D : InitialThetaData.{0})
set_option maxHeartbeats 1200000
open LocalConstruct in
def contribution (p : Nat.Primes) (w : EE.loc D p) : ℝ :=
  let e := ramIdx D.Kt (sectPlace D.placeSect w)
  if p = twoPrime then 2 * Real.log 2
  else if D.ℓ ∣ e then max ((1-1/(D.ℓ:ℝ)) * Real.log p) (Real.log D.ℓ / 2)
  else if p = Three21.threePrime ∨ 2 ≤ e then Real.log p / 2
  else 0

theorem contribution_le (p : Nat.Primes) (w : EE.loc D p) :
    contribution D p w ≤ LocalConstruct.logShellRadius (sectPlace D.placeSect w) p *
      Real.log p := by
  have hv := residueChar_sectPlace D.placeSect w
  have hn := Real.log_natCast_nonneg p.val
  unfold contribution
  dsimp only
  split
  · subst p
    simpa [twoPrime] using mul_le_mul_of_nonneg_right (Three21.radius_two D _ hv) hn
  rename_i h2
  have ho : Odd p.val := p.2.odd_of_ne_two (fun h => h2 (Subtype.ext h))
  split
  · rename_i he
    have h := Local21.credit hv ho D.prime.ℓ_prime D.prime.five_le he
    exact max_le (mul_le_mul_of_nonneg_right h.1 hn) h.2.le
  split
  · rename_i hr
    have hh : 1/2 ≤ LocalConstruct.logShellRadius (sectPlace D.placeSect w) p := by
      by_cases h3 : p = Three21.threePrime
      · subst p; exact Three21.radius_three D _ hv
      have h3' : p.val ≠ 3 := fun h => h3 (Subtype.ext h)
      obtain ⟨a,ha⟩ := ho
      have := p.2.two_le
      exact half hv (by omega) (hr.resolve_left h3)
    linarith only [mul_le_mul_of_nonneg_right hh hn]
  exact mul_nonneg (Origin.radius_nonneg hv) hn

def bank (S : Finset Nat.Primes) : ℝ :=
  ∑ p ∈ S, ∑ w : EE.loc D p, weight D.Fmod (.finite p) w * contribution D p w

theorem weighted (S : Finset Nat.Primes) : bank D S ≤ finiteMass D := by
  let A := S.image RationalPlace.finite
  let U := A ∪ (finiteRow_support D).toFinset
  have hs : Function.support (finiteRow D) ⊆ ↑U := fun x hx =>
    Finset.mem_union_right _ ((finiteRow_support D).mem_toFinset.mpr hx)
  rw [finiteMass,finsum_eq_sum_of_support_subset _ hs]
  refine le_trans (b := ∑ t ∈ A, finiteRow D t) ?_
    (Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left (fun w _ _ => row_nn D w))
  rw [show A = S.image RationalPlace.finite from rfl, Finset.sum_image]
  · exact Finset.sum_le_sum fun p _ => Finset.sum_le_sum fun w _ =>
      mul_le_mul_of_nonneg_left (contribution_le D p w) (weight_pos _ _ _).le
  · exact fun _ _ _ _ e => RationalPlace.finite.inj e

theorem weighted_sufficient (S : Finset Nat.Primes)
    (h : C D * D.qPilot.logQ ≤ bank D S + R D) :
    Corollary312Variant (concreteVariantData D) :=
  (exact_criterion D).2 (h.trans (add_le_add (weighted D S) le_rfl))

theorem level_bound : Real.log D.ℓ < 2*d D*finiteMass D := by
  obtain ⟨u, hu⟩ := D.global.bad_nonempty
  let p : Nat.Primes := ⟨residueChar u,Iut.residueChar_prime u⟩
  let w : EE.loc D p := ⟨Place.finite u,rfl⟩
  have hb : IsBadK D (sectPlace D.placeSect w) := ⟨u,hu,D.V.sectFin_liesOver u⟩
  have hv := residueChar_sectPlace D.placeSect w
  have h := (Local21.credit hv (D.global.bad_odd u hu) D.prime.ℓ_prime
    D.prime.five_le (bad_ramification D _ hb)).2
  have hr : Real.log D.ℓ / 2 < d D * finiteRow D (.finite p) := by
    have hlog := Real.log_natCast_nonneg p.val
    rw [finiteRow,primeMean,Finset.mul_sum]
    refine lt_of_lt_of_le ?_ (Finset.single_le_sum (f := fun v : EE.loc D p =>
      d D * (weight D.Fmod (.finite p) v *
      (LocalConstruct.logShellRadius (sectPlace D.placeSect v) p * Real.log p)))
      (fun v _ => mul_nonneg (dp D).le (mul_nonneg (weight_pos _ _ _).le
        (mul_nonneg (Origin.radius_nonneg (residueChar_sectPlace D.placeSect v)) hlog)))
      (Finset.mem_univ w))
    rw [←mul_assoc,weight_finite_eq,placeWeight,d,mul_div_cancel₀ _ (finrank_pos D.Fmod).ne']
    have hn : (1:ℝ) ≤ localDeg D.Fmod (fiberPlace D.Fmod w) := by
      exact_mod_cast (show 1 ≤ localDeg D.Fmod (fiberPlace D.Fmod w) from localDeg_pos _ _)
    exact h.trans_le (le_mul_of_one_le_left (mul_nonneg (Origin.radius_nonneg hv) hlog) hn)
  have hl : finiteRow D (.finite p) ≤ finiteMass D := by
    let S := insert (RationalPlace.finite p) (finiteRow_support D).toFinset
    have hs : Function.support (finiteRow D) ⊆ ↑S :=
      fun x hx => Finset.mem_insert_of_mem ((finiteRow_support D).mem_toFinset.mpr hx)
    rw [finiteMass,finsum_eq_sum_of_support_subset _ hs]
    exact Finset.single_le_sum (fun t _ => row_nn D t) (Finset.mem_insert_self _ _)
  linarith only [hr,mul_le_mul_of_nonneg_left hl (dp D).le]


theorem small_height (h : C D * D.qPilot.logQ ≤ B + R D) :
    Corollary312Variant (concreteVariantData D) :=
  (exact_criterion D).mpr (h.trans (add_le_add (small_primes D) le_rfl))

theorem constraints (h : ¬ Corollary312Variant (concreteVariantData D)) (t : ℝ) (ht : T D ≤ t) :
    Module.finrank ℚ D.Fmod < ⌈t / (6 * (B + Real.log Real.pi))⌉₊ ∧
    D.ℓ < ⌈Real.exp (t/3)⌉₊ ∧
    ∀ S : Finset Nat.Primes, (∀ p ∈ S, active D p) →
      (∏ p ∈ S, p.val) < ⌈Real.exp (t/3 - d D * (2*B + 2*Real.log Real.pi))⌉₊ := by
  have ho := (obstruction D h).1.trans (obstruction D h).2
  have hn := dp D
  have hπ := pi_pos
  have hB := B_pos
  rw [T] at ht
  refine ⟨?_,?_,?_⟩
  · rw [Nat.lt_ceil,lt_div_iff₀ (by positivity)]
    change d D * _ < _
    linarith only [mul_lt_mul_of_pos_left ((add_le_add (small_primes D) le_rfl).trans_lt ho) hn,ht]
  · rw [Nat.lt_ceil,← Real.log_lt_iff_lt_exp (ep D)]
    linarith only [ht,level_bound D,mul_lt_mul_of_pos_left ho hn,mul_pos hn hπ]
  · intro S ha
    have hp : (0:ℝ) < ∏ p ∈ S, (p.val:ℝ) :=
      Finset.prod_pos (fun p _ => by exact_mod_cast p.2.pos)
    rw [Nat.lt_ceil,Nat.cast_prod,← Real.log_lt_iff_lt_exp hp]
    have hS := size_bound D h S ha
    rw [logRad,T] at hS
    linarith only [ht,hS]

theorem family {n : ℕ} (h : Profile D (3*n))
    (wit : n ≠ 0 → ∃ r : Nat.Primes, Witness D r ∧ 13^(5*n-1) ≤ 2*r.val+1) :
    Corollary312Variant (concreteVariantData D) ∧ Corollary312Variant (concreteVariantDataLit D) := by
  suffices ht : Corollary312Variant (concreteVariantData D) from ⟨ht,to_literal ht⟩
  by_cases hn : n = 0
  · exact first_case h (by omega)
  obtain ⟨r,hw,hr⟩ := wit hn
  have h13 : 13^(3*n+1) ≤ (13:ℕ)^(5*n-1) :=
    Nat.pow_le_pow_right (by omega) (by omega)
  rw [pow_succ] at h13
  exact large_prime h hw (by omega)

/-- Interval form of the common-action question in FiveLaws/Common.lean.
    No countability or finiteness assumption on the observation fibre. -/
theorem shared_iff {X Y : Type*} (read : X → Y) (a b : X → ℝ) :
    (∃ f : Y → ℝ, ∀ x, a x ≤ f (read x) ∧ f (read x) ≤ b x) ↔
    (∀ x y, read x = read y → a x ≤ b y) := by
  constructor
  · rintro ⟨f,h⟩ x y he
    exact (h x).1.trans (he.symm ▸ (h y).2)
  · intro h
    let S := fun y => {r | ∃ x, read x = y ∧ a x = r}
    refine ⟨fun y => sSup (S y),fun x => ?_⟩
    have hm : a x ∈ S (read x) := ⟨x,rfl,rfl⟩
    have hb : ∀ r ∈ S (read x), r ≤ b x := by
      rintro _ ⟨z,hz,rfl⟩
      exact h z x hz
    exact ⟨le_csSup ⟨b x,hb⟩ hm,csSup_le ⟨a x,hm⟩ hb⟩

def need : ℝ := meanDepth D - D.qPilot.absLogQ

theorem need_exact : Corollary312Variant (concreteVariantData D) ↔ need D ≤ V D := by
  rw [need,V,variant_iff_depth,sub_le_iff_le_add]

theorem universal_iff_certificate :
    Cor312VariantHolds ↔
      ∃ f : ℝ → ℝ, ∀ E : InitialThetaData.{0},
        need E ≤ f (V E) ∧ f (V E) ≤ V E := by
  constructor
  · intro h; exact ⟨id,fun E => ⟨(need_exact E).mp (h E),le_rfl⟩⟩
  · rintro ⟨f,h⟩ E
    exact (need_exact E).mpr ((h E).1.trans (h E).2)

theorem no_fixed_readout {Y : Type*} (read : InitialThetaData.{0} → Y) (o : Y)
    (realize : ∀ n : ℕ, ∃ E : InitialThetaData.{0}, Profile E (3*n) ∧ read E = o) :
    ¬ ∃ f : Y → ℝ, ∀ E : InitialThetaData.{0}, need E ≤ f (read E) := by
  rintro ⟨f,h⟩
  have hp : 0 < Real.log 13 := Real.log_pos (by norm_num)
  obtain ⟨n,hn⟩ := exists_nat_gt (f o / Real.log 13)
  obtain ⟨E,he,ho⟩ := realize n
  have hu := h E
  rw [need,pilot he,depth_formula he,ho] at hu
  push_cast at hu
  have hx := (div_lt_iff₀ hp).mp hn
  linarith only [hu,hx,hp,mul_nonneg (Nat.cast_nonneg n) hp.le]

end Iut.Global21
end
#print axioms Iut.Global21.exact_criterion
#print axioms Iut.Global21.volume_exact
#print axioms Iut.Global21.radical
#print axioms Iut.Global21.weighted
#print axioms Iut.Global21.weighted_sufficient
#print axioms Iut.Global21.level_bound
#print axioms Iut.Global21.small_height
#print axioms Iut.Global21.sufficient
#print axioms Iut.Global21.constraints
#print axioms Iut.Global21.family
#print axioms Iut.Global21.shared_iff
#print axioms Iut.Global21.universal_iff_certificate
#print axioms Iut.Global21.no_fixed_readout

/- Finite arithmetic portion of the level-5 family proof.
   The recurrence is straight-line code for g_i = ψ_i (odd i)
   or ψ_i/(2s) (even i), reduced after each step.
   The passage from an arbitrary multiple to one of the eight
   abscissae is in Family.md, not assumed to have been formalized. -/
namespace Iut.Residue21
set_option maxHeartbeats 2500000
set_option maxRecDepth 12000

def eval169 (p t : ℤ) : ℤ :=
  let f := (4*(t^3+1))^2 % p
  let g1 : ℤ := 1
  let g2 : ℤ := 1
  let g3 := (3*t^4 + 12*t) % p
  let g4 := (2*(t^6+20*t^3-8)) % p
  let g5 := (f*g4*g2^3 - g1*g3^3) % p
  let g7 := (g5*g3^3 - f*g2*g4^3) % p
  let g6 := (g3*(g5*g2^2 - g1*g4^2)) % p
  let g8 := (g4*(g6*g3^2 - g2*g5^2)) % p
  let g9 := (f*g6*g4^3 - g3*g5^3) % p
  let g10 := (g5*(g7*g4^2 - g3*g6^2)) % p
  let g11 := (g7*g5^3 - f*g4*g6^3) % p
  let g18 := (g9*(g11*g8^2 - g7*g10^2)) % p
  let g19 := (g11*g9^3 - f*g8*g10^3) % p
  let g12 := (g6*(g8*g5^2 - g4*g7^2)) % p
  let g20 := (g10*(g12*g9^2 - g8*g11^2)) % p
  let g21 := (f*g12*g10^3 - g9*g11^3) % p
  let g13 := (f*g8*g6^3 - g5*g7^3) % p
  let g22 := (g11*(g13*g10^2 - g9*g12^2)) % p
  let g40 := (g20*(g22*g19^2 - g18*g21^2)) % p
  let g41 := (f*g22*g20^3 - g19*g21^3) % p
  let g23 := (g13*g11^3 - f*g10*g12^3) % p
  let g42 := (g21*(g23*g20^2 - g19*g22^2)) % p
  let g43 := (g23*g21^3 - f*g20*g22^3) % p
  let g83 := (g43*g41^3 - f*g40*g42^3) % p
  let g14 := (g7*(g9*g6^2 - g5*g8^2)) % p
  let g24 := (g12*(g14*g11^2 - g10*g13^2)) % p
  let g44 := (g22*(g24*g21^2 - g20*g23^2)) % p
  let g84 := (g42*(g44*g41^2 - g40*g43^2)) % p
  let g85 := (f*g44*g42^3 - g41*g43^3) % p
  let g45 := (f*g24*g22^3 - g21*g23^3) % p
  let g86 := (g43*(g45*g42^2 - g41*g44^2)) % p
  let g169 := (f*g86*g84^3 - g83*g85^3) % p
  g169

def xs : List ℤ := [78,89,26,71,7,84,120,103]
theorem tables :
    eval169 3 0 ≠ 0 ∧ eval169 13 0 ≠ 0 ∧ eval169 11 1 = 1 ∧
    xs.map (eval169 191) = [130,40,143,133,108,85,39,116] ∧
    xs.map (fun t => (eval169 191 t)^38 % 191) = [39,184,184,184,39,109,109,39] := by
  decide +kernel

theorem exclusion :
    ∀ a : Fin 5, ¬ ((2:ℤ)^(2*a.val) % 11 = (eval169 11 1)^2 % 11 ∧
      (2:ℤ)^(38*a.val) % 191 ∈ xs.map (fun t => (eval169 191 t)^38 % 191)) := by
  decide +kernel

#print axioms tables
#print axioms exclusion
end Iut.Residue21

noncomputable section
namespace Iut.Dilute21
open NumberField Wall WallEquiv LocalTheory Origin BlindA BlindB Joint Shift20
open scoped Classical
set_option maxHeartbeats 1000000
def squareSum (n : ℕ) (a : ℝ) := ∑ i ∈ Finset.range n, ((i:ℝ)+1)^2 * a^(i+1)

lemma square_eq (n : ℕ) (a : ℝ) : squareSum n a * (1-a)^3 =
    a*(1+a) - a^(n+1) * (((n:ℝ)*(1-a)+1)^2 + a) := by
  induction n with
  | zero => simp [squareSum]
  | succ n ih =>
    have hs : squareSum (n+1) a = squareSum n a + ((n:ℝ)+1)^2 * a^(n+1) :=
      Finset.sum_range_succ _ _
    rw [hs,add_mul,ih,Nat.cast_succ,pow_succ _ (n+1)]
    ring

lemma diluted (n : ℕ) (a d : ℝ) (ha : 0 ≤ a) (hd : 0 < d)
    (h : a + 1/d ≤ 1) (hn : 2*d^3 ≤ n) : squareSum n a ≤ n := by
  have hh : 0 < 1-a := by linarith only [h,one_div_pos.mpr hd]
  have hp : 1 ≤ d*(1-a) := by
    rw [mul_comm]
    exact (div_le_iff₀ hd).mp (by linarith)
  have hq : 1 ≤ d^3*(1-a)^3 := by
    rw [←mul_pow]
    exact one_le_pow₀ hp
  rw [← mul_le_mul_iff_left₀ (pow_pos hh 3),square_eq]
  have ht : 0 ≤ a^(n+1) * (((n:ℝ)*(1-a)+1)^2 + a) := by positivity
  have hu : a * (1+a) ≤ 2 := by nlinarith only [hh,ha]
  linarith only [hu,ht,hq,mul_le_mul_of_nonneg_right hn (pow_pos hh 3).le]

variable (D : InitialThetaData.{0})
open Sparse21 Global21

lemma share_bound (p : Nat.Primes) (w : EE.loc D p)
    (hg : ¬ IsBadK D (sectPlace D.placeSect w)) :
    share D p + 1/d D ≤ 1 := by
  have hw : 1 / d D ≤ weight D.Fmod (.finite p) w := by
    rw [weight_finite_eq,placeWeight]
    exact div_le_div_of_nonneg_right (by
      exact_mod_cast (show 1 ≤ localDeg D.Fmod (fiberPlace D.Fmod w) from localDeg_pos _ _))
      (dp D).le
  have hs : (∑ v : EE.loc D p, (weight D.Fmod (.finite p) v - bw D p v)) =
      1 - share D p := by rw [Finset.sum_sub_distrib,weight_sum_one,share]
  have ho := Finset.single_le_sum (f := fun v : EE.loc D p => weight D.Fmod (.finite p) v -
        bw D p v) (fun v _ => by
          unfold bw
          split
          · exact sub_nonneg.mpr le_rfl
          · exact sub_nonneg.mpr (weight_pos _ _ _).le) (Finset.mem_univ w)
  rw [hs,bw,if_neg hg,sub_zero] at ho
  linarith only [hw,ho]

theorem large_level (hn : 2*(d D)^3 ≤ nC D)
    (hs : ∀ p : Nat.Primes, 0 < qCost D (.finite p) →
      ∃ w : EE.loc D p, ¬ IsBadK D (sectPlace D.placeSect w)) :
    Corollary312Variant (concreteVariantDataLit D) := by
  apply literal_of_factor D
  intro p hp
  obtain ⟨w,hw⟩ := hs p hp
  have ha : 0 ≤ share D p := by
    refine Finset.sum_nonneg fun v _ => ?_
    unfold bw
    split
    · exact (weight_pos _ _ _).le
    · exact le_rfl
  rw [factor,Fin.sum_univ_eq_sum_range
    (fun j => ((j+1:ℕ):ℝ)^2 * share D p ^ (j+1)) (nC D)]
  push_cast
  exact diluted _ _ _ ha (dp D) (share_bound D p w hw) hn

theorem concentrated_if_failure (hn : 2*(d D)^3 ≤ nC D)
    (h : ¬ Corollary312Variant (concreteVariantDataLit D)) :
    ∃ p : Nat.Primes, 0 < qCost D (.finite p) ∧
      ∀ w : EE.loc D p, IsBadK D (sectPlace D.placeSect w) := by
  by_contra! he
  exact h (large_level D hn he)
end Iut.Dilute21
end
#print axioms Iut.Dilute21.large_level
#print axioms Iut.Dilute21.concentrated_if_failure
