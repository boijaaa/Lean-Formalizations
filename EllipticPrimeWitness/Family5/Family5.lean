import Sets
import Filter
import LevelVolume
import Chain
import Obstruction

/-!
# Family §5 — the consequences of local certificates and a uniform obstruction
The inequalities refer to the concrete and literal LANA variants.
No construction of initial data, nor a general IUT comparison, is assumed here.
-/
noncomputable section
namespace Family.Level
open Family.Balance Iut NumberField Iut.LocalTheory IsDedekindDomain HeightOneSpectrum WithZero
open Iut.Wall Iut.WallEquiv Iut.Global21 Iut.BlindA Iut.BlindB Iut.Origin
open scoped Classical
set_option maxHeartbeats 1800000

section
variable {D : InitialThetaData.{0}} {x : ℚ}
theorem selected_any (k : ℕ) (hj : D.jmod = (x : D.Fmod)) (hs : D.badChars = {13}) :
    (1+(k:ℝ) - (13:ℝ)^k/(D.ℓ:ℝ)) * Real.log 13 ≤ finiteRow D (.finite Shift20.P) := by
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
  have hmin : Local21.score p D.ℓ i ≤ Local21.score p D.ℓ k := by
    by_cases he : k = i
    · rw [he]
    exact (Local21.min_score p.2 hi he).le
  have hcost : 1 + (k:ℝ) - (p.val:ℝ)^k / D.ℓ ≤
      LocalConstruct.logShellRadius (sectPlace D.placeSect v) p := by
    refine le_trans ?_ hpk
    change 1 + (k:ℝ) - (p.val:ℝ)^k / D.ℓ ≤ 1 + (i:ℝ) - (p.val:ℝ)^i/D.ℓ
    have hl := ep D
    have hm : (p.val:ℝ)^i - i*(D.ℓ:ℝ) ≤ (p.val:ℝ)^k - (k:ℝ)*(D.ℓ:ℝ) := by
      unfold Local21.score at hmin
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


theorem fixed_cost :
    (19/5:ℝ) * Real.log 13 ≤ Real.log (131/5) + Real.log 79 / 2 + Real.log 6007 / 2 := by
  have h := Real.log_le_log (by positivity)
    (show (13:ℝ)^38 ≤ (131/5)^10 * 79^5 * 6007^5 by norm_num)
  rw [Real.log_mul (by norm_num) (by norm_num),Real.log_mul (by norm_num) (by norm_num),
      Real.log_pow,Real.log_pow,Real.log_pow,Real.log_pow] at h
  push_cast at h
  linarith only [h]
end

def Both (D : InitialThetaData.{0}) : Prop :=
  Corollary312Variant (concreteVariantData D) ∧
  Corollary312Variant (concreteVariantDataLit D)

variable {D : InitialThetaData.{0}} {m : ℕ}
variable (hm : 0 < m) (hc : m.Coprime 6)
  (hj : D.jmod = (J (T ℚ m) : D.Fmod)) (hs : D.badChars = {13})
  (hH : D.qPilot.logQ = 6*(1+(padicValNat 13 m:ℝ))*Real.log 13)
include hm hc hj hs hH

theorem at_blend {c : ℕ} (hn : NoClass D.ℓ c) : Both D := by
  by_cases hw : padicValNat 13 m ≤ 4
  · exact through_four hm hc hj hs hH hw
  obtain ⟨r,hp,h5,h13,hsize,_,_,hv,hd⟩ :=
    from_no_class D.prime.ℓ_prime D.prime.five_le hn hm hc (by omega)
  exact single_prime hj hs hH hp h5 h13 hv hd hsize

theorem at_single (cert : Single D.ℓ) : Both D := by
  by_cases hw : padicValNat 13 m ≤ 4
  · exact through_four hm hc hj hs hH hw
  obtain ⟨r,⟨hp,h5,h13,hsize,_,_,hv,hd⟩,_⟩ :=
    single_witness D.prime.ℓ_prime D.prime.five_le cert hm hc (by omega)
  exact single_prime hj hs hH hp h5 h13 hv hd hsize

/-- A violation of either inequality needs five simultaneous equations with
    a common level and index. The exponents of 2 may vary independently. -/
theorem necessary (hf : ¬ Both D) :
    5 ≤ padicValNat 13 m ∧
    131^2 * D.ℓ < 5^2 * 13^(2*(padicValNat 13 m+1)) ∧
    ∃ j : ℕ, 0 < j ∧ j.Coprime 6 ∧ m = 13^5*j ∧ FiveAt D.ℓ j := by
  have hw : 5 ≤ padicValNat 13 m := by
    by_contra! h
    exact hf (through_four hm hc hj hs hH (by omega))
  have hf' : ¬ Corollary312Variant (concreteVariantData D) :=
    fun ht => hf ⟨ht, Shift20.to_literal ht⟩
  obtain ⟨j,hj',hc',he⟩ := decompose hm hc hw
  refine ⟨hw,(level_cap hj hs hH hf').2,j,hj',hc',he,?_⟩
  by_contra hn
  obtain ⟨r,hp,h5,h13,hv,hd,heven,hsize⟩ :=
    block D.prime.ℓ_prime D.prime.five_le hm hc he hn
  haveI : Fact (Nat.Prime 79) := ⟨by norm_num⟩
  haveI : Fact (Nat.Prime 6007) := ⟨by norm_num⟩
  obtain ⟨v1,o1⟩ := pole79 hm hc
  obtain ⟨v2,o2⟩ := pole6007 hm hc
  have h79 : r ≠ 79 := by rintro rfl; exact o1 heven
  have h6007 : r ≠ 6007 := by rintro rfl; exact o2 heven
  exact hf (fourth_block hj hs hH v1 o1 v2 o2 hp h5 h13 h79 h6007 hv hd hsize)

/-- One possible target for the outstanding arithmetic problem. -/
theorem from_five (cert : ∀ j : ℕ, 0 < j → j.Coprime 6 → ¬ FiveAt D.ℓ j) :
    Both D := by
  by_contra hf
  obtain ⟨_,_,j,hj',hc',_,he⟩ := necessary hm hc hj hs hH hf
  exact cert j hj' hc' he

theorem above_cap (hl : 5^2 * 13^(2*(padicValNat 13 m+1)) ≤ 131^2 * D.ℓ) :
    Both D := by
  by_contra hf
  exact not_lt.mpr hl (necessary hm hc hj hs hH hf).2.1

/-- At fixed w, a sharper level bound, linear in 13^w instead of its square. -/
theorem sharp_cap (hf : ¬ Both D) :
    5 ≤ padicValNat 13 m ∧ 4 * D.ℓ < 5 * 13^(padicValNat 13 m - 3) := by
  have hw := (necessary hm hc hj hs hH hf).1
  refine ⟨hw,?_⟩
  by_contra! h
  haveI : Fact (Nat.Prime 79) := ⟨by norm_num⟩
  haveI : Fact (Nat.Prime 6007) := ⟨by norm_num⟩
  obtain ⟨v1,o1⟩ := pole79 hm hc
  obtain ⟨v2,o2⟩ := pole6007 hm hc
  have hp : Real.log 79/2 ≤ finiteRow D (.finite p79) := by
    simpa [p79] using odd_row hj p79.2 (by decide) v1 o1
  have hq : Real.log 6007/2 ≤ finiteRow D (.finite p6007) := by
    simpa [p6007] using odd_row hj p6007.2 (by decide) v2 o2
  have hrow := rows D {Shift20.P,p79,p6007} (by simp [Shift20.P,p79,p6007])
  have hne : Shift20.P ∉ ({p79,p6007} : Finset Nat.Primes) := by decide +kernel
  have hne' : p79 ≠ p6007 := by decide +kernel
  rw [Finset.sum_insert hne, Finset.sum_pair hne'] at hrow
  let k := padicValNat 13 m - 3
  have he : (k:ℝ)+3 = (padicValNat 13 m:ℝ) := by
    exact_mod_cast (show k+3 = padicValNat 13 m by unfold k; omega)
  have h' : 5 * (13:ℝ)^k ≤ 4 * (D.ℓ:ℝ) := by exact_mod_cast h
  have hdiv : (13:ℝ)^k / (D.ℓ:ℝ) ≤ 4/5 := by
    rw [div_le_iff₀ (ep D)]
    linarith only [h']
  have hlog := Real.log_pos (by norm_num : (1:ℝ) < 13)
  have cost := mul_le_mul_of_nonneg_right (C_lt D).le
    (show 0 ≤ 6*(1+(padicValNat 13 m:ℝ))*Real.log 13 by positivity)
  have good : Corollary312Variant (concreteVariantData D) := by
    apply (exact_criterion D).2
    rw [hH]
    linarith only [cost,hrow,hp,hq,offset D,fixed_cost,selected_any k hj hs,
      mul_le_mul_of_nonneg_right hdiv hlog.le,congrArg (fun x : ℝ => x * Real.log 13) he]
  exact hf ⟨good,Shift20.to_literal good⟩

theorem large_level (h : 5*13^(padicValNat 13 m - 3) ≤ 4*D.ℓ) : Both D := by
  by_contra hf
  exact not_lt.mpr h (sharp_cap hm hc hj hs hH hf).2

theorem through_five_large (hw : padicValNat 13 m ≤ 5) (hl : 212 ≤ D.ℓ) : Both D := by
  by_contra hf
  obtain ⟨hw',h⟩ := sharp_cap hm hc hj hs hH hf
  rw [show padicValNat 13 m - 3 = 2 by omega] at h
  norm_num at h
  omega

/-- A finite disjunction with no extra arithmetic hypotheses. -/
theorem certified (hl : D.ℓ = 5 ∨ D.ℓ = 7 ∨ D.ℓ = 11 ∨ D.ℓ = 17 ∨ D.ℓ = 19 ∨ D.ℓ = 23 ∨ D.ℓ = 37 ∨ D.ℓ = 43 ∨ D.ℓ = 73 ∨ D.ℓ = 89) : Both D := by
  rcases hl with h | h | h | h | h | h | h | h | h | h
  · exact at_level_five hm hc hj hs hH h
  · exact at_blend hm hc hj hs hH (c:=5) (by rw [h]; exact clean7)
  · exact at_blend hm hc hj hs hH (c:=6) (by rw [h]; exact clean11)
  · exact at_blend hm hc hj hs hH (c:=0) (by rw [h]; exact clean17)
  · exact at_blend hm hc hj hs hH (c:=1) (by rw [h]; exact clean19)
  · exact at_blend hm hc hj hs hH (c:=14) (by rw [h]; exact clean23)
  · exact at_blend hm hc hj hs hH (c:=15) (by rw [h]; exact clean37)
  · exact at_blend hm hc hj hs hH (c:=2) (by rw [h]; exact clean43)
  · exact at_blend hm hc hj hs hH (c:=49) (by rw [h]; exact clean73)
  · exact at_blend hm hc hj hs hH (c:=8) (by rw [h]; exact clean89)

/-- A finite level range suffices for each fixed maximum shift. -/
theorem cover (cutoff bound : ℕ)
    (hl13 : D.ℓ ≠ 13)
    (hw : padicValNat 13 m ≤ cutoff)
    (hcst : 5 * 13^(cutoff - 3) < 4 * (bound + 1))
    (cert : ∀ l : ℕ, l.Prime → 5 ≤ l → l ≠ 13 → l ≤ bound →
       ∀ j : ℕ, 0 < j → j.Coprime 6 → ¬ FiveAt l j) : Both D := by
  by_contra hf
  have hcap := (sharp_cap hm hc hj hs hH hf).2
  have hpow := Nat.pow_le_pow_right (by decide : 0 < 13)
    (show padicValNat 13 m - 3 ≤ cutoff - 3 by omega)
  have hle : D.ℓ ≤ bound := by omega
  exact hf (from_five hm hc hj hs hH
    (cert _ D.prime.ℓ_prime D.prime.five_le hl13 hle))

/-- This last theorem states the interface to the external certificate files.
    It does not supply the finite range hypothesis. -/
theorem seven_from_certificates
    (hl13 : D.ℓ ≠ 13) (hw : padicValNat 13 m ≤ 7)
    (cert : ∀ l : ℕ, l.Prime → 5 ≤ l → l ≠ 13 → l ≤ 35701 →
       ∀ j : ℕ, 0 < j → j.Coprime 6 → ¬ FiveAt l j) : Both D :=
  cover hm hc hj hs hH 7 35701 hl13 hw (by decide) cert

end Family.Level
end
#print axioms Family.Level.at_blend
#print axioms Family.Level.at_single
#print axioms Family.Level.necessary
#print axioms Family.Level.from_five
#print axioms Family.Level.above_cap

#print axioms Family.Level.selected_any
#print axioms Family.Level.sharp_cap
#print axioms Family.Level.large_level
#print axioms Family.Level.through_five_large
#print axioms Family.Level.certified
#print axioms Family.Level.cover
#print axioms Family.Level.seven_from_certificates
