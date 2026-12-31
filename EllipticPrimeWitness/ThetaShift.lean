/- ThetaShift, Lean 4.32.0. LANA 684d7466511692c69f7c5fe4e5a206d55c694320.
   Import PoleLedger from the same directory. No unconditional 3.12 is asserted. -/
import PoleLedger
import Iut.Concrete.Literal
import Iut.Concrete.Existence


noncomputable section
namespace Iut.Shift20
open NumberField Wall WallEquiv LocalTheory Origin BlindA BlindB Joint Scope17
open scoped Classical
variable (D : InitialThetaData.{0})

def P : Nat.Primes := ⟨13, by decide⟩

structure Profile (k : ℕ) : Prop where
  level : D.ℓ = 5
  only13 : D.badChars = {13}
  selected : ∀ w : EE.loc D P, IsBadK D (sectPlace D.placeSect w)
  unram : ∀ (v : FinitePlace D.F), v ∈ badPlacesOver D.F D.E D.VBad → ramIdx D.F v = 1
  tame : ∀ w : EE.loc D P, ramIdx D.Kt (sectPlace D.placeSect w) ≤ 11
  ord : ∀ (v : FinitePlace D.F) (hv : v ∈ badPlacesOver D.F D.E D.VBad),
    D.qOrder v hv = 6 + 10*k

variable {D} {k : ℕ} (h : Profile D k)
include h

theorem shift_dvd : 3 ∣ k := by
  obtain ⟨u, hu⟩ := D.global.bad_nonempty
  obtain ⟨v,hv,_⟩ := exists_liesOver_of_isBadPlace D.E D.prime.torsionField
    (show IsBadK D (D.V.sectFin u) from ⟨u,hu,D.V.sectFin_liesOver u⟩)
  have hd := D.six_dvd_qOrder17 v hv
  rw [h.ord] at hd
  omega

theorem size : nC D = 2 := by
  unfold nC
  rw [h.level]

def depth (k j : ℕ) : ℝ := if j = 0 then k else 4*(k:ℝ) + 2
def residue (j : ℕ) : ℝ := if j = 0 then 3/5 else 2/5

theorem values (i : Fin (nC D)) (w : EE.loc D P) :
    (rootDepth D i P w : ℝ) = depth k i.val ∧
    rootRate D i P w - (rootDepth D i P w : ℝ) = residue i.val := by
  obtain ⟨v,hv,hv'⟩ := EE.above_bad D P w (h.selected w)
  rw [rootDepth_eq_floor D i P w (by decide) (h.tame w),
    EE.rate_eq D i P w v hv hv', h.ord, EE.den, h.level, h.unram v hv]
  have hi := i.isLt
  have hs := size h
  rcases (show i.val = 0 ∨ i.val = 1 by omega) with hz|hz
  · rw [hz]
    have e : ⌊(((0+1)^2 : ℕ) : ℝ) * (↑(6+10*k : ℕ)) / ↑(2*5*1 : ℕ)⌋ = (k:ℤ) := by
      apply Int.floor_eq_iff.mpr
      norm_num
      constructor <;> linarith
    rw [e]
    norm_num [residue, depth]
    ring
  · rw [hz]
    have e : ⌊(((1+1)^2 : ℕ) : ℝ) * (↑(6+10*k : ℕ)) / ↑(2*5*1 : ℕ)⌋ = 4*(k:ℤ)+2 := by
      apply Int.floor_eq_iff.mpr
      norm_num
      constructor <;> linarith
    rw [e]
    norm_num [residue, depth]
    ring

theorem ind2 (i : Fin (nC D)) (c : InitialThetaData.Lab (nC D) i → EE.loc D P) :
    ind2Term D i P c = residue i.val * Real.log 13 := by
  rw [ind2Term_exact, (values h i _).2]
  norm_num [P]

theorem none_of_other (p : Nat.Primes) (hp : RationalPlace.finite p ≠ .finite P) :
    p.val ∉ D.badChars := by
  rw [h.only13, Finset.mem_singleton]
  exact fun hm => hp (congrArg RationalPlace.finite (Subtype.ext hm))

theorem gap_i (i : Fin (nC D)) :
    (∑ᶠ v, gapHullAt D i v) = residue i.val * Real.log 13 := by
  rw [finsum_eq_single _ (.finite P) ?_, gapHullAt_single]
  · simp_rw [(values h i _).2]
    rw [← Finset.sum_mul,weight_sum_one,one_mul]
    norm_num [P]
  · intro t ht
    cases t with
    | finite p => exact gapHullAt_eq_zero D i p (none_of_other h _ ht)
    | infinite => rfl

theorem depth_i (i : Fin (nC D)) :
    (∑ᶠ v, depthAt D i v) = depth k i.val * Real.log 13 := by
  rw [finsum_eq_single _ (.finite P) ?_, depthAt]
  · simp_rw [(values h i _).1]
    rw [← Finset.sum_mul,weight_sum_one,one_mul]
    norm_num [P]
  · intro t ht
    cases t with
    | finite p => exact depthAt_zero D i p (none_of_other h _ ht)
    | infinite => rfl

theorem gap_formula : gap D = Real.log 13 / 2 := by
  rw [gap_eq]
  simp_rw [gap_i h]
  rw [Fin.sum_univ_eq_sum_range (fun j => residue j * Real.log 13), size h]
  norm_num [Finset.sum_range_succ,residue]
  ring

theorem depth_formula : meanDepth D = (5*(k:ℝ)+2)/2 * Real.log 13 := by
  rw [meanDepth]
  simp_rw [depth_i h]
  rw [Fin.sum_univ_eq_sum_range (fun j => depth k j * Real.log 13), size h]
  norm_num [Finset.sum_range_succ,depth]
  ring

theorem pilot : D.qPilot.absLogQ = ((k:ℝ) + 3/5) * Real.log 13 := by
  have e := meanDepth_eq D
  rw [gap_formula h, depth_formula h, size h] at e
  norm_num [sFactor,Finset.sum_range_succ] at e
  linarith only [e]

theorem exact_target :
    Corollary312Variant (concreteVariantData D) ↔
      (3*(k:ℝ)/2 + 2/5) * Real.log 13 ≤ logVol D (hullOf D (vcI D)) := by
  rw [variant_iff_depth, pilot h, depth_formula h]
  constructor <;> intro hx <;> linarith only [hx]

theorem mass_eq : mass D = Real.log 13 := by
  rw [mass, finsum_eq_single _ (.finite P) ?_,massAt]
  · simp_rw [if_pos (h.selected _)]
    rw [← Finset.sum_mul,weight_sum_one,one_mul]
    norm_num [P]
  · intro t ht
    cases t with
    | finite p =>
      apply Finset.sum_eq_zero
      intro w _
      have hh : ¬ IsBadK D (sectPlace D.placeSect w) := by
        intro hw
        obtain ⟨v,hv,hl⟩ := EE.above_bad D p w hw
        have hv' := D.bad_residueChar_mem v hv
        apply none_of_other h p ht
        have hr := residueChar_sectPlace D.placeSect w
        have he := residueChar_eq_of_liesOver hl
        rwa [← hr,he]
      rw [if_neg hh,mul_zero]
    | infinite => rfl

theorem first_case (hz : k = 0) : Corollary312Variant (concreteVariantData D) := by
  apply (exact_target h).mpr
  have ht := global_volume_lower D
  rw [size h, mass_eq h] at ht
  rw [hz]
  norm_num at ht ⊢
  linarith only [ht, Real.log_pos (show (1:ℝ) < 13 by norm_num)]

end Iut.Shift20
end

noncomputable section
namespace Iut.Shift20
open NumberField Wall WallEquiv LocalTheory Origin BlindA BlindB Joint Scope17 Scout18 Bridge19
open scoped Classical
variable {D : InitialThetaData.{0}} {k : ℕ}

/-- A rational prime outside the selected set at which every moduli place
    has a pole of order prime to 5. No assumption about the volume itself. -/
structure Witness (D : InitialThetaData.{0}) (r : Nat.Primes) : Prop where
  large : 5 ≤ r.val
  other : r ≠ P
  polar : ∀ w : EE.loc D r, 1 < (fiberPlace D.Fmod w).maximalIdeal.valuation D.Fmod D.jmod
  indiv : ∀ w : EE.loc D r, ¬ (5:ℤ) ∣ Scout18.ordAt (fiberPlace D.Fmod w) D.jmod

theorem pole_local (h : Profile D k) {r : Nat.Primes} (b : Witness D r) :
    3/5 * Real.log r ≤ poleAt D (.finite r) := by
  rw [poleAt]
  calc
    _ = ∑ w : EE.loc D r, weight D.Fmod (.finite r) w * (3/5 * Real.log r) := by
      rw [← Finset.sum_mul,weight_sum_one,one_mul]
    _ ≤ _ := by
      refine Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right ?_ (Real.log_pos (by exact_mod_cast r.2.one_lt)).le)
        (weight_pos _ _ _).le
      have hg : ¬ IsBadK D (sectPlace D.placeSect w) := by
        intro hw
        obtain ⟨v,hv,hl⟩ := EE.above_bad D r w hw
        apply none_of_other h r (fun eq => b.other (RationalPlace.finite.inj eq))
        rw [← residueChar_sectPlace D.placeSect w, residueChar_eq_of_liesOver hl]
        exact D.bad_residueChar_mem v hv
      unfold Bridge19.pole
      dsimp only
      rw [if_pos b.large,if_neg hg,if_neg (not_le.mpr (b.polar w)),h.level]
      push_cast
      rw [if_pos (b.indiv w)]
      split <;> norm_num


theorem poles (h : Profile D k) (S : Finset Nat.Primes)
    (b : ∀ r ∈ S, Witness D r) :
    3/5 * Real.log (∏ r ∈ S, (r.val:ℝ)) ≤ poleSum D := by
  have hn : ∀ r ∈ S, (r.val:ℝ) ≠ 0 := fun r _ => by exact_mod_cast r.2.ne_zero
  rw [Real.log_prod hn,Finset.mul_sum]
  let T := S.image RationalPlace.finite
  let U := T ∪ (pole_support D).toFinset
  have hs : Function.support (poleAt D) ⊆ ↑U := fun x hx =>
    Finset.mem_union_right _ ((pole_support D).mem_toFinset.mpr hx)
  rw [poleSum, finsum_eq_sum_of_support_subset _ hs]
  calc
    _ ≤ ∑ r ∈ S, poleAt D (.finite r) :=
      Finset.sum_le_sum fun r hr => pole_local h (b r hr)
    _ = ∑ w ∈ T, poleAt D w := by
      rw [show T = S.image RationalPlace.finite from rfl,Finset.sum_image]
      exact fun _ _ _ _ e => RationalPlace.finite.inj e
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_union_left)
      (fun w _ _ => poleAt_nonneg D w)

theorem large_product (h : Profile D k) (S : Finset Nat.Primes) (b : ∀ r ∈ S, Witness D r)
    (hr : 13^k ≤ ∏ r ∈ S, r.val) : Corollary312Variant (concreteVariantData D) := by
  have hl : (k:ℝ) * Real.log 13 ≤ Real.log (∏ r ∈ S, (r.val:ℝ)) := by
    rw [← Real.log_pow]
    exact Real.log_le_log (by positivity) (by exact_mod_cast hr)
  apply (exact_target h).mpr
  refine le_trans ?_ (budget_le D)
  have hi := improved_ge D
  rw [jointBudget, mass_eq h, size h] at hi
  rw [budget,meanLabels,size h]
  norm_num at hi ⊢
  have hp := Real.log_pos (show (1:ℝ) < Real.pi by linarith only [Real.pi_gt_three])
  linarith only [hi, poles h S b, hl, hp, Real.log_pos (show (1:ℝ) < 2 by norm_num),
    Real.log_pos (show (1:ℝ) < 13 by norm_num)]


theorem large_prime (h : Profile D k) {r : Nat.Primes} (b : Witness D r)
    (hr : 13^k ≤ r.val) : Corollary312Variant (concreteVariantData D) := by
  exact large_product h {r} (by simpa using b) (by simpa using hr)

theorem to_literal (ht : Corollary312Variant (concreteVariantData D)) :
    Corollary312Variant (concreteVariantDataLit D) := ht.trans D.rhs_le_rhsLit

end Iut.Shift20
end


noncomputable section
namespace Iut.Shift20
open NumberField Wall WallEquiv LocalTheory Origin BlindA BlindB Joint Scope17
open scoped Classical
variable (D : InitialThetaData.{0})

/-- Divide out the forced factor of two before separating residues. -/
theorem even_residues (v : FinitePlace D.F) (hv : v ∈ badPlacesOver D.F D.E D.VBad) :
    nC D * (nC D+1) ≤ ∑ i : Fin (nC D), ((i.val+1)^2*D.qOrder v hv)%EE.den D v := by
  obtain ⟨a,ha⟩ := dvd_trans (by decide : 2 ∣ 6) (D.six_dvd_qOrder17 v hv)
  have cp := (D.coprime_qOrder v hv).of_dvd_right (show a ∣ D.qOrder v hv by
    rw [ha]; exact dvd_mul_left _ _)
  have h5 : 5 ≤ D.ℓ := D.prime.five_le
  have hs := EE.residue_sum D.prime.ℓ_prime (dvd_mul_right D.ℓ (ramIdx D.F v)) cp
    (show 2 * nC D < D.ℓ by unfold nC; omega)
  rw [Finset.mul_sum] at hs
  apply hs.trans_eq
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [ha, EE.den, mul_assoc 2, mul_left_comm _ 2 a,Nat.mul_mod_mul_left]

theorem even_cost (p : Nat.Primes) (w : EE.loc D p) (v : FinitePlace D.F)
    (hw : FinitePlace.LiesOver (sectPlace D.placeSect w) v)
    (hv : v ∈ badPlacesOver D.F D.E D.VBad) :
    2 * ((nC D : ℝ) * ((nC D : ℝ)+1) / (2 * EE.den D v)) ≤
    ∑ i : Fin (nC D), (rootRate D i p w - (EE.topDigit D i v hv : ℝ)) := by
  have hd : (0:ℝ) < EE.den D v := by exact_mod_cast EE.den_pos D v
  rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
  have he : (nC D : ℝ) * ((nC D : ℝ)+1) ≤
      ∑ i : Fin (nC D), ((((i.val+1)^2*D.qOrder v hv)%EE.den D v : ℕ) : ℝ) := by
    exact_mod_cast even_residues D v hv
  simp_rw [← EE.remainder_eq D p w v hv hw] at he
  rw [← Finset.sum_mul] at he
  linarith only [he]

theorem point (p : Nat.Primes) (w : EE.loc D p) :
    (2 * (nC D : ℝ)) * EE.allowance D p w ≤ residueAt D p w := by
  have hp := (Real.log_pos (show (1:ℝ) < p by exact_mod_cast p.2.one_lt)).le
  by_cases h : IsBadK D (sectPlace D.placeSect w)
  · have hh := (EE.above_bad D p w h).choose_spec
    rw [EE.allowance,dif_pos h, residueAt, ← Finset.sum_mul,← mul_assoc, mul_assoc 2,← mul_div_assoc]
    apply mul_le_mul_of_nonneg_right _ hp
    refine (even_cost D p w _ hh.2 hh.1).trans ?_
    apply le_of_eq
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold Int.fract
    rw [← show (EE.topDigit D i _ hh.1 : ℤ) = ⌊rootRate D i p w⌋ from
      EE.topDigit_eq D i p w _ hh.1 hh.2,Int.cast_natCast]
  · rw [EE.allowance,dif_neg h,mul_zero]
    exact Finset.sum_nonneg fun i _ => mul_nonneg (Int.fract_nonneg _) hp


theorem twice : 2 * EE.guaranteed D ≤ residueMean D := by
  have hp : (0:ℝ) < nC D := by exact_mod_cast nC_pos D
  rw [residueMean, le_div_iff₀ hp, mul_right_comm, EE.guaranteed, Finset.mul_sum]
  refine Finset.sum_le_sum fun q _ => ?_
  rw [EE.primeBound,Finset.mul_sum]
  refine Finset.sum_le_sum fun w _ => ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (point D _ w) (weight_pos _ _ _).le

theorem twice_gap : 2 * EE.guaranteed D ≤ gap D :=
  (twice D).trans (sandwich D).2

def newLimit : ℝ :=
  (2*(D.ℓ:ℝ)) * (Bridge19.budget D + 2 * EE.guaranteed D) / (sFactor (nC D) - 1)

theorem strictly_better : Bridge19.limit D < newLimit D := by
  have hl : (0:ℝ) < D.ℓ := by exact_mod_cast D.prime.ℓ_prime.pos
  apply div_lt_div_of_pos_right _ (sub_pos.mpr D.one_lt_wallS)
  apply mul_lt_mul_of_pos_left _ (by positivity)
  linarith only [EE.guaranteed_pos D]

theorem newLimit_le : newLimit D ≤ ceiling312 D := by
  apply div_le_div_of_nonneg_right _ (sub_nonneg.mpr D.one_lt_wallS.le)
  exact mul_le_mul_of_nonneg_left (add_le_add (Bridge19.budget_le D)
    (twice_gap D)) (by positivity)

theorem improved312 (h : D.qPilot.logQ ≤ newLimit D) :
    Corollary312Variant (concreteVariantData D) := by
  apply (Scope17.target D 0).mpr
  rw [Scope17.rest,Source17.conservation]
  exact h.trans (newLimit_le D)

theorem remaining :
    Corollary312Variant (concreteVariantData D) ↔
    (sFactor (nC D) - 1) * D.qPilot.absLogQ - (Bridge19.budget D + 2 * EE.guaranteed D)
      ≤ (logVol D (hullOf D (vcI D)) - Bridge19.budget D) + (gap D - 2 * EE.guaranteed D) := by
  rw [variant_iff_depth,meanDepth_eq]
  constructor <;> intro hx <;> linarith only [hx]

end Iut.Shift20
end

noncomputable section
namespace Iut.Shift20

def a6 {K : Type*} [Field K] (t : K) := -2*(t^6+20*t^3-8)
def b6 {K : Type*} [Field K] (t : K) := t^3 * (t^3-8)^3

theorem discriminant6 {K : Type*} [Field K] (t : K) :
    16*b6 t^2*(a6 t^2-4*b6 t) = 4096*t^6*(t^3-8)^6*(1+t^3)^3 := by
  unfold a6 b6
  ring

theorem quadratic6 {K : Type*} [Field K] (t s : K) (hs : s^2 = t^3+1) :
    a6 t^2-4*b6 t = (16*s^3)^2 := by
  rw [mul_pow,← pow_mul,show 3*2 = 2*3 by decide,pow_mul,hs]
  unfold a6 b6
  ring

theorem c4_6 {K : Type*} [Field K] (t : K) :
    16*(a6 t^2-3*b6 t) = 16*(4+t^3)*(64+48*t^3+228*t^6+t^9) := by
  unfold a6 b6
  ring

def u (n : ℕ) : ℕ := if n % 3 = 0 then 1 else if n % 3 = 1 then 31 else 7
def mult (n : ℕ) := 13^(5*n) * u n

theorem mult_mod (n : ℕ) : mult n % 18 = 1 := by
  have hpow (m : ℕ) : (13^15)^m % 18 = 1 := by
    rw [Nat.pow_mod]
    norm_num
  have hn : 5*n = 15*(n / 3) + 5*(n % 3) := by omega
  unfold mult
  rw [hn,pow_add,pow_mul, mul_assoc, Nat.mul_mod, hpow]
  unfold u
  rcases (show n%3=0 ∨ n%3=1 ∨ n%3=2 by omega) with hz|hz|hz <;> rw [hz] <;> decide

theorem mult_factor (n : ℕ) : 13^(5*n) ∣ mult n ∧ ¬ 13^(5*n+1) ∣ mult n := by
  unfold mult
  refine ⟨dvd_mul_right _ _, ?_⟩
  rw [pow_succ,Nat.mul_dvd_mul_iff_left (by positivity : 0 < 13^(5*n))]
  unfold u
  split_ifs <;> decide

theorem valuation_case (n : ℕ) :
    6*(1+5*n) = 6+10*(3*n) ∧ Nat.Coprime 5 (6*(1+5*n)) := by
  refine ⟨by omega, Nat.prime_five.coprime_iff_not_dvd.mpr ?_⟩
  omega

theorem weak_bound_short (k : ℕ) (hk : 3 ≤ k) :
    Real.log 13 + 5/4 * Real.log 2 + 5/2 * Real.log Real.pi <
    (3*(k:ℝ)/2+2/5) * Real.log 13 := by
  have hp := Real.log_pos (show (1:ℝ) < 13 by norm_num)
  have h2 := Real.log_le_log (by norm_num : (0:ℝ)<2) (by norm_num : (2:ℝ) ≤ 13)
  have hpi := Real.log_le_log Real.pi_pos (show Real.pi ≤ 13 by linarith only [Real.pi_lt_four])
  have h3 : (3:ℝ) ≤ k := by exact_mod_cast hk
  linarith only [hp,h2,hpi,mul_le_mul_of_nonneg_right h3 hp.le]

end Iut.Shift20
end

noncomputable section
namespace Iut.Shift20
open NumberField WeierstrassCurve OrbicurveDataSection
open scoped Classical

variable {F : Type} [Field F] [NumberField F] {E : WeierstrassCurve F} [E.IsElliptic]
variable {Fbar : Type} [Field Fbar] [Algebra F Fbar] [IsAlgClosure F Fbar]
variable {T : Set (FinitePlace ↥(fieldOfModuli F E))}
variable (g : IsInitialThetaGlobalData F E Fbar T) (p : AdmissiblePrimeData F E Fbar T)

/-- Conditional construction of the remaining record fields, also at level five.
    The basic data (a)-(c) and avoidance of exceptional j are inputs. -/
def complete (hj : ∀ c ∈ AffOrbicurve.excJ, E.j ≠ (c : F)) :
    InitialThetaData.{0} := by
  have h5 := p.five_le
  let tf : TateFamily E p.torsionField p.ℓ T :=
    tateFamilyOfTorsion E p.torsionField p.ℓ
      (fun v hv => by obtain ⟨n,hn⟩ := g.bad_odd v hv; omega)
      g.bad_multiplicative p.ℓ_prime (by omega)
      p.TK le_rfl ((sq p.ℓ).symm.le.trans p.card_TK.symm.le)
  exact { F := F, Fbar := Fbar, E := E, VBad := T, global := g, prime := p,
          orb := p.orbicurveData hj, localData := p.localThetaData tf hj }

theorem level_preserved (hj : ∀ c ∈ AffOrbicurve.excJ, E.j ≠ (c : F)) :
    (complete g p hj).ℓ = p.ℓ := rfl

end Iut.Shift20
end

namespace Iut.Shift20
open Wall WallEquiv

def sample : Finset Nat.Primes :=
  {⟨59, by norm_num⟩,
   ⟨67, by norm_num⟩,
   ⟨89, by norm_num⟩,
   ⟨103, by norm_num⟩,
   ⟨137, by norm_num⟩,
   ⟨173, by norm_num⟩,
   ⟨211, by norm_num⟩,
   ⟨223, by norm_num⟩,
   ⟨241, by norm_num⟩,
   ⟨271, by norm_num⟩,
   ⟨281, by norm_num⟩,
   ⟨293, by norm_num⟩,
   ⟨331, by norm_num⟩,
   ⟨379, by norm_num⟩,
   ⟨419, by norm_num⟩,
   ⟨421, by norm_num⟩,
   ⟨443, by norm_num⟩,
   ⟨463, by norm_num⟩,
   ⟨487, by norm_num⟩,
   ⟨547, by norm_num⟩,
   ⟨569, by norm_num⟩,
   ⟨571, by norm_num⟩,
   ⟨619, by norm_num⟩,
   ⟨631, by norm_num⟩,
   ⟨659, by norm_num⟩,
   ⟨691, by norm_num⟩,
   ⟨727, by norm_num⟩,
   ⟨929, by norm_num⟩,
   ⟨997, by norm_num⟩,
   ⟨1019, by norm_num⟩,
   ⟨1093, by norm_num⟩,
   ⟨1109, by norm_num⟩,
   ⟨1201, by norm_num⟩,
   ⟨1301, by norm_num⟩,
   ⟨1399, by norm_num⟩,
   ⟨1409, by norm_num⟩,
   ⟨1621, by norm_num⟩,
   ⟨1663, by norm_num⟩,
   ⟨1733, by norm_num⟩,
   ⟨1831, by norm_num⟩}

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2000000 in
theorem sample_size : 13^96 ≤ ∏ r ∈ sample, r.val := by
  decide +kernel

theorem sample312 {D : InitialThetaData.{0}} {k : ℕ} (h : Profile D k)
    (hk : k ≤ 96) (b : ∀ r ∈ sample, Witness D r) :
    Corollary312Variant (concreteVariantData D) ∧
    Corollary312Variant (concreteVariantDataLit D) := by
  have ht := large_product h sample b
    ((Nat.pow_le_pow_right (by decide : 0 < 13) hk).trans sample_size)
  exact ⟨ht,to_literal ht⟩

end Iut.Shift20

#print axioms Iut.Shift20.complete
#print axioms Iut.Shift20.shift_dvd
#print axioms Iut.Shift20.size
#print axioms Iut.Shift20.values
#print axioms Iut.Shift20.ind2
#print axioms Iut.Shift20.none_of_other
#print axioms Iut.Shift20.gap_i
#print axioms Iut.Shift20.depth_i
#print axioms Iut.Shift20.gap_formula
#print axioms Iut.Shift20.depth_formula
#print axioms Iut.Shift20.pilot
#print axioms Iut.Shift20.exact_target
#print axioms Iut.Shift20.mass_eq
#print axioms Iut.Shift20.first_case
#print axioms Iut.Shift20.pole_local
#print axioms Iut.Shift20.poles
#print axioms Iut.Shift20.large_product
#print axioms Iut.Shift20.large_prime
#print axioms Iut.Shift20.to_literal
#print axioms Iut.Shift20.even_residues
#print axioms Iut.Shift20.even_cost
#print axioms Iut.Shift20.point
#print axioms Iut.Shift20.twice
#print axioms Iut.Shift20.twice_gap
#print axioms Iut.Shift20.strictly_better
#print axioms Iut.Shift20.newLimit_le
#print axioms Iut.Shift20.improved312
#print axioms Iut.Shift20.remaining
#print axioms Iut.Shift20.discriminant6
#print axioms Iut.Shift20.quadratic6
#print axioms Iut.Shift20.c4_6
#print axioms Iut.Shift20.mult_mod
#print axioms Iut.Shift20.mult_factor
#print axioms Iut.Shift20.valuation_case
#print axioms Iut.Shift20.weak_bound_short
#print axioms Iut.Shift20.level_preserved
#print axioms Iut.Shift20.sample_size
#print axioms Iut.Shift20.sample312
