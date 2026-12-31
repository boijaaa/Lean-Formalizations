/- PoleLedger. Lean 4.32.0 with LANA 684d7466511692c69f7c5fe4e5a206d55c694320.
   NormGrid is included below. The new results start at PoleLedger module Pole.
   Original LANA and adapted results retain their source credits. Conditional applications only. -/
/- NormGrid, Lean 4.32.0. LANA 684d7466511692c69f7c5fe4e5a206d55c694320.
   Independent exterior estimates and conditional implications. -/
import Mathlib.LinearAlgebra.Lagrange
/- CurveShift.lean, Lean 4.32.0. LANA 684d7466511692c69f7c5fe4e5a206d55c694320. -/
import Iut.Arakelov.QPilot
import Iut.NumberTheory.SixExponentials.LogPrimes
import Iut.Tripod.StableOdd
import Iut.Tripod.TwoAdic
import Mathlib.AlgebraicGeometry.EllipticCurve.ModelsWithJ
/- ThetaJoint. Tested against LANA 684d7466511692c69f7c5fe4e5a206d55c694320. Older headers credit source snapshots. -/
/- EE v0.15 and the LANA Ind2 bound, Lean 4.32.0.
   Epistemic-Exoskeleton 8797b1a0545fe4c415f3dfd027956053dce00549
   LANA 2a0dc7ab2249ef2e2a156e50760d0bf9e43944a1
   Quantitative lower bound and conditional tests, not a complete proof of 3.12.
   See accompanying licenses. -/
/- Ind2 in the LANA concrete model (2a0dc7ab), Lean 4.32.0.
   Part of the tensor inclusion proof adapts the LANA Project ShellBound.lean.
   Copyright (c) 2026 LANA Project, Apache License 2.0. See accompanying LICENSE-LANA.
   No assertion of Corollary 3.12. -/
import Iut.WallEquiv.Gap
import Iut.WallEquiv.VcI
import Iut.Reconstruction.Local.LogVolume
import Iut.Multiradial.Thm311
import Iut.Multiradial.MonoTheta.GaussSS
import Iut.Concrete.ThetaRegion
import Iut.WallEquiv.NonDerivable
import Iut.Concrete.LocalEstimate
import Iut.Multiradial.ThetaPilotCompare
import Iut.Multiradial.ThetaLink.Link
import Iut.Concrete.SectionAverage

/-!
# Strictness for finite hulls and the local (Ind2) term

At a finite place the hulls of admissible regions are compact and open. Proper
inclusion leaves a nonempty open difference of positive Haar measure. Thus a
single point escaping the scaled shell hull detects a positive (Ind2) term.
-/

namespace Iut

open NumberField MeasureTheory
open scoped Pointwise

universe u

namespace LocalConstruct

variable {K : Type u} [Field K] [NumberField K] {ι : Type} [Fintype ι]
  {p : Nat.Primes} {c : ι → Place K}

/-- A proper inclusion of a closed set in an open set strictly increases the
normalized log-volume, provided both measures are positive and finite. -/
theorem componentVol_lt_of_ssubset_finite (hc : ∀ j, IsOver K p (c j))
    {S T : Set (Tensor K (.finite p) c)} (hST : S ⊂ T)
    (hSc : IsClosed S) (hTo : IsOpen T)
    (hS : 0 < haar (.finite p) c S) (hT : haar (.finite p) c T < ⊤) :
    componentVol (.finite p) c S < componentVol (.finite p) c T := by
  obtain ⟨x, hxT, hxS⟩ := Set.exists_of_ssubset hST
  have ho : IsOpen (T ∩ Sᶜ) := hTo.inter hSc.isOpen_compl
  have hpos : 0 < haar (.finite p) c (T ∩ Sᶜ) := ho.measure_pos _ ⟨x, hxT, hxS⟩
  have hd : Disjoint S (T ∩ Sᶜ) := Set.disjoint_left.mpr fun _ hs ht => ht.2 hs
  have hfin : haar (.finite p) c S ≠ ⊤ := (lt_of_le_of_lt (measure_mono hST.1) hT).ne
  have hlt : haar (.finite p) c S < haar (.finite p) c T := by
    calc
      haar (.finite p) c S < haar (.finite p) c S + haar (.finite p) c (T ∩ Sᶜ) :=
        ENNReal.lt_add_right hfin hpos.ne'
      _ = haar (.finite p) c (S ∪ (T ∩ Sᶜ)) := (measure_union hd ho.measurableSet).symm
      _ ≤ haar (.finite p) c T := measure_mono (Set.union_subset hST.1 Set.inter_subset_left)
  unfold componentVol
  have hn : (0 : ℝ) < Module.finrank (baseField (.finite p)) (Tensor K (.finite p) c) := by
    exact_mod_cast finrank_tensor_finite_pos p hc
  refine div_lt_div_of_pos_right ?_ hn
  refine Real.log_lt_log (div_pos (ENNReal.toReal_pos hS.ne' hfin) toReal_haar_integralAt_pos) ?_
  exact div_lt_div_of_pos_right ((ENNReal.toReal_lt_toReal hfin hT.ne).mpr hlt)
    toReal_haar_integralAt_pos

end LocalConstruct

namespace LocalTheory

variable {K : Type u} [Field K] [NumberField K] {ι : Type} [Fintype ι]
  {p : Nat.Primes} {c : ι → Place K}

/-- Strict monotonicity on finite hulls. -/
theorem componentVol_leastHull_lt_of_ssubset (hc : ∀ j, LocalConstruct.IsOver K p (c j))
    {U V : Set (Tensor K (.finite p) c)}
    (hU : U ∈ admissible K (.finite p) c) (hV : V ∈ admissible K (.finite p) c)
    (h : leastHull (.finite p) c U ⊂ leastHull (.finite p) c V) :
    componentVol K (.finite p) c (leastHull (.finite p) c U) <
      componentVol K (.finite p) c (leastHull (.finite p) c V) := by
  refine LocalConstruct.componentVol_lt_of_ssubset_finite hc h ?_ ?_
    (LocalConstruct.admissible_haar_pos (leastHull_admissible hU))
    (LocalConstruct.admissible_haar_lt_top (leastHull_admissible hV))
  · obtain ⟨a, _, _, he⟩ := exists_leastHull_eq hU
    rw [he]
    exact (LocalConstruct.isCompact_smul_integralAt (vQ := .finite p) (c := c) a).isClosed
  · obtain ⟨b, hb, _, he⟩ := exists_leastHull_eq hV
    rw [he]
    exact LocalConstruct.isOpen_smul_of_isUnit (vQ := .finite p) hb
      (LocalConstruct.isOpen_integral p c)

end LocalTheory

namespace WallEquiv

open Wall LocalTheory

variable (D : InitialThetaData.{0}) (i : Fin (nC D)) (p : Nat.Primes)
  (c : InitialThetaData.Lab (nC D) i → LocalTheory.Fiber D.Fmod (.finite p))

/-- Any point of the theta component outside the scaled shell hull gives strict growth. -/
theorem ind2Term_pos_of_witness
    {x : LocalTheory.Tensor D.Kt (.finite p) (LocalTheory.tuple D.placeSect _ c)}
    (hx : x ∈ D.thetaComponent (nC D) i (.finite p) c)
    (hnot : x ∉ D.scaleElt (nC D) i p c •
      leastHull (.finite p) (LocalTheory.tuple D.placeSect _ c)
        (LocalTheory.shell D.Kt p (LocalTheory.tuple D.placeSect _ c))) :
    0 < ind2Term D i p c := by
  have hs := D.isUnit_scaleElt _ i p c
  have hsh := shell_admissible p (LocalTheory.tuple D.placeSect _ c)
  have hθ := D.thetaComponentOn_admissible _ i _ (InitialThetaData.ivLabels_nonempty _ i)
    (.finite p) c
  unfold ind2Term
  rw [← leastHull_units_smul hs hsh] at hnot ⊢
  refine sub_pos.mpr (componentVol_leastHull_lt_of_ssubset
    (p := p) (c := LocalTheory.tuple D.placeSect _ c) (tuple_isOver D.placeSect p c)
    (lgpComp_admissible D i (.finite p) c) hθ ?_)
  exact (Set.ssubset_iff_of_subset (leastHull_mono (lgpComp_subset_theta D i (.finite p) c)
    hθ)).mpr ⟨x, subset_leastHull hθ hx, hnot⟩

/-- Strict growth is equivalent to the existence of a single indeterminacy
automorphism carrying a point of the scaled shell outside its hull. -/
theorem ind2Term_pos_iff_exists_indAut :
    0 < ind2Term D i p c ↔
      ∃ φ ∈ LocalTheory.indAut D.Kt (.finite p) (LocalTheory.tuple D.placeSect _ c),
        ∃ x ∈ lgpComp D i (.finite p) c, φ x ∉ D.scaleElt (nC D) i p c •
          leastHull (.finite p) (LocalTheory.tuple D.placeSect _ c)
            (LocalTheory.shell D.Kt p (LocalTheory.tuple D.placeSect _ c)) := by
  constructor
  · intro hpos
    have hn : ¬ D.thetaFinite (nC D) i p c ⊆ D.scaleElt (nC D) i p c •
        leastHull (.finite p) (LocalTheory.tuple D.placeSect _ c)
          (LocalTheory.shell D.Kt p (LocalTheory.tuple D.placeSect _ c)) := by
      intro hsub
      have hs := D.isUnit_scaleElt _ i p c
      have hθ := D.thetaComponentOn_admissible _ i _ (InitialThetaData.ivLabels_nonempty _ i)
        (.finite p) c
      obtain ⟨a, ha, _, he⟩ := exists_leastHull_eq
        (shell_admissible p (LocalTheory.tuple D.placeSect _ c))
      unfold ind2Term at hpos
      rw [he, smul_smul] at hsub hpos
      exact (not_le_of_gt (sub_pos.mp hpos)) (LocalConstruct.componentVol_le_of_subset
        (leastHull_subset (hs.mul ha) hsub)
        (LocalConstruct.admissible_haar_pos (leastHull_admissible hθ))
        (LocalConstruct.haar_smul_integralAt_lt_top (vQ := .finite p)
          (c := LocalTheory.tuple D.placeSect _ c) _))
    obtain ⟨y, hy, hnot⟩ := Set.not_subset.mp hn
    rw [D.thetaFinite_eq] at hy
    obtain ⟨φ, hφ, x, hx, rfl⟩ := Set.mem_iUnion₂.mp hy
    exact ⟨φ, hφ, x, hx, hnot⟩
  · rintro ⟨φ, hφ, x, hx, hnot⟩
    refine ind2Term_pos_of_witness D i p c (x := φ x) ?_ hnot
    change φ x ∈ D.thetaFinite (nC D) i p c
    rw [D.thetaFinite_eq]
    exact Set.mem_iUnion₂.mpr ⟨φ, hφ, x, hx, rfl⟩

end WallEquiv

end Iut

namespace Iut

section
variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

private lemma primitive_common_form [IsLocalRing R] {x y : M}
    (hx : ∃ f : M →ₗ[R] R, IsUnit (f x))
    (hy : ∃ g : M →ₗ[R] R, IsUnit (g y)) :
    ∃ f : M →ₗ[R] R, IsUnit (f x) ∧ IsUnit (f y) := by
  obtain ⟨f, hf⟩ := hx
  obtain ⟨g, hg⟩ := hy
  by_cases hfy : IsUnit (f y)
  · exact ⟨f, hf, hfy⟩
  by_cases hgx : IsUnit (g x)
  · exact ⟨g, hgx, hg⟩
  have hu {a b : R} (ha : IsUnit a) (hb : ¬ IsUnit b) : IsUnit (a + b) := by
    have h : IsUnit (a + b + -b) := by simpa only [add_assoc, add_neg_cancel, add_zero] using ha
    exact (IsLocalRing.isUnit_or_isUnit_of_isUnit_add h).resolve_right
      (fun h' ↦ hb ((IsUnit.neg_iff _).mp h'))
  refine ⟨f + g, hu hf hgx, ?_⟩
  rw [LinearMap.add_apply, add_comm]
  exact hu hg hfy

private lemma lattice_aut_of_form (x y : M) (f : M →ₗ[R] R)
    (hx : IsUnit (f x)) (hy : IsUnit (f y)) :
    ∃ e : M ≃ₗ[R] M, e x = y := by
  obtain ⟨a, ha⟩ := hx.exists_left_inv
  obtain ⟨b, hb⟩ := hy.exists_left_inv
  let T (u : R) (s t : M) : M →ₗ[R] M := LinearMap.id + (u • f).smulRight (t - s)
  have T_apply (u : R) (s t z : M) : T u s t z = z + (u * f z) • (t - s) := rfl
  have hcomp (s t : M) (u v : R) (hu : u * f s = 1) (hv : v * f t = 1) :
      (T v t s).comp (T u s t) = LinearMap.id := by
    apply LinearMap.ext
    intro z
    have h : v * f (T u s t z) = u * f z := by
      rw [T_apply, map_add, map_smul, map_sub, smul_eq_mul]
      calc
        _ = v * (u * f z * f t + (1 - u * f s) * f z) := by ring
        _ = (v * f t) * (u * f z) := by rw [hu]; ring
        _ = u * f z := by rw [hv, one_mul]
    rw [LinearMap.comp_apply, T_apply v, h, T_apply, add_assoc, ← smul_add, sub_add_sub_cancel, sub_self, smul_zero, add_zero,
      LinearMap.id_apply]
  refine ⟨LinearEquiv.ofLinear (T a x y) (T b y x) (hcomp y x b a hb ha)
    (hcomp x y a b ha hb), ?_⟩
  rw [LinearEquiv.ofLinear_apply, T_apply, ha, one_smul, add_comm x, sub_add_cancel]
end

private lemma primitive_form (p : Nat.Primes) {M : Type*} [AddCommGroup M]
    [Module ℤ_[p] M] [Module.Free ℤ_[p] M] [Module.Finite ℤ_[p] M]
    (x : M) (hx : ¬ ∃ z : M, (p.val : ℤ_[p]) • z = x) :
    ∃ f : M →ₗ[ℤ_[p]] ℤ_[p], IsUnit (f x) := by
  classical
  let B := Module.Free.chooseBasis ℤ_[p] M
  by_contra hn
  have hd (i : Module.Free.ChooseBasisIndex ℤ_[p] M) : (p.val : ℤ_[p]) ∣ B.repr x i := by
    apply (PadicInt.norm_lt_one_iff_dvd _).mp
    apply PadicInt.not_isUnit_iff.mp
    exact fun h ↦ hn ⟨B.coord i, h⟩
  choose c hc using hd
  apply hx
  refine ⟨∑ i, c i • B i, ?_⟩
  rw [Finset.smul_sum]
  simp_rw [smul_smul, ← hc]
  exact B.sum_repr x

section
variable {R K V : Type*} [CommRing R] [Field K] [Algebra R K] [IsFractionRing R K]
    [AddCommGroup V] [Module R V] [Module K V] [IsScalarTower R K V]

private lemma lattice_basis_extension (L : Submodule R V)
    (hL : Submodule.span K (L : Set V) = ⊤)
    {ι : Type*} (B : Module.Basis ι R L) :
    ∃ C : Module.Basis ι K V, ∀ i, C i = (B i : V) := by
  have h : LinearIndependent K (L.subtype ∘ B) :=
    (LinearIndependent.iff_fractionRing R K).mp
      (B.linearIndependent.map' L.subtype (LinearMap.ker_eq_bot.mpr L.injective_subtype))
  have hs : Submodule.span K (Set.range (L.subtype ∘ B)) = ⊤ := by
    rw [← Submodule.span_span_of_tower R, Set.range_comp, Submodule.span_image,
      B.span_eq, Submodule.map_subtype_top, hL]
  exact ⟨Module.Basis.mk h hs.ge, fun i ↦ Module.Basis.mk_apply _ _ i⟩

private lemma lattice_aut_extension (L : Submodule R V) [Module.Free R L]
    (hL : Submodule.span K (L : Set V) = ⊤) (e : L ≃ₗ[R] L) :
    ∃ g : V ≃ₗ[K] V, g '' (L : Set V) = (L : Set V) ∧ ∀ z : L, g z = (e z : V) := by
  let B := Module.Free.chooseBasis R L
  obtain ⟨C, hC⟩ := lattice_basis_extension L hL B
  obtain ⟨D, hD⟩ := lattice_basis_extension L hL (B.map e)
  let g := C.equiv D (Equiv.refl _)
  have he : (g.toLinearMap.restrictScalars R).comp L.subtype = L.subtype.comp e.toLinearMap := by
    apply B.ext
    intro i
    change C.equiv D (Equiv.refl _) (B i : V) = (e (B i) : V)
    rw [← hC, Module.Basis.equiv_apply, hD, Equiv.refl_apply, Module.Basis.map_apply]
  have hge (z : L) : g z = (e z : V) := LinearMap.congr_fun he z
  refine ⟨g, Set.Subset.antisymm ?_ ?_, hge⟩
  · rintro _ ⟨z, hz, rfl⟩
    exact (hge ⟨z, hz⟩).symm ▸ (e ⟨z, hz⟩).property
  · intro z hz
    obtain ⟨w, hw⟩ := e.surjective ⟨z, hz⟩
    exact ⟨w, w.property, (hge w).trans (congrArg Subtype.val hw)⟩
end

/-- The stabilizer of a full lattice acts transitively on the vectors outside pL. -/
theorem primitive_lattice_aut (p : Nat.Primes) {V : Type*} [AddCommGroup V]
    [Module ℚ_[p] V] [Module ℤ_[p] V] [IsScalarTower ℤ_[p] ℚ_[p] V]
    (L : Submodule ℤ_[p] V) [Module.Free ℤ_[p] L] [Module.Finite ℤ_[p] L]
    (hL : Submodule.span ℚ_[p] (L : Set V) = ⊤) {x y : V}
    (hx : x ∈ L) (hy : y ∈ L)
    (hnx : ¬ ∃ z ∈ L, (p.val : ℤ_[p]) • z = x)
    (hny : ¬ ∃ z ∈ L, (p.val : ℤ_[p]) • z = y) :
    ∃ g : V ≃ₗ[ℚ_[p]] V, g '' (L : Set V) = (L : Set V) ∧ g x = y := by
  let X : L := ⟨x, hx⟩
  let Y : L := ⟨y, hy⟩
  have hX := primitive_form p X (by
    rintro ⟨z, hz⟩
    exact hnx ⟨z, z.property, congrArg Subtype.val hz⟩)
  have hY := primitive_form p Y (by
    rintro ⟨z, hz⟩
    exact hny ⟨z, z.property, congrArg Subtype.val hz⟩)
  obtain ⟨f, hfx, hfy⟩ := primitive_common_form hX hY
  obtain ⟨e, he⟩ := lattice_aut_of_form X Y f hfx hfy
  obtain ⟨g, hg, hge⟩ := lattice_aut_extension L hL e
  exact ⟨g, hg, (hge X).trans (congrArg Subtype.val he)⟩

end Iut

/-!
# The factor log-shell as a full lattice

The closed additive subgroup in the completion is stable under ℤ_p by
density. A bound on coordinates supplies finite generation, and rescaled
basis vectors give the full ℚ_p-span.
-/

namespace Iut.LocalConstruct

open NumberField
open scoped Valued

universe u

variable {K : Type u} [Field K] [NumberField K] (p : Nat.Primes) (v : Place K)

/-- Restrict scalars from the same ℚ_p-action used in the packet. -/
noncomputable instance instAlgebraPadicIntFactor : Algebra ℤ_[p] (Factor K p v) where
  smul r x := (r : ℚ_[p]) • x
  algebraMap := (algebraMap ℚ_[p] (Factor K p v)).comp (algebraMap ℤ_[p] ℚ_[p])
  commutes' r x := Algebra.commutes (r : ℚ_[p]) x
  smul_def' r x := Algebra.smul_def (r : ℚ_[p]) x

instance instIsScalarTowerPadicIntFactor : IsScalarTower ℤ_[p] ℚ_[p] (Factor K p v) :=
  ⟨fun r s x => by
    change ((r : ℚ_[p]) * s) • x = (r : ℚ_[p]) • s • x
    exact mul_smul _ _ _⟩

instance instIsTorsionFreePadicIntFactor : Module.IsTorsionFree ℤ_[p] (Factor K p v) :=
  Module.IsTorsionFree.comap (fun r : ℤ_[p] => (r : ℚ_[p]))
    (fun _ hr => isRegular_iff_ne_zero.mpr
      (PadicInt.coe_ne_zero.mpr (isRegular_iff_ne_zero.mp hr))) (fun _ _ => rfl)

/-- The log-shell is a closed additive subgroup in the completion. Density
of the natural numbers then gives stability under p-adic integer scalars. -/
theorem exists_factorLogShell_submodule :
    ∃ L : Submodule ℤ_[p] (Factor K p v), (L : Set (Factor K p v)) = factorLogShell p v := by
  by_cases h : IsOver K p v
  · letI := padicAlgebra h.residueChar_finPart
    haveI : ContinuousSMul ℚ_[p] (completionAt K (finPart K v)) :=
      continuousSMul_of_algebraMap ℚ_[p] _ (continuous_padicEmb h.residueChar_finPart)
    have hp := norm_natCast_lt_one_completion h.residueChar_finPart
    let A := Reconstruction.logShellSub p.2 hp
    have hA : (A : Set (completionAt K (finPart K v))) = Iut.logShell (completionAt K (finPart K v)) p :=
      Reconstruction.coe_logShellSub p.2 hp
    have ho : IsOpen (A : Set (completionAt K (finPart K v))) :=
      AddSubgroup.isOpen_mono (Reconstruction.integersSub_le p.2 hp)
        (Reconstruction.isOpen_integersSub (k := completionAt K (finPart K v)))
    have hc : IsClosed (A : Set (completionAt K (finPart K v))) := AddSubgroup.isClosed_of_isOpen _ ho
    have hsmul : ∀ (r : ℤ_[p]) (y : completionAt K (finPart K v)), y ∈ A →
        (r : ℚ_[p]) • y ∈ A := by
      intro r y hy
      have hcont : Continuous fun t : ℤ_[p] => (t : ℚ_[p]) • y :=
        continuous_subtype_val.smul continuous_const
      have hcl : IsClosed {t : ℤ_[p] | (t : ℚ_[p]) • y ∈ A} := hc.preimage hcont
      refine PadicInt.denseRange_natCast.induction_on r hcl fun n => ?_
      change ((n : ℤ_[p]) : ℚ_[p]) • y ∈ A
      rw [PadicInt.coe_natCast, Nat.cast_smul_eq_nsmul]
      exact A.nsmul_mem hy n
    refine ⟨{ carrier := factorMk p v '' (A : Set (completionAt K (finPart K v)))
              zero_mem' := ⟨0, A.zero_mem, map_zero _⟩
              add_mem' := ?_
              smul_mem' := ?_ }, by rw [factorLogShell, ← hA]; rfl⟩
    · rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
      exact ⟨a + b, A.add_mem ha hb, map_add _ a b⟩
    · rintro r _ ⟨a, ha, rfl⟩
      exact ⟨(r : ℚ_[p]) • a, hsmul r a ha, map_smul (factorMkₗ p v h) (r : ℚ_[p]) a⟩
  · haveI := subsingleton_factor p v h
    refine ⟨⊤, Set.Subset.antisymm (fun _ _ => ?_) (fun _ _ => Submodule.mem_top)⟩
    exact ⟨0, zero_mem_logShell, Subsingleton.elim _ _⟩

/-- Bounded coordinates put the shell inside a finitely generated module
over the Noetherian ring ℤ_p. -/
theorem factorLogShell_fg (L : Submodule ℤ_[p] (Factor K p v))
    (hL : (L : Set (Factor K p v)) = factorLogShell p v) : L.FG := by
  obtain ⟨M, -, hM⟩ := exists_factorLogShell_coord_bound p v
  have hp1 : (1 : ℝ) < p := by exact_mod_cast p.2.one_lt
  have hp0 : (0 : ℝ) < p := zero_lt_one.trans hp1
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt M hp1
  let q : ℚ_[p] := ((p : ℕ) : ℚ_[p]) ^ n
  have hq0 : q ≠ 0 := pow_ne_zero _ (by exact_mod_cast p.2.ne_zero)
  have hqnorm : ‖q‖ = ((p : ℝ) ^ n)⁻¹ := by
    unfold q
    rw [norm_pow, Padic.norm_p, inv_pow]
  let b := Module.finBasis ℚ_[p] (Factor K p v)
  let N := Submodule.span ℤ_[p] (Set.range fun k => q⁻¹ • b k)
  have hN : N.FG := Submodule.fg_span (Set.finite_range _)
  have hLN : L ≤ N := by
    intro x hx
    have hxs : x ∈ factorLogShell p v := hL ▸ (show x ∈ (L : Set (Factor K p v)) from hx)
    rw [← b.sum_repr x]
    refine Submodule.sum_mem _ fun k _ => ?_
    have hk : ‖b.repr x k * q‖ ≤ 1 := by
      rw [norm_mul, hqnorm, ← div_eq_mul_inv, div_le_one (pow_pos hp0 n)]
      exact (hM x hxs k).trans hn.le
    let r : ℤ_[p] := ⟨_, hk⟩
    have hterm : b.repr x k • b k = r • (q⁻¹ • b k) := by
      change _ = (b.repr x k * q) • (q⁻¹ • b k)
      rw [smul_smul, mul_assoc, mul_inv_cancel₀ hq0, mul_one]
    rw [hterm]
    exact Submodule.smul_mem _ r (Submodule.subset_span ⟨k, rfl⟩)
  haveI : IsNoetherian ℤ_[p] N := isNoetherian_of_fg_of_noetherian N hN
  have h := (IsNoetherian.noetherian (L.comap N.subtype)).map N.subtype
  rwa [Submodule.map_comap_subtype, inf_eq_right.mpr hLN] at h

/-- A single power of p takes every element of the chosen basis into the shell. -/
theorem span_factorLogShell_eq_top :
    Submodule.span ℚ_[p] (factorLogShell p v) = ⊤ := by
  let b := Module.finBasis ℚ_[p] (Factor K p v)
  obtain ⟨m, hm⟩ := exists_pow_smul_finBasis_mem p v
  let q : ℚ_[p] := ((p : ℕ) : ℚ_[p]) ^ m
  have hq0 : q ≠ 0 := pow_ne_zero _ (by exact_mod_cast p.2.ne_zero)
  refine (Submodule.eq_top_iff_forall_basis_mem b).mpr fun k => ?_
  obtain ⟨y, hy, hye⟩ := hm k
  have hmem : q • b k ∈ factorLogShell p v := by
    change ((p : ℕ) : ℚ_[p]) ^ m • Module.finBasis ℚ_[p] (Factor K p v) k ∈ _
    rw [← hye]
    exact factorMk_mem_factorLogShell_of_norm_le_one p v y hy
  have h := (Submodule.span ℚ_[p] (factorLogShell p v)).smul_mem q⁻¹
    (Submodule.subset_span hmem)
  rwa [inv_smul_smul₀ hq0] at h

/-- Each factor log-shell is the underlying set of a full finite free lattice. -/
theorem exists_factorLogShell_lattice :
    ∃ L : Submodule ℤ_[p] (Factor K p v), (L : Set (Factor K p v)) = factorLogShell p v ∧
      Module.Free ℤ_[p] L ∧ Module.Finite ℤ_[p] L ∧ Submodule.span ℚ_[p] (L : Set (Factor K p v)) = ⊤ := by
  obtain ⟨L, hL⟩ := exists_factorLogShell_submodule p v
  haveI : Module.Finite ℤ_[p] L := Module.Finite.iff_fg.mpr (factorLogShell_fg p v L hL)
  refine ⟨L, hL, Module.free_of_finite_type_torsion_free', inferInstance, ?_⟩
  rw [hL, span_factorLogShell_eq_top]

end Iut.LocalConstruct

noncomputable section
namespace Iut.LocalConstruct
open NumberField
open scoped Pointwise
variable {K : Type*} [Field K] [NumberField K] {p : Nat.Primes} {w : FinitePlace K}

def fits (p : Nat.Primes) (w : FinitePlace K) (x : completionAt K w) (m : ℤ) : Prop :=
  ∀ z ∈ Iut.logShell (completionAt K w) p,
    ∃ u ∈ Iut.logShell (completionAt K w) p, x * z = ((p : ℕ) : completionAt K w) ^ m * u

theorem fits_bound (hw : residueChar w = p) {x : completionAt K w} (hx : x ≠ 0)
    {m : ℤ} (fit : fits p w x m) : (m : ℝ) ≤ ordp K w x := by
  obtain ⟨y,hy,h0,hmax,_⟩ := exists_isGreatest_logShellRadius hw
  obtain ⟨u,hu,e⟩ := fit y hy
  have hu0 : u ≠ 0 := by
    intro z
    rw [z,mul_zero] at e
    exact mul_ne_zero hx h0 e
  have hD : 0 < (localDeg K w : ℝ) * Real.log (residueChar w) :=
    mul_pos (by exact_mod_cast localDeg_pos w)
      (Real.log_pos (by exact_mod_cast (residueChar_prime w).one_lt))
  have hmin : ordp K w y ≤ ordp K w u := by
    unfold ordp
    exact div_le_div_of_nonneg_right (neg_le_neg (Real.log_le_log (norm_pos_iff.mpr hu0)
      (hmax u hu))) hD.le
  have he := congrArg (ordp K w) e
  rw [← hw, ordp_mul _ _ _ hx h0,
    ordp_mul _ _ _ (zpow_ne_zero _ (residueChar_ne_zero' w)) hu0,
    ordp_zpow_residueChar] at he
  linarith only [he,hmin]

theorem depth_exists (hw : residueChar w = p) {x : completionAt K w} (hx : x ≠ 0) :
    ∃ m : ℤ, fits p w x m ∧ ∀ n, fits p w x n → n ≤ m := by
  apply Int.exists_greatest_of_bdd
  · exact ⟨⌊ordp K w x⌋,fun _ hm => Int.le_floor.mpr (fits_bound hw hx hm)⟩
  · refine ⟨⌊ordp K w x - (logLatticeA (residueChar w) (ramIdx K w) +
        logLatticeB (residueChar w) (ramIdx K w))⌋, ?_⟩
    unfold fits
    rw [← hw]
    exact fun z hz => exists_mul_mem_logShell w hx hz

theorem primitive_at_depth {x : completionAt K w} {m : ℤ} (fit : fits p w x m)
    (greatest : ∀ n, fits p w x n → n ≤ m) :
    ∃ z ∈ Iut.logShell (completionAt K w) p, ∃ u ∈ Iut.logShell (completionAt K w) p,
      x * z = ((p : ℕ) : completionAt K w)^m * u ∧
      ¬ ∃ t ∈ Iut.logShell (completionAt K w) p, ((p : ℕ) : completionAt K w) * t = u := by
  have hnot : ¬ fits p w x (m+1) := fun h => by have := greatest (m+1) h; omega
  unfold fits at hnot
  push Not at hnot
  obtain ⟨z,hz,ne⟩ := hnot
  obtain ⟨u,hu,e⟩ := fit z hz
  refine ⟨z,hz,u,hu,e,?_⟩
  rintro ⟨t,ht,rfl⟩
  apply ne t ht
  rw [e,zpow_add₀ (by exact_mod_cast p.2.ne_zero),zpow_one,mul_assoc]

theorem max_primitive (hw : residueChar w = p) {y : completionAt K w} (hy0 : y ≠ 0)
    (hmax : ∀ z ∈ Iut.logShell (completionAt K w) p, ‖z‖ ≤ ‖y‖) :
    ¬ ∃ z ∈ Iut.logShell (completionAt K w) p, ((p : ℕ) : completionAt K w) * z = y := by
  rintro ⟨z,hz,e⟩
  have hn : 0 < ‖z‖ := norm_pos_iff.mpr fun h => hy0 (e.symm.trans (by rw [h,mul_zero]))
  have he : ‖y‖ < ‖z‖ := by
    rw [← e,norm_mul]
    exact mul_lt_of_lt_one_left hn (norm_natCast_lt_one_completion hw)
  exact (hmax z hz).not_gt he
end Iut.LocalConstruct
end

noncomputable section
namespace Iut.LocalConstruct
open NumberField
open scoped TensorProduct Pointwise
variable {K : Type*} [Field K] [NumberField K] {p : Nat.Primes} {v : Place K}

theorem primitive_move (hv : IsOver K p v)
    {u y : completionAt K (finPart K v)}
    (hu : u ∈ Iut.logShell (completionAt K (finPart K v)) p)
    (hy : y ∈ Iut.logShell (completionAt K (finPart K v)) p)
    (pu : ¬ ∃ z ∈ Iut.logShell (completionAt K (finPart K v)) p, ((p : ℕ) : completionAt K (finPart K v)) * z = u)
    (py : ¬ ∃ z ∈ Iut.logShell (completionAt K (finPart K v)) p, ((p : ℕ) : completionAt K (finPart K v)) * z = y) :
    ∃ g ∈ factorAut p v, g (factorMk p v u) = factorMk p v y := by
  obtain ⟨L,hL,hfree,hfinite,hspan⟩ := exists_factorLogShell_lattice p v
  have mem : ∀ z ∈ Iut.logShell (completionAt K (finPart K v)) p, factorMk p v z ∈ L := by
    intro z hz
    exact (show factorMk p v z ∈ (L : Set (Factor K p v)) by rw [hL]; exact ⟨z,hz,rfl⟩)
  have prim : ∀ x : completionAt K (finPart K v),
      (¬ ∃ z ∈ Iut.logShell (completionAt K (finPart K v)) p,
        ((p : ℕ) : completionAt K (finPart K v)) * z = x) →
      ¬ ∃ z ∈ L, ((p : ℕ) : ℤ_[p]) • z = factorMk p v x := by
    rintro x h ⟨z,hz,e⟩
    change z ∈ (L : Set (Factor K p v)) at hz
    rw [hL] at hz
    obtain ⟨b,hb,rfl⟩ := hz
    refine h ⟨b,hb, factorMk_injective p v hv ?_⟩
    rw [map_mul,map_natCast]
    rw [Nat.cast_smul_eq_nsmul, nsmul_eq_mul] at e
    exact e
  obtain ⟨g,hg,eq⟩ := Iut.primitive_lattice_aut p L hspan
    (mem _ hu) (mem _ hy) (prim u pu) (prim y py)
  rw [hL] at hg
  exact ⟨g,hg,eq⟩
end Iut.LocalConstruct
end

noncomputable section
namespace Iut.LocalConstruct
open NumberField
open scoped TensorProduct Pointwise
variable {K : Type*} [Field K] [NumberField K] {ι : Type} [Fintype ι] {p : Nat.Primes}
  {c : ι → Place K} (hc : ∀ j, IsOver K p (c j))

def moved (l : ι) (x : completionAt K (finPart K (c l))) :=
   ⋃ φ ∈ tensorAut p c, φ '' (incl p c l _ (hW hc l) x • tensorLogShell p c)

-- Generalizes incl_smul_tensorLogShell_subset from LANA to every verified depth.
open Classical in
theorem fit_subset (l : ι) (x : completionAt K (finPart K (c l))) (m : ℤ)
    (fit : fits p _ x m) :
    incl p c l (finPart K (c l)) (hW hc l) x • tensorLogShell p c ⊆
      (((p : ℕ) : ℚ_[p]) ^ m) • tensorLogShell p c := by
  set t : ℚ_[p] := ((p : ℕ) : ℚ_[p]) ^ m
  have hfac : ∀ y ∈ Iut.logShell (completionAt K (finPart K (c l))) p,
      ∃ y' ∈ Iut.logShell (completionAt K (finPart K (c l))) p,
        factorMk p (c l) x * factorMk p (c l) y = t • factorMk p (c l) y' := by
    intro y hy
    obtain ⟨y',hy',e⟩ := fit y hy
    refine ⟨y',hy',?_⟩
    rw [← map_mul,e,map_mul,Algebra.smul_def,
      algebraMap_factor_apply_of_isOver p (c l) (hc l)]
    simp only [t,map_zpow₀,map_natCast]
  -- span induction over `⊗𝓘`
  rintro _ ⟨z, hz, rfl⟩
  have key : ∀ z ∈ tensorLogShell p c,
      incl p c l (finPart K (c l)) (hW hc l) x * z ∈ t • tensorLogShell p c := by
    intro z hz
    induction hz using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨b, rfl⟩ := hz
      obtain ⟨y, hy, hyb⟩ := (b l).2
      obtain ⟨y', hy', hfy⟩ := hfac y hy
      rw [incl_mul_tprod, ← hyb, hfy]
      have hupd : Function.update (fun j => (b j : Factor K p (c j))) l
          (t • factorMk p (c l) y') =
          Function.update (Function.update (fun j => (b j : Factor K p (c j))) l
            (factorMk p (c l) y')) l (t • (Function.update (fun j => (b j : Factor K p (c j))) l
              (factorMk p (c l) y')) l) := by
        simp
      rw [hupd, MultilinearMap.map_update_smul, Function.update_eq_self]
      refine ⟨_, Submodule.subset_span ⟨fun j => ⟨Function.update
        (fun j => (b j : Factor K p (c j))) l (factorMk p (c l) y') j, ?_⟩, rfl⟩, rfl⟩
      by_cases hj : j = l
      · subst hj; rw [Function.update_self]; exact ⟨y', hy', rfl⟩
      · rw [Function.update_of_ne hj]; exact (b j).2
    | zero => rw [mul_zero]; exact ⟨0, (Submodule.span ℤ_[p] _).zero_mem, smul_zero _⟩
    | add z₁ z₂ _ _ h₁ h₂ =>
      obtain ⟨u₁, hu₁, e₁⟩ := h₁
      obtain ⟨u₂, hu₂, e₂⟩ := h₂
      refine ⟨u₁ + u₂, (Submodule.span ℤ_[p] _).add_mem hu₁ hu₂, ?_⟩
      beta_reduce at e₁ e₂ ⊢
      rw [smul_add, e₁, e₂, mul_add]
    | smul r z _ hz' =>
      obtain ⟨u, hu, e⟩ := hz'
      refine ⟨r • u, (Submodule.span ℤ_[p] _).smul_mem r hu, ?_⟩
      beta_reduce at e ⊢
      rw [padicInt_smul_def, padicInt_smul_def, mul_smul_comm, ← e, smul_comm]
  exact key z hz

theorem move_generator (l : ι) (x : completionAt K (finPart K (c l))) (m : ℤ)
    (fit : fits p _ x m) (greatest : ∀ n, fits p _ x n → n ≤ m)
    (y : ∀ j, completionAt K (finPart K (c j)))
    (hy0 : ∀ j, y j ≠ 0)
    (hy : ∀ j, y j ∈ Iut.logShell (completionAt K (finPart K (c j))) p)
    (hm : ∀ j, ∀ z ∈ Iut.logShell (completionAt K (finPart K (c j))) p, ‖z‖ ≤ ‖y j‖) :
    (((p : ℕ) : ℚ_[p]) ^ m) • (∏ j, incl p c j _ (hW hc j) (y j)) ∈ moved hc l x := by
  classical
  obtain ⟨z,hz,u,hu,eq,pu⟩ := primitive_at_depth fit greatest
  obtain ⟨g,hg,gu⟩ := primitive_move (hc l) hu (hy l) pu
    (max_primitive (hres hc l) (hy0 l) (hm l))
  let G : ∀ j, Factor K p (c j) ≃ₗ[ℚ_[p]] Factor K p (c j) :=
    Function.update (fun j => LinearEquiv.refl ℚ_[p] (Factor K p (c j))) l g
  have hG : ∀ j, G j ∈ factorAut p (c j) := by
    intro j
    by_cases hj : j = l
    · subst j; simpa [G] using hg
    · simp [G,Function.update_of_ne hj,factorAut]
  let b := fun j => factorMk p (c j) (y j)
  let d : ∀ j, Factor K p (c j) := Function.update b l (factorMk p (c l) z)
  have hd : PiTensorProduct.tprod ℚ_[p] d ∈ tensorLogShell p c := by
    refine Submodule.subset_span ⟨fun j => ⟨d j, ?_⟩,rfl⟩
    by_cases hj : j = l
    · subst j; simp only [d, Function.update_self]; exact ⟨z,hz,rfl⟩
    · simp only [d, Function.update_of_ne hj]; exact ⟨y j,hy j,rfl⟩
  refine Set.mem_iUnion₂.mpr ⟨⇑(PiTensorProduct.congr G),⟨G,hG,rfl⟩,
    incl p c l _ (hW hc l) x * PiTensorProduct.tprod ℚ_[p] d,⟨_,hd,rfl⟩,?_⟩
  let t := ((p : ℕ) : ℚ_[p]) ^ m
  have hxu : factorMk p (c l) x * d l = t • factorMk p (c l) u := by
    rw [show d l = factorMk p (c l) z from Function.update_self _ _ _,← map_mul,eq,map_mul,
      Algebra.smul_def,algebraMap_factor_apply_of_isOver p (c l) (hc l)]
    simp only [t,map_zpow₀,map_natCast]
  rw [incl_mul_tprod,hxu,PiTensorProduct.congr_tprod,prod_incl_eq_tprod hc]
  have he : (fun j => G j (Function.update d l (t • factorMk p (c l) u) j)) =
      Function.update b l (t • b l) := by
    funext j
    by_cases hj : j = l
    · subst j; simp only [G,Function.update_self,map_smul,gu,b]
    · simp [G,d,Function.update_of_ne hj]
  rw [he,MultilinearMap.map_update_smul,Function.update_eq_self]
end Iut.LocalConstruct
end

noncomputable section
namespace Iut.LocalConstruct
open NumberField
open scoped TensorProduct Pointwise
variable {K : Type*} [Field K] [NumberField K] {ι : Type} [Fintype ι] {p : Nat.Primes}
  {c : ι → Place K} (hc : ∀ j, IsOver K p (c j))

/-- The orbit hull is exactly the maximal common integral shift of the shell hull. -/
theorem exact_hull (l : ι) (x : completionAt K (finPart K (c l))) (m : ℤ)
    (fit : fits p _ x m) (greatest : ∀ n, fits p _ x n → n ≤ m) :
    LocalTheory.leastHull (.finite p) c (moved hc l x) =
      incl p c l _ (hW hc l) (((p : ℕ) : completionAt K (finPart K (c l)))^m) •
      LocalTheory.leastHull (.finite p) c (tensorLogShell p c) := by
  classical
  choose y hy hy0 hm hrad using fun j =>
    exists_isGreatest_logShellRadius (K:=K) (p:=p) (hres hc j)
  let Y := ∏ j, incl p c j (finPart K (c j)) (hW hc j) (y j)
  let t := ((p : ℕ) : ℚ_[p]) ^ m
  let b : Tensor K (.finite p) c := incl p c l _ (hW hc l) (((p:ℕ) : completionAt K (finPart K (c l)))^m)
  have hb : b = algebraMap ℚ_[p] (Tensor K (.finite p) c) t := by
    rw [← incl_padicEmb hc l t]
    simp only [b,t,map_zpow₀,map_natCast]
  have hbu : IsUnit b := isUnit_incl p c l _ _ _ (zpow_ne_zero _ (by exact_mod_cast p.2.ne_zero))
  have hY : IsUnit Y := isUnit_prod_incl _ (hW hc) y hy0
  have he := leastHull_tensorLogShell_eq hc y hy0 hy hm
  have hsub : tensorLogShell p c ⊆ Y • integralAt (.finite p) c := by
    rw [← show LocalTheory.leastHull (.finite p) c (tensorLogShell p c) = Y • integralAt (.finite p) c from he]
    exact LocalTheory.subset_leastHull (LocalTheory.shell_admissible p c)
  rw [he,smul_smul]
  refine LocalTheory.leastHull_eq (hbu.mul hY) ?_ ?_
  · refine Set.iUnion₂_subset fun φ hφ => ?_
    have him := Set.image_mono (f:=φ) (fit_subset hc l x m fit)
    rw [image_smul_tensorLogShell (tensorAut_subset_latticeAut p c hφ)] at him
    intro r hr
    obtain ⟨s,hs,rfl⟩ := him hr
    obtain ⟨q,hq,rfl⟩ := hsub hs
    refine ⟨q,hq,?_⟩
    change (b*Y)*q = t • (Y*q)
    rw [hb, Algebra.smul_def, mul_assoc]
  · intro a _ ha
    have hg : b*Y ∈ moved hc l x := by
      rw [hb,← Algebra.smul_def]
      exact move_generator hc l x m fit greatest y hy0 hy hm
    obtain ⟨o,ho,e⟩ := ha hg
    change a * o = b*Y at e
    rintro _ ⟨r,hr,rfl⟩
    refine ⟨o*r,mul_mem_integral p c ho hr,?_⟩
    change a * (o*r) = (b*Y)*r
    rw [← mul_assoc,e]

theorem vol_shift (l : ι) (x : completionAt K (finPart K (c l))) (hx : x ≠ 0) :
    componentVol (.finite p) c (incl p c l _ (hW hc l) x •
      LocalTheory.leastHull (.finite p) c (tensorLogShell p c)) =
    componentVol (.finite p) c (LocalTheory.leastHull (.finite p) c (tensorLogShell p c)) -
      ordp K _ x * Real.log p := by
  classical
  choose y hy hy0 hm hrad using fun j =>
    exists_isGreatest_logShellRadius (K:=K) (p:=p) (hres hc j)
  let W j := finPart K (c j)
  have hWi : ∀ j,c j=Place.finite (W j) := hW hc
  let Y := ∏ j, incl p c j (W j) (hWi j) (y j)
  have ha : incl p c l (W l) (hWi l) x * Y = ∏ j, incl p c j (W j) (hWi j)
      (Function.update y l (x * y l) j) := by
    rw [prod_incl_update, map_mul]
    unfold Y
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ l), mul_assoc]
  have hB0 := update_ne_zero W y hy0 l _ (mul_ne_zero hx (hy0 l))
  rw [leastHull_tensorLogShell_eq hc y hy0 hy hm,smul_smul,ha]
  change componentVol (.finite p) c (_ • integral p c) =
      componentVol (.finite p) c (_ • integral p c) - _
  rw [componentVol_prod_incl_smul_integral hc W hWi _ hB0,
    componentVol_prod_incl_smul_integral hc W hWi _ hy0,sum_ordp_update,ordp_mul _ _ _ hx (hy0 l)]
  ring

/-- Exact excess over the hull scaled by x, without summing over automorphisms. -/
theorem orbit_excess (l : ι) (x : completionAt K (finPart K (c l))) (hx : x ≠ 0)
    (m : ℤ) (fit : fits p _ x m) (greatest : ∀ n, fits p _ x n → n ≤ m) :
    componentVol (.finite p) c (LocalTheory.leastHull (.finite p) c (moved hc l x)) -
    componentVol (.finite p) c (incl p c l _ (hW hc l) x •
      LocalTheory.leastHull (.finite p) c (tensorLogShell p c)) =
    (ordp K _ x - (m : ℝ)) * Real.log p := by
  have he : ordp K (finPart K (c l)) (((p : ℕ) : completionAt K (finPart K (c l))) ^ m) = m := by
    rw [← hres hc l, ordp_zpow_residueChar]
  rw [exact_hull hc l x m fit greatest,
    vol_shift hc l _ (zpow_ne_zero _ (by exact_mod_cast p.2.ne_zero)), vol_shift hc l x hx, he]
  ring

end Iut.LocalConstruct
end

/-!
# Nonintegral valuations at bad places

At a bad place the normalized valuation of the chosen root is
qOrder / (2 ℓ e). The coprimality condition on the initial Θ-data keeps
the factor ℓ in the denominator after multiplication by any n prime to ℓ.
-/

namespace Iut.InitialThetaData

open NumberField

universe u

variable (D : InitialThetaData.{u})

/-- In particular one may take n = j² whenever ℓ does not divide j. -/
theorem not_integer_mul_ordp_qroot_of_bad (v : FinitePlace D.Kt)
    (hv : IsBadK D v) (n : ℕ) (hn : Nat.Coprime D.ℓ n) :
    ¬ ∃ m : ℤ, (m : ℝ) = (n : ℝ) * ordp D.Kt v (D.qroot v) := by
  obtain ⟨w, hw, hvw⟩ := exists_liesOver_of_isBadPlace D.E D.prime.torsionField hv
  have hprime : Nat.Prime D.ℓ := D.prime.ℓ_prime
  have hcop : Nat.Coprime D.ℓ (n * D.qOrder w hw) :=
    Nat.Coprime.mul_right hn (D.coprime_qOrder w hw)
  have hℓ : (D.ℓ : ℝ) ≠ 0 := by exact_mod_cast hprime.ne_zero
  have he : (ramIdx D.F w : ℝ) ≠ 0 := by exact_mod_cast (ramIdx_pos' w).ne'
  have hden : (2 * (D.ℓ : ℝ) * ramIdx D.F w) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero hℓ) he
  rintro ⟨m, hm⟩
  rw [D.ordp_qroot v w hvw hw, ← mul_div_assoc, eq_div_iff hden] at hm
  have heq : (n : ℝ) * D.qOrder w hw =
      (D.ℓ : ℝ) * ((m : ℝ) * 2 * ramIdx D.F w) := by
    rw [← hm]
    ring
  have hd : (D.ℓ : ℤ) ∣ (n : ℤ) * D.qOrder w hw := by
    refine ⟨m * 2 * ramIdx D.F w, ?_⟩
    exact_mod_cast heq
  apply (hprime.coprime_iff_not_dvd.mp hcop)
  exact_mod_cast hd

/-- Every initial Θ-datum has a section place with nonintegral root valuation. -/
theorem exists_noninteger_ordp_qroot_sect :
    ∃ (p : Nat.Primes) (w : LocalTheory.Fiber D.Fmod (.finite p)),
      ¬ ∃ m : ℤ, (m : ℝ) = ordp D.Kt (LocalTheory.sectPlace D.placeSect w)
        (D.qroot (LocalTheory.sectPlace D.placeSect w)) := by
  obtain ⟨u, hu⟩ := D.global.bad_nonempty
  let p : Nat.Primes := ⟨residueChar u, Iut.residueChar_prime u⟩
  let w : LocalTheory.Fiber D.Fmod (.finite p) := ⟨Place.finite u, rfl⟩
  have hv : IsBadK D (D.V.sectFin u) := ⟨u, hu, D.V.sectFin_liesOver u⟩
  refine ⟨p, w, ?_⟩
  change ¬ ∃ m : ℤ, (m : ℝ) = ordp D.Kt (D.V.sectFin u) (D.qroot (D.V.sectFin u))
  simpa only [Nat.cast_one, one_mul] using
    (D.not_integer_mul_ordp_qroot_of_bad (D.V.sectFin u) hv 1 (Nat.coprime_one_right _))

end Iut.InitialThetaData

noncomputable section
namespace Iut.WallEquiv
open Wall LocalTheory NumberField
open scoped Pointwise
variable (D : InitialThetaData) (i : Fin (nC D)) (p : Nat.Primes)

def rootRate (w : Fiber D.Fmod (.finite p)) : ℝ :=
  ordp D.Kt (sectPlace D.placeSect w) (D.qroot (sectPlace D.placeSect w) ^ (i.val+1)^2)

def rootFits (w : Fiber D.Fmod (.finite p)) (m : ℤ) : Prop :=
  LocalConstruct.fits p (sectPlace D.placeSect w) (D.qroot (sectPlace D.placeSect w) ^ (i.val+1)^2) m

theorem rootDepth_exists (w : Fiber D.Fmod (.finite p)) :
    ∃ m : ℤ, rootFits D i p w m ∧ ∀ n, rootFits D i p w n → n ≤ m :=
  LocalConstruct.depth_exists (residueChar_sectPlace D.placeSect w)
    (pow_ne_zero _ (D.qroot_ne_zero _))

def rootDepth (w : Fiber D.Fmod (.finite p)) : ℤ :=
  (rootDepth_exists D i p w).choose

theorem rootDepth_le (w : Fiber D.Fmod (.finite p)) :
    (rootDepth D i p w : ℝ) ≤ rootRate D i p w :=
  LocalConstruct.fits_bound (residueChar_sectPlace D.placeSect w)
    (pow_ne_zero _ (D.qroot_ne_zero _)) (rootDepth_exists D i p w).choose_spec.1

theorem excess_at {K : Type*} [Field K] [NumberField K] {ι : Type} [Fintype ι]
    {C : ι → Place K} (hc : ∀ j, LocalConstruct.IsOver K p (C j)) (l : ι)
    (w : FinitePlace K) (hw : C l = Place.finite w) (x : completionAt K w) (hx : x ≠ 0)
    (m : ℤ) (hf : LocalConstruct.fits p w x m) (hg : ∀ n, LocalConstruct.fits p w x n → n ≤ m) :
    componentVol K (.finite p) C (leastHull (.finite p) C
      (⋃ φ ∈ indAut K (.finite p) C, φ '' (incl K p C l w hw x • shell K p C))) -
    componentVol K (.finite p) C (incl K p C l w hw x • leastHull (.finite p) C (shell K p C)) =
      (ordp K w x - (m : ℝ)) * Real.log p := by
  obtain rfl : w = LocalConstruct.finPart K (C l) := LocalConstruct.eq_finPart hw
  exact LocalConstruct.orbit_excess hc l x hx m hf hg

theorem ind2Term_exact
    (c : InitialThetaData.Lab (nC D) i → Fiber D.Fmod (.finite p)) :
    ind2Term D i p c =
    (rootRate D i p (c (InitialThetaData.distinguished (nC D) i)) -
      (rootDepth D i p (c (InitialThetaData.distinguished (nC D) i)) : ℝ)) * Real.log p := by
  let l := InitialThetaData.distinguished (nC D) i
  let C := LocalTheory.tuple D.placeSect (.finite p) c
  let w := sectPlace D.placeSect (c l)
  let x := D.qroot w ^ (i.val+1)^2
  have hc : ∀ j, LocalConstruct.IsOver D.Kt p (C j) := tuple_isOver D.placeSect p c
  have he : D.thetaComponent (nC D) i (.finite p) c = D.thetaFinite (nC D) i p c := rfl
  unfold ind2Term
  rw [he, D.thetaFinite_eq]
  have hs := (rootDepth_exists D i p (c l)).choose_spec
  exact excess_at p hc l w (tuple_finite D.placeSect c l) x (pow_ne_zero _ (D.qroot_ne_zero _))
    (rootDepth D i p (c l)) hs.1 hs.2

theorem rootRate_not_integer (w : Fiber D.Fmod (.finite p))
    (hv : IsBadK D (sectPlace D.placeSect w)) :
    ¬ ∃ m : ℤ, (m : ℝ) = rootRate D i p w := by
  unfold rootRate
  rw [ordp_pow']
  apply D.not_integer_mul_ordp_qroot_of_bad _ hv
  apply Nat.Coprime.pow_right
  apply D.prime.ℓ_prime.coprime_iff_not_dvd.mpr
  apply Nat.not_dvd_of_pos_of_lt (Nat.succ_pos _)
  have hi := i.isLt
  change i.val + 1 < D.ℓ
  unfold nC at hi
  omega
end Iut.WallEquiv
end

noncomputable section
namespace Iut.WallEquiv
open Wall LocalTheory NumberField
variable (D : InitialThetaData.{0}) (i : Fin (nC D)) (p : Nat.Primes)

theorem depth_zero_of_good (w : Fiber D.Fmod (.finite p))
    (hv : ¬ IsBadK D (sectPlace D.placeSect w)) :
    rootRate D i p w = 0 ∧ rootDepth D i p w = 0 := by
  have h : D.qroot (sectPlace D.placeSect w) = 1 := qrootOf_of_not D hv
  have h0 : rootRate D i p w = 0 := by simp [rootRate,h,ordp]
  refine ⟨h0, le_antisymm ?_ ?_⟩
  · have hle := rootDepth_le D i p w
    rw [h0] at hle
    exact_mod_cast hle
  · apply (rootDepth_exists D i p w).choose_spec.2
    intro z hz
    exact ⟨z,hz,by rw [h,one_pow,zpow_zero]⟩

theorem ind2Term_lower
    (c : InitialThetaData.Lab (nC D) i → Fiber D.Fmod (.finite p)) :
    Int.fract (rootRate D i p (c (InitialThetaData.distinguished _ i))) * Real.log p ≤
      ind2Term D i p c := by
  rw [ind2Term_exact]
  apply mul_le_mul_of_nonneg_right _ (Real.log_pos (by exact_mod_cast p.2.one_lt)).le
  unfold Int.fract
  exact sub_le_sub_left (Int.cast_le.mpr (Int.le_floor.mpr (rootDepth_le D i p _))) _

/-- Only the distinguished factor matters, even for mixed tuples over a bad characteristic. -/
theorem ind2Term_pos_iff_bad
    (c : InitialThetaData.Lab (nC D) i → Fiber D.Fmod (.finite p)) :
    0 < ind2Term D i p c ↔
      IsBadK D (sectPlace D.placeSect (c (InitialThetaData.distinguished _ i))) := by
  let w := c (InitialThetaData.distinguished (nC D) i)
  constructor
  · intro h
    by_contra hv
    obtain ⟨h1,h2⟩ := depth_zero_of_good D i p w hv
    rw [ind2Term_exact,h1,h2] at h
    simp at h
  · intro hv
    refine lt_of_lt_of_le (mul_pos ?_ (Real.log_pos (by exact_mod_cast p.2.one_lt)))
      (ind2Term_lower D i p c)
    exact Int.fract_pos.mpr fun e => rootRate_not_integer D i p w hv ⟨_,e.symm⟩

theorem gapHullAt_single :
    gapHullAt D i (.finite p) =
    ∑ w : Fiber D.Fmod (.finite p), weight D.Fmod (.finite p) w *
      ((rootRate D i p w - (rootDepth D i p w : ℝ)) * Real.log p) := by
  classical
  rw [gapHullAt]
  simp_rw [ind2Term_exact]
  exact sum_prod_tuple_mul_coord (weight D.Fmod (.finite p)) (weight_sum_one D.Fmod _)
    (fun w => (rootRate D i p w - (rootDepth D i p w : ℝ)) * Real.log p)
    (InitialThetaData.distinguished _ i)

theorem gapHullAt_pos_of_bad (w : Fiber D.Fmod (.finite p))
    (hv : IsBadK D (sectPlace D.placeSect w)) :
    0 < gapHullAt D i (.finite p) := by
  let c : InitialThetaData.Lab (nC D) i → Fiber D.Fmod (.finite p) := fun _ => w
  rw [gapHullAt]
  have hn : ∀ d : InitialThetaData.Lab (nC D) i → Fiber D.Fmod (.finite p),
      0 ≤ tupleWeight (.finite p) d * ind2Term D i p d :=
    fun d => mul_nonneg (Finset.prod_nonneg fun _ _ => (weight_pos _ _ _).le)
      (ind2Term_nonneg D i p d)
  exact (mul_pos (show 0 < tupleWeight (.finite p) c from
    Finset.prod_pos fun _ _ => weight_pos _ _ _) ((ind2Term_pos_iff_bad D i p c).mpr hv)).trans_le
    (Finset.single_le_sum (fun d _ => hn d) (Finset.mem_univ c))

/-- Strictness of the hull gap, at every admissible initial datum. -/
theorem gap_pos : 0 < gap D := by
  obtain ⟨u, hu⟩ := D.global.bad_nonempty
  let q : Nat.Primes := ⟨residueChar u, Iut.residueChar_prime u⟩
  let w : Fiber D.Fmod (.finite q) := ⟨Place.finite u, rfl⟩
  have hv : IsBadK D (sectPlace D.placeSect w) := ⟨u, hu, D.V.sectFin_liesOver u⟩
  rw [gap_eq]
  refine div_pos (Finset.sum_pos (fun j _ => ?_) ⟨⟨0, nC_pos D⟩, Finset.mem_univ _⟩)
    (by exact_mod_cast nC_pos D)
  exact (gapHullAt_pos_of_bad D j q w hv).trans_le
    (single_le_finsum _ (finite_support_gapHullAt D j) (gapHullAt_nonneg D j))

end Iut.WallEquiv
end

noncomputable section
namespace Iut.WallEquiv
open Wall LocalTheory NumberField
variable (D : InitialThetaData.{0})

/-- The remaining weighted integer shifts after the valuation terms cancel. -/
def depthAt (i : Fin (nC D)) : RationalPlace → ℝ
  | .finite p => ∑ w : Fiber D.Fmod (.finite p),
      weight D.Fmod (.finite p) w * ((rootDepth D i p w : ℝ) * Real.log p)
  | .infinite => 0

def meanDepth : ℝ :=
  (∑ i : Fin (nC D), ∑ᶠ v, depthAt D i v) / nC D

theorem depthAt_eq (i : Fin (nC D)) (v : RationalPlace) :
    depthAt D i v =
    -((vol D.placeSect (nC D)).packetVol i v ((lgp D (integralRegion D) i).region v)) -
      gapHullAt D i v := by
  rcases v with p | _
  · rw [depthAt, packetVol_lgp_integral_finite, gapHullAt_single, D.logQAt_eq_sect]
    have hℓ : (D.ℓ : ℝ) ≠ 0 := by exact_mod_cast D.prime.ℓ_prime.ne_zero
    rw [eq_sub_iff_add_eq, ← Finset.sum_add_distrib]
    have he : ∀ w : Fiber D.Fmod (.finite p),
        weight D.Fmod (.finite p) w * ((rootDepth D i p w : ℝ) * Real.log p) +
        weight D.Fmod (.finite p) w * ((rootRate D i p w - (rootDepth D i p w : ℝ)) * Real.log p) =
        (((i.val+1 : ℕ) : ℝ)^2 * Real.log p) * (weight D.Fmod (.finite p) w *
          ordp D.Kt (sectPlace D.placeSect w) (D.qroot (sectPlace D.placeSect w))) := by
      intro w
      rw [rootRate, ordp_pow', Nat.cast_pow]
      ring
    rw [Finset.sum_congr rfl (fun w _ => he w), ← Finset.mul_sum]
    field_simp
  · have h := (vol D.placeSect (nC D)).packetVol_integral i .infinite
    change 0 = -((vol D.placeSect (nC D)).packetVol i .infinite _) - 0
    rw [show (vol D.placeSect (nC D)).packetVol i .infinite
      ((lgp D (integralRegion D) i).region .infinite) = 0 from h]
    ring

theorem depthAt_zero (i : Fin (nC D)) (p : Nat.Primes) (h : (p : ℕ) ∉ D.badChars) :
    depthAt D i (.finite p) = 0 := by
  rw [depthAt_eq, gapHullAt_eq_zero D i p h, packetVol_lgp_integral_finite, logQAt_eq_zero D p h]
  ring

theorem finite_support_depthAt (i : Fin (nC D)) : (Function.support (depthAt D i)).Finite := by
  have hf := (vol D.placeSect (nC D)).finite_support_packetVol (lgp D (integralRegion D) i)
  refine (hf.union (finite_support_gapHullAt D i)).subset ?_
  intro v hv
  by_contra hn
  simp only [Set.mem_union,Function.mem_support,not_or,not_not] at hn
  exact hv (by rw [depthAt_eq,hn.1,hn.2]; ring)

theorem meanDepth_eq :
    meanDepth D = sFactor (nC D) * D.qPilot.absLogQ - gap D := by
  rw [← neg_neg (sFactor _ * _), ← logVol_lgp_integral, gap_eq]
  unfold meanDepth logVol LogVolumeData.processionVol
  change _ = -( (∑ i : Fin (nC D), (vol D.placeSect (nC D)).globalVol (lgp D (integralRegion D) i)) / (nC D : ℝ)) - _
  rw [← neg_div, ← sub_div, ← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
  refine congrArg₂ (· / ·) (Finset.sum_congr rfl fun i _ => ?_) rfl
  unfold LogVolumeData.globalVol
  rw [← finsum_neg_distrib]
  have hf := (vol D.placeSect (nC D)).finite_support_packetVol (lgp D (integralRegion D) i)
  refine Eq.trans ?_ (finsum_sub_distrib (Function.HasFiniteSupport.neg hf)
    (finite_support_gapHullAt D i))
  exact finsum_congr fun v => depthAt_eq D i v

theorem rhs_eq_container_sub_meanDepth :
    (concreteVariantData D).rhsData.rhs = logVol D (hullOf D (vcI D)) - meanDepth D := by
  rw [meanDepth_eq, gap_eq_rhs_add]
  ring

theorem variant_iff_depth :
    Corollary312Variant (concreteVariantData D) ↔
      meanDepth D ≤ logVol D (hullOf D (vcI D)) + D.qPilot.absLogQ := by
  rw [variant_iff_le_rhs, rhs_eq_container_sub_meanDepth]
  constructor <;> intro h <;> linarith

theorem variant_of_break_even
    (h : (sFactor (nC D) - 1) * D.qPilot.absLogQ ≤ logVol D (hullOf D (vcI D))) :
    -D.qPilot.absLogQ < (concreteVariantData D).rhsData.rhs := by
  linarith only [gap_eq_rhs_add D, gap_pos D, h]

end Iut.WallEquiv
end

noncomputable section
namespace Iut.WallEquiv
open Wall LocalTheory NumberField
variable (D : InitialThetaData.{0}) (i : Fin (nC D)) (p : Nat.Primes)

/-- The interval uses only a valuation, the residue characteristic and the ramification index. -/
theorem rootDepth_bounds (w : Fiber D.Fmod (.finite p)) :
    let e := ramIdx D.Kt (sectPlace D.placeSect w)
    ⌊rootRate D i p w - (logLatticeA p e + logLatticeB p e)⌋ ≤ rootDepth D i p w ∧
    rootDepth D i p w ≤ ⌊rootRate D i p w⌋ := by
  refine ⟨?_,Int.le_floor.mpr (rootDepth_le D i p w)⟩
  apply (rootDepth_exists D i p w).choose_spec.2
  have fit : ∀ (v : FinitePlace D.Kt) (x : completionAt D.Kt v) (_ : x ≠ 0)
      (_ : residueChar v = p),
      LocalConstruct.fits p v x ⌊ordp D.Kt v x - (logLatticeA p (ramIdx D.Kt v) +
        logLatticeB p (ramIdx D.Kt v))⌋ := by
    intro v x hx hv
    unfold LocalConstruct.fits
    rw [← hv]
    exact fun z hz => LocalConstruct.exists_mul_mem_logShell v hx hz
  exact fit _ _ (pow_ne_zero _ (D.qroot_ne_zero _)) (residueChar_sectPlace D.placeSect w)

theorem rootDepth_eq_floor (w : Fiber D.Fmod (.finite p))
    (hp : (p : ℕ) ≠ 2) (he : ramIdx D.Kt (sectPlace D.placeSect w) ≤ (p : ℕ) - 2) :
    rootDepth D i p w = ⌊rootRate D i p w⌋ := by
  obtain ⟨hl,hu⟩ := rootDepth_bounds D i p w
  rw [logLatticeA_add_B_eq_zero hp (ramIdx_pos' _) he, sub_zero] at hl
  exact le_antisymm hu hl

theorem ind2Term_tame
    (c : InitialThetaData.Lab (nC D) i → Fiber D.Fmod (.finite p))
    (hp : (p : ℕ) ≠ 2)
    (he : ramIdx D.Kt (sectPlace D.placeSect (c (InitialThetaData.distinguished _ i))) ≤
      (p : ℕ) - 2) :
    ind2Term D i p c =
      Int.fract (rootRate D i p (c (InitialThetaData.distinguished _ i))) * Real.log p := by
  rw [ind2Term_exact, rootDepth_eq_floor D i p _ hp he]
  rfl

theorem rootDepth_zero_of_small (w : Fiber D.Fmod (.finite p))
    (hp : (p : ℕ) ≠ 2) (he : ramIdx D.Kt (sectPlace D.placeSect w) ≤ (p : ℕ) - 2)
    (hs : rootRate D i p w < 1) : rootDepth D i p w = 0 := by
  rw [rootDepth_eq_floor D i p w hp he]
  exact Int.floor_eq_zero_iff.mpr ⟨D.ordp_pow_nonneg _ _,hs⟩

end Iut.WallEquiv
end

noncomputable section
namespace Iut.WallEquiv
open Wall LocalTheory NumberField
variable (D : InitialThetaData.{0})

abbrev DepthTable := ∀ (_ : Fin (nC D)) (p : Nat.Primes), Fiber D.Fmod (.finite p) → ℤ

/-- A finite sum, indexed only by the bad characteristics and the places over them. -/
def totalShift (f : DepthTable D) : ℝ :=
  (∑ i : Fin (nC D), ∑ q ∈ D.badChars.attach,
    let p : Nat.Primes := ⟨q.val, D.badChars_prime _ q.property⟩
    ∑ w : Fiber D.Fmod (.finite p),
      weight D.Fmod (.finite p) w * ((f i p w : ℝ) * Real.log p)) / nC D

theorem meanDepth_finite : meanDepth D = totalShift D (rootDepth D) := by
  classical
  refine congrArg₂ (· / ·) (Finset.sum_congr rfl fun i _ => ?_) rfl
  have hs : Function.support (depthAt D i) ⊆ ↑(badPrimePlaces D) := by
    intro v hv
    rcases v with p | _
    · by_contra h
      apply hv
      apply depthAt_zero
      intro hp
      apply h
      simp only [badPrimePlaces, Finset.coe_image, Set.mem_image, Finset.mem_coe,
        Finset.mem_attach, true_and, Subtype.exists]
      exact ⟨p,hp,rfl⟩
    · exact absurd rfl hv
  rw [finsum_eq_sum_of_support_subset _ hs, badPrimePlaces, Finset.sum_image]
  · rfl
  · intro p _ q _ h
    have he := congrArg Subtype.val (RationalPlace.finite.inj h)
    exact Subtype.ext he

theorem totalShift_mono {f g : DepthTable D} (h : ∀ i p w, f i p w ≤ g i p w) :
    totalShift D f ≤ totalShift D g := by
  unfold totalShift
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun q _ => ?_
  let p : Nat.Primes := ⟨q.val, D.badChars_prime _ q.property⟩
  exact Finset.sum_le_sum fun w _ =>
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (Int.cast_le.mpr (h i p w))
      (Real.log_pos (by exact_mod_cast p.2.one_lt)).le) (weight_pos _ _ _).le

def highDepth : DepthTable D := fun i p w => ⌊rootRate D i p w⌋
open scoped Classical in
def lowDepth : DepthTable D := fun i p w =>
  if IsBadK D (sectPlace D.placeSect w) then
    let e := ramIdx D.Kt (sectPlace D.placeSect w)
    ⌊rootRate D i p w - (logLatticeA p e + logLatticeB p e)⌋
  else 0

theorem meanDepth_bounds :
    totalShift D (lowDepth D) ≤ meanDepth D ∧ meanDepth D ≤ totalShift D (highDepth D) := by
  rw [meanDepth_finite]
  refine ⟨totalShift_mono D ?_, totalShift_mono D fun i p w => (rootDepth_bounds D i p w).2⟩
  intro i p w
  unfold lowDepth
  split
  · exact (rootDepth_bounds D i p w).1
  · rename_i hv
    exact (depth_zero_of_good D i p w hv).2.ge

theorem variant_of_floor_bound
    (h : totalShift D (highDepth D) ≤ logVol D (hullOf D (vcI D)) + D.qPilot.absLogQ) :
    Corollary312Variant (concreteVariantData D) :=
  (variant_iff_depth D).mpr ((meanDepth_bounds D).2.trans h)

theorem not_variant_of_lower_bound
    (h : logVol D (hullOf D (vcI D)) + D.qPilot.absLogQ < totalShift D (lowDepth D)) :
    ¬ Corollary312Variant (concreteVariantData D) :=
  fun hv => (not_le.mpr h) ((meanDepth_bounds D).1.trans ((variant_iff_depth D).mp hv))

end Iut.WallEquiv
end

namespace Iut.WallEquiv
open Wall LocalTheory NumberField
variable (D : InitialThetaData.{0}) (i : Fin (nC D)) (p : Nat.Primes)

/-- The sign of the weighted packet, as opposed to the sign at a single tuple. -/
theorem gapHullAt_pos_iff_badChar :
    0 < gapHullAt D i (.finite p) ↔ (p : ℕ) ∈ D.badChars := by
  classical
  constructor
  · intro h
    by_contra hgood
    exact h.ne' (gapHullAt_eq_zero D i p hgood)
  · intro hp
    obtain ⟨a,ha,hchar⟩ := Finset.mem_image.mp hp
    obtain ⟨u,hu,hau⟩ := D.bad_finite.mem_toFinset.mp ha
    have eq : (⟨residueChar u, Iut.residueChar_prime u⟩ : Nat.Primes) = p :=
      Subtype.ext ((residueChar_eq_of_liesOver hau).symm.trans hchar)
    subst p
    exact gapHullAt_pos_of_bad D i _ ⟨Place.finite u,rfl⟩ ⟨u,hu,D.V.sectFin_liesOver u⟩

theorem variant_iff_finite :
    Corollary312Variant (concreteVariantData D) ↔
    totalShift D (rootDepth D) ≤ logVol D (hullOf D (vcI D)) + D.qPilot.absLogQ := by
  rw [variant_iff_depth, meanDepth_finite]

end Iut.WallEquiv

-- Dependency audit
#print axioms Iut.LocalConstruct.componentVol_lt_of_ssubset_finite
#print axioms Iut.LocalTheory.componentVol_leastHull_lt_of_ssubset
#print axioms Iut.WallEquiv.ind2Term_pos_of_witness
#print axioms Iut.WallEquiv.ind2Term_pos_iff_exists_indAut
#print axioms Iut.primitive_lattice_aut
#print axioms Iut.LocalConstruct.instAlgebraPadicIntFactor
#print axioms Iut.LocalConstruct.instIsScalarTowerPadicIntFactor
#print axioms Iut.LocalConstruct.instIsTorsionFreePadicIntFactor
#print axioms Iut.LocalConstruct.exists_factorLogShell_submodule
#print axioms Iut.LocalConstruct.factorLogShell_fg
#print axioms Iut.LocalConstruct.span_factorLogShell_eq_top
#print axioms Iut.LocalConstruct.exists_factorLogShell_lattice
#print axioms Iut.LocalConstruct.fits_bound
#print axioms Iut.LocalConstruct.depth_exists
#print axioms Iut.LocalConstruct.primitive_at_depth
#print axioms Iut.LocalConstruct.max_primitive
#print axioms Iut.LocalConstruct.primitive_move
#print axioms Iut.LocalConstruct.fit_subset
#print axioms Iut.LocalConstruct.move_generator
#print axioms Iut.LocalConstruct.exact_hull
#print axioms Iut.LocalConstruct.vol_shift
#print axioms Iut.LocalConstruct.orbit_excess
#print axioms Iut.InitialThetaData.not_integer_mul_ordp_qroot_of_bad
#print axioms Iut.InitialThetaData.exists_noninteger_ordp_qroot_sect
#print axioms Iut.WallEquiv.rootDepth_exists
#print axioms Iut.WallEquiv.rootDepth_le
#print axioms Iut.WallEquiv.excess_at
#print axioms Iut.WallEquiv.ind2Term_exact
#print axioms Iut.WallEquiv.rootRate_not_integer
#print axioms Iut.WallEquiv.depth_zero_of_good
#print axioms Iut.WallEquiv.ind2Term_lower
#print axioms Iut.WallEquiv.ind2Term_pos_iff_bad
#print axioms Iut.WallEquiv.gapHullAt_single
#print axioms Iut.WallEquiv.gapHullAt_pos_of_bad
#print axioms Iut.WallEquiv.gap_pos
#print axioms Iut.WallEquiv.depthAt_eq
#print axioms Iut.WallEquiv.depthAt_zero
#print axioms Iut.WallEquiv.finite_support_depthAt
#print axioms Iut.WallEquiv.meanDepth_eq
#print axioms Iut.WallEquiv.rhs_eq_container_sub_meanDepth
#print axioms Iut.WallEquiv.variant_iff_depth
#print axioms Iut.WallEquiv.variant_of_break_even
#print axioms Iut.WallEquiv.rootDepth_bounds
#print axioms Iut.WallEquiv.rootDepth_eq_floor
#print axioms Iut.WallEquiv.ind2Term_tame
#print axioms Iut.WallEquiv.rootDepth_zero_of_small
#print axioms Iut.WallEquiv.meanDepth_finite
#print axioms Iut.WallEquiv.totalShift_mono
#print axioms Iut.WallEquiv.meanDepth_bounds
#print axioms Iut.WallEquiv.variant_of_floor_bound
#print axioms Iut.WallEquiv.not_variant_of_lower_bound
#print axioms Iut.WallEquiv.gapHullAt_pos_iff_badChar
#print axioms Iut.WallEquiv.variant_iff_finite

/- Epistemic Exoskeleton v0.14 and v0.15. Extracted declarations.
   any_base.lean (blob daa017e2dfa01641889074999428a6b1e2259203)
   Arbitrary.lean (blob 28c03b1a12689b52360f206e0e00db96e43a6d34)
   Context reduced to the dependencies of run_div and zeroes_read. -/
namespace Multiplication
/-- 1桁ずつ読む筆算。`S` は記憶(かけ算なら繰り上がり)、`Q` は1桁の問題、`D` は答えの1桁 -/
structure Machine (S Q D : Type) where
  next : S → Q → S
  out  : S → Q → D

section
variable {S Q D : Type}

/-- 問題を読み終えたときの記憶 -/
def run (M : Machine S Q D) : S → List Q → S
  | s, [] => s
  | s, p :: w => run M (M.next s p) w

/-- 答え。読んだ順に並べる(右端の桁から) -/
def answer (M : Machine S Q D) : S → List Q → List D
  | _, [] => []
  | s, p :: w => M.out s p :: answer M (M.next s p) w
theorem answer_length (M : Machine S Q D) (w : List Q) (s : S) : (answer M s w).length = w.length := by
  induction w generalizing s with
  | nil => rfl
  | cons p u ih => simp [answer, ih]
end
/-- 並べた数字が表す数。右端の桁から並べる -/
def value {b : Nat} : List (Fin b) → Nat
  | [] => 0
  | d :: w => d.val + b * value w
end Multiplication

open Multiplication
namespace Arbitrary

variable {b m k : Nat}

/-- v0.14 の times から倍率の上限を外したもの。 -/
def mulMachine (b m : Nat) (hb : 0 < b) : Machine (Fin m) (Fin b) (Fin b) where
  next c d := ⟨(m * d.val + c.val) / b, by
    apply Nat.div_lt_of_lt_mul
    have h := Nat.mul_le_mul_left m d.isLt
    rw [Nat.mul_succ, Nat.mul_comm m b] at h
    have := c.isLt
    omega⟩
  out c d := ⟨(m * d.val + c.val) % b, Nat.mod_lt _ hb⟩

/-- v0.14 の times_correct の計算は m > b でも通用する。 -/
theorem mul_correct (hb : 0 < b) : ∀ (w : List (Fin b)) (c : Fin m),
    value (answer (mulMachine b m hb) c w) + b ^ w.length * (run (mulMachine b m hb) c w).val = m * value w + c.val
  | [], c => by simp [answer, run, value]
  | d :: w, c => by
    let A := mulMachine b m hb
    have ih := mul_correct hb w (A.next c d)
    have h1 : (A.out c d).val + b * (A.next c d).val = m * d.val + c.val := Nat.mod_add_div _ _
    change (A.out c d).val + b * value (answer A (A.next c d) w) +
      b ^ (w.length + 1) * (run A (A.next c d) w).val = m * (d.val + b * value w) + c.val
    have h3 := congrArg (fun x => b * x) ih
    simp only [Nat.mul_add] at h3
    rw [Nat.pow_succ, Nat.mul_comm (b ^ w.length) b, Nat.mul_assoc, Nat.mul_add, ← Nat.mul_left_comm b m (value w)]
    dsimp only [A] at *
    omega

theorem value_lt : ∀ w : List (Fin b), value w < b ^ w.length
  | [] => by simp [value]
  | d::w => by
    have h := Nat.mul_le_mul_left b (value_lt w)
    rw [Nat.mul_succ] at h
    rw [value, List.length_cons, Nat.pow_succ, Nat.mul_comm _ b]
    have := d.isLt
    omega

theorem run_div (hb : 0 < b) (w : List (Fin b)) (c : Fin m) :
    (run (mulMachine b m hb) c w).val = (m * value w + c.val) / (b ^ w.length) := by
  have h := mul_correct hb w c
  have hv := value_lt (answer (mulMachine b m hb) c w)
  rw [answer_length] at hv
  rw [Nat.mul_comm (b^w.length)] at h
  symm
  apply Nat.div_eq_of_lt_le
  · omega
  · rw [Nat.succ_mul]; omega

/-- 長さ k の基数 b 表現。 -/
def expand (b : Nat) (hb : 0 < b) : Nat → Nat → List (Fin b)
  | 0, _ => []
  | n+1, x => ⟨x%b, Nat.mod_lt _ hb⟩ :: expand b hb n (x/b)

theorem expand_length (hb : 0 < b) : ∀ n x, (expand b hb n x).length = n
  | 0, _ => rfl
  | n+1, x => by simp [expand, expand_length hb n]

theorem expand_value (hb : 0 < b) : ∀ n x, x < b^n → value (expand b hb n x) = x
  | 0, x, h => by simp at h; simp [expand, value, h]
  | n+1, x, h => by
    rw [Nat.pow_succ] at h
    rw [expand, value, expand_value hb n (x/b) ((Nat.div_lt_iff_lt_mul hb).mpr h)]
    exact Nat.mod_add_div _ _

def zeroes (b : Nat) (hb : 0 < b) (k : Nat) : List (Fin b) := List.replicate k ⟨0,hb⟩

theorem zeroes_value (hb : 0 < b) : ∀ k, value (zeroes b hb k) = 0
  | 0 => rfl
  | k+1 => by
    change 0 + b * value (zeroes b hb k) = 0
    simp [zeroes_value hb k]

theorem zeroes_read (hb : 0 < b) (hk : m ≤ b^k) (r : Fin m) :
    value (answer (mulMachine b m hb) r (zeroes b hb k)) = r.val ∧
    (run (mulMachine b m hb) r (zeroes b hb k)).val = 0 := by
  have h := mul_correct hb (zeroes b hb k) r
  have hr : (run (mulMachine b m hb) r (zeroes b hb k)).val = 0 := by
    rw [run_div, zeroes_value, Nat.mul_zero, Nat.zero_add]
    have hl : (zeroes b hb k).length = k := List.length_replicate ..
    rw [hl]
    exact Nat.div_eq_of_lt (Nat.lt_of_lt_of_le r.isLt hk)
  rw [hr, Nat.mul_zero, Nat.add_zero, zeroes_value, Nat.mul_zero, Nat.zero_add] at h
  exact ⟨h, hr⟩


end Arbitrary


/- EE v0.15, ProductGraph.lean (10bf3bbb2e8b8a07cd4c6b138f372e6e87c28a24)
   and ShortestBFS.lean (3d1268bd20ccc97826a94d1a6d9b01e0d05626db).
   List.bind and List.mem_bind updated to flatMap and mem_flatMap in Lean 4.32. -/
namespace ProductGraph
section Closure
variable {V Q : Type} [DecidableEq V]

/-- One deterministic transition for each symbol. -/
def expand (step : V → Q → V) (alphabet : List Q) (L : List V) :=
  L.flatMap fun x => alphabet.map (step x)

omit [DecidableEq V] in
theorem in_expand {step : V → Q → V} {alphabet : List Q} {L : List V} {y : V} :
    y ∈ expand step alphabet L ↔ ∃ x ∈ L, ∃ p ∈ alphabet, step x p = y := by
  simp [expand,List.mem_flatMap]


end Closure
end ProductGraph
namespace ShortestBFS
open ProductGraph

section Search
variable {V Q : Type} (step : V → Q → V) (alphabet : List Q) (goal : V → Bool)

/-- The same vertex may appear several times in a layer. This does not
affect the first accepting layer. No ordering on functions is required. -/
def walk : V → List Q → V
  | x,[] => x
  | x,p::w => walk (step x p) w

theorem walk_append (x : V) (u v : List Q) :
    walk step x (u ++ v) = walk step (walk step x u) v := by
  induction u generalizing x with
  | nil => rfl
  | cons _ _ ih => exact ih _

/-- Search at most n layers forward from L. Sentinel n+1 means failure. -/
def seek : Nat → List V → Nat
  | 0,L => if L.any goal then 0 else 1
  | n+1,L => if L.any goal then 0 else 1 + seek n (expand step alphabet L)

def Hit (L : List V) (n : Nat) : Prop :=
  ∃ x ∈ L, ∃ w, w.length = n ∧ goal (walk step x w) = true

theorem hit_zero (L : List V) : Hit step goal L 0 ↔ L.any goal = true := by
  simp [Hit,walk,List.any_eq_true]

theorem hit_succ (full : ∀ d, d ∈ alphabet) (L : List V) (n : Nat) :
    Hit step goal L (n+1) ↔ Hit step goal (expand step alphabet L) n := by
  constructor
  · rintro ⟨x,hx,w,hn,h⟩
    cases w with
    | nil => simp at hn
    | cons p w =>
      rw [List.length_cons] at hn
      exact ⟨_,in_expand.mpr ⟨x,hx,p,full _,rfl⟩,w,Nat.succ.inj hn,h⟩
  · rintro ⟨y,hy,w,hn,h⟩
    obtain ⟨x,hx,p,_,rfl⟩ := in_expand.mp hy
    exact ⟨x,hx,p::w,by rw [List.length_cons,hn],h⟩

theorem seek_first (full : ∀ d, d ∈ alphabet) {L : List V} {n fuel : Nat}
    (ok : Hit step goal L n) (low : ∀ t, Hit step goal L t → n ≤ t) (room : n ≤ fuel) :
    seek step alphabet goal fuel L = n := by
  induction n generalizing L fuel with
  | zero =>
    have := (hit_zero step goal L).mp ok
    cases fuel <;> simp [seek,this]
  | succ n ih =>
    cases fuel with
    | zero => omega
    | succ k =>
      have miss : L.any goal ≠ true := by
        intro a
        have := low _ ((hit_zero step goal L).mpr a)
        omega
      have next := (hit_succ step alphabet goal full L n).mp ok
      have best : ∀ t, Hit step goal (expand step alphabet L) t → n ≤ t := by
        intro t ht
        have := low _ ((hit_succ step alphabet goal full L t).mpr ht)
        omega
      rw [seek,if_neg miss,ih next best (by omega),Nat.add_comm]

end Search


end ShortestBFS

namespace Iut.EE
open Multiplication Arbitrary ShortestBFS
open Iut.Wall Iut.WallEquiv Iut.LocalTheory NumberField

/-- Read the high part of N*A/B directly from the output, even when N > B.
    A/B may itself exceed 1. The digit fed to the machine is A % B. -/
def readHigh (B N A : ℕ) (hb : 0 < B) (hn : 0 < N) : ℕ :=
  let F := mulMachine B N hb
  let digit : Fin B := ⟨A % B, Nat.mod_lt A hb⟩
  let carry := run F ⟨0,hn⟩ [digit]
  N * (A / B) + value (answer F carry (zeroes B hb 2))

theorem readHigh_eq (B N A : ℕ) (hb : 0 < B) (hn : 0 < N) (hk : N ≤ B^2) :
    readHigh B N A hb hn = (N*A)/B := by
  unfold readHigh
  dsimp only
  rw [(zeroes_read hb hk _).1, run_div]
  simp only [List.length_cons,List.length_nil,value,Nat.zero_add,Nat.pow_one,Nat.mul_zero,Nat.add_zero]
  have he : N*A = N*(A%B) + B*(N*(A/B)) := by
    calc
      _ = N*(A%B+B*(A/B)) := by rw [Nat.mod_add_div]
      _ = _ := by ring
  rw [he,Nat.add_mul_div_left _ _ hb, Nat.add_comm]

theorem readHigh_floor (B N A : ℕ) (hb : 0 < B) (hn : 0 < N) (hk : N ≤ B^2) :
    (readHigh B N A hb hn : ℤ) = ⌊(N : ℝ) * A / B⌋ := by
  rw [readHigh_eq B N A hb hn hk, ← Nat.cast_mul, ← Int.natCast_floor_eq_floor (by positivity),
    Nat.floor_div_eq_div]

abbrev loc (D : InitialThetaData.{0}) (p : Nat.Primes) := Fiber D.Fmod (.finite p)

noncomputable def den (D : InitialThetaData.{0}) (v : FinitePlace D.F) := 2 * D.ℓ * ramIdx D.F v

theorem den_ge (D : InitialThetaData.{0}) (v : FinitePlace D.F) :
    D.ℓ ≤ den D v := by
  unfold den
  exact le_trans (by omega : D.ℓ ≤ 2 * D.ℓ) (Nat.le_mul_of_pos_right _ (ramIdx_pos' v))

theorem den_pos (D : InitialThetaData.{0}) (v : FinitePlace D.F) : 0 < den D v :=
  lt_of_lt_of_le D.prime.ℓ_prime.pos (den_ge D v)

theorem slots (D : InitialThetaData.{0}) (i : Fin (nC D)) : i.val+1 < D.ℓ := by
  have := i.isLt
  unfold nC at this
  omega

section Local
variable (D : InitialThetaData.{0}) (i : Fin (nC D)) (p : Nat.Primes)
    (w : loc D p) (v : FinitePlace D.F) (hv : v ∈ badPlacesOver D.F D.E D.VBad)
    (h : FinitePlace.LiesOver (sectPlace D.placeSect w) v)

noncomputable def topDigit (D : InitialThetaData.{0}) (i : Fin (nC D)) (v : FinitePlace D.F)
    (hv : v ∈ badPlacesOver D.F D.E D.VBad) : ℕ :=
  readHigh (den D v) ((i.val+1)^2) (D.qOrder v hv) (den_pos D v) (by positivity)

include h in
theorem rate_eq :
    rootRate D i p w = (((i.val+1)^2 : ℕ) : ℝ) * D.qOrder v hv / den D v := by
  rw [rootRate,ordp_pow',D.ordp_qroot _ v h hv, ← mul_div_assoc]
  simp only [den,Nat.cast_mul,Nat.cast_ofNat]

include h in
theorem topDigit_eq :
    (topDigit D i v hv : ℤ) = highDepth D i p w := by
  unfold highDepth topDigit
  rw [rate_eq D i p w v hv h]
  exact readHigh_floor _ _ _ _ _ (Nat.pow_le_pow_left ((slots D i).le.trans (den_ge D v)) _)

include h in
theorem depth_le_read : rootDepth D i p w ≤ (topDigit D i v hv : ℤ) := by
  rw [topDigit_eq D i p w v hv h]
  exact (rootDepth_bounds D i p w).2

include h in
theorem depth_eq_read (hp : (p : ℕ) ≠ 2)
    (he : ramIdx D.Kt (sectPlace D.placeSect w) ≤ (p : ℕ) - 2) :
    rootDepth D i p w = (topDigit D i v hv : ℤ) := by
  rw [topDigit_eq D i p w v hv h]
  exact rootDepth_eq_floor D i p w hp he
end Local
end Iut.EE

namespace Iut.EE
open ShortestBFS Wall WallEquiv LocalTheory NumberField

def down (x : ℤ) (_ : Unit) := x-1

theorem down_walk (x : ℤ) (w : List Unit) :
    walk down x w = x - (w.length : ℤ) := by
  induction w generalizing x with
  | nil => simp [walk]
  | cons _ _ ih =>
    rw [walk,ih,List.length_cons]
    unfold down
    omega

/-- A bounded search over possible integer shifts, with a specified Boolean test. -/
def correction (lo hi : ℤ) (test : ℤ → Bool) : ℕ :=
  seek down [()] test (hi-lo).toNat [hi]

theorem correct_shift {lo hi m : ℤ} {test : ℤ → Bool} (hl : lo ≤ m) (hu : m ≤ hi)
    (yes : test m = true) (best : ∀ n, test n = true → n ≤ m) :
    hi - (correction lo hi test : ℤ) = m := by
  have ok : Hit down test [hi] (hi-m).toNat := by
    refine ⟨hi, by simp, List.replicate (hi-m).toNat (), List.length_replicate .., ?_⟩
    rw [down_walk,List.length_replicate,show hi - (↑(hi-m).toNat : ℤ) = m by omega]
    exact yes
  have low : ∀ t, Hit down test [hi] t → (hi-m).toNat ≤ t := by
    rintro t ⟨x,hx,w,hw,ht⟩
    simp only [List.mem_singleton] at hx
    rw [hx,down_walk,hw] at ht
    have := best _ ht
    omega
  have eq : correction lo hi test = (hi-m).toNat :=
    seek_first down [()] test (by simp) ok low (by omega)
  rw [eq]
  omega

variable (D : InitialThetaData.{0})
abbrev Tests := ∀ (_ : Fin (nC D)) (p : Nat.Primes), loc D p → ℤ → Bool
def faithful (T : Tests D) : Prop :=
  ∀ i p w n, T i p w n = true ↔ rootFits D i p w n

noncomputable def scan (T : Tests D) : DepthTable D := fun i p w =>
  highDepth D i p w - (correction (lowDepth D i p w) (highDepth D i p w) (T i p w) : ℤ)

theorem shift_interval (i : Fin (nC D)) (p : Nat.Primes) (w : loc D p) :
    lowDepth D i p w ≤ rootDepth D i p w ∧ rootDepth D i p w ≤ highDepth D i p w := by
  refine ⟨?_,(rootDepth_bounds D i p w).2⟩
  unfold lowDepth
  split
  · exact (rootDepth_bounds D i p w).1
  · rename_i hv
    exact (depth_zero_of_good D i p w hv).2.ge

theorem scan_exact (T : Tests D) (ht : faithful D T) : scan D T = rootDepth D := by
  funext i p w
  have h := (rootDepth_exists D i p w).choose_spec
  obtain ⟨hl,hu⟩ := shift_interval D i p w
  exact correct_shift hl hu ((ht i p w _).mpr h.1) (fun n hn => h.2 n ((ht i p w n).mp hn))

theorem variant_by_scan (T : Tests D) (ht : faithful D T) :
    Corollary312Variant (concreteVariantData D) ↔
      totalShift D (scan D T) ≤ logVol D (hullOf D (vcI D)) + D.qPilot.absLogQ := by
  rw [scan_exact D T ht,variant_iff_finite]

/- No effective access to membership is presumed by this logical instance. -/
open scoped Classical in
noncomputable def oracle : Tests D := fun i p w n => decide (rootFits D i p w n)

theorem oracle_correct : faithful D (oracle D) := by
  intro i p w n
  simp [oracle]

theorem unconditional_scan :
    meanDepth D = totalShift D (scan D (oracle D)) := by
  rw [scan_exact D _ (oracle_correct D),meanDepth_finite]

end Iut.EE

namespace Iut.EE
open Wall WallEquiv NumberField LocalTheory
open scoped BigOperators

/-- Minimum sum of distinct, strictly positive naturals. -/
theorem distinct_sum (s : Finset ℕ) (hp : ∀ x ∈ s, 0 < x) :
    s.card * (s.card + 1) ≤ 2 * ∑ x ∈ s, x := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases hs : s.Nonempty
    · obtain ⟨m,hm,hmax⟩ := Finset.exists_max_image s id hs
      have hs' : s ⊆ Finset.Icc 1 m := fun a ha => Finset.mem_Icc.mpr ⟨hp a ha,hmax a ha⟩
      have hcard := Finset.card_le_card hs'
      rw [Nat.card_Icc] at hcard
      have h := ih (s.erase m) (Finset.erase_ssubset hm) (fun x hx => hp x (Finset.mem_of_mem_erase hx))
      have he := Finset.card_erase_add_one hm
      have hu := Finset.sum_erase_add _ (fun x : ℕ => x) hm
      rw [← hu,← he]
      have hm2 : (s.erase m).card + 1 ≤ m := by omega
      nlinarith only [hm2,h]
    · simp [Finset.not_nonempty_iff_eq_empty.mp hs]

theorem squares_inj {ℓ B A n : ℕ} (hl : ℓ.Prime) (hd : ℓ ∣ B) (ha : Nat.Coprime ℓ A)
    (hn : 2*n < ℓ) :
    Function.Injective (fun i : Fin n => ((i.val+1)^2*A)%B) := by
  intro i j eq
  have he : (i.val+1)^2 ≡ (j.val+1)^2 [MOD ℓ] :=
    Nat.ModEq.cancel_right_of_coprime ha (Nat.ModEq.of_dvd hd eq)
  have lt : ∀ u v : Fin n, (u.val+1)^2 ≡ (v.val+1)^2 [MOD ℓ] → ¬ u.val < v.val := by
    intro u v h huv
    have hdv := (Nat.modEq_iff_dvd' (Nat.pow_le_pow_left (by omega) 2)).mp h
    rw [Nat.sq_sub_sq] at hdv
    rcases hl.dvd_mul.mp hdv with h1|h1
    · exact (Nat.not_dvd_of_pos_of_lt (by omega) (by omega)) h1
    · exact (Nat.not_dvd_of_pos_of_lt (by omega) (by omega)) h1
  exact Fin.ext (by have := lt i j he; have := lt j i he.symm; omega)

theorem residue_sum {ℓ B A n : ℕ} (hl : ℓ.Prime) (hd : ℓ ∣ B) (ha : Nat.Coprime ℓ A)
    (hn : 2*n < ℓ) :
    n*(n+1) ≤ 2 * ∑ i : Fin n, ((i.val+1)^2*A)%B := by
  let r := fun i : Fin n => ((i.val+1)^2*A)%B
  have inj : Function.Injective r := squares_inj hl hd ha hn
  have hp : ∀ x ∈ Finset.univ.image r, 0 < x := by
    intro x hx
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
    apply Nat.pos_of_ne_zero
    intro hz
    have dv := hd.trans (Nat.dvd_of_mod_eq_zero hz)
    have hi : Nat.Coprime ℓ (i.val+1) :=
      hl.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))
    exact (hl.coprime_iff_not_dvd.mp ((hi.pow_right 2).mul_right ha)) dv
  have h := distinct_sum _ hp
  rw [Finset.card_image_of_injective _ inj,Finset.card_univ,Fintype.card_fin,
    Finset.sum_image inj.injOn] at h
  exact h
end Iut.EE

namespace Iut.EE
open Wall WallEquiv NumberField LocalTheory

variable (D : InitialThetaData.{0}) (p : Nat.Primes) (w : loc D p)
    (v : FinitePlace D.F) (hv : v ∈ badPlacesOver D.F D.E D.VBad)
    (h : FinitePlace.LiesOver (sectPlace D.placeSect w) v)

theorem readHigh_balance (B N A : ℕ) (hb : 0 < B) (hn : 0 < N) (hk : N ≤ B^2) :
    ((N : ℝ)*A/B - (readHigh B N A hb hn : ℝ))* B = ((N*A)%B : ℕ) := by
  rw [readHigh_eq B N A hb hn hk, sub_mul, div_mul_cancel₀ _ (by positivity)]
  have eq : (((N*A)%B : ℕ) : ℝ) + (B : ℝ)*((N*A/B : ℕ) : ℝ) = (N : ℝ)*A := by
    exact_mod_cast Nat.mod_add_div (N*A) B
  linarith only [eq]

include h in
theorem remainder_eq (i : Fin (nC D)) :
    (rootRate D i p w - (topDigit D i v hv : ℝ)) * den D v =
      (((i.val+1)^2 * D.qOrder v hv)%den D v : ℕ) := by
  rw [rate_eq D i p w v hv h]
  exact readHigh_balance _ _ _ _ _ (Nat.pow_le_pow_left ((slots D i).le.trans (den_ge D v)) _)

theorem residue_floor :
    nC D * (nC D + 1) ≤ 2 * ∑ i : Fin (nC D), ((i.val+1)^2*D.qOrder v hv)%den D v := by
  have h5 : 5 ≤ D.ℓ := D.prime.five_le
  have hl : Nat.Prime D.ℓ := D.prime.ℓ_prime
  refine residue_sum hl ?_ (D.coprime_qOrder v hv) ?_
  · unfold den
    exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  · unfold nC
    omega

/- Quantitative bound even before any lattice membership queries. -/
include h in
theorem carry_cost (hv : v ∈ badPlacesOver D.F D.E D.VBad) :
    (nC D : ℝ) * ((nC D : ℝ)+1) / (2 * den D v) ≤
    ∑ i : Fin (nC D), (rootRate D i p w - (topDigit D i v hv : ℝ)) := by
  have hd : (0:ℝ) < den D v := by exact_mod_cast den_pos D v
  rw [div_le_iff₀ (by positivity), mul_left_comm, ← mul_assoc]
  have hu := residue_floor D v hv
  have he : (nC D : ℝ) * ((nC D : ℝ)+1) ≤ 2 *
      ∑ i : Fin (nC D), ((((i.val+1)^2*D.qOrder v hv)%den D v : ℕ) : ℝ) := by
    exact_mod_cast hu
  simp_rw [← remainder_eq D p w v hv h] at he
  rw [← Finset.sum_mul] at he
  linarith only [he]

include h in
theorem charged_floor (hv : v ∈ badPlacesOver D.F D.E D.VBad) :
    (nC D : ℝ) * ((nC D : ℝ)+1) / (2 * den D v) ≤
    ∑ i : Fin (nC D), (rootRate D i p w - (rootDepth D i p w : ℝ)) := by
  refine le_trans (carry_cost D p w v h hv) (Finset.sum_le_sum fun i _ => sub_le_sub_left ?_ _)
  exact_mod_cast depth_le_read D i p w v hv h
end Iut.EE

noncomputable section
namespace Iut.EE
open Wall WallEquiv NumberField LocalTheory
open scoped Classical
variable (D : InitialThetaData.{0}) (p : Nat.Primes) (w : loc D p)

theorem above_bad (h : IsBadK D (sectPlace D.placeSect w)) :
    ∃ v ∈ badPlacesOver D.F D.E D.VBad, FinitePlace.LiesOver (sectPlace D.placeSect w) v :=
  exists_liesOver_of_isBadPlace D.E D.prime.torsionField h

def digits : DepthTable D := fun i p w =>
  if h : IsBadK D (sectPlace D.placeSect w) then
    (topDigit D i (above_bad D p w h).choose (above_bad D p w h).choose_spec.1 : ℤ)
  else 0

theorem digits_eq : digits D = highDepth D := by
  funext i p w
  unfold digits
  split
  · rename_i h
    exact topDigit_eq D i p w _ _ (above_bad D p w h).choose_spec.2
  · rename_i h
    simp [highDepth,(depth_zero_of_good D i p w h).1]

def readAndSearch (T : Tests D) : DepthTable D := fun i p w =>
  digits D i p w - (correction (lowDepth D i p w) (digits D i p w) (T i p w) : ℤ)

theorem combined_exact (T : Tests D) (ht : faithful D T) :
    readAndSearch D T = rootDepth D := by
  unfold readAndSearch
  rw [digits_eq]
  exact scan_exact D T ht

theorem variant_iff_combined (T : Tests D) (ht : faithful D T) :
    Corollary312Variant (concreteVariantData D) ↔
      totalShift D (readAndSearch D T) ≤ logVol D (hullOf D (vcI D)) + D.qPilot.absLogQ := by
  rw [combined_exact D T ht,variant_iff_finite]

def allowance : ℝ :=
  if h : IsBadK D (sectPlace D.placeSect w) then
    ((nC D : ℝ) + 1) / (2 * den D (above_bad D p w h).choose) * Real.log p
  else 0

theorem allowance_pos (h : IsBadK D (sectPlace D.placeSect w)) : 0 < allowance D p w := by
  rw [allowance,dif_pos h]
  have hd := den_pos D (above_bad D p w h).choose
  exact mul_pos (by positivity) (Real.log_pos (by exact_mod_cast p.2.one_lt))

theorem allowance_nonneg : 0 ≤ allowance D p w := by
  by_cases h : IsBadK D (sectPlace D.placeSect w)
  · exact (allowance_pos D p w h).le
  · rw [allowance,dif_neg h]

theorem point_bound :
    (nC D : ℝ) * allowance D p w ≤
      ∑ i : Fin (nC D), ((rootRate D i p w - (rootDepth D i p w : ℝ)) * Real.log p) := by
  by_cases h : IsBadK D (sectPlace D.placeSect w)
  · have hh := (above_bad D p w h).choose_spec
    rw [allowance,dif_pos h,← Finset.sum_mul,← mul_assoc,← mul_div_assoc]
    exact mul_le_mul_of_nonneg_right (charged_floor D p w _ hh.2 hh.1)
      (Real.log_pos (by exact_mod_cast p.2.one_lt)).le
  · rw [allowance,dif_neg h,mul_zero]
    exact Finset.sum_nonneg fun i _ => mul_nonneg (sub_nonneg.mpr (rootDepth_le D i p w))
      (Real.log_pos (by exact_mod_cast p.2.one_lt)).le

def primeBound : ℝ := ∑ w : loc D p, weight D.Fmod (.finite p) w * allowance D p w

theorem prime_bound :
    (nC D : ℝ) * primeBound D p ≤ ∑ i : Fin (nC D), gapHullAt D i (.finite p) := by
  simp_rw [gapHullAt_single]
  rw [primeBound, Finset.mul_sum,Finset.sum_comm]
  refine Finset.sum_le_sum fun w _ => ?_
  rw [mul_left_comm, ← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (point_bound D p w) (weight_pos _ _ _).le

theorem primeBound_pos (hp : (p : ℕ) ∈ D.badChars) : 0 < primeBound D p := by
  obtain ⟨a,ha,hchar⟩ := Finset.mem_image.mp hp
  obtain ⟨u,hu,hau⟩ := D.bad_finite.mem_toFinset.mp ha
  have eq : (⟨residueChar u, Iut.residueChar_prime u⟩ : Nat.Primes) = p :=
    Subtype.ext ((residueChar_eq_of_liesOver hau).symm.trans hchar)
  subst p
  let q : Nat.Primes := ⟨residueChar u, Iut.residueChar_prime u⟩
  let z : loc D q := ⟨Place.finite u, rfl⟩
  have h := allowance_pos D q z ⟨u,hu,D.V.sectFin_liesOver u⟩
  exact (mul_pos (weight_pos D.Fmod (.finite q) z) h).trans_le
    (Finset.single_le_sum (fun x _ => mul_nonneg (weight_pos D.Fmod (.finite q) x).le
      (allowance_nonneg D q x)) (Finset.mem_univ z))

def guaranteed : ℝ :=
  ∑ q ∈ D.badChars.attach, primeBound D ⟨q.val,D.badChars_prime _ q.property⟩

theorem guaranteed_pos : 0 < guaranteed D := by
  obtain ⟨u, hu⟩ := D.global.bad_nonempty
  let b := D.V.sectFin u
  have hv : IsBadK D b := ⟨u,hu,D.V.sectFin_liesOver u⟩
  obtain ⟨v,hv',_⟩ := exists_liesOver_of_isBadPlace D.E D.prime.torsionField hv
  exact Finset.sum_pos (fun q _ => primeBound_pos D _ q.property)
    ⟨⟨residueChar v, D.bad_residueChar_mem _ hv'⟩, Finset.mem_attach _ _⟩

theorem gap_finite (i : Fin (nC D)) :
    (∑ᶠ t, gapHullAt D i t) =
      ∑ q ∈ D.badChars.attach, gapHullAt D i (.finite ⟨q.val,D.badChars_prime _ q.property⟩) := by
  have hs : Function.support (gapHullAt D i) ⊆ ↑(badPrimePlaces D) := by
    intro t ht
    rcases t with p | _
    · by_contra h
      apply ht
      apply gapHullAt_eq_zero
      intro hp
      apply h
      simp only [badPrimePlaces, Finset.coe_image, Set.mem_image, Finset.mem_coe,
        Finset.mem_attach, true_and, Subtype.exists]
      exact ⟨p,hp,rfl⟩
    · exact absurd rfl ht
  rw [finsum_eq_sum_of_support_subset _ hs,badPrimePlaces,Finset.sum_image]
  · rfl
  · intro p _ q _ h
    have he := congrArg Subtype.val (RationalPlace.finite.inj h)
    exact Subtype.ext he

theorem guaranteed_le_gap : guaranteed D ≤ gap D := by
  rw [gap_eq, le_div_iff₀ (by exact_mod_cast nC_pos D),mul_comm,guaranteed,Finset.mul_sum]
  simp_rw [gap_finite]
  rw [Finset.sum_comm (s := Finset.univ) (t := D.badChars.attach)]
  exact Finset.sum_le_sum fun q _ => prime_bound D _

theorem meanDepth_upper :
    meanDepth D ≤ sFactor (nC D) * D.qPilot.absLogQ - guaranteed D := by
  rw [meanDepth_eq]
  exact sub_le_sub_left (guaranteed_le_gap D) _

theorem variant_of_guarantee
    (h : (sFactor (nC D) - 1) * D.qPilot.absLogQ - logVol D (hullOf D (vcI D)) ≤ guaranteed D) :
    Corollary312Variant (concreteVariantData D) := by
  rw [variant_iff_depth]
  linarith only [meanDepth_upper D,h]

end Iut.EE
end

namespace Iut.EE
open Wall WallEquiv NumberField LocalTheory
open scoped Pointwise

section Closure
variable {K : Type*} [Field K] [NumberField K] {p : Nat.Primes} {w : FinitePlace K}
  {x : completionAt K w}

theorem fits_down (hres : residueChar w = p) {a b : ℤ} (hab : a ≤ b)
    (fit : LocalConstruct.fits p w x b) : LocalConstruct.fits p w x a := by
  intro z hz
  obtain ⟨u,hu,h⟩ := fit z hz
  let k : ℕ := (b-a).toNat
  have he : b = a + (k : ℤ) := by unfold k; omega
  have hp := LocalConstruct.norm_natCast_lt_one_completion hres
  let L := Reconstruction.logShellSub p.2 hp
  have hl : (L : Set (completionAt K w)) = logShell (completionAt K w) p :=
    Reconstruction.coe_logShellSub p.2 hp
  rw [←hl] at hu
  refine ⟨((p : ℕ)^k) • u,?_,?_⟩
  · rw [←hl]
    exact L.nsmul_mem hu _
  · rw [h,he,zpow_add₀ (by exact_mod_cast p.2.ne_zero),zpow_natCast,mul_assoc,
      nsmul_eq_mul,Nat.cast_pow]
end Closure

variable (D : InitialThetaData.{0}) (i : Fin (nC D)) (p : Nat.Primes) (w : loc D p)

theorem fits_iff (b : ℤ) :
    rootFits D i p w b ↔ b ≤ rootDepth D i p w := by
  have hm := (rootDepth_exists D i p w).choose_spec
  exact ⟨hm.2 b,fun h => fits_down (residueChar_sectPlace D.placeSect w) h hm.1⟩

/-- To lower an upper bound to b, it suffices to request a single escaping element. -/
def escape (b : ℤ) : Prop :=
  let v := sectPlace D.placeSect w
  let L := logShell (completionAt D.Kt v) p
  ∃ z ∈ L, ∀ u ∈ L, D.qroot v ^ (i.val+1)^2 * z ≠ ((p : ℕ) : completionAt D.Kt v)^(b+1) * u

theorem escape_iff (b : ℤ) : escape D i p w b ↔ rootDepth D i p w ≤ b := by
  have he : escape D i p w b ↔ ¬ rootFits D i p w (b+1) := by
    unfold rootFits LocalConstruct.fits
    push Not
    rfl
  rw [he,fits_iff]
  omega

abbrev Requests := ∀ (_ : Fin (nC D)) (p : Nat.Primes), loc D p → ℕ

noncomputable def proposed (k : Requests D) : DepthTable D :=
  fun i p w => digits D i p w - (k i p w : ℤ)

def certified (k : Requests D) : Prop :=
  ∀ i p w, k i p w = 0 ∨
    ((p : ℕ) ∈ D.badChars ∧ escape D i p w (proposed D k i p w))

theorem proposed_upper {k : Requests D} (hk : certified D k) :
    meanDepth D ≤ totalShift D (proposed D k) := by
  rw [meanDepth_finite]
  refine totalShift_mono D fun i p w => ?_
  rcases hk i p w with h|h
  · rw [proposed,digits_eq,h,Int.ofNat_zero,sub_zero]
    exact (shift_interval D i p w).2
  · exact (escape_iff D i p w _).mp h.2

theorem variant_iff_witnesses :
    Corollary312Variant (concreteVariantData D) ↔
    ∃ k : Requests D, certified D k ∧
      totalShift D (proposed D k) ≤ logVol D (hullOf D (vcI D)) + D.qPilot.absLogQ := by
  constructor
  · intro h
    let k : Requests D := fun i p w => (digits D i p w - rootDepth D i p w).toNat
    have eq : proposed D k = rootDepth D := by
      funext i p w
      have h1 := (shift_interval D i p w).2
      unfold proposed k
      rw [digits_eq]
      omega
    refine ⟨k,?_,by rw [eq]; exact (variant_iff_finite D).mp h⟩
    intro i p w
    by_cases hp : (p : ℕ) ∈ D.badChars
    · exact Or.inr ⟨hp,(escape_iff D i p w _).mpr (by rw [eq])⟩
    · have hn : ¬ IsBadK D (sectPlace D.placeSect w) :=
        not_isBadK_of_notMem D (by rw [residueChar_sectPlace D.placeSect]; exact hp)
      obtain ⟨hr,hd⟩ := depth_zero_of_good D i p w hn
      left
      simp [k,digits_eq,highDepth,hd,hr]
  · rintro ⟨k,hk,he⟩
    exact (variant_iff_depth D).mpr ((proposed_upper D hk).trans he)
end Iut.EE

namespace Iut.EE
open Multiplication Arbitrary

/-- In radix 26 the first output after the multiplication 36*25 is 16.
    Appending zeros exposes the carry as the two digits 8 and 1. -/
theorem example_digits :
    (answer (mulMachine 26 36 (by decide)) ⟨0,by decide⟩
      [⟨25,by decide⟩,⟨0,by decide⟩,⟨0,by decide⟩]).map Fin.val = [16,8,1] := by decide

theorem example_high : readHigh 26 36 25 (by decide) (by decide) = 34 := by decide

theorem example_scan : correction 31 34 (fun m => decide (m ≤ 32)) = 2 := by decide

end Iut.EE

-- Additional dependency audit
#print axioms Multiplication.answer_length
#print axioms Arbitrary.mul_correct
#print axioms Arbitrary.value_lt
#print axioms Arbitrary.run_div
#print axioms Arbitrary.expand_length
#print axioms Arbitrary.expand_value
#print axioms Arbitrary.zeroes_value
#print axioms Arbitrary.zeroes_read
#print axioms ProductGraph.in_expand
#print axioms ShortestBFS.walk_append
#print axioms ShortestBFS.hit_zero
#print axioms ShortestBFS.hit_succ
#print axioms ShortestBFS.seek_first
#print axioms Iut.EE.readHigh_eq
#print axioms Iut.EE.readHigh_floor
#print axioms Iut.EE.den_ge
#print axioms Iut.EE.den_pos
#print axioms Iut.EE.slots
#print axioms Iut.EE.rate_eq
#print axioms Iut.EE.topDigit_eq
#print axioms Iut.EE.depth_le_read
#print axioms Iut.EE.depth_eq_read
#print axioms Iut.EE.down_walk
#print axioms Iut.EE.correct_shift
#print axioms Iut.EE.shift_interval
#print axioms Iut.EE.scan_exact
#print axioms Iut.EE.variant_by_scan
#print axioms Iut.EE.oracle_correct
#print axioms Iut.EE.unconditional_scan
#print axioms Iut.EE.distinct_sum
#print axioms Iut.EE.squares_inj
#print axioms Iut.EE.residue_sum
#print axioms Iut.EE.readHigh_balance
#print axioms Iut.EE.remainder_eq
#print axioms Iut.EE.residue_floor
#print axioms Iut.EE.carry_cost
#print axioms Iut.EE.charged_floor
#print axioms Iut.EE.above_bad
#print axioms Iut.EE.digits_eq
#print axioms Iut.EE.combined_exact
#print axioms Iut.EE.variant_iff_combined
#print axioms Iut.EE.allowance_pos
#print axioms Iut.EE.allowance_nonneg
#print axioms Iut.EE.point_bound
#print axioms Iut.EE.prime_bound
#print axioms Iut.EE.primeBound_pos
#print axioms Iut.EE.guaranteed_pos
#print axioms Iut.EE.gap_finite
#print axioms Iut.EE.guaranteed_le_gap
#print axioms Iut.EE.meanDepth_upper
#print axioms Iut.EE.variant_of_guarantee
#print axioms Iut.EE.fits_down
#print axioms Iut.EE.fits_iff
#print axioms Iut.EE.escape_iff
#print axioms Iut.EE.proposed_upper
#print axioms Iut.EE.variant_iff_witnesses
#print axioms Iut.EE.example_digits
#print axioms Iut.EE.example_high
#print axioms Iut.EE.example_scan

/-
Epistemic Exoskeleton excerpts
MIT License

Copyright (c) 2026 boijaaa

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.

-/

/-
  規則 73　時計の列

  黒 1 マスから始めた規則 73 の模様は、次の「時計の列」と同じものである。

    ・時計が横にずっと並んでいる。まん中の時計だけ段 1 に鳴り、ほかは全部、段 0 に鳴る。
    ・鳴った瞬間に、両どなりのうちちょうど 1 つが同時に鳴っていたら、次は 3 段後に鳴る。
      そうでなければ(両方鳴った、または両方鳴らなかったら)、次は 2 段後に鳴る。

  ■ 証明していること(すべての段 t、すべての時計 i について)
  1. even_cells   偶数番目のマス 2i は、時計 i が鳴っている段だけ白い
  2. odd_cells    奇数番目のマス 2i+1 は、1 つ前の段で両どなりの時計 i と i+1 が同時に鳴ったときだけ黒い
                  (段 0 では白。odd_start)
  3. next_ring    時計は、鳴ってから 2 段後か 3 段後に必ずまた鳴り、そのあいだは鳴らない。
                  3 段後になるのは、ちょうど 1 つのとなりが同時に鳴ったとき
  4. edge_four    右端から 4 番目のマスは、段を 4 で割った余りが 0 か 1 のときだけ黒い
                  だから、行の右端の並びがもとに戻る周期は、4 の倍数に限る(period_four)

  ■ 証明していないこと
     時計の鳴り方が、いつか決まったくり返しに落ち着くかどうか。

  ■ 確かめ方
       lean clocks73.lean
     Lean 4.13.0。外部パッケージなし。エラーが出ず、末尾の公理の一覧に sorryAx がなければ成立。
-/

namespace Clocks

/-- Wolfram の番号付け。左・中・右の 3 マスを 2 進数と見て、規則番号のその桁を次の状態にする。 -/
def rule (R : Nat) (l c r : Bool) : Bool := R.testBit (4 * l.toNat + 2 * c.toNat + r.toNat)

/-- 時刻 t のマス x。時刻 0 では x = 0 だけが ON(黒)。 -/
def cell (R : Nat) : Nat → Int → Bool
  | 0, x => decide (x = 0)
  | t + 1, x => rule R (cell R t (x - 1)) (cell R t x) (cell R t (x + 1))

/-- 段 t で、時計 i が次に鳴るまでの残りの段数。0 なら、いま鳴っている。 -/
def wait : Nat → Int → Nat
  | 0, i => if i = 0 then 1 else 0
  | t + 1, i =>
    match wait t i with
    | 0 => if decide (wait t (i - 1) = 0) = decide (wait t (i + 1) = 0) then 1 else 2
    | n + 1 => n

/-- 段 t に時計 i が鳴っているか。 -/
def rings (t : Nat) (i : Int) : Bool := decide (wait t i = 0)

/-- 奇数番目のマス 2i+1 の色を、時計で書いたもの。 -/
def both : Nat → Int → Bool
  | 0, _ => false
  | t + 1, i => rings t i && rings t (i + 1)

theorem wait_zero (t : Nat) (i : Int) (h : wait t i = 0) :
    wait (t + 1) i = if rings t (i - 1) = rings t (i + 1) then 1 else 2 := by
  simp only [wait, h, rings]
  rfl

theorem wait_succ (t : Nat) (i : Int) (n : Nat) (h : wait t i = n + 1) : wait (t + 1) i = n := by
  simp only [wait, h]

theorem wait_le (t : Nat) (i : Int) : wait t i ≤ 2 := by
  induction t with
  | zero => simp only [wait]; split <;> omega
  | succ t ih =>
    cases h : wait t i with
    | zero => rw [wait_zero t i h]; split <;> omega
    | succ n => rw [wait_succ t i n h]; omega

theorem rule_ends : ∀ a b o : Bool, (o = true → a = false ∧ b = false) → rule 73 (!a) o (!b) = (a && b) := by decide

theorem rule_xor : ∀ a b : Bool, rule 73 a true b = !decide (a = b) := by decide

/-- 奇数番目のマスが黒なら、その両どなりの時計は、いまは鳴っていない。 -/
theorem both_quiet (t : Nat) (i : Int) (h : both t i = true) : rings t i = false ∧ rings t (i + 1) = false := by
  cases t with
  | zero => cases h
  | succ t =>
    simp only [both, Bool.and_eq_true] at h
    obtain ⟨h1, h2⟩ := h
    simp only [rings, decide_eq_true_eq] at h1 h2
    constructor
    · simp only [rings, decide_eq_false_iff_not]; rw [wait_zero t i h1]; split <;> omega
    · simp only [rings, decide_eq_false_iff_not]; rw [wait_zero t (i + 1) h2]; split <;> omega

/-- 時計が鳴っているとき、その両どなりの奇数番目のマスは白い。 -/
theorem ringing_white (t : Nat) (i : Int) (h : rings t i = true) : both t (i - 1) = false ∧ both t i = false := by
  constructor
  · cases h2 : both t (i - 1) with
    | false => rfl
    | true => have := (both_quiet t (i - 1) h2).2; rw [show i - 1 + 1 = i by omega, h] at this; cases this
  · cases h2 : both t i with
    | false => rfl
    | true => have := (both_quiet t i h2).1; rw [h] at this; cases this

/-- 鳴っていない時計は、両どなりのマスの色が同じなら次に鳴り、違うなら次も鳴らない。 -/
theorem quiet_step (t : Nat) (i : Int) (h : rings t i = false) :
    rings (t + 1) i = decide (both t (i - 1) = both t i) := by
  have hw : wait t i ≠ 0 := by simpa only [rings, decide_eq_false_iff_not] using h
  cases t with
  | zero =>
    have hi : i = 0 := by
      by_cases e : i = 0
      · exact e
      · exact absurd (by simp only [wait, if_neg e]) hw
    subst hi; decide
  | succ s =>
    have e1 : both (s + 1) (i - 1) = (rings s (i - 1) && rings s i) := by
      show (rings s (i - 1) && rings s (i - 1 + 1)) = _
      rw [show i - 1 + 1 = i by omega]
    have e2 : both (s + 1) i = (rings s i && rings s (i + 1)) := rfl
    rw [e1, e2]
    cases hs : wait s i with
    | zero =>
      have r : rings s i = true := by simp only [rings, hs, decide_true]
      simp only [r, Bool.and_true, Bool.true_and]
      have hz := wait_zero s i hs
      by_cases e : rings s (i - 1) = rings s (i + 1)
      · rw [if_pos e] at hz
        rw [decide_eq_true e]; simp only [rings, wait_succ (s + 1) i 0 hz, decide_true]
      · rw [if_neg e] at hz
        rw [decide_eq_false e]; simp only [rings, wait_succ (s + 1) i 1 hz]; decide
    | succ n =>
      have r : rings s i = false := by simp only [rings, hs]; exact decide_eq_false (by omega)
      simp only [r, Bool.and_false, Bool.false_and]
      have hn := wait_succ s i n hs
      have hle := wait_le s i
      have : n = 1 := by omega
      subst this
      simp only [rings, wait_succ (s + 1) i 0 hn]

theorem main (t : Nat) : (∀ i : Int, cell 73 t (2 * i) = !rings t i) ∧ (∀ i : Int, cell 73 t (2 * i + 1) = both t i) := by
  induction t with
  | zero =>
    constructor
    · intro i
      by_cases h : i = 0
      · subst h; decide
      · have a : cell 73 0 (2 * i) = false := by simp only [cell]; exact decide_eq_false (by omega)
        have b : rings 0 i = true := by simp only [rings, wait, if_neg h, decide_true]
        rw [a, b]; rfl
    · intro i
      simp only [cell, both]; exact decide_eq_false (by omega)
  | succ t ih =>
    obtain ⟨he, ho⟩ := ih
    constructor
    · intro i
      show rule 73 (cell 73 t (2 * i - 1)) (cell 73 t (2 * i)) (cell 73 t (2 * i + 1)) = _
      rw [show 2 * i - 1 = 2 * (i - 1) + 1 by omega, ho (i - 1), he i, ho i]
      cases r : rings t i with
      | true =>
        obtain ⟨a, b⟩ := ringing_white t i r
        rw [a, b]
        have hw : wait t i = 0 := by simpa only [rings, decide_eq_true_eq] using r
        have : rings (t + 1) i = false := by
          simp only [rings, decide_eq_false_iff_not]; rw [wait_zero t i hw]; split <;> omega
        rw [this]; decide
      | false => rw [quiet_step t i r, Bool.not_false, rule_xor]
    · intro i
      show rule 73 (cell 73 t (2 * i + 1 - 1)) (cell 73 t (2 * i + 1)) (cell 73 t (2 * i + 1 + 1)) = _
      rw [show 2 * i + 1 - 1 = 2 * i by omega, show 2 * i + 1 + 1 = 2 * (i + 1) by omega, he i, ho i, he (i + 1)]
      exact rule_ends _ _ _ (both_quiet t i)

/-- 1. 偶数番目のマス 2i は、時計 i が鳴っている段だけ白い。 -/
theorem even_cells (t : Nat) (i : Int) : cell 73 t (2 * i) = !rings t i := (main t).1 i

/-- 2. 奇数番目のマス 2i+1 は、1 つ前の段で時計 i と i+1 が同時に鳴ったときだけ黒い。 -/
theorem odd_cells (t : Nat) (i : Int) : cell 73 (t + 1) (2 * i + 1) = (rings t i && rings t (i + 1)) := (main (t + 1)).2 i

theorem odd_start (i : Int) : cell 73 0 (2 * i + 1) = false := (main 0).2 i

/-- 3. 鳴ってから、次に鳴るまで。 -/
theorem next_ring (t : Nat) (i : Int) (h : rings t i = true) :
    rings (t + 1) i = false ∧
    (rings (t + 2) i = true ↔ rings t (i - 1) = rings t (i + 1)) ∧
    (rings t (i - 1) ≠ rings t (i + 1) → rings (t + 3) i = true) := by
  have hw : wait t i = 0 := by simpa only [rings, decide_eq_true_eq] using h
  have hz := wait_zero t i hw
  by_cases e : rings t (i - 1) = rings t (i + 1)
  · rw [if_pos e] at hz
    have h2 := wait_succ (t + 1) i 0 hz
    refine ⟨by simp only [rings, hz]; decide, ⟨fun _ => e, fun _ => by simp only [rings, h2]; decide⟩, fun n => absurd e n⟩
  · rw [if_neg e] at hz
    have h2 := wait_succ (t + 1) i 1 hz
    have h3 := wait_succ (t + 2) i 0 h2
    refine ⟨by simp only [rings, hz]; decide, ⟨fun k => absurd k (by simp only [rings, h2]; decide), fun k => absurd k e⟩, fun _ => by simp only [rings, h3]; decide⟩

/-! ## 右端の 4 段ごとのくり返し -/

/-- 光の届いていない外側は、偶数段で白、奇数段で黒。 -/
theorem far (t : Nat) (x : Int) (h : (t : Int) < x) : cell 73 t x = decide (t % 2 = 1) := by
  induction t generalizing x with
  | zero => simp only [cell]; rw [decide_eq_false (show ¬ (x = 0) by omega)]; decide
  | succ t ih =>
    show rule 73 _ _ _ = _
    rw [ih (x - 1) (by omega), ih x (by omega), ih (x + 1) (by omega)]
    rcases Nat.mod_two_eq_zero_or_one t with e | e
    · rw [e, show (t + 1) % 2 = 1 by omega]; decide
    · rw [e, show (t + 1) % 2 = 0 by omega]; decide

theorem edge0 (t : Nat) : cell 73 t t = decide (t % 2 = 0) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    show rule 73 (cell 73 t ((t + 1 : Nat) - 1)) (cell 73 t (t + 1 : Nat)) (cell 73 t ((t + 1 : Nat) + 1)) = _
    rw [show ((t + 1 : Nat) : Int) - 1 = t by omega, ih, far t _ (by omega), far t _ (by omega)]
    rcases Nat.mod_two_eq_zero_or_one t with e | e
    · rw [e, show (t + 1) % 2 = 1 by omega]; decide
    · rw [e, show (t + 1) % 2 = 0 by omega]; decide

theorem edge1 (t : Nat) : cell 73 t ((t : Int) - 1) = false := by
  induction t with
  | zero => rfl
  | succ t ih =>
    show rule 73 (cell 73 t (((t + 1 : Nat) : Int) - 1 - 1)) (cell 73 t (((t + 1 : Nat) : Int) - 1)) (cell 73 t (((t + 1 : Nat) : Int) - 1 + 1)) = _
    rw [show ((t + 1 : Nat) : Int) - 1 - 1 = (t : Int) - 1 by omega, show ((t + 1 : Nat) : Int) - 1 = (t : Int) by omega, ih, edge0,
      far t _ (by omega)]
    rcases Nat.mod_two_eq_zero_or_one t with e | e
    · rw [e]; decide
    · rw [e]; decide

theorem edge2 (t : Nat) : cell 73 (t + 1) (((t + 1 : Nat) : Int) - 2) = decide ((t + 1) % 2 = 0) := by
  induction t with
  | zero => decide
  | succ t ih =>
    show rule 73 (cell 73 (t + 1) (((t + 1 + 1 : Nat) : Int) - 2 - 1)) (cell 73 (t + 1) (((t + 1 + 1 : Nat) : Int) - 2))
      (cell 73 (t + 1) (((t + 1 + 1 : Nat) : Int) - 2 + 1)) = _
    rw [show ((t + 1 + 1 : Nat) : Int) - 2 - 1 = ((t + 1 : Nat) : Int) - 2 by omega,
      show ((t + 1 + 1 : Nat) : Int) - 2 = ((t + 1 : Nat) : Int) - 1 by omega, ih, edge1,
      show ((t + 1 : Nat) : Int) - 1 + 1 = ((t + 1 : Nat) : Int) by omega, edge0]
    rcases Nat.mod_two_eq_zero_or_one (t + 1) with e | e
    · rw [e, show (t + 1 + 1) % 2 = 1 by omega]; decide
    · rw [e, show (t + 1 + 1) % 2 = 0 by omega]; decide

/-- 4. 右端から 4 番目のマスは、段を 4 で割った余りが 0 か 1 のときだけ黒い(段 1 から先)。 -/
theorem edge_four (t : Nat) : cell 73 (t + 1) (((t + 1 : Nat) : Int) - 3) = decide ((t + 1) % 4 < 2) := by
  induction t with
  | zero => decide
  | succ t ih =>
    show rule 73 (cell 73 (t + 1) (((t + 1 + 1 : Nat) : Int) - 3 - 1)) (cell 73 (t + 1) (((t + 1 + 1 : Nat) : Int) - 3))
      (cell 73 (t + 1) (((t + 1 + 1 : Nat) : Int) - 3 + 1)) = _
    rw [show ((t + 1 + 1 : Nat) : Int) - 3 - 1 = ((t + 1 : Nat) : Int) - 3 by omega,
      show ((t + 1 + 1 : Nat) : Int) - 3 = ((t + 1 : Nat) : Int) - 2 by omega, ih, edge2,
      show ((t + 1 : Nat) : Int) - 2 + 1 = ((t + 1 : Nat) : Int) - 1 by omega, edge1]
    have h : (t + 1) % 4 = 0 ∨ (t + 1) % 4 = 1 ∨ (t + 1) % 4 = 2 ∨ (t + 1) % 4 = 3 := by omega
    rcases h with e | e | e | e
    · rw [e, show (t + 1) % 2 = 0 by omega, show (t + 1 + 1) % 4 = 1 by omega]; decide
    · rw [e, show (t + 1) % 2 = 1 by omega, show (t + 1 + 1) % 4 = 2 by omega]; decide
    · rw [e, show (t + 1) % 2 = 0 by omega, show (t + 1 + 1) % 4 = 3 by omega]; decide
    · rw [e, show (t + 1) % 2 = 1 by omega, show (t + 1 + 1) % 4 = 0 by omega]; decide

/-- p 段ごとに見て、右端から 4 番目のマスの色がずっと変わらないなら、p は 4 の倍数。 -/
theorem period_four (T p : Nat)
    (h : ∀ s : Nat, cell 73 (T + p * s + 1) (((T + p * s + 1 : Nat) : Int) - 3) = cell 73 (T + 1) (((T + 1 : Nat) : Int) - 3)) :
    p % 4 = 0 := by
  have key : ∀ s : Nat, ((T + p * s + 1) % 4 < 2 ↔ (T + 1) % 4 < 2) := by
    intro s
    have := h s
    rw [edge_four, edge_four] at this
    exact decide_eq_decide.mp this
  have h2 := key 2
  have h3 := key 3
  omega

end Clocks

#print axioms Clocks.even_cells
#print axioms Clocks.odd_cells
#print axioms Clocks.next_ring
#print axioms Clocks.edge_four
#print axioms Clocks.period_four




/-! Restrictions on the local lattices generated by genuine initial theta data.
The last lemma isolates a local containment. No global comparison is assumed. -/

namespace Iut.BlindDirect
set_option quotPrecheck false

open NumberField Wall WallEquiv
open scoped Pointwise
noncomputable section

variable (D : InitialThetaData.{0})

/-- The numerator of the distinguished slope is prime to the level. -/
lemma level_not_dvd (i : Fin (nC D)) (w : FinitePlace D.F)
    (hw : w ∈ badPlacesOver D.F D.E D.VBad) :
    ¬ D.ℓ ∣ (i.val + 1)^2 * D.qOrder w hw := by
  have hp : D.ℓ.Prime := D.prime.ℓ_prime
  have hi : i.val < (D.ℓ - 1) / 2 := i.isLt
  intro hd
  have hq := (Nat.Prime.coprime_iff_not_dvd hp).mp (D.coprime_qOrder w hw)
  have h := hp.dvd_of_dvd_pow ((hp.dvd_mul.mp hd).resolve_right hq)
  have := Nat.le_of_dvd (Nat.succ_pos i.val) h
  omega

/-- A lower bound for the distance above every smaller integral exponent,
including the floor. -/
lemma slope_separation (i : Fin (nC D)) (v : FinitePlace D.Kt) (w : FinitePlace D.F)
    (h : (Place.finite v).LiesOver (Place.finite w))
    (hw : w ∈ badPlacesOver D.F D.E D.VBad) (m : ℕ)
    (hm : (m : ℝ) ≤ ((i.val + 1 : ℕ) : ℝ)^2 * ordp D.Kt v (D.qroot v)) :
    1 / (2 * (D.ℓ : ℝ) * ramIdx D.F w) ≤
      ((i.val + 1 : ℕ) : ℝ)^2 * ordp D.Kt v (D.qroot v) - m := by
  let A := (i.val + 1)^2 * D.qOrder w hw
  let B := 2 * D.ℓ * ramIdx D.F w
  have hB : (0 : ℝ) < B := by
    exact_mod_cast Nat.mul_pos (Nat.mul_pos two_pos D.prime.ℓ_prime.pos) (ramIdx_pos' w)
  have hr : ((i.val + 1 : ℕ) : ℝ)^2 * ordp D.Kt v (D.qroot v) = (A : ℝ) / B := by
    rw [D.ordp_qroot v w h hw, ← mul_div_assoc]
    simp only [A, B, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  rw [hr] at hm ⊢
  have hle : m * B ≤ A := by exact_mod_cast (le_div_iff₀ hB).mp hm
  have hne : m * B ≠ A := by
    intro he
    apply level_not_dvd D i w hw
    change D.ℓ ∣ A
    rw [← he]
    exact ⟨m * 2 * ramIdx D.F w, by unfold B; ring⟩
  have hstep : m * B + 1 ≤ A := Nat.succ_le_of_lt (lt_of_le_of_ne hle hne)
  have hcast : (m : ℝ) * B + 1 ≤ A := by exact_mod_cast hstep
  have hBc : (B : ℝ) = 2 * (D.ℓ : ℝ) * ramIdx D.F w := by simp [B]
  rw [← hBc, le_sub_iff_add_le, le_div_iff₀ hB, add_mul, div_mul_cancel₀ _ hB.ne']
  linarith

variable (i : Fin (nC D)) (p : Nat.Primes)
  (c : InitialThetaData.Lab (nC D) i → LocalTheory.Fiber D.Fmod (.finite p))

local notation "T" => LocalTheory.tuple D.placeSect (.finite p) c
local notation "L" => LocalTheory.shell D.Kt p T
local notation "P" => ((p : ℕ) : LocalTheory.Tensor D.Kt (.finite p) T)
local notation "V" => LocalConstruct.componentVol (.finite p) T
local notation "H" => LocalTheory.leastHull (.finite p) T
local notation "v₀" => LocalTheory.sectPlace D.placeSect (c (InitialThetaData.distinguished _ i))
local notation "a₀" => (((i.val + 1 : ℕ) : ℝ)^2 * ordp D.Kt v₀ (D.qroot v₀))

/-- Two exact shifts with a common admissible reference region. -/
lemma shift_difference (m : ℕ) (U : Set (LocalTheory.Tensor D.Kt (.finite p) T))
    (hU : U ∈ LocalTheory.admissible D.Kt (.finite p) T) :
    V (P ^ m • U) - V (D.scaleElt (nC D) i p c • U) =
      (a₀ - m) * Real.log p := by
  have hp := (LocalConstruct.isUnit_natCast_prime p T).pow m
  have hs := D.isUnit_scaleElt _ i p c
  have h₁ := LocalConstruct.admissible_haar_pos hU
  have h₂ := LocalConstruct.admissible_haar_lt_top hU
  rw [LocalConstruct.componentVol_units_smul hp h₁ h₂,
    LocalConstruct.componentVol_units_smul hs h₁ h₂]
  have hvp : V (P ^ m • LocalTheory.integral D.Kt (.finite p) T) = -(m : ℝ) * Real.log p :=
    LocalConstruct.componentVol_prime_pow_smul_integral p T
      (LocalTheory.tuple_isOver D.placeSect p c) m
  have hvs : V (D.scaleElt (nC D) i p c • LocalTheory.integral D.Kt (.finite p) T) =
      -a₀ * Real.log p := Wall.componentVol_scaleElt D i p c
  change V (P ^ m • LocalTheory.integral D.Kt (.finite p) T) + V U -
      (V (D.scaleElt (nC D) i p c • LocalTheory.integral D.Kt (.finite p) T) + V U) = _
  rw [hvp, hvs]
  ring

/-- The orbit cannot lie one full p-adic step deeper than the distinguished slope. -/
lemma theta_not_too_deep (m : ℕ) (hm : a₀ < m) :
    ¬ D.thetaFinite (nC D) i p c ⊆ P ^ m • L := by
  intro h
  have hL := LocalTheory.shell_admissible p T
  have hsub : D.scaleElt (nC D) i p c • L ⊆ P ^ m • L :=
    (lgpComp_subset_theta D i (.finite p) c).trans h
  have hvol := LocalConstruct.componentVol_le_of_subset hsub
    (LocalConstruct.admissible_haar_pos (lgpComp_admissible D i (.finite p) c))
    (LocalConstruct.admissible_haar_lt_top (LocalConstruct.units_smul_mem_admissible
      ((LocalConstruct.isUnit_natCast_prime p T).pow m) hL))
  have hneg := mul_neg_of_neg_of_pos (sub_neg.mpr hm)
    (Real.log_pos (show (1 : ℝ) < p by exact_mod_cast p.2.one_lt))
  rw [← shift_difference D i p c m L hL] at hneg
  exact (not_lt.mpr hvol) (sub_neg.mp hneg)

/-- Local reduction of the gain to containment of a scalar multiple of the shell
in the hull of the union. The scalar multiple need not lie in the union itself. -/
lemma ind2_lower_of_floor_shell (w : FinitePlace D.F)
    (h : (Place.finite v₀).LiesOver (Place.finite w))
    (hw : w ∈ badPlacesOver D.F D.E D.VBad)
    (hsub : P ^ ⌊a₀⌋₊ • L ⊆ H (D.thetaFinite (nC D) i p c)) :
    1 / (2 * (D.ℓ : ℝ) * ramIdx D.F w) * Real.log p ≤ ind2Term D i p c := by
  have hL := LocalTheory.shell_admissible p T
  have hθ := D.thetaComponentOn_admissible _ i _ (InitialThetaData.ivLabels_nonempty _ i)
    (.finite p) c
  have hp := (LocalConstruct.isUnit_natCast_prime p T).pow ⌊a₀⌋₊
  have hs : P ^ ⌊a₀⌋₊ • H L ⊆ H (D.thetaFinite (nC D) i p c) := by
    rw [← LocalTheory.leastHull_units_smul hp hL]
    obtain ⟨b, hb, _, he⟩ := LocalTheory.exists_leastHull_eq hθ
    change H (D.thetaFinite (nC D) i p c) = _ at he
    rw [he] at hsub ⊢
    exact LocalTheory.leastHull_subset hb hsub
  have hvol := LocalConstruct.componentVol_le_of_subset hs
    (LocalConstruct.admissible_haar_pos (LocalConstruct.units_smul_mem_admissible hp
      (LocalTheory.leastHull_admissible hL)))
    (LocalConstruct.admissible_haar_lt_top (LocalTheory.leastHull_admissible hθ))
  have hnn : 0 ≤ a₀ := mul_nonneg (sq_nonneg _) (D.ordp_qroot_nonneg v₀)
  have hsep := slope_separation D i v₀ w h hw _ (Nat.floor_le hnn)
  have hl := mul_le_mul_of_nonneg_right hsep
    (Real.log_pos (show (1 : ℝ) < p by exact_mod_cast p.2.one_lt)).le
  rw [← shift_difference D i p c _ _ (LocalTheory.leastHull_admissible hL)] at hl
  exact hl.trans (sub_le_sub hvol le_rfl)
end
end Iut.BlindDirect



/-! Ramification forced by the Tate root, a uniform shell-radius lower bound
at every bad place and a sufficient condition in terms of base q-orders. -/
noncomputable section
namespace Iut.Origin
open NumberField Wall WallEquiv LocalTheory
open scoped Pointwise

variable (D : InitialThetaData.{0})

theorem bad_ramification (v : FinitePlace D.Kt) (h : IsBadK D v) :
    D.ℓ ∣ ramIdx D.Kt v := by
  haveI : Fact (residueChar v).Prime := ⟨residueChar_prime v⟩
  obtain ⟨m, hm, _⟩ := LocalConstruct.exists_pow_eq_zpow_mul
    (p := residueChar v) rfl (D.qroot_ne_zero v) (dvd_refl _)
  by_contra hn
  have hp : Nat.Prime D.ℓ := D.prime.ℓ_prime
  exact D.not_integer_mul_ordp_qroot_of_bad v h _ (hp.coprime_iff_not_dvd.mpr hn) ⟨m,hm⟩

section Local
open LocalConstruct PadicLogVolume
variable {K : Type} [Field K] [NumberField K] {v : FinitePlace K} {p : Nat.Primes}

theorem radius_ge_mem (hv : residueChar v = p) {x : completionAt K v}
    (hx : x ∈ Iut.logShell (completionAt K v) p) (hn : x ≠ 0) :
    -ordp K v x ≤ logShellRadius v p := by
  obtain ⟨y, _, _, hmax, hr⟩ := exists_isGreatest_logShellRadius hv
  rw [hr]
  apply neg_le_neg
  unfold ordp
  exact div_le_div_of_nonneg_right
    (neg_le_neg (Real.log_le_log (norm_pos_iff.mpr hn) (hmax x hx)))
    (mul_pos (by exact_mod_cast localDeg_pos v)
      (Real.log_pos (by exact_mod_cast (residueChar_prime v).one_lt))).le

theorem radius_nonneg (hv : residueChar v = p) : 0 ≤ logShellRadius v p := by
  have h := radius_ge_mem hv (x := 1)
    (closedBall_subset_logShell p.2 (norm_natCast_lt_one_completion hv) (by simp)) one_ne_zero
  simpa [ordp] using h

/-- The logarithm on principal units contains a point of normalized valuation
k/e whenever k/e > 1/(p-1). -/
theorem radius_ge_cut (hv : residueChar v = p) (ho : Odd (p : ℕ)) (k : ℕ)
    (hk : 1 / ((p : ℝ) - 1) < (k : ℝ) / ramIdx K v) :
    1 - (k : ℝ) / ramIdx K v ≤ logShellRadius v p := by
  let y := unif v ^ k
  have hy : y ≠ 0 := pow_ne_zero _ (unif_ne_zero v)
  have hyv : ordp K v y = (k : ℝ) / ramIdx K v := by
    rw [div_eq_mul_inv, show y = unif v ^ k from rfl, ordp_pow', ordp_unif]
  have hpk := norm_natCast_lt_one_completion hv
  have hnorm := norm_eq_rpow_ordp v hy
  rw [hv,hyv] at hnorm
  obtain ⟨a, ha, heq⟩ := exists_padicLog_eq_of_norm_le_rpow p.2 hpk hk hnorm.le
  have hpos : 0 < (k : ℝ) / ramIdx K v :=
    lt_trans (one_div_pos.mpr (sub_pos.mpr (by exact_mod_cast p.2.one_lt))) hk
  have hu : ‖1 + a - 1‖ < 1 := by
    simpa using ha.trans_lt (Real.rpow_lt_one (norm_nonneg _) hpk hpos)
  let P : completionAt K v := (p : ℕ)
  have hP : P ≠ 0 := by unfold P; exact_mod_cast p.2.ne_zero
  have hPv : ordp K v P = 1 := by
    unfold P
    rw [← hv, ordp_residueChar]
  have h2 : ordp K v 2 = 0 := by
    unfold ordp
    rw [norm_two_eq_one p.2 hpk ho, Real.log_one, neg_zero, zero_div]
  have h2P : 2 * P ≠ 0 := mul_ne_zero two_ne_zero hP
  have hx : (2 * P)⁻¹ * y ∈ Iut.logShell (completionAt K v) p :=
    ⟨1 + a,hu,by rw [heq]⟩
  have h := radius_ge_mem hv hx (mul_ne_zero (inv_ne_zero h2P) hy)
  rw [LocalConstruct.ordp_mul _ _ _ (inv_ne_zero h2P) hy, ordp_inv,
    LocalConstruct.ordp_mul _ _ _ two_ne_zero hP,h2,hPv,hyv] at h
  linarith only [h]

theorem fits_mul {x y : completionAt K v} {a b : ℤ}
    (hx : fits p v x a) (hy : fits p v y b) : fits p v (x*y) (a+b) := by
  intro z hz
  obtain ⟨u,hu,he⟩ := hy z hz
  obtain ⟨t,ht,hf⟩ := hx u hu
  refine ⟨t,ht,?_⟩
  rw [mul_assoc, he, mul_left_comm x, hf, zpow_add₀ (by exact_mod_cast p.2.ne_zero)]
  ring
end Local

/-- Choose the first multiple of 1/ℓ strictly above 1/2. It is at most 3/5,
including for residue characteristic 3. -/
theorem radius_bad (v : FinitePlace D.Kt) {p : Nat.Primes}
    (hv : residueChar v = p) (hb : IsBadK D v) :
    (2 : ℝ) / 5 ≤ LocalConstruct.logShellRadius v p := by
  have ho : Odd (p : ℕ) := by
    obtain ⟨u,hu,hvu⟩ := hb
    rw [← hv, residueChar_eq_of_liesOver hvu]
    exact D.global.bad_odd u hu
  have hp3 : 3 ≤ (p : ℕ) := by
    obtain ⟨m,hm⟩ := ho
    have := p.2.two_le
    omega
  have h5 : 5 ≤ D.ℓ := D.prime.five_le
  have hprime : Nat.Prime D.ℓ := D.prime.ℓ_prime
  obtain ⟨a,ha⟩ := hprime.odd_of_ne_two (by omega)
  obtain ⟨b,hb'⟩ := bad_ramification D v hb
  have he : 0 < ramIdx D.Kt v := ramIdx_pos' _
  have hb0 : 0 < b := Nat.pos_of_ne_zero (fun h => by rw [h,mul_zero] at hb'; omega)
  let k := (a+1)*b
  have he' : (0 : ℝ) < ramIdx D.Kt v := by exact_mod_cast he
  have hl : (1 : ℝ)/2 < (k : ℝ) / ramIdx D.Kt v := by
    rw [div_lt_div_iff₀ (by norm_num) he', one_mul]
    have hn : ramIdx D.Kt v < k*2 := by
      rw [hb', show k*2 = ((a+1)*2)*b by unfold k; ring]
      exact Nat.mul_lt_mul_of_pos_right (by omega) hb0
    exact_mod_cast hn
  have hu : (k : ℝ) / ramIdx D.Kt v ≤ 3/5 := by
    rw [div_le_div_iff₀ he' (by norm_num)]
    have hn : k*5 ≤ 3*ramIdx D.Kt v := by
      rw [hb', ← mul_assoc, show k*5 = ((a+1)*5)*b by unfold k; ring]
      exact Nat.mul_le_mul_right _ (by omega)
    exact_mod_cast hn
  have hp3' : (3 : ℝ) ≤ p := by exact_mod_cast hp3
  have ht : 1 / ((p : ℝ)-1) ≤ 1/2 :=
    one_div_le_one_div_of_le (by norm_num) (by linarith)
  exact le_trans (by linarith only [hu]) (radius_ge_cut hv ho k (ht.trans_lt hl))

theorem arch_nonneg (i : Fin (nC D)) : 0 ≤ hullPacket D i .infinite := by
  refine Finset.sum_nonneg fun c _ => mul_nonneg
    (Finset.prod_nonneg fun _ _ => (weight_pos _ _ _).le) ?_
  let C := LocalTheory.tuple D.placeSect .infinite c
  obtain ⟨a,ha,hs,he⟩ := exists_leastHull_eq (vcIComp_admissible D i .infinite c)
  have hone : 1 ∈ vcIComp D i .infinite c :=
    LocalConstruct.archLogShellSet_subset_archLogShell C (LocalConstruct.one_mem_archLogShellSet C)
  obtain ⟨z,hz,haz⟩ := hs hone
  change a * z = 1 at haz
  have hsub : (1 : LocalTheory.Tensor D.Kt .infinite C) • integral D.Kt .infinite C ⊆
      a • integral D.Kt .infinite C := by
    rw [one_smul]
    intro x hx
    refine ⟨z*x,?_,?_⟩
    · change z ∈ LocalConstruct.archIntegral C at hz
      change x ∈ LocalConstruct.archIntegral C at hx
      change z*x ∈ LocalConstruct.archIntegral C
      intro m
      rw [map_mul,norm_mul]
      exact (mul_le_of_le_one_right (norm_nonneg _) (hx m)).trans (hz m)
    · change a * (z*x) = x
      rw [← mul_assoc,haz,one_mul]
  have h := componentVol_mono D.Kt .infinite C 1 a isUnit_one ha hsub
  rw [one_smul,componentVol_integral] at h
  rw [he]
  exact h

theorem finite_packet (i : Fin (nC D)) (p : Nat.Primes) :
    hullPacket D i (.finite p) =
      ∑ w : EE.loc D p, weight D.Fmod (.finite p) w *
        ((((i.val+2 : ℕ) : ℝ) * LocalConstruct.logShellRadius (sectPlace D.placeSect w) p)
          * Real.log p) := by
  classical
  rw [hullPacket_finite]
  simp_rw [tuple_finite,LocalConstruct.finPart_finite]
  have h := sum_prod_tuple_mul_sum (ι := InitialThetaData.Lab (nC D) i)
    (weight D.Fmod (.finite p)) (weight_sum_one D.Fmod _)
    (fun w => LocalConstruct.logShellRadius (sectPlace D.placeSect w) p * Real.log p)
  rw [LocalTheory.card_labelType,Finset.mul_sum] at h
  exact h.trans (Finset.sum_congr rfl fun _ _ => by ring)

theorem variant_of_radius
    (h : ∀ (i : Fin (nC D)) (p : Nat.Primes) (w : EE.loc D p),
      (rootDepth D i p w : ℝ) ≤ ((i.val+2 : ℕ) : ℝ) *
        LocalConstruct.logShellRadius (sectPlace D.placeSect w) p) :
    Corollary312Variant (concreteVariantData D) := by
  apply (variant_iff_depth D).mpr
  refine le_trans ?_ (le_add_of_nonneg_right (Wall.absLogQ_pos D).le)
  rw [logVol_hull_vcI_eq, meanDepth]
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ =>
    finsum_le_finsum' (finite_support_depthAt D i) (finite_support_hullPacket D i) ?_)
    (Nat.cast_nonneg _)
  intro t
  rcases t with p|_
  · rw [depthAt,finite_packet]
    exact Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (h i p w)
        (Real.log_pos (by exact_mod_cast p.2.one_lt)).le) (weight_pos _ _ _).le
  · exact arch_nonneg D i

/-- Sufficient arithmetic range. No restriction on the residue primes or their
ramification beyond those already provided by the initial data. -/
theorem variant_of_qOrder
    (h : ∀ (v : FinitePlace D.F) (hv : v ∈ badPlacesOver D.F D.E D.VBad),
      5 * D.qOrder v hv ≤ 8 * ramIdx D.F v) :
    Corollary312Variant (concreteVariantData D) := by
  apply variant_of_radius D
  intro i p w
  have hr := residueChar_sectPlace D.placeSect w
  by_cases hb : IsBadK D (sectPlace D.placeSect w)
  · obtain ⟨v,hv,hw⟩ := EE.above_bad D p w hb
    have hd : (0 : ℝ) < EE.den D v := by exact_mod_cast EE.den_pos D v
    have hj : 2*(i.val+1) ≤ D.ℓ := by
      have hi := i.isLt
      unfold nC at hi
      omega
    refine (rootDepth_le D i p w).trans (le_trans ?_
      (mul_le_mul_of_nonneg_left (radius_bad D _ hr hb) (Nat.cast_nonneg _)))
    rw [EE.rate_eq D i p w v hv hw, ← mul_div_assoc,
      div_le_div_iff₀ hd (by norm_num)]
    have hu : (i.val+1)^2 * D.qOrder v hv * 5 ≤ (i.val+2)*2*EE.den D v := by
      calc
        _ = (i.val+1)^2 * (5 * D.qOrder v hv) := by ring
        _ ≤ (i.val+1)^2 * (8 * ramIdx D.F v) := Nat.mul_le_mul_left _ (h v hv)
        _ = (i.val+1) * 2 * (2 * (i.val+1)) * (2 * ramIdx D.F v) := by ring
        _ ≤ (i.val+2) * 2 * D.ℓ * (2 * ramIdx D.F v) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul (by omega) hj)
        _ = _ := by unfold EE.den; ring
    exact_mod_cast hu
  · rw [(depth_zero_of_good D i p w hb).2, Int.cast_zero]
    exact mul_nonneg (Nat.cast_nonneg _) (radius_nonneg hr)

end Iut.Origin
end



namespace Iut.Origin
open NumberField

variable (D : InitialThetaData.{0})

/-- The Tate root forces ℓ to divide the relative ramification index at
every bad place, even when ℓ already divides the base absolute index. -/
theorem bad_relative_ramification (v : FinitePlace D.Kt) (w : FinitePlace D.F)
    (hvw : FinitePlace.LiesOver v w) (hw : w ∈ badPlacesOver D.F D.E D.VBad) :
    D.ℓ ∣ relRamIdx v w := by
  haveI : Fact (residueChar v).Prime := ⟨residueChar_prime v⟩
  obtain ⟨m, hm, _⟩ := LocalConstruct.exists_pow_eq_zpow_mul
    (p := residueChar v) rfl (D.qroot_ne_zero v) (dvd_refl _)
  have hp : Nat.Prime D.ℓ := D.prime.ℓ_prime
  have hℓ : (D.ℓ : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have he : (ramIdx D.F w : ℝ) ≠ 0 := by exact_mod_cast (ramIdx_pos' w).ne'
  have hden : (2 * (D.ℓ : ℝ) * ramIdx D.F w) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero hℓ) he
  rw [D.ordp_qroot v w hvw hw, ramIdx_eq_mul hvw, Nat.cast_mul,
    ← mul_div_assoc, eq_div_iff hden] at hm
  have heq : (relRamIdx v w : ℝ) * D.qOrder w hw = (D.ℓ : ℝ) * ((m : ℝ) * 2) := by
    apply mul_left_cancel₀ he
    rw [← mul_assoc, ← hm]
    ring
  have hd : (D.ℓ : ℤ) ∣ (relRamIdx v w : ℤ) * D.qOrder w hw := by
    refine ⟨m * 2, ?_⟩
    exact_mod_cast heq
  apply (D.coprime_qOrder w hw).dvd_of_dvd_mul_right
  exact_mod_cast hd

end Iut.Origin


noncomputable section
namespace Iut.Origin
open NumberField Wall WallEquiv LocalTheory
open scoped Pointwise
variable (D : InitialThetaData.{0})

/-- The shifts at different labels of one actual local shell are coupled. -/
theorem depth_coupled (i j k : Fin (nC D)) (p : Nat.Primes) (w : EE.loc D p)
    (hs : (i.val+1)^2 + (j.val+1)^2 = (k.val+1)^2) :
    rootDepth D i p w + rootDepth D j p w ≤ rootDepth D k p w := by
  apply (rootDepth_exists D k p w).choose_spec.2
  unfold rootFits
  rw [←hs, pow_add]
  exact fits_mul (rootDepth_exists D i p w).choose_spec.1
    (rootDepth_exists D j p w).choose_spec.1

/- Total section weight of bad places with a log(p) factor. -/
open Classical in
def massAt : RationalPlace → ℝ
  | .infinite => 0
  | .finite p => ∑ w : EE.loc D p, weight D.Fmod (.finite p) w *
      (if IsBadK D (sectPlace D.placeSect w) then Real.log p else 0)

def mass : ℝ := ∑ᶠ t, massAt D t

theorem packet_lower (i : Fin (nC D)) (t : RationalPlace) :
    (((i.val+2 : ℕ) : ℝ) * (2/5)) * massAt D t ≤ hullPacket D i t := by
  classical
  rcases t with p|_
  · rw [massAt, Finset.mul_sum, finite_packet]
    refine Finset.sum_le_sum fun w _ => ?_
    rw [mul_left_comm]
    apply mul_le_mul_of_nonneg_left _ (weight_pos _ _ _).le
    have hr := residueChar_sectPlace D.placeSect w
    have hl := (Real.log_pos (show (1 : ℝ) < p by exact_mod_cast p.2.one_lt)).le
    by_cases hb : IsBadK D (sectPlace D.placeSect w)
    · rw [if_pos hb]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (radius_bad D _ hr hb) (Nat.cast_nonneg _)) hl
    · rw [if_neg hb,mul_zero]
      exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (radius_nonneg hr)) hl
  · rw [massAt,mul_zero]
    exact arch_nonneg D i

theorem massAt_nonneg (t : RationalPlace) : 0 ≤ massAt D t := by
  classical
  rcases t with p|_
  · rw [massAt]
    refine Finset.sum_nonneg fun w _ => mul_nonneg (weight_pos _ _ _).le ?_
    split
    · exact (Real.log_pos (show (1 : ℝ) < p by exact_mod_cast p.2.one_lt)).le
    · exact le_rfl
  · exact le_rfl

theorem packet_total (i : Fin (nC D)) :
    (((i.val+2 : ℕ) : ℝ) * (2/5)) * mass D ≤ ∑ᶠ t, hullPacket D i t := by
  rw [mass, mul_finsum]
  refine finsum_le_finsum' ?_ (finite_support_hullPacket D i) (packet_lower D i)
  refine (finite_support_hullPacket D i).subset ?_
  intro t ht
  exact (lt_of_lt_of_le (lt_of_le_of_ne (mul_nonneg (by positivity) (massAt_nonneg D t))
    (Ne.symm ht)) (packet_lower D i t)).ne'

theorem sum_labels (n : ℕ) :
    ∑ j ∈ Finset.range n, (((j+2 : ℕ) : ℝ) * (2/5)) =
      (n : ℝ) * (n+3) / 5 := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ,ih]
    push_cast
    ring

theorem global_volume_lower :
    (((nC D : ℝ) + 3) / 5) * mass D ≤ logVol D (hullOf D (vcI D)) := by
  rw [logVol_hull_vcI_eq,le_div_iff₀ (by exact_mod_cast nC_pos D)]
  refine le_trans ?_ (Finset.sum_le_sum fun i _ => packet_total D i)
  rw [← Finset.sum_mul, Fin.sum_univ_eq_sum_range
    (fun j => (((j+2 : ℕ) : ℝ) * (2/5))) (nC D),sum_labels]
  exact le_of_eq (by ring)

/-- A sufficient budget using only bad-place data and the residue lower bound. -/
theorem variant_of_budget
    (h : (sFactor (nC D) - 1) * D.qPilot.absLogQ ≤
      (((nC D : ℝ) + 3) / 5) * mass D + EE.guaranteed D) :
    Corollary312Variant (concreteVariantData D) := by
  apply EE.variant_of_guarantee D
  linarith only [h,global_volume_lower D]
end Iut.Origin
end


noncomputable section
namespace Iut.Origin
open NumberField Wall WallEquiv LocalTheory
variable (D : InitialThetaData.{0})

/-- Average over the labels before comparing the available radius. -/
theorem variant_of_summed_depth
    (h : ∀ (p : Nat.Primes) (w : EE.loc D p),
      ∑ i : Fin (nC D), (rootDepth D i p w : ℝ) ≤
      ∑ i : Fin (nC D), ((i.val+2 : ℕ) : ℝ) *
        LocalConstruct.logShellRadius (sectPlace D.placeSect w) p) :
    Corollary312Variant (concreteVariantData D) := by
  apply (variant_iff_depth D).mpr
  refine le_trans ?_ (le_add_of_nonneg_right (Wall.absLogQ_pos D).le)
  rw [logVol_hull_vcI_eq, meanDepth]
  rw [← finsum_sum_comm Finset.univ (fun t i => depthAt D i t)
        (fun i _ => finite_support_depthAt D i),
      ← finsum_sum_comm Finset.univ (fun t i => hullPacket D i t)
        (fun i _ => finite_support_hullPacket D i)]
  refine div_le_div_of_nonneg_right (finsum_le_finsum'
    (Function.HasFiniteSupport.sum (f := depthAt D) (finite_support_depthAt D) _)
    (Function.HasFiniteSupport.sum (f := hullPacket D) (finite_support_hullPacket D) _)
    ?_) (Nat.cast_nonneg _)
  intro t
  rcases t with p|_
  · simp_rw [depthAt, finite_packet]
    rw [Finset.sum_comm,Finset.sum_comm (s := Finset.univ (α := Fin (nC D)))
      (t := Finset.univ (α := EE.loc D p))]
    refine Finset.sum_le_sum fun w _ => ?_
    rw [← Finset.mul_sum,← Finset.mul_sum,← Finset.sum_mul,← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (h p w)
      (Real.log_pos (by exact_mod_cast p.2.one_lt)).le) (weight_pos _ _ _).le
  · exact Finset.sum_le_sum fun i _ => arch_nonneg D i

theorem variant_of_avg_order
    (h : ∀ (v : FinitePlace D.F) (hv : v ∈ badPlacesOver D.F D.E D.VBad),
      5 * (nC D + 1) * D.qOrder v hv ≤ 12 * (nC D + 3) * ramIdx D.F v) :
    Corollary312Variant (concreteVariantData D) := by
  apply variant_of_summed_depth D
  intro p w
  have hr := residueChar_sectPlace D.placeSect w
  by_cases hb : IsBadK D (sectPlace D.placeSect w)
  · obtain ⟨v,hv,hw⟩ := EE.above_bad D p w hb
    refine (Finset.sum_le_sum (fun i _ => rootDepth_le D i p w)).trans
      (le_trans ?_ (Finset.sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_left (radius_bad D _ hr hb)
          (Nat.cast_nonneg (i.val+2))))
    simp_rw [fun i => EE.rate_eq D i p w v hv hw]
    rw [← Finset.sum_div,← Finset.sum_mul, Fin.sum_univ_eq_sum_range
      (fun j => (((j+1)^2 : ℕ) : ℝ)) (nC D),
      Fin.sum_univ_eq_sum_range (fun j => (((j+2 : ℕ) : ℝ)*(2/5))) (nC D),sum_labels]
    have hℓ : 2 * (nC D : ℝ) + 1 = D.ℓ := by
      have hh : 5 ≤ D.ℓ := D.prime.five_le
      have hp : D.ℓ.Prime := D.prime.ℓ_prime
      have ho : Odd D.ℓ := hp.odd_of_ne_two (by omega)
      obtain ⟨r,hr'⟩ := ho
      exact_mod_cast (show 2*nC D + 1 = D.ℓ by unfold nC; omega)
    have hx : (0 : ℝ) < D.ℓ := by exact_mod_cast D.prime.ℓ_prime.pos
    have he : (0 : ℝ) < ramIdx D.F v := by exact_mod_cast ramIdx_pos' v
    have hu : 5 * ((nC D : ℝ)+1) * D.qOrder v hv ≤
        12 * ((nC D : ℝ)+3) * ramIdx D.F v := by exact_mod_cast h v hv
    simp only [Nat.cast_pow,Nat.cast_add,Nat.cast_one,sum_range_succ_sq,hℓ,
      EE.den,Nat.cast_mul,Nat.cast_ofNat]
    field_simp
    nlinarith only [mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg (nC D) : (0:ℝ) ≤ _),hu]
  · refine Finset.sum_le_sum fun i _ => ?_
    rw [(depth_zero_of_good D i p w hb).2, Int.cast_zero]
    exact mul_nonneg (Nat.cast_nonneg _) (radius_nonneg hr)
end Iut.Origin
end

#print axioms Iut.BlindDirect.level_not_dvd
#print axioms Iut.BlindDirect.slope_separation
#print axioms Iut.BlindDirect.shift_difference
#print axioms Iut.BlindDirect.theta_not_too_deep
#print axioms Iut.BlindDirect.ind2_lower_of_floor_shell
#print axioms Iut.Origin.bad_ramification
#print axioms Iut.Origin.radius_ge_mem
#print axioms Iut.Origin.radius_nonneg
#print axioms Iut.Origin.radius_ge_cut
#print axioms Iut.Origin.fits_mul
#print axioms Iut.Origin.radius_bad
#print axioms Iut.Origin.arch_nonneg
#print axioms Iut.Origin.finite_packet
#print axioms Iut.Origin.variant_of_radius
#print axioms Iut.Origin.variant_of_qOrder
#print axioms Iut.Origin.bad_relative_ramification
#print axioms Iut.Origin.depth_coupled
#print axioms Iut.Origin.packet_lower
#print axioms Iut.Origin.massAt_nonneg
#print axioms Iut.Origin.packet_total
#print axioms Iut.Origin.sum_labels
#print axioms Iut.Origin.global_volume_lower
#print axioms Iut.Origin.variant_of_budget
#print axioms Iut.Origin.variant_of_summed_depth
#print axioms Iut.Origin.variant_of_avg_order
namespace Multiplication
theorem length_le_of_subset {α : Type} [DecidableEq α] :
    ∀ (L S : List α), L.Nodup → (∀ x ∈ L, x ∈ S) → L.length ≤ S.length := by
  intro L
  induction L with
  | nil => intro S _ _; simp
  | cons x L ih =>
    intro S hn hs
    have hx : x ∈ S := hs x List.mem_cons_self
    have hn' := List.nodup_cons.mp hn
    have h1 : ∀ y ∈ L, y ∈ S.erase x := by
      intro y hy
      have hne : y ≠ x := by
        intro h; subst h; exact hn'.1 hy
      exact (List.mem_erase_of_ne hne).mpr (hs y (List.mem_cons_of_mem x hy))
    have h2 := ih (S.erase x) hn'.2 h1
    have h3 := List.length_erase_of_mem hx
    have h4 : 0 < S.length := List.length_pos_of_mem hx
    simp only [List.length_cons]
    omega
theorem surjective_of_injective {S : Type} [DecidableEq S] (Ss : List S) (hSs : Ss.Nodup) (σ : S → S)
    (hσ : ∀ r ∈ Ss, σ r ∈ Ss) (h : ∀ r ∈ Ss, ∀ r' ∈ Ss, σ r = σ r' → r = r') (s : S) (hs : s ∈ Ss) :
    ∃ r ∈ Ss, σ r = s := by
  apply Classical.byContradiction
  intro hno
  have h1 : (s :: Ss.map σ).length ≤ Ss.length := by
    apply length_le_of_subset
    · refine List.nodup_cons.mpr ⟨?_, ?_⟩
      · intro h2
        obtain ⟨r, hr, hrs⟩ := List.mem_map.mp h2
        exact hno ⟨r, hr, hrs⟩
      · show List.Pairwise _ (List.map _ _)
        rw [List.pairwise_map]
        exact List.Pairwise.imp_of_mem (fun ha hb hab h2 => hab (h _ ha _ hb h2)) hSs
    · intro x hx
      rcases List.mem_cons.mp hx with hx | hx
      · rw [hx]; exact hs
      · obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hx
        exact hσ r hr
  rw [List.length_cons, List.length_map] at h1
  omega
end Multiplication
namespace Recipe
theorem count_nodup {α : Type} [DecidableEq α] {l : List α} (h : l.Nodup) (a : α) :
    l.count a = if a ∈ l then 1 else 0 := by
  induction l with
  | nil => simp
  | cons b l ih =>
    have h1 := List.nodup_cons.mp h
    rw [List.count_cons, ih h1.2]
    by_cases hb : b = a
    · subst hb; simp [h1.1]
    · have : ¬ a = b := fun h => hb h.symm
      simp [hb, this]

theorem perm_of_nodup {α : Type} [DecidableEq α] {l m : List α} (hl : l.Nodup) (hm : m.Nodup) (h : ∀ a, a ∈ l ↔ a ∈ m) :
    l.Perm m := by
  rw [List.perm_iff_count]
  intro a
  rw [count_nodup hl, count_nodup hm]
  simp only [h]
end Recipe
namespace Rigid
abbrev Shape := Nat → Nat → Nat → List Nat

def Valid (F : Shape) (b m : Nat) : Prop :=
  (∀ r, r < m → F b r 0 = [] ∧ ∀ p, p < b → (F b r p = [] ∨ p ∈ F b r p) ∧ (∀ q ∈ F b r p, q < b ∧ F b r q = F b r p)) ∧
  ∀ name : Nat → Nat → Nat,
  (∀ p, p < b → ∀ r, r < m → name p r < m) →
  (∀ p, p < b → ∀ r t, r < m → t < m → name p r = name p t → r = t) →
  (∀ r, r < m → ∀ p, p < b → F b r p = [] → name p r = r) →
  (∀ r, r < m → ∀ p, p < b → ∀ q ∈ F b r p, name p r = name q r) →
  ∀ p, p < b → ∀ r, r < m → name p r = r

end Rigid

/-!
A signed integer weight on (name,position) yields an optimality certificate.
On each non-anchor block the true name must be the unique cheapest name.
The total weight cannot change because every position uses every name.
-/
namespace Rigid

theorem submatrix {F : Shape} {b m M : Nat} (h : Valid F b M) (R : Nat → Nat)
    (bound : ∀ r, r < m → R r < M)
    (inj : ∀ r t, r < m → t < m → R r = R t → r = t) :
    Valid (fun b r p => F b (R r) p) b m := by
  refine ⟨fun r hr => h.1 (R r) (bound _ hr), ?_⟩
  intro name inside distinct anchor same
  letI := Classical.propDecidable
  let has := fun i => ∃ r, r < m ∧ R r = i
  let N := fun p i => if e : has i then R (name p (Classical.choose e)) else i
  have app (p r : Nat) (hr : r < m) : N p (R r) = R (name p r) := by
    have ex : has (R r) := ⟨r,hr,rfl⟩
    have hx := Classical.choose_spec ex
    dsimp only [N]
    rw [dif_pos ex, inj _ r hx.1 hr hx.2]
  have rest (p i : Nat) (hi : ¬has i) : N p i = i := dif_neg hi
  have answer : ∀ p, p < b → ∀ i, i < M → N p i = i := by
    apply h.2 N
    · intro p hp i hi
      by_cases e : has i
      · obtain ⟨r,hr,rfl⟩ := e
        rw [app p r hr]
        exact bound _ (inside p hp r hr)
      · rw [rest p i e]
        exact hi
    · intro p hp i j _ _ eq
      by_cases e : has i
      · obtain ⟨r,hr,rfl⟩ := e
        rw [app p r hr] at eq
        by_cases f : has j
        · obtain ⟨t,ht,rfl⟩ := f
          rw [app p t ht] at eq
          exact congrArg R (distinct _ hp _ _ hr ht
            (inj _ _ (inside _ hp r hr) (inside _ hp t ht) eq))
        · rw [rest p j f] at eq
          exact False.elim (f ⟨_,inside _ hp r hr,eq⟩)
      · rw [rest p i e] at eq
        by_cases f : has j
        · obtain ⟨t,ht,rfl⟩ := f
          rw [app p t ht] at eq
          exact False.elim (e ⟨_,inside _ hp t ht,eq.symm⟩)
        · rw [rest p j f] at eq
          exact eq
    · intro i _ p hp hx
      by_cases e : has i
      · obtain ⟨r,hr,rfl⟩ := e
        rw [app p r hr, anchor _ hr p hp hx]
      · exact rest p i e
    · intro i _ p hp q hq
      by_cases e : has i
      · obtain ⟨r,hr,rfl⟩ := e
        rw [app p r hr, app q r hr, same _ hr p hp q hq]
      · rw [rest p i e, rest q i e]
  intro p hp r hr
  exact inj _ _ (inside _ hp _ hr) hr ((app p r hr).symm.trans (answer _ hp _ (bound _ hr)))

def isum (w : Nat → Int) : List Nat → Int
  | [] => 0
  | a :: l => w a + isum w l

private theorem perm (w : Nat → Int) {l m : List Nat} (h : l.Perm m) :
    isum w l = isum w m := by
  induction h with
  | nil => rfl
  | cons x _ ih => simp only [isum, ih]
  | swap x y l => simp only [isum]; omega
  | trans _ _ h1 h2 => rw [h1, h2]

theorem append (w : Nat → Int) (l m : List Nat) :
    isum w (l ++ m) = isum w l + isum w m := by
  induction l with
  | nil => simp [isum]
  | cons a l ih => show w a + isum w (l ++ m) = w a + isum w l + isum w m; rw [ih]; omega

private theorem diff {w f g : Nat → Int} (l : List Nat)
    (h : ∀ a ∈ l, w a = f a - g a) :
    isum w l = isum f l - isum g l := by
  induction l with
  | nil => simp [isum]
  | cons a l ih =>
    simp only [isum,h _ (List.mem_cons_self),ih (fun x hx => h x (List.mem_cons_of_mem _ hx))]
    omega

private theorem swap (w : Nat → Nat → Int) (l m : List Nat) :
    isum (fun r => isum (w r) m) l = isum (fun p => isum (fun r => w r p) l) m := by
  induction l with
  | nil =>
    simp only [isum]; induction m with
    | nil => rfl
    | cons a l ih => rw [isum, ← ih]; rfl
  | cons a l ih =>
    rw [isum, ih]
    clear ih
    induction m with
    | nil => simp [isum]
    | cons p m ih =>
      simp only [isum] at ih ⊢
      omega

private theorem unchanged (l : List Nat) (w : Nat → Int) (N : Nat → Nat)
    (hd : l.Nodup) (into : ∀ r ∈ l, N r ∈ l)
    (inj : ∀ r t, r ∈ l → t ∈ l → N r = N t → r = t) :
    isum (fun r => w (N r) - w r) l = 0 := by
  have hnodup : (l.map N).Nodup := by
    show List.Pairwise _ (List.map _ _)
    rw [List.pairwise_map]
    exact List.Pairwise.imp_of_mem (fun hr ht ne eq => ne (inj _ _ hr ht eq)) hd
  have h : (l.map N).Perm l := by
    apply Recipe.perm_of_nodup hnodup hd
    intro t
    rw [List.mem_map]
    exact ⟨fun ⟨r,hr,eq⟩ => eq ▸ into r hr, Multiplication.surjective_of_injective l hd N into
      (fun r hr t ht => inj r t hr ht) t⟩
  have ma (s : List Nat) : isum w (s.map N) = isum (fun r => w (N r)) s := by
    induction s <;> simp_all [isum]
  rw [diff (f := fun r => w (N r)) (g := w) l (fun _ _ => rfl), ←ma,perm w h]
  omega

private theorem groups {g : Nat → List Nat} (w : Nat → Int) (X : Nat → Prop) (l : List Nat)
    (nd : l.Nodup)
    (hg : ∀ a ∈ l, a ∈ g a ∧ (g a).Nodup ∧ (∀ q ∈ g a, q ∈ l ∧ g q = g a))
    (pos : ∀ a ∈ l, 0 ≤ isum w (g a) ∧ (isum w (g a) = 0 → ∀ q ∈ g a, X q)) :
    0 ≤ isum w l ∧ (isum w l = 0 → ∀ q ∈ l, X q) := by
  suffices aux : ∀ n, l.length = n → 0 ≤ isum w l ∧ (isum w l = 0 → ∀ q ∈ l, X q) from aux _ rfl
  intro n
  induction n using Nat.strongRecOn generalizing l with
  | ind n ih =>
    intro ln
    by_cases e : l = []
    · subst l; simp [isum]
    obtain ⟨a,ha⟩ := List.exists_mem_of_ne_nil _ e
    let z := g a
    obtain ⟨az,hz,mem⟩ := hg a ha
    let pred := fun x => z.contains x
    let rest := l.filter fun x => !pred x
    have rem (q : Nat) : q ∈ rest ↔ q ∈ l ∧ q ∉ z := by simp [rest,pred]
    have part : (z ++ rest).Perm l := by
      have h : z.Perm (l.filter pred) := by
        apply Recipe.perm_of_nodup hz (List.Pairwise.sublist (List.filter_sublist) nd)
        intro q
        simp only [List.mem_filter,pred]
        simp
        exact ⟨fun hq => ⟨(mem q hq).1,hq⟩,fun hq => hq.2⟩
      exact (h.append_right _).trans (List.filter_append_perm pred l)
    have sz := part.length_eq
    rw [List.length_append] at sz
    have small : rest.length < n := by
      have lt : 0 < z.length := List.length_pos_of_mem az
      omega
    have gp (p : Nat) (hp : p ∈ rest) :
        p ∈ g p ∧ (g p).Nodup ∧ (∀ q ∈ g p, q ∈ rest ∧ g q = g p) := by
      obtain ⟨hl,hz⟩ := (rem p).mp hp
      obtain ⟨pg,hd,same⟩ := hg p hl
      refine ⟨pg,hd,?_⟩
      intro q hq
      obtain ⟨hql,eq⟩ := same q hq
      refine ⟨(rem q).mpr ⟨hql,?_⟩,eq⟩
      intro hqz
      exact hz (show p ∈ g a from (eq.symm.trans (mem q hqz).2) ▸ pg)
    obtain ⟨lo,hx⟩ := ih _ small rest (List.Pairwise.sublist (List.filter_sublist) nd)
      gp (fun p hp => pos p ((rem p).mp hp).1) rfl
    obtain ⟨loz,hxz⟩ := pos a ha
    have d : isum w z + isum w rest = isum w l := (append _ _ _).symm.trans (perm _ part)
    change 0 ≤ isum w z at loz
    refine ⟨by omega, ?_⟩
    intro he q hq
    by_cases t : q ∈ z
    · exact hxz (show isum w z = 0 by omega) _ t
    · exact hx (by omega) _ ((rem _).mpr ⟨hq,t⟩)

def Safe (F : Shape) (b r p : Nat) : Prop :=
  (F b r p).Nodup ∧ (F b r p = [] ∨ p ∈ F b r p) ∧
    (∀ q ∈ F b r p, q < b ∧ F b r q = F b r p)

def Cheapest (W : Nat → Nat → Int) (m r : Nat) (g : List Nat) : Prop :=
  ∀ t, t < m → t ≠ r → isum (W r) g < isum (W t) g

theorem dual {F : Shape} {m b : Nat} (W : Nat → Nat → Int)
    (cert : ∀ r, r < m → F b r 0 = [] ∧ ∀ p, p < b →
      Safe F b r p ∧ (F b r p ≠ [] → Cheapest W m r (F b r p))) : Valid F b m := by
  refine ⟨fun r hr => ⟨(cert r hr).1, fun p hp => ((cert r hr).2 p hp).1.2⟩, ?_⟩
  intro N inside inj anchor same
  let X (r p : Nat) := N p r = r
  let w (r p : Nat) := W (N p r) p - W r p
  let rows := List.range m
  let ps := List.range b
  have rowcost (r : Nat) (hr : r ∈ rows) :
      0 ≤ isum (w r) ps ∧ (isum (w r) ps = 0 → ∀ q ∈ ps, X r q) := by
    replace hr := List.mem_range.mp hr
    let g (p : Nat) := if F b r p = [] then [p] else F b r p
    apply groups (g := g) _ _ _ (List.nodup_range)
    · intro p hp
      obtain ⟨⟨nd,mem,hp'⟩,_⟩ := (cert r hr).2 p (List.mem_range.mp hp)
      by_cases e : F b r p = []
      · simp [g,e]; exact List.mem_range.mp hp
      refine ⟨by rw [show g p = _ from if_neg e]; exact mem.resolve_left e,
        by rw [show g p = _ from if_neg e]; exact nd,?_⟩
      intro q hq
      rw [show g p = _ from if_neg e] at hq
      obtain ⟨hq',eq⟩ := hp' q hq
      exact ⟨List.mem_range.mpr hq', by simp [g,eq,e]⟩
    · intro p hp
      replace hp := List.mem_range.mp hp
      by_cases e : F b r p = []
      · simp [g,e,w,X,isum,anchor _ hr p hp e]
      have eq : g p = F b r p := if_neg e
      rw [eq, diff (f := W (N p r)) (g := W r) _ (by
        intro q hq; simp only [w,same r hr p hp q hq])]
      by_cases et : N p r = r
      · rw [et]
        exact ⟨by omega, fun _ q hq => (same r hr p hp q hq).symm.trans et⟩
      have cheap := ((cert r hr).2 p hp).2 e _ (inside p hp _ hr) et
      exact ⟨by omega, fun hz => False.elim (by omega)⟩
  have zero : isum (fun r => isum (w r) ps) rows = 0 := by
    rw [swap]
    have unit (p : Nat) (hp : p ∈ ps) : isum (fun r => w r p) rows = 0 := by
      replace hp := List.mem_range.mp hp
      apply unchanged rows (fun r => W r p) (N p) (List.nodup_range)
      · intro r hr
        exact List.mem_range.mpr (inside p hp r (List.mem_range.mp hr))
      · intro r t hr ht
        exact inj _ hp r t (List.mem_range.mp hr) (List.mem_range.mp ht)
    suffices h : ∀ l : List Nat, (∀ p, p ∈ l → p ∈ ps) → isum (fun p => isum (fun r => w r p) rows) l = 0 from
      h ps (fun _ h => h)
    intro l
    induction l with
    | nil => intro; rfl
    | cons p l ih =>
      intro hyp
      rw [isum, unit p (hyp p (List.mem_cons_self)), ih (fun q hq => hyp q (List.mem_cons_of_mem _ hq))]
      rfl
  have cost := groups (g := fun r => [r]) (fun r => isum (w r) ps) (fun r => ∀ q ∈ ps, X r q) rows
    (List.nodup_range) (by intro r hr; simp [hr]) (by intro r hr; simpa [isum] using rowcost r hr)
  intro p hp r hr
  exact cost.2 zero _ (List.mem_range.mpr hr) _ (List.mem_range.mpr hp)

#print axioms submatrix
#print axioms dual
end Rigid

/-! The same square root of −1 in the initial field supplies an enlarged
fractional ideal in every dyadic log shell. The resulting global volume is
additional to the lower bound from the selected bad places. -/

noncomputable section
namespace Iut.BlindA
open NumberField Wall WallEquiv LocalTheory Origin

variable (D : InitialThetaData.{0})

abbrev twoPrime : Nat.Primes := ⟨2, Nat.prime_two⟩
abbrev dyadic : RationalPlace := .finite twoPrime

section Local
open LocalConstruct PadicLogVolume

/-- A global element has exactly half the order of 2 at every finite place. -/
theorem global_half_order :
    ∃ b : D.Kt, b ≠ 0 ∧ ∀ v : FinitePlace D.Kt,
      ordp D.Kt v (algebraMap D.Kt (completionAt D.Kt v) b) = ordp D.Kt v 2 / 2 := by
  obtain ⟨r, hr⟩ := D.global.sqrt_neg_one
  let i := algebraMap D.F D.Kt r
  have hi : i * i = -1 := by
    unfold i
    rw [← map_mul, ← hr, map_neg, map_one]
  have hi0 : i ≠ 0 := by
    intro h
    rw [h, mul_zero] at hi
    exact one_ne_zero (neg_eq_zero.mp hi.symm)
  have hb : (1+i)^2 = 2*i := by
    rw [add_sq, sq i, hi]
    ring
  refine ⟨1+i, fun h => ?_, ?_⟩
  · rw [h, zero_pow (by decide : (2 : ℕ) ≠ 0)] at hb
    exact mul_ne_zero two_ne_zero hi0 hb.symm
  intro v
  let f := algebraMap D.Kt (completionAt D.Kt v)
  have hf : f i ≠ 0 := (map_ne_zero_iff f f.injective).mpr hi0
  have hfi : (f i)^2 = -1 := by rw [sq, ← map_mul, hi, map_neg, map_one]
  have hunit : ordp D.Kt v (f i) = 0 := by
    have h := ordp_pow' v (f i) 2
    rw [hfi, show ordp D.Kt v (-1) = 0 by simp [ordp], Nat.cast_ofNat] at h
    linarith only [h]
  have he : (f (1+i))^2 = 2 * f i := by rw [← map_pow, hb, map_mul, map_ofNat]
  have h := ordp_pow' v (f (1+i)) 2
  rw [he, LocalConstruct.ordp_mul _ _ _ two_ne_zero hf, hunit, Nat.cast_ofNat] at h
  change ordp D.Kt v (f (1+i)) = ordp D.Kt v 2 / 2
  linarith only [h]

/-- A single nonzero global multiplier of valuation −ord_v(2)/2
takes the local integer ball into the log shell at every finite place. -/
theorem all_shells :
    ∃ a : D.Kt, a ≠ 0 ∧ ∀ (v : FinitePlace D.Kt) (p : Nat.Primes), residueChar v = p →
      let x := algebraMap D.Kt (completionAt D.Kt v) a
      ordp D.Kt v x = -(ordp D.Kt v 2 / 2) ∧
      ∀ u : completionAt D.Kt v, ‖u‖ ≤ 1 → x*u ∈ Iut.logShell (completionAt D.Kt v) p := by
  obtain ⟨b,hb,hord⟩ := global_half_order D
  refine ⟨2⁻¹*b, mul_ne_zero (inv_ne_zero two_ne_zero) hb, ?_⟩
  intro v p hv
  let f := algebraMap D.Kt (completionAt D.Kt v)
  have hb' : f b ≠ 0 := (map_ne_zero_iff f f.injective).mpr hb
  let x := f (2⁻¹*b)
  have hx : x ≠ 0 := (map_ne_zero_iff f f.injective).mpr (mul_ne_zero (inv_ne_zero two_ne_zero) hb)
  have hxo : ordp D.Kt v x = -(ordp D.Kt v 2 / 2) := by
    unfold x
    rw [map_mul, map_inv₀, map_ofNat, LocalConstruct.ordp_mul _ _ _
      (inv_ne_zero two_ne_zero) hb', ordp_inv, hord v]
    ring
  refine ⟨hxo, ?_⟩
  intro u hu
  by_cases hp : (p : ℕ) = 2
  case neg =>
    have hpk := norm_natCast_lt_one_completion hv
    have h2 : ordp D.Kt v 2 = 0 := by
      unfold ordp
      rw [norm_two_eq_one p.2 hpk (p.2.odd_of_ne_two hp),Real.log_one,neg_zero,zero_div]
    have hnorm := norm_eq_rpow_ordp v hx
    rw [hxo,h2,zero_div,neg_zero,Real.rpow_zero] at hnorm
    apply closedBall_subset_logShell p.2 hpk
    change x*u ∈ Metric.closedBall (0 : completionAt D.Kt v) 1
    rw [Metric.mem_closedBall,dist_zero_right,norm_mul,hnorm,one_mul]
    exact hu
  have hpe : p = twoPrime := Subtype.ext hp
  subst p
  have h2 : ordp D.Kt v 2 = 1 := by
    have h := ordp_residueChar v
    rw [hv] at h
    simpa [twoPrime] using h
  rw [h2] at hxo
  change x*u ∈ Iut.logShell (completionAt D.Kt v) 2
  let y := (2 * 2) * x
  have h22 : (2 * 2 : completionAt D.Kt v) ≠ 0 := mul_ne_zero two_ne_zero two_ne_zero
  have hy : y ≠ 0 := mul_ne_zero h22 hx
  have hyo : ordp D.Kt v y = 3/2 := by
    unfold y
    rw [LocalConstruct.ordp_mul _ _ _ h22 hx, LocalConstruct.ordp_mul _ _ _ two_ne_zero
      two_ne_zero, h2, hxo]
    norm_num
  have hpk : ‖(2 : completionAt D.Kt v)‖ < 1 := by
    simpa [twoPrime] using norm_natCast_lt_one_completion hv
  have hnorm : ‖y*u‖ ≤ ‖(2 : completionAt D.Kt v)‖ ^ ((3 : ℝ)/2) := by
    rw [norm_mul]
    refine (mul_le_of_le_one_right (norm_nonneg _) hu).trans ?_
    have h := norm_eq_rpow_ordp v hy
    rw [hv,hyo] at h
    simpa [twoPrime] using h.le
  have ht : 1 / (((2 : ℕ) : ℝ) - 1) < 3/2 := by norm_num
  have hpk' : ‖((2 : ℕ) : completionAt D.Kt v)‖ < 1 := by simpa using hpk
  have hnorm' : ‖y*u‖ ≤ ‖((2 : ℕ) : completionAt D.Kt v)‖ ^ ((3 : ℝ)/2) := by
    simpa using hnorm
  obtain ⟨c,hc,he⟩ := exists_padicLog_eq_of_norm_le_rpow Nat.prime_two hpk' ht hnorm'
  refine ⟨1+c, ?_, ?_⟩
  · simpa using hc.trans_lt (Real.rpow_lt_one (norm_nonneg _) hpk' (by norm_num : (0 : ℝ) < 3/2))
  · change x*u = (2 * ((2 : ℕ) : completionAt D.Kt v))⁻¹ * padicLog (1+c)
    rw [he, Nat.cast_ofNat, show y = 2*2*x from rfl, mul_assoc (2*2), inv_mul_cancel_left₀ h22]

/-- The entire global fractional ideal generated by b/2 maps into each
dyadic shell. The local multiplier may be any integral element. -/
theorem dyadic_ideal :
    ∃ a : D.Kt, a ≠ 0 ∧ ∀ v : FinitePlace D.Kt, residueChar v = twoPrime →
      let x := algebraMap D.Kt (completionAt D.Kt v) a
      ordp D.Kt v x = -(1/2) ∧
      ∀ u : completionAt D.Kt v, ‖u‖ ≤ 1 → x*u ∈ Iut.logShell (completionAt D.Kt v) 2 := by
  obtain ⟨a,ha,h⟩ := all_shells D
  refine ⟨a,ha,?_⟩
  intro v hv
  have h2 : ordp D.Kt v 2 = 1 := by
    have h := ordp_residueChar v
    rw [hv] at h
    simpa [twoPrime] using h
  have ho := (h v twoPrime hv).1
  rw [h2] at ho
  exact ⟨ho, (h v twoPrime hv).2⟩

theorem radius_two (v : FinitePlace D.Kt) (hv : residueChar v = twoPrime) :
    1/2 ≤ LocalConstruct.logShellRadius v twoPrime := by
  obtain ⟨a,ha,h⟩ := dyadic_ideal D
  have hm := (h v hv).2 1 (by simp)
  rw [mul_one] at hm
  have hn := (map_ne_zero_iff (algebraMap D.Kt (completionAt D.Kt v))
    (algebraMap D.Kt (completionAt D.Kt v)).injective).mpr ha
  have hr := radius_ge_mem hv hm hn
  rw [(h v hv).1, neg_neg] at hr
  exact hr
end Local

theorem dyadic_good (w : EE.loc D twoPrime) :
    ¬ IsBadK D (sectPlace D.placeSect w) := by
  rintro ⟨u,hu,hwu⟩
  have hr := residueChar_sectPlace D.placeSect w
  rw [residueChar_eq_of_liesOver hwu] at hr
  have ho := D.global.bad_odd u hu
  rw [hr] at ho
  exact (Nat.not_odd_iff_even.mpr even_two) ho

theorem dyadic_zero : massAt D dyadic = 0 := by
  classical
  rw [dyadic,massAt]
  exact Finset.sum_eq_zero fun w _ => by rw [if_neg (dyadic_good D w),mul_zero]

theorem packet_two (i : Fin (nC D)) :
    ((i.val+2 : ℕ) : ℝ) * (1/2) * Real.log 2 ≤ hullPacket D i dyadic := by
  rw [dyadic,finite_packet]
  have hl : 0 ≤ Real.log 2 := (Real.log_pos (by norm_num : (1 : ℝ) < 2)).le
  let z : ℝ := ((i.val+2 : ℕ) : ℝ) * (1/2) * Real.log 2
  calc
    z = (∑ w, weight D.Fmod (.finite twoPrime) w) * z := by rw [weight_sum_one,one_mul]
    _ ≤ _ := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left ?_ (weight_pos _ _ _).le
      have h := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (radius_two D _ (residueChar_sectPlace D.placeSect w))
        (Nat.cast_nonneg (i.val+2))) hl
      simpa [z,twoPrime] using h

theorem mass_support : (Function.support (massAt D)).Finite := by
  let i : Fin (nC D) := ⟨0,nC_pos D⟩
  refine (finite_support_hullPacket D i).subset ?_
  intro t ht
  have hm : 0 < massAt D t := lt_of_le_of_ne (massAt_nonneg D t) (Ne.symm ht)
  have hc : 0 < (((i.val+2 : ℕ) : ℝ) * (2/5)) := by positivity
  exact (lt_of_lt_of_le (mul_pos hc hm) (packet_lower D i t)).ne'

theorem packet_with_two (i : Fin (nC D)) :
    (((i.val+2 : ℕ) : ℝ) * (2/5)) * (mass D + (5/4)*Real.log 2) ≤
      ∑ᶠ t, hullPacket D i t := by
  classical
  let d : RationalPlace → ℝ := fun t => if t = dyadic then (5/4)*Real.log 2 else 0
  have hd : (Function.support d).Finite := by
    refine (Set.finite_singleton dyadic).subset ?_
    intro t ht
    by_contra h
    exact ht (if_neg h)
  have hs : ∑ᶠ t, d t = (5/4)*Real.log 2 := by
    rw [finsum_eq_single _ dyadic (fun t ht => if_neg ht)]
    exact if_pos rfl
  rw [mass, ← hs, ← finsum_add_distrib (mass_support D) hd, mul_finsum]
  refine finsum_le_finsum' ?_ (finite_support_hullPacket D i) ?_
  · refine ((mass_support D).union hd).subset ?_
    intro t ht
    by_contra hn
    have hm : massAt D t = 0 := by
      by_contra h
      exact hn (Or.inl h)
    have hd0 : d t = 0 := by
      by_contra h
      exact hn (Or.inr h)
    apply ht
    dsimp only
    rw [hm,hd0,add_zero,mul_zero]
  · intro t
    dsimp only
    by_cases ht : t = dyadic
    · subst t
      rw [dyadic_zero,zero_add,show d dyadic = (5/4)*Real.log 2 from if_pos rfl]
      refine le_trans ?_ (packet_two D i)
      exact le_of_eq (by ring)
    · rw [show d t = 0 from if_neg ht,add_zero]
      exact packet_lower D i t

/-- A uniform positive addition to the contribution from all selected bad places. -/
theorem global_volume_with_two :
    (((nC D : ℝ) + 3) / 5) * mass D + (((nC D : ℝ) + 3) / 4) * Real.log 2 ≤
      logVol D (hullOf D (vcI D)) := by
  rw [logVol_hull_vcI_eq,le_div_iff₀ (by exact_mod_cast nC_pos D)]
  refine le_trans ?_ (Finset.sum_le_sum fun i _ => packet_with_two D i)
  rw [← Finset.sum_mul, Fin.sum_univ_eq_sum_range
    (fun j => (((j+2 : ℕ) : ℝ) * (2/5))) (nC D),sum_labels]
  exact le_of_eq (by ring)

theorem variant_with_two
    (h : (sFactor (nC D) - 1) * D.qPilot.absLogQ ≤
      (((nC D : ℝ) + 3) / 5) * mass D + (((nC D : ℝ) + 3) / 4) * Real.log 2 +
      EE.guaranteed D) :
    Corollary312Variant (concreteVariantData D) := by
  apply EE.variant_of_guarantee D
  linarith only [h,global_volume_with_two D]

end Iut.BlindA
end

#print axioms Iut.BlindA.global_half_order
#print axioms Iut.BlindA.all_shells
#print axioms Iut.BlindA.dyadic_ideal
#print axioms Iut.BlindA.radius_two
#print axioms Iut.BlindA.global_volume_with_two
#print axioms Iut.BlindA.variant_with_two

/-!
The finite-prime hull matrix factors as a column of label counts times a
single row of expected log-radii.  We retain the full finite contribution
and bound the remaining archimedean average between two elementary constants.
-/

namespace Iut.BlindB

open NumberField Wall WallEquiv LocalTheory
open scoped Pointwise

noncomputable section

set_option maxHeartbeats 1600000

private lemma average {ι E : Type} [Fintype ι] [Fintype E] [inst : Fintype (ι → E)]
    (w : E → ℝ) (hw : ∑ v, w v = 1) (f : E → ℝ) :
    ∑ c : ι → E, (∏ j, w (c j)) * (∑ j, f (c j)) =
      Fintype.card ι * ∑ v, w v * f v := by
  classical
  rw [Subsingleton.elim inst Pi.instFintype]
  clear inst
  exact sum_prod_tuple_mul_sum w hw f

variable (D : InitialThetaData.{0})

/-- Contribution per label at the rational prime p. -/
def primeMean (p : Nat.Primes) : ℝ :=
  ∑ v : LocalTheory.Fiber D.Fmod (.finite p), weight D.Fmod (.finite p) v *
    (LocalConstruct.logShellRadius (sectPlace D.placeSect v) p * Real.log p)

/-- Every finite packet is determined by a single mean, including at wild primes. -/
theorem packet_factor (i : Fin (nC D)) (p : Nat.Primes) :
    hullPacket D i (.finite p) = ((i.val : ℝ) + 2) * primeMean D p := by
  rw [hullPacket_finite]
  let f : LocalTheory.Fiber D.Fmod (.finite p) → ℝ := fun v =>
    LocalConstruct.logShellRadius (sectPlace D.placeSect v) p * Real.log p
  calc
    _ = ∑ c : InitialThetaData.Lab (nC D) i → LocalTheory.Fiber D.Fmod (.finite p),
        (∏ j, weight D.Fmod (.finite p) (c j)) * (∑ j, f (c j)) := by
      refine Finset.sum_congr rfl fun c _ => ?_
      refine congrArg (tupleWeight (.finite p) c * ·) (Finset.sum_congr rfl fun j _ => ?_)
      rw [tuple_finite D.placeSect c j]
      rfl
    _ = _ := by
      rw [average _ (weight_sum_one D.Fmod (.finite p)) f, card_labelType]
      push_cast
      rfl

/-- All two-by-two minors vanish, even for distinct residue characteristics. -/
theorem packet_minor (i j : Fin (nC D)) (p r : Nat.Primes) :
    hullPacket D i (.finite p) * hullPacket D j (.finite r) =
    hullPacket D i (.finite r) * hullPacket D j (.finite p) := by
  simp only [packet_factor]
  ring

open LocalConstruct PadicLogVolume in
private lemma radius_nonneg {K : Type} [Field K] [NumberField K]
    {p : Nat.Primes} {w : FinitePlace K} (hw : residueChar w = p) :
    0 ≤ logShellRadius w p := by
  obtain ⟨y, _, _, hmax, heq⟩ := exists_isGreatest_logShellRadius (p := p) hw
  have h1 : (1 : completionAt K w) ∈ Iut.logShell (completionAt K w) p :=
    closedBall_subset_logShell p.2 (norm_natCast_lt_one_completion hw) (by simp)
  have hy : 1 ≤ ‖y‖ := by simpa using hmax 1 h1
  rw [heq, ordp]
  exact neg_nonneg.mpr (div_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr (Real.log_nonneg hy))
    (mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg
      (by exact_mod_cast (residueChar_prime w).one_lt.le))))

theorem primeMean_nonneg (p : Nat.Primes) : 0 ≤ primeMean D p := by
  refine Finset.sum_nonneg fun v _ => mul_nonneg (weight_pos _ _ _).le ?_
  exact mul_nonneg (radius_nonneg (p := p) (residueChar_sectPlace D.placeSect v))
    (Real.log_nonneg (by exact_mod_cast p.2.one_lt.le))

/-- The coefficient at infinity is set to zero to isolate the finite contribution. -/
def finiteRow : RationalPlace → ℝ
  | .finite p => primeMean D p
  | .infinite => 0

theorem finiteRow_support : (Function.support (finiteRow D)).Finite := by
  let i : Fin (nC D) := ⟨0, nC_pos D⟩
  refine (finite_support_hullPacket D i).subset ?_
  intro v h
  rcases v with p | _
  · change hullPacket D i (.finite p) ≠ 0
    rw [packet_factor]
    exact mul_ne_zero (by positivity) h
  · exact (h rfl).elim

def finiteMass : ℝ := ∑ᶠ v, finiteRow D v

theorem finiteMass_nonneg : 0 ≤ finiteMass D := by
  refine finsum_nonneg fun v => ?_
  rcases v with p | _
  · exact primeMean_nonneg D p
  · exact le_rfl

/-- Exact common finite coefficient for each capsule, with the archimedean value separated. -/
theorem capsule_split (i : Fin (nC D)) :
    (∑ᶠ v, hullPacket D i v) =
      ((i.val : ℝ) + 2) * finiteMass D + hullPacket D i .infinite := by
  have key : hullPacket D i = fun v => ((i.val : ℝ) + 2) * finiteRow D v +
      if v = .infinite then hullPacket D i .infinite else 0 := by
    funext v
    rcases v with p | _
    · simp [finiteRow, packet_factor]
    · simp [finiteRow]
  have hs : (Function.support (fun v => ((i.val : ℝ) + 2) * finiteRow D v)).Finite :=
    (finiteRow_support D).subset fun v hv h => hv (by dsimp only; rw [h, mul_zero])
  have hi : (Function.support (fun v : RationalPlace =>
      if v = .infinite then hullPacket D i .infinite else 0)).Finite :=
    (Set.finite_singleton RationalPlace.infinite).subset fun v hv => by
      by_contra h
      exact hv (if_neg h)
  conv_lhs => rw [key]
  rw [finsum_add_distrib hs hi, ← mul_finsum,
    finsum_eq_single _ RationalPlace.infinite fun x hx => if_neg hx, if_pos rfl]
  rfl

/-- Mean number of labels in a capsule. -/
def meanLabels : ℝ := ((nC D : ℝ) + 3) / 2

private lemma label_sum (x : ℝ) :
    (∑ i : Fin (nC D), ((i.val : ℝ) + 2) * x) / nC D = meanLabels D * x := by
  have h := sum_affine_quadratic (nC D) x 0 0
  simp only [zero_mul, add_zero] at h
  have hn : (nC D : ℝ) ≠ 0 := by exact_mod_cast (nC_pos D).ne'
  simp_rw [mul_comm _ x]
  rw [h, meanLabels]
  field_simp

def archMean : ℝ := (∑ i : Fin (nC D), hullPacket D i .infinite) / nC D

theorem volume_split :
    logVol D (hullOf D (vcI D)) = meanLabels D * finiteMass D + archMean D := by
  rw [logVol_hull_vcI_eq]
  simp_rw [capsule_split]
  rw [Finset.sum_add_distrib, add_div, label_sum]
  rfl

/-- Residual scalar inequality after eliminating all finite tuples and capsules. -/
theorem variant_iff :
    Corollary312Variant (concreteVariantData D) ↔
    (sFactor (nC D) - 1) * D.qPilot.absLogQ ≤
      meanLabels D * finiteMass D + archMean D + gap D := by
  rw [variant_iff_le_rhs, gap_eq_rhs_add, volume_split]
  constructor <;> intro h <;> linarith only [h]

/-- The endpoint in the real line generated by the tensor unit belongs to the ball.
Every polydisc containing that point must contain the entire smaller polydisc. -/
private theorem arch_lower {K : Type} [Field K] [NumberField K]
    {ι : Type} [Fintype ι] (c : ι → Place K) :
    Fintype.card ι * Real.log Real.pi ≤
      LocalConstruct.componentVol .infinite c
        (leastHull .infinite c (LocalConstruct.archLogShell c)) := by
  let t := Real.pi ^ Fintype.card ι
  have ht : 0 < t := pow_pos Real.pi_pos _
  have hunit : LocalConstruct.archTensorInner c 1 1 = 1 := by
    have h := LocalConstruct.archTensorInner_self_tprod c 1
    simp only [Pi.one_apply, LocalConstruct.archAbs_one, Finset.prod_const_one, one_pow] at h
    exact h
  have hmem : algebraMap ℝ (LocalConstruct.Tensor K .infinite c) t ∈
      LocalConstruct.archLogShell c := by
    have hs : algebraMap ℝ (LocalConstruct.Tensor K .infinite c) t =
        t • (1 : LocalConstruct.Tensor K .infinite c) := by
      rw [Algebra.smul_def, mul_one]
    rw [hs, LocalConstruct.mem_archLogShell]
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, hunit, mul_one]
    exact le_of_eq (pow_two t).symm
  obtain ⟨a, ha, hsub, heq⟩ := exists_leastHull_eq (LocalConstruct.archLogShell_admissible c)
  have hsmall : algebraMap ℝ (LocalConstruct.Tensor K .infinite c) t •
      LocalConstruct.archIntegral c ⊆ a • LocalConstruct.archIntegral c := by
    intro x hx
    refine (LocalConstruct.mem_smul_archIntegral_iff ha).mpr fun m => ?_
    refine ((LocalConstruct.mem_algebraMap_smul_archIntegral ht).mp hx m).trans ?_
    have h := (LocalConstruct.mem_smul_archIntegral_iff ha).mp (hsub hmem) m
    rwa [LocalConstruct.norm_archChar_algebraMap, abs_of_pos ht] at h
  rw [heq, ← Real.log_pow]
  have hu : IsUnit (algebraMap ℝ (LocalConstruct.Tensor K .infinite c) t) :=
    (isUnit_iff_ne_zero.mpr ht.ne').map _
  change Real.log t ≤ _
  rw [← LocalConstruct.componentVol_arch_scale (c := c) t ht]
  exact LocalConstruct.componentVol_mono (vQ := .infinite) (c := c) _ a hu ha hsmall

/-- The common label count controls the archimedean term on both sides. -/
theorem packet_arch_bounds (i : Fin (nC D)) :
    ((i.val : ℝ) + 2) * Real.log Real.pi ≤ hullPacket D i .infinite ∧
    hullPacket D i .infinite ≤ ((i.val : ℝ) + 2) * Real.log (Real.sqrt 2 * Real.pi) := by
  have hconst (x : ℝ) :
      (∑ c : InitialThetaData.Lab (nC D) i → LocalTheory.Fiber D.Fmod .infinite,
        tupleWeight .infinite c * (Fintype.card (InitialThetaData.Lab (nC D) i) * x)) =
      ((i.val : ℝ) + 2) * x := by
    rw [← Finset.sum_mul, sum_tupleWeight D.placeSect (nC D) i .infinite,
      one_mul, card_labelType]
    push_cast
    rfl
  constructor
  · rw [← hconst, hullPacket]
    refine Finset.sum_le_sum fun c _ => mul_le_mul_of_nonneg_left ?_
      (Finset.prod_nonneg fun _ _ => (weight_pos _ _ _).le)
    exact arch_lower (tuple D.placeSect .infinite c)
  · rw [← hconst, hullPacket]
    refine Finset.sum_le_sum fun c _ => mul_le_mul_of_nonneg_left ?_
      (Finset.prod_nonneg fun _ _ => (weight_pos _ _ _).le)
    exact (LocalConstruct.componentVol_archLogShell_le_leastHull_le
      (tuple D.placeSect .infinite c)).2

theorem arch_bounds :
    meanLabels D * Real.log Real.pi ≤ archMean D ∧
      archMean D ≤ meanLabels D * Real.log (Real.sqrt 2 * Real.pi) := by
  rw [← label_sum D, ← label_sum D, archMean]
  exact ⟨div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ =>
      (packet_arch_bounds D i).1) (Nat.cast_nonneg _),
    div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ =>
      (packet_arch_bounds D i).2) (Nat.cast_nonneg _)⟩

theorem volume_bounds :
    meanLabels D * (finiteMass D + Real.log Real.pi) ≤ logVol D (hullOf D (vcI D)) ∧
      logVol D (hullOf D (vcI D)) ≤
        meanLabels D * (finiteMass D + Real.log (Real.sqrt 2 * Real.pi)) := by
  rw [volume_split, mul_add, mul_add]
  exact ⟨add_le_add le_rfl (arch_bounds D).1, add_le_add le_rfl (arch_bounds D).2⟩

/-- The arithmetic condition here contains only one-place means and the pilot degree. -/
theorem variant_of_mass (h : (sFactor (nC D) - 1) * D.qPilot.absLogQ ≤
    meanLabels D * (finiteMass D + Real.log Real.pi)) :
    Corollary312Variant (concreteVariantData D) :=
  variant_of_ss D (h.trans (volume_bounds D).1)

/-- An explicit case with no assumptions on ramification, number of bad places or the gap. -/
theorem variant_of_small_pilot (h : (sFactor (nC D) - 1) * D.qPilot.absLogQ ≤
    meanLabels D * Real.log Real.pi) :
    Corollary312Variant (concreteVariantData D) := by
  apply variant_of_mass
  exact h.trans (mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_left (finiteMass_nonneg D)) (by unfold meanLabels; positivity))

end
end Iut.BlindB
/-! Common denominator read from the normalized local Ind2 gain. -/
noncomputable section
namespace Iut.Joint
open NumberField Wall WallEquiv LocalTheory

def Clears (x : ℝ) (k : ℕ) : Prop := ∃ z : ℤ, (k:ℝ) * x = z
def Period (x : ℝ) (l : ℕ) : Prop := 0 < l ∧ ∀ k : ℕ, Clears x k ↔ l ∣ k

theorem unique_level {x : ℝ} {a b : ℕ} (ha : Period x a) (hb : Period x b) : a = b :=
  Nat.dvd_antisymm ((ha.2 b).mp ((hb.2 b).mpr (dvd_refl _)))
    ((hb.2 a).mp ((ha.2 a).mpr (dvd_refl _)))

theorem rational_period {L a : ℕ} (hl : Nat.Prime L) (hc : ¬ L ∣ a) (z : ℤ) :
    Period ((a:ℝ)/L - (z:ℝ)) L := by
  have hL : (L:ℝ) ≠ 0 := by exact_mod_cast hl.ne_zero
  refine ⟨hl.pos, ?_⟩
  intro k
  constructor
  · rintro ⟨m,hm⟩
    have he : (k:ℝ)*a = (L:ℝ)*((m:ℝ)+k*z) := by
      rw [mul_sub, ← mul_div_assoc, sub_eq_iff_eq_add, div_eq_iff hL] at hm
      rw [hm,mul_comm]
    have hd : (L:ℤ) ∣ (k:ℤ)*a := by
      refine ⟨m + k*z, ?_⟩
      exact_mod_cast he
    have dk : L ∣ k*a := by exact_mod_cast hd
    exact (hl.dvd_mul.mp dk).resolve_right hc
  · rintro ⟨b,rfl⟩
    refine ⟨(b:ℤ)*a - (L:ℤ)*b*z,?_⟩
    push_cast
    field_simp

variable (D : InitialThetaData.{0})
def signal (i : Fin (nC D)) (p : Nat.Primes) (w : EE.loc D p) (v : FinitePlace D.F) : ℝ :=
  2 * (ramIdx D.F v:ℝ) * (rootRate D i p w - (rootDepth D i p w:ℝ))

theorem signal_period (i : Fin (nC D)) (p : Nat.Primes) (w : EE.loc D p)
    (v : FinitePlace D.F) (hv : v ∈ badPlacesOver D.F D.E D.VBad)
    (h : FinitePlace.LiesOver (sectPlace D.placeSect w) v) :
    Period (signal D i p w v) D.ℓ := by
  let z : ℤ := 2 * (ramIdx D.F v:ℤ) * rootDepth D i p w
  have he : (ramIdx D.F v:ℝ) ≠ 0 := by exact_mod_cast (ramIdx_pos' v).ne'
  have hl : (D.ℓ:ℝ) ≠ 0 := by exact_mod_cast D.prime.ℓ_prime.ne_zero
  have e : signal D i p w v =
      (((i.val+1)^2 * D.qOrder v hv : ℕ):ℝ) / D.ℓ - (z:ℝ) := by
    rw [signal, EE.rate_eq D i p w v hv h]
    unfold EE.den z
    push_cast
    field_simp
  rw [e]
  exact rational_period D.prime.ℓ_prime (BlindDirect.level_not_dvd D i v hv) z

theorem period_from_lattice (i : Fin (nC D)) (p : Nat.Primes)
    (c : InitialThetaData.Lab (nC D) i → EE.loc D p)
    (v : FinitePlace D.F) (hv : v ∈ badPlacesOver D.F D.E D.VBad)
    (h : FinitePlace.LiesOver
       (sectPlace D.placeSect (c (InitialThetaData.distinguished (nC D) i))) v) :
    Period (2 * (ramIdx D.F v:ℝ) * (ind2Term D i p c / Real.log p)) D.ℓ := by
  have hp : Real.log p ≠ 0 := (Real.log_pos (by exact_mod_cast p.2.one_lt)).ne'
  rw [ind2Term_exact,mul_div_cancel_right₀ _ hp]
  exact signal_period D i p _ v hv h

def Observed (x : ℝ) : Prop :=
  ∃ (i : Fin (nC D)) (p : Nat.Primes) (w : EE.loc D p) (v : FinitePlace D.F),
    v ∈ badPlacesOver D.F D.E D.VBad ∧
    FinitePlace.LiesOver (sectPlace D.placeSect w) v ∧ x = signal D i p w v

theorem common {x : ℝ} (hx : Observed D x) : Period x D.ℓ := by
  obtain ⟨i,p,w,v,hv,h,rfl⟩ := hx
  exact signal_period D i p w v hv h

theorem incompatible {x y : ℝ} {l m : ℕ} (hx : Period x l) (hy : Period y m)
    (hd : l ≠ m) : ¬ ∃ E : InitialThetaData.{0}, Observed E x ∧ Observed E y := by
  rintro ⟨E,h1,h2⟩
  exact hd ((unique_level hx (common E h1)).trans (unique_level (common E h2) hy))

/-- Pairwise testing certifies agreement of this readout only. -/
theorem from_pairs {ι : Type} [Nonempty ι] (x : ι → ℝ)
    (h : ∀ i j, ∃ E : InitialThetaData.{0}, Observed E (x i) ∧ Observed E (x j)) :
    ∃ l : ℕ, ∀ i, Period (x i) l := by
  obtain ⟨a⟩ := ‹Nonempty ι›
  obtain ⟨E,ha,_⟩ := h a a
  refine ⟨E.ℓ, fun i => ?_⟩
  obtain ⟨F,hf,hi⟩ := h a i
  rw [unique_level (common E ha) (common F hf)]
  exact common F hi
end Iut.Joint
end
noncomputable section
namespace Iut.Joint
open NumberField Wall WallEquiv LocalTheory Origin BlindA BlindB
/-- Blocks are supplied by the experiment. Co-generation inside a block
forces its assigned level to be constant. The dual certificate fixes the assignment. -/
theorem assignment_rigid {F : Rigid.Shape} {m b : ℕ} (W : ℕ → ℕ → ℤ)
    (cert : ∀ r, r < m → F b r 0 = [] ∧ ∀ p, p < b →
      Rigid.Safe F b r p ∧ (F b r p ≠ [] → Rigid.Cheapest W m r (F b r p)))
    (level : ℕ → ℕ) (hd : Function.Injective level)
    (X : ℕ → ℕ → ℝ) (name : ℕ → ℕ → ℕ)
    (inside : ∀ p, p < b → ∀ r, r < m → name p r < m)
    (inj : ∀ p, p < b → ∀ r t, r < m → t < m → name p r = name p t → r = t)
    (anchor : ∀ r, r < m → ∀ p, p < b → F b r p = [] → name p r = r)
    (readout : ∀ p, p < b → ∀ r, r < m → Period (X p r) (level (name p r)))
    (co : ∀ r, r < m → ∀ p, p < b → ∀ q ∈ F b r p,
      ∃ E : InitialThetaData.{0}, Observed E (X p r) ∧ Observed E (X q r)) :
    ∀ p, p < b → ∀ r, r < m → name p r = r := by
  apply (Rigid.dual W cert).2 name inside inj anchor
  intro r hr p hp q hq
  have hqb := (((cert r hr).2 p hp).1.2.2 q hq).1
  obtain ⟨E,h1,h2⟩ := co r hr p hp q hq
  apply hd
  exact (unique_level (readout p hp r hr) (common E h1)).trans
    (unique_level (common E h2) (readout q hqb r hr))

variable (D : InitialThetaData.{0})
theorem common_rate (i j : Fin (nC D)) (p : Nat.Primes) (w : EE.loc D p)
    (v : FinitePlace D.F) (hv : v ∈ badPlacesOver D.F D.E D.VBad)
    (h : FinitePlace.LiesOver (sectPlace D.placeSect w) v) :
    ((j.val : ℝ)+1)^2 * rootRate D i p w = ((i.val : ℝ)+1)^2 * rootRate D j p w := by
  rw [EE.rate_eq D i p w v hv h, EE.rate_eq D j p w v hv h]
  push_cast
  ring

/-- The two normalized rows have equal denominators, yet no single place
can produce the proposed rates at labels one and two. -/
theorem false_match :
    Period (2 * (3/5)) 5 ∧ Period (2 * (4/5)) 5 ∧
    ¬ ∃ (E : InitialThetaData.{0}) (p : Nat.Primes) (w : EE.loc E p)
      (v : FinitePlace E.F) (i j : Fin (nC E)),
      v ∈ badPlacesOver E.F E.E E.VBad ∧
      FinitePlace.LiesOver (sectPlace E.placeSect w) v ∧
      i.val = 0 ∧ j.val = 1 ∧ rootRate E i p w = 3/5 ∧ rootRate E j p w = 24/5 := by
  refine ⟨?_,?_,?_⟩
  · convert rational_period (L := 5) (a := 6) (by decide) (by decide) 0 using 1
    norm_num
  · convert rational_period (L := 5) (a := 8) (by decide) (by decide) 0 using 1
    norm_num
  · rintro ⟨E,p,w,v,i,j,hv,h,h0,h1,ha,hb⟩
    have he := common_rate E i j p w v hv h
    norm_num [h0,h1,ha,hb] at he

theorem finite_lower :
    (2/5) * (mass D + (5/4)*Real.log 2) ≤ finiteMass D := by
  classical
  let i : Fin (nC D) := ⟨0,nC_pos D⟩
  let d : RationalPlace → ℝ := fun t => if t = dyadic then (5/4)*Real.log 2 else 0
  have hd : (Function.support d).Finite := by
    refine (Set.finite_singleton dyadic).subset ?_
    intro t ht
    by_contra h
    exact ht (if_neg h)
  have hs : ∑ᶠ t, d t = (5/4)*Real.log 2 := by
    rw [finsum_eq_single _ dyadic (fun t ht => if_neg ht)]
    exact if_pos rfl
  rw [mass, ← hs, ← finsum_add_distrib (mass_support D) hd, mul_finsum]
  refine finsum_le_finsum' ?_ (finiteRow_support D) ?_
  · refine ((mass_support D).union hd).subset ?_
    intro t ht
    by_contra hn
    have hm : massAt D t = 0 := by
      by_contra h
      exact hn (Or.inl h)
    have hd0 : d t = 0 := by
      by_contra h
      exact hn (Or.inr h)
    apply ht
    dsimp only
    rw [hm,hd0,add_zero,mul_zero]
  · intro t
    dsimp only
    by_cases ht : t = dyadic
    · subst t
      rw [dyadic_zero,zero_add,show d dyadic = (5/4)*Real.log 2 from if_pos rfl]
      have h := packet_two D i
      rw [packet_factor] at h
      change _ ≤ primeMean D twoPrime
      norm_num [i] at h
      linarith only [h]
    · rw [show d t = 0 from if_neg ht,add_zero]
      rcases t with p|_
      · have h := packet_lower D i (.finite p)
        rw [packet_factor] at h
        change _ ≤ primeMean D p
        norm_num [i] at h
        linarith only [h]
      · simp [massAt,finiteRow]

def jointBudget : ℝ := ((nC D : ℝ)+3)/5 * mass D +
  ((nC D : ℝ)+3)/4 * Real.log 2 + ((nC D : ℝ)+3)/2 * Real.log Real.pi

theorem joint_volume : jointBudget D ≤ logVol D (hullOf D (vcI D)) := by
  refine le_trans ?_ (volume_bounds D).1
  have h := mul_le_mul_of_nonneg_left (add_le_add_left (finite_lower D) (Real.log Real.pi))
    (show 0 ≤ meanLabels D by unfold meanLabels; positivity)
  unfold jointBudget
  unfold meanLabels at h ⊢
  linarith only [h]

theorem conditional312
    (h : (sFactor (nC D) - 1) * D.qPilot.absLogQ ≤ jointBudget D + EE.guaranteed D) :
    Corollary312Variant (concreteVariantData D) := by
  apply EE.variant_of_guarantee D
  linarith only [joint_volume D,h]
end Iut.Joint
end
#print axioms Iut.Joint.period_from_lattice
#print axioms Iut.Joint.incompatible
#print axioms Iut.Joint.from_pairs
#print axioms Iut.Joint.assignment_rigid
#print axioms Iut.Joint.false_match
#print axioms Iut.Joint.joint_volume
#print axioms Iut.Joint.conditional312
namespace Iut.Joint.Selected
set_option maxHeartbeats 6000000
set_option maxRecDepth 4096
def rows : ℕ := 5
def block : ℕ → List ℕ
  | 0 => [2, 3, 5, 6, 12, 13, 14, 15, 16]
  | 1 => [1, 4, 6, 7, 10, 12, 13, 14, 15]
  | 2 => [2, 6, 7, 8, 10, 12, 13, 15, 16]
  | 3 => [1, 2, 3, 4, 5, 11, 12, 13, 16]
  | 4 => [1, 3, 7, 8, 9, 10, 11, 14, 16]
  | _ => []

def weight (r p : ℕ) : ℤ :=
  ((block r).length : ℤ) - if p ∈ block r then 300 else 0

def shape : Rigid.Shape := fun _ r p => if p ∈ block r then block r else []

private theorem block_check :
    ∀ r : Fin rows, 0 ∉ block r ∧ (block r).Nodup ∧
      (∀ p ∈ block r, p < 17) ∧
      (∀ t : Fin rows, t.val ≠ r.val →
       Rigid.isum (weight r) (block r) < Rigid.isum (weight t) (block r)) := by
  decide +kernel

theorem cert : ∀ r, r < rows → shape 17 r 0 = [] ∧ ∀ p, p < 17 →
      Rigid.Safe shape 17 r p ∧
      (shape 17 r p ≠ [] → Rigid.Cheapest weight rows r (shape 17 r p)) := by
  intro r hr
  obtain ⟨hz, hn, hb, hc⟩ := block_check ⟨r,hr⟩
  change 0 ∉ block r at hz
  refine ⟨if_neg hz,?_⟩
  intro p _
  by_cases hp : p ∈ block r
  · rw [show shape 17 r p = block r from if_pos hp]
    refine ⟨?_,fun _ t ht nt => hc ⟨t,ht⟩ nt⟩
    unfold Rigid.Safe
    rw [show shape 17 r p = block r from if_pos hp]
    exact ⟨hn,Or.inr hp,fun q hq => ⟨hb q hq,if_pos hq⟩⟩
  · simp [Rigid.Safe,shape,hp]

theorem valid : Rigid.Valid shape 17 rows := Rigid.dual weight cert

theorem fixed (level : ℕ → ℕ) (hd : Function.Injective level)
    (X : ℕ → ℕ → ℝ) (name : ℕ → ℕ → ℕ)
    (inside : ∀ p, p < 17 → ∀ r, r < rows → name p r < rows)
    (inj : ∀ p, p < 17 → ∀ r t, r < rows → t < rows → name p r = name p t → r = t)
    (anchor : ∀ r, r < rows → ∀ p, p < 17 → shape 17 r p = [] → name p r = r)
    (readout : ∀ p, p < 17 → ∀ r, r < rows → Period (X p r) (level (name p r)))
    (co : ∀ r, r < rows → ∀ p, p < 17 → ∀ q ∈ shape 17 r p,
      ∃ E : InitialThetaData.{0}, Observed E (X p r) ∧ Observed E (X q r)) :
    ∀ p, p < 17 → ∀ r, r < rows → name p r = r :=
  assignment_rigid weight cert level hd X name inside inj anchor readout co
end Iut.Joint.Selected
#print axioms Iut.Joint.Selected.fixed
#print axioms Iut.BlindB.packet_minor
#print axioms Iut.BlindB.volume_bounds
noncomputable section
namespace Iut.Joint
open NumberField Wall WallEquiv LocalTheory Origin BlindB
variable (D : InitialThetaData.{0})

/-- The fractional part is unchanged by integral variations in lattice depth. -/
theorem fractional_readout (i : Fin (nC D)) (p : Nat.Primes)
    (c : InitialThetaData.Lab (nC D) i → EE.loc D p) :
    Int.fract (ind2Term D i p c / Real.log p) =
    Int.fract (rootRate D i p (c (InitialThetaData.distinguished (nC D) i))) := by
  have hp : Real.log p ≠ 0 := (Real.log_pos (by exact_mod_cast p.2.one_lt)).ne'
  rw [ind2Term_exact, mul_div_cancel_right₀ _ hp, Int.fract_sub_intCast]

/-- Lift compatibility uses LANA's j-invariant identity. -/
theorem lifts (u v : FinitePlace D.F)
    (hu : u ∈ badPlacesOver D.F D.E D.VBad)
    (hv : v ∈ badPlacesOver D.F D.E D.VBad)
    (same : placeUnder (k := D.Fmod) u = placeUnder (k := D.Fmod) v) :
    (D.qOrder u hu : ℝ) / ramIdx D.F u = (D.qOrder v hv : ℝ) / ramIdx D.F v := by
  rw [D.qOrder_div_ramIdx u hu, D.qOrder_div_ramIdx v hv, same]

def residueAt (p : Nat.Primes) (w : EE.loc D p) : ℝ :=
  ∑ i : Fin (nC D), Int.fract (rootRate D i p w) * Real.log p

def residueSum (p : Nat.Primes) : ℝ :=
  ∑ w : EE.loc D p, weight D.Fmod (.finite p) w * residueAt D p w

def residueMean : ℝ :=
  (∑ q ∈ D.badChars.attach, residueSum D ⟨q.val,D.badChars_prime _ q.property⟩) / nC D

theorem point_residue (p : Nat.Primes) (w : EE.loc D p) :
    (nC D : ℝ) * EE.allowance D p w ≤ residueAt D p w := by
  have hp := (Real.log_pos (show (1:ℝ) < p by exact_mod_cast p.2.one_lt)).le
  by_cases h : IsBadK D (sectPlace D.placeSect w)
  · have hh := (EE.above_bad D p w h).choose_spec
    rw [EE.allowance,dif_pos h, residueAt, ← Finset.sum_mul,← mul_assoc,← mul_div_assoc]
    apply mul_le_mul_of_nonneg_right _ hp
    refine (EE.carry_cost D p w _ hh.2 hh.1).trans ?_
    apply le_of_eq
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold Int.fract
    rw [← show (EE.topDigit D i _ hh.1 : ℤ) = ⌊rootRate D i p w⌋ from
      EE.topDigit_eq D i p w _ hh.1 hh.2,Int.cast_natCast]
  · rw [EE.allowance,dif_neg h,mul_zero]
    exact Finset.sum_nonneg fun i _ => mul_nonneg (Int.fract_nonneg _) hp

theorem residue_bounds (p : Nat.Primes) :
    (nC D : ℝ) * EE.primeBound D p ≤ residueSum D p ∧
    residueSum D p ≤ ∑ i : Fin (nC D), gapHullAt D i (.finite p) := by
  constructor
  · rw [EE.primeBound,Finset.mul_sum]
    refine Finset.sum_le_sum fun w _ => ?_
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (point_residue D p w) (weight_pos _ _ _).le
  · simp_rw [gapHullAt_single]
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun w _ => ?_
    rw [← Finset.mul_sum]
    apply mul_le_mul_of_nonneg_left _ (weight_pos _ _ _).le
    refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right ?_
      (Real.log_pos (by exact_mod_cast p.2.one_lt)).le
    unfold Int.fract
    exact sub_le_sub_left (Int.cast_le.mpr (rootDepth_bounds D i p w).2) _

theorem sandwich : EE.guaranteed D ≤ residueMean D ∧ residueMean D ≤ gap D := by
  have hp : (0:ℝ) < nC D := by exact_mod_cast nC_pos D
  constructor
  · rw [residueMean, le_div_iff₀ hp,mul_comm,EE.guaranteed,Finset.mul_sum]
    exact Finset.sum_le_sum fun q _ => (residue_bounds D _).1
  · rw [residueMean,gap_eq]
    simp_rw [EE.gap_finite]
    rw [Finset.sum_comm (s := Finset.univ) (t := D.badChars.attach)]
    exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun q _ =>
      (residue_bounds D _).2) hp.le

theorem residue312
    (h : (sFactor (nC D) - 1) * D.qPilot.absLogQ ≤ jointBudget D + residueMean D) :
    Corollary312Variant (concreteVariantData D) := by
  rw [variant_iff_depth, meanDepth_eq]
  linarith only [h,joint_volume D,(sandwich D).2]

/-- Exactly the additional terms available above the sufficient bound. -/
def excess : ℝ := meanLabels D * (finiteMass D - (2/5) * (mass D + (5/4)*Real.log 2)) +
    (archMean D - meanLabels D * Real.log Real.pi) + (gap D - residueMean D)

theorem excess_nonneg : 0 ≤ excess D := by
  exact add_nonneg (add_nonneg (mul_nonneg (by unfold meanLabels; positivity)
    (sub_nonneg.mpr (finite_lower D))) (sub_nonneg.mpr (arch_bounds D).1))
    (sub_nonneg.mpr (sandwich D).2)

theorem exact312 :
    Corollary312Variant (concreteVariantData D) ↔
    (sFactor (nC D) - 1) * D.qPilot.absLogQ - jointBudget D - residueMean D ≤ excess D := by
  rw [BlindB.variant_iff]
  unfold jointBudget excess meanLabels
  constructor <;> intro h <;> linarith only [h]
end Iut.Joint
end
#print axioms Iut.Joint.fractional_readout
#print axioms Iut.Joint.lifts
#print axioms Iut.Joint.sandwich
#print axioms Iut.Joint.residue312
#print axioms Iut.Joint.excess_nonneg
#print axioms Iut.Joint.exact312
noncomputable section
namespace Iut.Joint
open Wall WallEquiv LocalTheory
variable (D : InitialThetaData.{0})

/-- Improvement at a single bad residual characteristic. -/
def increment (q : ↥D.badChars) : ℝ :=
  let p : Nat.Primes := ⟨q.val,D.badChars_prime _ q.property⟩
  residueSum D p / nC D - EE.primeBound D p

theorem increment_nonneg (q : ↥D.badChars) : 0 ≤ increment D q := by
  unfold increment
  dsimp only
  rw [sub_nonneg,le_div_iff₀ (by exact_mod_cast nC_pos D),mul_comm]
  exact (residue_bounds D _).1

def allowanceOn (S : Finset ↥D.badChars) : ℝ :=
  EE.guaranteed D + ∑ q ∈ S, increment D q

theorem all_positions : allowanceOn D D.badChars.attach = residueMean D := by
  unfold allowanceOn increment
  dsimp only
  rw [Finset.sum_sub_distrib,← Finset.sum_div]
  unfold residueMean EE.guaranteed
  ring

theorem more_positions : Monotone (allowanceOn D) := by
  intro a b h
  exact add_le_add le_rfl (Finset.sum_le_sum_of_subset_of_nonneg h
      (fun q _ _ => increment_nonneg D q))

/-- A certificate can stop at any collection of rational primes. -/
theorem subset312 (S : Finset ↥D.badChars)
    (h : (sFactor (nC D) - 1) * D.qPilot.absLogQ ≤ jointBudget D + allowanceOn D S) :
    Corollary312Variant (concreteVariantData D) := by
  apply residue312 D
  rw [← all_positions]
  exact h.trans (add_le_add le_rfl (more_positions D (show S ⊆ D.badChars.attach from
    fun q _ => Finset.mem_attach _ _)))

namespace Selected

theorem cover : ∀ j : Fin 16, ∃ r : Fin rows, j.val+1 ∈ block r := by decide +kernel

/-- A bucket holds any number of bad characteristics, possibly none.
The union is taken before computing the sum so overlaps are not counted twice. -/
def requested (slot : ↥D.badChars → Fin 16) (R : Finset (Fin rows)) :=
  D.badChars.attach.filter fun q => ∃ r ∈ R, (slot q).val + 1 ∈ block r

theorem full_request (slot : ↥D.badChars → Fin 16) :
    requested D slot Finset.univ = D.badChars.attach := by
  apply Finset.filter_true_of_mem
  intro q _
  obtain ⟨r,hr⟩ := cover (slot q)
  exact ⟨r,Finset.mem_univ _,hr⟩

theorem masked312 (slot : ↥D.badChars → Fin 16) (R : Finset (Fin rows))
    (h : (sFactor (nC D) - 1) * D.qPilot.absLogQ ≤
       jointBudget D + allowanceOn D (requested D slot R)) :
    Corollary312Variant (concreteVariantData D) :=
  subset312 D _ h

theorem complete_value (slot : ↥D.badChars → Fin 16) :
    allowanceOn D (requested D slot Finset.univ) = residueMean D := by
  rw [full_request,all_positions]
end Selected
end Iut.Joint
end
#print axioms Iut.Joint.subset312
#print axioms Iut.Joint.Selected.masked312
#print axioms Iut.Joint.Selected.complete_value
namespace Iut.Joint
/-- A diagnostic family of scalar inputs. This does not assert that they
are realized by curves. At level five, labels one and two, a shift by
ten in the order raises the normalized q-degree by one. -/
theorem invisible_shift (B : ℝ) :
    ∃ t A : ℕ, A = 10*t+6 ∧ Nat.Coprime 5 A ∧ 2*5 ∣ 5*A ∧
      (A:ℝ)/10 - t = 3/5 ∧ 4*(A:ℝ)/10 - (4*(t:ℝ)+2) = 2/5 ∧
      Period (2*((A:ℝ)/10 - t)) 5 ∧ Period (2*(4*(A:ℝ)/10 - (4*(t:ℝ)+2))) 5 ∧
      B + (A:ℝ)/10 < ((t:ℝ)+(4*(t:ℝ)+2))/2 := by
  obtain ⟨t,ht⟩ := exists_nat_gt B
  refine ⟨t,10*t+6,rfl,?_,?_,?_,?_,?_,?_,?_⟩
  · unfold Nat.Coprime
    rw [Nat.gcd_rec, show (10*t+6) % 5 = 1 by omega]
    decide
  · exact ⟨5*t+3,by omega⟩
  · push_cast; ring
  · push_cast; ring
  · convert rational_period (L := 5) (a := 6) (by decide) (by decide) 0 using 1
    push_cast; ring
  · convert rational_period (L := 5) (a := 4) (by decide) (by decide) 0 using 1
    push_cast; ring
  · push_cast
    linarith only [ht,Nat.cast_nonneg t (α := ℝ)]
end Iut.Joint
#print axioms Iut.Joint.invisible_shift

namespace Iut.Source17
open NumberField Arakelov Wall WallEquiv

noncomputable section
variable (D : InitialThetaData.{0})

/-- All translates by natural numbers have the same pole at a selected bad place. -/
theorem translated_norm (n : ℕ) (w : FinitePlace D.F)
    (hw : w ∈ badPlacesOver D.F D.E D.VBad) :
    ‖FinitePlace.embedding w.maximalIdeal (D.E.j - n)‖ =
      ‖((D.tateParam w hw).q : localCompletion w)‖⁻¹ := by
  have hj := (D.tateParam w hw).norm_tateJ (twelve_ne_zero w)
  rw [D.tateParam_tateJ w hw] at hj
  have ht : ‖-(n : localCompletion w)‖ < ‖FinitePlace.embedding w.maximalIdeal D.E.j‖ := by
    rw [norm_neg, hj]
    exact (IsUltrametricDist.norm_natCast_le_one (localCompletion w) n).trans_lt
      ((one_lt_inv₀ (D.tateParam w hw).norm_q_pos).mpr (D.tateParam w hw).norm_lt_one)
  rw [map_sub, map_natCast, sub_eq_add_neg,
    IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm ht.ne', max_eq_left ht.le, hj]

theorem translated_ne_zero (n : ℕ) : D.E.j - n ≠ 0 := by
  obtain ⟨w, hw⟩ := D.badFinset_nonempty
  have h := translated_norm D n w (D.qPilot.mem_bad hw)
  intro hz
  rw [hz, map_zero, norm_zero] at h
  exact (inv_pos.mpr (D.tateParam w (D.qPilot.mem_bad hw)).norm_q_pos).ne' h.symm

open scoped Classical in
def outside (n : ℕ) (w : FinitePlace D.F) : ℝ :=
  if w ∈ badPlacesOver D.F D.E D.VBad then 0 else -Real.log (w (D.E.j - n))

def arch (n : ℕ) (v : InfinitePlace D.F) : ℝ :=
  -((v.mult : ℝ) * Real.log (v (D.E.j - n)))

def shifted (n : ℕ) : ArithLineBundle D.F :=
  (qDivisor D).mul (ArithLineBundle.principal _ (translated_ne_zero D n))

theorem shifted_fin (n : ℕ) (w : FinitePlace D.F) :
    (shifted D n).finDeg w = outside D n w := by
  classical
  rw [shifted, ArithLineBundle.finDeg_mul, outside]
  by_cases hw : w ∈ badPlacesOver D.F D.E D.VBad
  · rw [if_pos hw]
    simp only [ArithLineBundle.finDeg, qDivisor, dif_pos hw,
      ArithLineBundle.principal, translated_norm D n w hw, Real.log_inv]
    ring
  · rw [if_neg hw, ArithLineBundle.finDeg_principal]
    simp [ArithLineBundle.finDeg, qDivisor, dif_neg hw]

theorem shifted_inf (n : ℕ) (v : InfinitePlace D.F) :
    (shifted D n).infDeg v = arch D n v := by
  simp [shifted, ArithLineBundle.infDeg, ArithLineBundle.mul, qDivisor,
    ArithLineBundle.principal, arch]

theorem outside_finite (n : ℕ) : (Function.support (outside D n)).Finite := by
  rw [← show (shifted D n).finDeg = outside D n from funext (shifted_fin D n)]
  exact (shifted D n).finite_support_finDeg

/-- The same normalized mass is obtained for every shift n. -/
theorem conservation (n : ℕ) :
    ((∑ᶠ w, outside D n w) + ∑ v, arch D n v) / Module.finrank ℚ D.F =
      D.qPilot.logQ := by
  have h : (shifted D n).degNorm = D.qPilot.logQ := by
    rw [shifted, ArithLineBundle.degNorm_mul_principal, degNorm_qDivisor]
  simpa only [ArithLineBundle.degNorm, ArithLineBundle.deg, shifted_fin, shifted_inf] using h

/-- It suffices to bound the translated records away from the chosen bad places.
    G can be any certified lower bound on the actual gap, including zero. -/
theorem variant_of_caps (n : ℕ) (B : FinitePlace D.F → ℝ)
    (A : InfinitePlace D.F → ℝ) (G : ℝ)
    (hB : (Function.support B).Finite)
    (hf : ∀ w, outside D n w ≤ B w) (ha : ∀ v, arch D n v ≤ A v)
    (hg : G ≤ gap D)
    (hc : (sFactor (nC D) - 1) *
      (((∑ᶠ w, B w) + ∑ v, A v) / Module.finrank ℚ D.F / (2 * (D.ℓ : ℝ))) ≤
      logVol D (hullOf D (vcI D)) + G) :
    Corollary312Variant (concreteVariantData D) := by
  have hq : D.qPilot.absLogQ ≤
      ((∑ᶠ w, B w) + ∑ v, A v) / Module.finrank ℚ D.F / (2 * (D.ℓ : ℝ)) := by
    rw [QPilotData.absLogQ, ← conservation D n]
    exact div_le_div_of_nonneg_right (div_le_div_of_nonneg_right
      (add_le_add (finsum_le_finsum' (outside_finite D n) hB hf)
        (Finset.sum_le_sum fun v _ => ha v)) (Nat.cast_nonneg _)) (by positivity)
  have hs : 0 ≤ sFactor (nC D) - 1 := sub_nonneg.mpr D.one_lt_wallS.le
  have h := (mul_le_mul_of_nonneg_left hq hs).trans hc
  rw [gap_eq_rhs_add] at hg
  apply (variant_iff_le_rhs D).mpr
  linarith only [h, hg]

end
end Iut.Source17

/-
Copyright (c) 2026 LANA Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LANA Project
-/

namespace Iut
open NumberField WeierstrassCurve Iut.Anabelian WithZero
open scoped Valued Classical
universe u

-- The following argument adapts Iut.Cor312.ThetaData.TwoTorsion to 3.
section
variable {F : Type*} [Field F] [NumberField F] (E : WeierstrassCurve F) [E.IsElliptic]
variable {Fbar : Type*} [Field Fbar] [Algebra F Fbar] [IsAlgClosure F Fbar]

open scoped Classical in
/-- **Rational `6`-torsion gives nine rational `3`-torsion points**: `|E(F)[3]| ≥ 9`. -/
theorem nine_le_card_torsionBy_three17 (h6 : SixTorsionRational F E Fbar) :
    3 * 3 ≤ Nat.card ↥(AddSubgroup.torsionBy E.toAffine.Point ((3 : ℕ) : ℤ)) := by
  haveI : IsAlgClosed Fbar := IsAlgClosure.isAlgClosed F
  haveI : CharZero Fbar := charZero_of_injective_algebraMap (algebraMap F Fbar).injective
  have hE : E.baseChange F = E := by
    rw [WeierstrassCurve.baseChange, Algebra.algebraMap_self, WeierstrassCurve.map_id]
  haveI : (E.baseChange Fbar).IsElliptic := inferInstanceAs (E.map (algebraMap F Fbar)).IsElliptic
  set f := Affine.Point.baseChange (W' := E) F Fbar with hf
  have hinj : Function.Injective f := Affine.Point.map_injective _
  have hcard : Nat.card ↥(AddSubgroup.torsionBy (E.baseChange Fbar).toAffine.Point ((3 : ℕ) : ℤ))
      = 3 ^ 2 := card_torsionBy_eq_sq' (E.baseChange Fbar) 3 (by decide)
  -- every `3`-torsion point over `F̄` is the image of a `3`-torsion point over `F`
  have hlift : ∀ P : ↥(AddSubgroup.torsionBy (E.baseChange Fbar).toAffine.Point ((3 : ℕ) : ℤ)),
      ∃ Q : ↥(AddSubgroup.torsionBy (E.baseChange F).toAffine.Point ((3 : ℕ) : ℤ)), f Q = P := by
    intro P
    have hP6 : (P : (E.baseChange Fbar).toAffine.Point) ∈
        AddSubgroup.torsionBy (Affine.Point (Affine.baseChange E Fbar)) 6 := by
      have h2 := P.2
      rw [mem_torsionBy_iff'] at h2 ⊢
      have : (6 : ℤ) • (P : (E.baseChange Fbar).toAffine.Point) =
          (2 : ℤ) • (((3 : ℕ) : ℤ) • (P : (E.baseChange Fbar).toAffine.Point)) := by
        rw [smul_smul]; norm_num
      rw [this, h2, smul_zero]
    obtain ⟨Q, hQ⟩ := h6 _ hP6
    refine ⟨⟨Q, ?_⟩, hQ⟩
    rw [mem_torsionBy_iff']
    apply hinj
    rw [map_zsmul, map_zero, hQ]
    exact (mem_torsionBy_iff' _ _).mp P.2
  choose g hg using hlift
  have hginj : Function.Injective g := fun P P' h => Subtype.ext (by rw [← hg P, ← hg P', h])
  haveI : Finite ↥(AddSubgroup.torsionBy (E.baseChange Fbar).toAffine.Point ((3 : ℕ) : ℤ)) :=
    Nat.finite_of_card_ne_zero (by rw [hcard]; norm_num)
  haveI : Finite ↥(AddSubgroup.torsionBy (E.baseChange F).toAffine.Point ((3 : ℕ) : ℤ)) := by
    refine Finite.of_injective (fun Q => (⟨f Q, ?_⟩ :
      ↥(AddSubgroup.torsionBy (E.baseChange Fbar).toAffine.Point ((3 : ℕ) : ℤ)))) ?_
    · rw [mem_torsionBy_iff', ← map_zsmul, (mem_torsionBy_iff' _ _).mp Q.2,
        map_zero]
    · intro Q Q' h
      exact Subtype.ext (hinj (congrArg Subtype.val h))
  have key := Nat.card_le_card_of_injective g hginj
  rw [hcard] at key
  have h' : Nat.card ↥(AddSubgroup.torsionBy (E.baseChange F).toAffine.Point ((3 : ℕ) : ℤ)) =
      Nat.card ↥(AddSubgroup.torsionBy E.toAffine.Point ((3 : ℕ) : ℤ)) := by
    rw [hE]
  rw [← h']
  omega

end
namespace InitialThetaData
variable (D : InitialThetaData.{u})

theorem qOrder_conjugate17 {u v : FinitePlace D.F} {w : FinitePlace D.Fmod}
    (hu : u ∈ badPlacesOver D.F D.E D.VBad) (hv : v ∈ badPlacesOver D.F D.E D.VBad)
    (huw : FinitePlace.LiesOver u w) (hvw : FinitePlace.LiesOver v w) :
    D.qOrder u hu = D.qOrder v hv := by
  haveI : IsGalois D.Fmod D.F := D.prime.galois_deg_prime.1
  have h := D.qOrder_div_ramIdx u hu
  rw [← eq_placeUnder_of_liesOver huw, eq_placeUnder_of_liesOver hvw,
      ← D.qOrder_div_ramIdx v hv, ramIdx_eq_of_liesOver huw hvw] at h
  have hn : (ramIdx D.F v : ℝ) ≠ 0 := by exact_mod_cast (ramIdx_pos' v).ne'
  exact_mod_cast (div_left_inj' hn).mp h

theorem root_dvd_order17 {K : Type u} [Field K] [NumberField K] [Algebra D.F K]
    {v : FinitePlace K} {w : FinitePlace D.F} (h : FinitePlace.LiesOver v w)
    (hw : w ∈ badPlacesOver D.F D.E D.VBad) {n : ℕ} (hn : n ≠ 0) (x : localCompletion v)
    (hx : x ^ n = embedCompletion h ((D.tateParam w hw).q : localCompletion w)) :
    n ∣ relRamIdx v w * D.qOrder w hw := by
  have hy : embedCompletion h ((D.tateParam w hw).q : localCompletion w) ≠ 0 :=
    (map_ne_zero _).mpr (Units.ne_zero _)
  have hv := congrArg (fun z : localCompletion v => Valued.v z) hx
  have hz : Valued.v x ≠ 0 := by
    apply (Valuation.ne_zero_iff _).mpr
    intro h0
    rw [h0, zero_pow hn] at hx
    exact hy hx.symm
  rw [map_pow, ← exp_log hz, valued_embedCompletion, valued_tateParameter_q _
    (isUniformizer_unifAt w), ← exp_nsmul, ← exp_nsmul, exp_inj,
    nsmul_eq_mul, nsmul_eq_mul, ← D.qOrder_eq_orderNat] at hv
  have hd : (n : ℤ) ∣ (relRamIdx v w : ℤ) * D.qOrder w hw := by
    refine ⟨-log (Valued.v x), ?_⟩
    linear_combination hv
  exact_mod_cast hd

theorem ell_dvd_relative17 {v : FinitePlace D.Kt} {w : FinitePlace D.F}
    (h : FinitePlace.LiesOver v w) (hw : w ∈ badPlacesOver D.F D.E D.VBad) :
    D.ℓ ∣ relRamIdx v w := by
  have hroot := qrootOf_pow D v w h hw
  have hd := D.root_dvd_order17 h hw (n := 2 * D.ℓ)
    (mul_ne_zero two_ne_zero D.prime.ℓ_prime.ne_zero) (qrootOf D v) hroot
  exact (D.coprime_qOrder w hw).dvd_of_dvd_mul_right
    (dvd_trans (dvd_mul_left D.ℓ 2) hd)

set_option maxHeartbeats 1000000 in
theorem six_dvd_qOrder17 (w : FinitePlace D.F) (hw : w ∈ badPlacesOver D.F D.E D.VBad) :
    6 ∣ D.qOrder w hw := by
  let K : IntermediateField D.F D.Fbar := ⊥
  letI : DecidableEq ↥K := fun x y => Classical.propDecidable (x = y)
  letI : FiniteDimensional D.F ↥K :=
    (IntermediateField.botEquiv D.F D.Fbar).symm.toLinearEquiv.finiteDimensional
  letI : NumberField ↥K := NumberField.of_module_finite D.F ↥K
  obtain ⟨v, hv⟩ := FinitePlace.exists_liesOver (K := ↥K) w
  have he : relRamIdx v w = 1 := by
    have hle := relRamIdx_le_finrank hv
    have hfin : Module.finrank D.F ↥K = 1 := IntermediateField.finrank_bot
    have hne := relRamIdx_ne_zero hv
    omega
  let T := AddSubgroup.torsionBy D.E.toAffine.Point ((3 : ℕ) : ℤ)
  let f : D.E.toAffine.Point →+ (curveK D.E K).toAffine.Point := pointMap D.E (algebraMap D.F ↥K)
  let TK : AddSubgroup (curveK D.E K).toAffine.Point := T.map f
  have ht : TK ≤ AddSubgroup.torsionBy (curveK D.E K).toAffine.Point ((3 : ℕ) : ℤ) := by
    rintro _ ⟨P,hP,rfl⟩
    change P ∈ AddSubgroup.torsionBy D.E.toAffine.Point ((3 : ℕ) : ℤ) at hP
    rw [AddSubgroup.torsionBy.nsmul_iff] at hP ⊢
    rw [← map_nsmul, hP, map_zero]
  have hc : 3 * 3 ≤ Nat.card ↥TK := by
    have hc' : Nat.card ↥T = Nat.card ↥TK :=
      Nat.card_congr (T.equivMapOfInjective f (pointMap_injective D.E (algebraMap D.F ↥K))).toEquiv
    rw [← hc']
    exact nine_le_card_torsionBy_three17 D.E D.global.six_torsion_rational
  have hodd : ∀ z ∈ D.VBad, residueChar z ≠ 2 := by
    intro z hz
    obtain ⟨a,ha⟩ := D.global.bad_odd z hz
    omega
  have hb := isBadPlace_of_liesOver D.E K hv hw
  let S := tateStructureOfTorsion D.E K 3 hodd D.global.bad_multiplicative
    Nat.prime_three (by decide) TK ht hc hb
  have h3 : 3 * 3 ≤ Nat.card ↥(TateStructure.torsion 3 (curveKw D.E K v)) := by
    haveI := S.finite_torsion 3
    let g : (curveK D.E K).toAffine.Point →+ (curveKw D.E K v).toAffine.Point := pointMap (curveK D.E K) (emb K v)
    have hg : ∀ P ∈ TK, g P ∈ TateStructure.torsion 3 (curveKw D.E K v) := by
      intro P hP
      have hP' := ht hP
      rw [AddSubgroup.torsionBy.nsmul_iff] at hP' ⊢
      rw [← map_nsmul, hP', map_zero]
    refine hc.trans (Nat.card_le_card_of_injective (fun P => ⟨g P.1, hg P.1 P.2⟩) ?_)
    intro P Q hpq
    exact Subtype.ext (pointMap_injective (curveK D.E K) (emb K v) (congrArg Subtype.val hpq))
  obtain ⟨x, hx⟩ := S.exists_pow_eq_q 3 (by decide) h3
    (four_le_card_torsion_two D.E K D.twoTorsionRational v S)
  rw [TateStructure.t_q_eq_embedCompletion hv S (D.tateParam w hw) (D.tateParam_tateJ w hw)] at hx
  have hd := D.root_dvd_order17 hv hw (n := 2 * 3) (by decide) x hx
  rw [he, one_mul] at hd
  exact hd

end InitialThetaData
end Iut


/- The proof of tate_order adapts LANA Project, Iut/Tripod/TwoAdic.lean
   (2026, Apache-2.0) to arbitrary multiplicative places. -/
noncomputable section
namespace Iut.Realize
open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum WeierstrassCurve WithZero
open scoped WithZero
variable {F : Type} [Field F] [NumberField F]

theorem tate_order (E : WeierstrassCurve F) [E.IsElliptic] (w : FinitePlace F)
    (hm : HasMultiplicativeReductionAt E w) :
    w.maximalIdeal.valuation F E.j = exp ((qOrderAt E hm : ℕ) : ℤ) := by
  let t := tateParameterAt E hm
  have hq : Valued.v (t.q : localCompletion w) = exp (-((qOrderAt E hm : ℕ) : ℤ)) :=
    valued_tateParameter_q _ (isUniformizer_unifAt w)
  have hJ : t.tateJ = FinitePlace.embedding w.maximalIdeal E.j := tateParameterAt_tateJ E hm
  have h1 : ‖t.tateJ * (t.q : localCompletion w)‖ = 1 := by
    rw [norm_mul, t.norm_tateJ (twelve_ne_zero w),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr t.q.ne_zero)]
  rw [norm_eq_one_iff_valued, map_mul, hJ, hq, FinitePlace.embedding_apply,
    valuedAdicCompletion_eq_valuation', exp_neg] at h1
  rw [eq_inv_of_mul_eq_one_left h1, inv_inv]

/-- Congruence modulo one additional power fixes the valuation exactly. -/
theorem prescribe (S : Finset (FinitePlace F)) (a : ↥S → ℕ) :
    ∃ t : 𝓞 F, ∀ w : ↥S, w.val.maximalIdeal.intValuation t =
      exp (-(a w : ℤ)) := by
  classical
  let P (w : ↥S) := w.val.maximalIdeal
  let I (w : ↥S) := (P w).asIdeal ^ (a w+1)
  have cop : Pairwise (Function.onFun IsCoprime I) := by
    intro i j hij
    change IsCoprime ((P i).asIdeal ^ (a i+1)) ((P j).asIdeal ^ (a j+1))
    apply IsCoprime.pow
    haveI := (P i).isMaximal
    haveI := (P j).isMaximal
    apply Ideal.isCoprime_of_isMaximal
    intro h
    exact hij (Subtype.ext (FinitePlace.maximalIdeal_injective (HeightOneSpectrum.ext h)))
  choose π hπ using fun i : ↥S => (P i).intValuation_exists_uniformizer
  obtain ⟨t,ht⟩ := Ideal.exists_forall_sub_mem_ideal cop (fun i => (π i)^(a i))
  refine ⟨t, fun i => ?_⟩
  have eq : (P i).intValuation ((π i)^(a i)) = exp (-(a i : ℤ)) := by
    rw [map_pow, hπ i, ← exp_nsmul]
    simp
  have hl := ((P i).intValuation_le_pow_iff_mem _ (a i+1)).mpr (ht i)
  refine Eq.trans ((P i).intValuation.map_eq_of_sub_lt (lt_of_le_of_lt hl ?_)) eq
  rw [eq, exp_lt_exp]
  omega

def family (t : F) : WeierstrassCurve F := ⟨1,0,0,0,t⟩

omit [NumberField F] in
theorem unit_c4 (t : F) : (family t).c₄ = 1 := by
  norm_num [family, c₄, b₂, b₄]

omit [NumberField F] in
theorem disc (t : F) : (family t).Δ = -t * (1+432*t) := by
  simp [family, Δ, b₂, b₄, b₆, b₈]
  ring

theorem integral (t : 𝓞 F) (v : FinitePlace F) :
    IsIntegralModel (v.maximalIdeal.valuation F) (family (algebraMap (𝓞 F) F t)) := by
  refine ⟨by simp [family],by simp [family],by simp [family],by simp [family],?_⟩
  exact v.maximalIdeal.valuation_le_one (K := F) t

theorem stable (t : 𝓞 F) (v : FinitePlace F) :
    HasStableReductionAt (family (algebraMap (𝓞 F) F t)) v := by
  apply hasStableReductionAt_of_isStableModel _ v 1
  rw [one_smul]
  have hi := integral t v
  rcases (hi.Δ).eq_or_lt with he|hl
  · exact Or.inl ⟨hi,he⟩
  · exact Or.inr ⟨hi,hl,by rw [unit_c4,map_one]⟩

theorem order_disc (v : FinitePlace F) (t : F) (n : ℕ) (hn : 0 < n)
    (ht : v.maximalIdeal.valuation F t = exp (-(n:ℤ))) :
    v.maximalIdeal.valuation F (family t).Δ = exp (-(n:ℤ)) := by
  let W := v.maximalIdeal.valuation F
  have ht1 : W t < 1 := by
    change v.maximalIdeal.valuation F t < 1
    rw [ht, ← exp_zero, exp_lt_exp]
    omega
  have h432 : W (432:F) ≤ 1 := by
    simpa only [map_ofNat] using v.maximalIdeal.valuation_le_one (K := F) (432 : 𝓞 F)
  have hh : W (432*t) < W 1 := by
    rw [map_one,map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left zero_le h432) ht1
  rw [disc, map_mul, Valuation.map_neg, ht, W.map_add_eq_of_lt_left hh, map_one, mul_one]

theorem order_curve (v : FinitePlace F) (t : 𝓞 F) (n : ℕ) (hn : 0 < n)
    (ht : v.maximalIdeal.intValuation t = exp (-(n:ℤ)))
    [he : (family (algebraMap (𝓞 F) F t)).IsElliptic] :
    ∃ hm : HasMultiplicativeReductionAt (family (algebraMap (𝓞 F) F t)) v,
      qOrderAt _ hm = n := by
  have hd := order_disc v (algebraMap (𝓞 F) F t) n hn (by rw [valuation_of_algebraMap, ht])
  have hΔ : v.maximalIdeal.valuation F (family (algebraMap (𝓞 F) F t)).Δ < 1 := by
    rw [hd, ← exp_zero, exp_lt_exp]
    omega
  have hm : HasMultiplicativeReductionAt (family (algebraMap (𝓞 F) F t)) v := by
    refine ⟨1,?_⟩
    rw [one_smul]
    exact hasMultiplicativeReduction_baseChange_of_isMultModel _ _
      ⟨integral t v,hΔ,by rw [unit_c4, map_one]⟩
  refine ⟨hm,?_⟩
  have h := tate_order _ v hm
  rw [WeierstrassCurve.j, unit_c4, one_pow, mul_one,
    Units.val_inv_eq_inv_val, coe_Δ', map_inv₀, hd, exp_neg, inv_inv] at h
  exact_mod_cast (exp_injective h.symm)

/-- Over any number field, one semistable elliptic curve realizes arbitrary
positive Tate orders on a prescribed nonempty finite set of finite places.
Additional bad places are permitted. -/
theorem simultaneous (S : Finset (FinitePlace F)) (hne : S.Nonempty)
    (a : ↥S → ℕ) (ha : ∀ w, 0 < a w) :
    ∃ (E : WeierstrassCurve F) (_ : E.IsElliptic),
      (∀ v : FinitePlace F, HasStableReductionAt E v) ∧
      ∀ w : ↥S, ∃ h : HasMultiplicativeReductionAt E w.val, qOrderAt E h = a w := by
  classical
  obtain ⟨t,ht⟩ := prescribe S a
  obtain ⟨w,hw⟩ := hne
  have hd := order_disc w (algebraMap (𝓞 F) F t) _ (ha ⟨w,hw⟩)
    (by rw [valuation_of_algebraMap]; exact ht ⟨w,hw⟩)
  haveI hE : (family (algebraMap (𝓞 F) F t)).IsElliptic := by
    rw [isElliptic_iff,isUnit_iff_ne_zero]
    intro h
    rw [h,map_zero] at hd
    exact WithZero.exp_ne_zero hd.symm
  exact ⟨_, hE, stable t, fun v => order_curve v.val t (a v) (ha v) (ht v)⟩

end Iut.Realize
end
#print axioms Iut.Realize.simultaneous


noncomputable section
namespace Iut.Scope17
open NumberField Wall WallEquiv Joint Source17
open scoped Classical
variable (D : InitialThetaData.{0})
abbrev Selected := ↥D.qPilot.badFinset
def order (w : Selected D) := D.qOrder w.val (D.qPilot.mem_bad w.property)
def step (w : Selected D) := 2 * D.ℓ * ramIdx D.F w.val
def moved (w : Selected D) (k : ℕ) := order D w + step D w * k

theorem step_pos (w : Selected D) : 0 < step D w :=
  Nat.mul_pos (Nat.mul_pos (by decide) D.prime.ℓ_prime.pos) (ramIdx_pos' _)

theorem six (w : Selected D) : 6 ∣ order D w :=
  D.six_dvd_qOrder17 _ _

/-- Keeping the field, the curve and the place fixes the Tate order. -/
theorem rigid (w : Selected D) (k : ℕ)
    (h : HasMultiplicativeReductionAt D.E w.val)
    (he : qOrderAt D.E h = moved D w k) : k = 0 := by
  change order D w = order D w + step D w * k at he
  exact (Nat.mul_eq_zero.mp (show step D w * k = 0 by omega)).resolve_left
    (step_pos D w).ne'

/-- This is an iff for the divisibility test alone. -/
theorem shift_test (w : Selected D) (k : ℕ) :
    6 ∣ moved D w k ↔ 3 ∣ ramIdx D.F w.val * k := by
  have hl : ¬ 3 ∣ D.ℓ := by
    intro h
    have he := (Nat.prime_dvd_prime_iff_eq Nat.prime_three D.prime.ℓ_prime).mp h
    have := D.prime.five_le
    omega
  rw [moved, Nat.dvd_add_right (six D w), step, mul_assoc 2, mul_assoc 2,
    show 6 = 2*3 by rfl, Nat.mul_dvd_mul_iff_left (by decide : 0 < 2),mul_assoc]
  exact ⟨fun h => (Nat.prime_three.dvd_mul.mp h).resolve_left hl,fun h => dvd_mul_of_dvd_right h _⟩

theorem unit_step (w : Selected D) : 6 ∣ moved D w 1 ↔ 3 ∣ ramIdx D.F w.val := by
  rw [shift_test,mul_one]

theorem allowed_triples (w : Selected D) (k : ℕ) :
    6 ∣ moved D w (3*k) ∧ Nat.Coprime D.ℓ (moved D w (3*k)) := by
  constructor
  · rw [shift_test]
    exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _
  · have hd : D.ℓ ∣ step D w * (3*k) :=
      dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _
    unfold moved
    rw [Nat.coprime_add_iff_left hd]
    exact D.coprime_qOrder _ _

/-- The old and new order arrays can both be realized in the larger
class of semistable curves. No new InitialThetaData is constructed. -/
theorem alternative (k : Selected D → ℕ) :
    ∃ (E : WeierstrassCurve D.F) (_ : E.IsElliptic),
      (∀ v : FinitePlace D.F, HasStableReductionAt E v) ∧
      ∀ w : Selected D, ∃ h : HasMultiplicativeReductionAt E w.val,
        qOrderAt E h = moved D w (k w) := by
  apply Realize.simultaneous D.qPilot.badFinset D.badFinset_nonempty
  intro w
  exact Nat.add_pos_left (D.qOrder_pos _ _) _

theorem equal_shifts {u v : Selected D} {w : FinitePlace D.Fmod}
    (hu : FinitePlace.LiesOver u.val w) (hv : FinitePlace.LiesOver v.val w)
    {a b : ℕ} (h : moved D u a = moved D v b) : a = b := by
  haveI : IsGalois D.Fmod D.F := D.prime.galois_deg_prime.1
  have ho : order D u = order D v := D.qOrder_conjugate17 _ _ hu hv
  have hs : step D u = step D v := by unfold step; rw [ramIdx_eq_of_liesOver hu hv]
  rw [moved,moved,ho,hs] at h
  exact Nat.eq_of_mul_eq_mul_left (step_pos D v) (Nat.add_left_cancel h)
end Iut.Scope17
end
#print axioms Iut.InitialThetaData.six_dvd_qOrder17
#print axioms Iut.Scope17.rigid
#print axioms Iut.Scope17.shift_test
#print axioms Iut.Scope17.allowed_triples
#print axioms Iut.Scope17.alternative
#print axioms Iut.Scope17.equal_shifts
#print axioms Iut.Source17.conservation
#print axioms Iut.Source17.variant_of_caps


noncomputable section
namespace Iut.Scope17
open NumberField Wall WallEquiv Joint Source17
open scoped Classical
variable (D : InitialThetaData.{0})

def rest (n : ℕ) : ℝ :=
  ((∑ᶠ w, outside D n w) + ∑ v, arch D n v) / Module.finrank ℚ D.F

/-- Cost per unit k, in the unscaled logQ convention. -/
def cost (w : Selected D) : ℝ :=
  D.qPilot.weight w.val * step D w * Real.log (residueChar w.val)

theorem cost_pos (w : Selected D) : 0 < cost D w :=
  mul_pos (mul_pos (D.qPilot.weight_pos _ w.property) (by exact_mod_cast step_pos D w))
    (Real.log_pos (by exact_mod_cast (residueChar_prime w.val).one_lt))

variable (Y : InitialThetaData.{0})

/-- Comparison requires explicit matching of all selected places and weights.
The fields can differ. No pairing is asserted to exist for arbitrary inputs. -/
structure Match (k : Selected D → ℕ) (f : Selected D ≃ Selected Y) : Prop where
  level : Y.ℓ = D.ℓ
  weights : ∀ w, Y.qPilot.weight (f w).val = D.qPilot.weight w.val
  primes : ∀ w, residueChar (f w).val = residueChar w.val
  orders : ∀ w, order Y (f w) = moved D w (k w)

variable {D Y} {k : Selected D → ℕ} {f : Selected D ≃ Selected Y}

theorem Match.sieve (h : Match D Y k f) (w : Selected D) :
    3 ∣ ramIdx D.F w.val * k w := by
  rw [← shift_test, ← h.orders]
  exact six Y _

theorem logQ_sum (D : InitialThetaData.{0}) : D.qPilot.logQ =
    ∑ w : Selected D, D.qPilot.weight w.val * (order D w : ℝ) * Real.log (residueChar w.val) := by
  rw [QPilotData.logQ, Finset.attach_eq_univ]
  rfl

theorem Match.balance (h : Match D Y k f) (n m : ℕ) :
    rest Y m - rest D n = ∑ w, cost D w * (k w : ℝ) := by
  rw [rest, rest, conservation, conservation, logQ_sum Y,logQ_sum D,
    ← Equiv.sum_comp f, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [h.orders,h.weights,h.primes, moved,cost]
  push_cast
  ring

theorem Match.at_each (h : Match D Y k f) (n m : ℕ) (w : Selected D) :
    (k w : ℝ) ≤ (rest Y m - rest D n) / cost D w := by
  rw [le_div_iff₀ (cost_pos D w),h.balance,mul_comm]
  exact Finset.single_le_sum (fun x _ => mul_nonneg (cost_pos D x).le
    (Nat.cast_nonneg _)) (Finset.mem_univ w)

theorem Match.no_increase (h : Match D Y k f) {n m : ℕ} (hr : rest Y m ≤ rest D n) :
    ∀ w, k w = 0 := by
  intro w
  have hk : (k w : ℝ) ≤ 0 := le_trans (h.at_each n m w)
    (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hr) (cost_pos D w).le)
  exact Nat.eq_zero_of_le_zero (by exact_mod_cast hk)

theorem Match.transfer_iff (h : Match D Y k f) (n : ℕ) :
    Corollary312Variant (concreteVariantData Y) ↔
    (sFactor (nC Y) - 1) * ((rest D n + ∑ w, cost D w * (k w : ℝ)) / (2 * (D.ℓ : ℝ))) ≤
      logVol Y (hullOf Y (vcI Y)) + gap Y := by
  rw [← h.balance n 0, add_sub_cancel, rest, conservation, ← h.level,
    ← QPilotData.absLogQ, variant_iff_depth, meanDepth_eq]
  constructor <;> intro hh <;> linarith only [hh]

theorem outside_sufficient (D : InitialThetaData.{0}) (n : ℕ)
    (h : (sFactor (nC D) - 1) * (rest D n / (2 * (D.ℓ:ℝ))) ≤
      jointBudget D + residueMean D) :
    Corollary312Variant (concreteVariantData D) := by
  rw [rest,conservation] at h
  exact residue312 D h
end Iut.Scope17
end
#print axioms Iut.Scope17.Match.sieve
#print axioms Iut.Scope17.Match.balance
#print axioms Iut.Scope17.Match.at_each
#print axioms Iut.Scope17.Match.no_increase
#print axioms Iut.Scope17.Match.transfer_iff
#print axioms Iut.Scope17.outside_sufficient


noncomputable section
namespace Iut.Scope17
open NumberField Wall WallEquiv Joint Source17
open scoped Classical
variable (D Y : InitialThetaData.{0})

def below (w : Selected D) : Nat.Primes :=
  ⟨residueChar w.val, residueChar_prime w.val⟩

def coeff (p : Nat.Primes) : ℚ :=
  ∑ w : Selected D with below D w = p,
    (inertDeg D.F w.val : ℚ) / Module.finrank ℚ D.F * order D w

theorem expand (n : ℕ) (S : Finset Nat.Primes) (hS : ∀ w, below D w ∈ S) :
    rest D n = ∑ p ∈ S, coeff D p • Real.log (p.val : ℝ) := by
  rw [rest,conservation,logQ_sum]
  rw [← Finset.sum_fiberwise_of_maps_to (g := below D) (s := Finset.univ) (t := S)
      (fun i _ => hS i)]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [coeff, Finset.sum_smul]
  refine Finset.sum_congr rfl fun w hw => ?_
  rw [← (Finset.mem_filter.mp hw).2,Rat.smul_def]
  push_cast
  rfl

/-- Equality of exterior totals cannot hide cancellation across rational
primes, even when the signs of the changes are mixed. -/
theorem by_prime (n m : ℕ) :
    rest D n = rest Y m ↔ ∀ p, coeff D p = coeff Y p := by
  let S := (Finset.univ.image (below D)) ∪ (Finset.univ.image (below Y))
  have hd : ∀ w, below D w ∈ S := fun w => Finset.mem_union_left _
    (Finset.mem_image_of_mem _ (Finset.mem_univ w))
  have hy : ∀ w, below Y w ∈ S := fun w => Finset.mem_union_right _
    (Finset.mem_image_of_mem _ (Finset.mem_univ w))
  constructor
  · intro h p
    let T := insert p S
    rw [expand D n T (fun w => Finset.mem_insert_of_mem (hd w)),
      expand Y m T (fun w => Finset.mem_insert_of_mem (hy w))] at h
    have hs : ∑ q ∈ T, (coeff D q - coeff Y q) • Real.log (q.val : ℝ) = 0 := by
      simp_rw [sub_smul, Finset.sum_sub_distrib, h, sub_self]
    exact sub_eq_zero.mp ((linearIndependent_iff'.mp Real.linearIndependent_log_primes)
      T (fun q => coeff D q - coeff Y q) hs p (Finset.mem_insert_self _ _))
  · intro h
    rw [expand D n S hd, expand Y m S hy]
    exact Finset.sum_congr rfl (fun p _ => by rw [h p])

/-- A comparison theorem across two actual inputs. The two inputs need
not have the same field. A positive increase requires exterior room. -/
theorem transfer (m n : ℕ) (h : rest Y m ≤ rest D n)
    (hb : (sFactor (nC Y)-1) * (rest D n / (2 * (Y.ℓ:ℝ))) ≤
      jointBudget Y + residueMean Y) :
    Corollary312Variant (concreteVariantData Y) := by
  apply outside_sufficient Y m
  exact le_trans (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right h (by positivity)) (sub_nonneg.mpr Y.one_lt_wallS.le)) hb
end Iut.Scope17
end
#print axioms Iut.Scope17.by_prime
#print axioms Iut.Scope17.transfer

noncomputable section
namespace Iut.Scope17
open NumberField Wall WallEquiv Joint Source17 Origin
open scoped Classical
variable (D : InitialThetaData.{0})

def ceiling312 : ℝ :=
  (2 * (D.ℓ:ℝ)) * (logVol D (hullOf D (vcI D)) + gap D) / (sFactor (nC D) - 1)

theorem target (n : ℕ) :
    Corollary312Variant (concreteVariantData D) ↔ rest D n ≤ ceiling312 D := by
  have hl : (0:ℝ) < D.ℓ := by exact_mod_cast D.prime.ℓ_prime.pos
  have hs := sub_pos.mpr D.one_lt_wallS
  rw [rest, conservation, ceiling312, le_div_iff₀ hs]
  have eq : D.qPilot.logQ = D.qPilot.absLogQ * (2 * (D.ℓ:ℝ)) := by
    rw [QPilotData.absLogQ, div_mul_cancel₀ _ (by positivity)]
  rw [eq, mul_right_comm, mul_comm (2 * (D.ℓ:ℝ)), mul_le_mul_iff_left₀
    (show (0:ℝ) < 2 * D.ℓ by positivity),variant_iff_depth,meanDepth_eq]
  constructor <;> intro h <;> linarith only [h]

def exteriorPositive (n : ℕ) : ℝ :=
  ((∑ᶠ w, max (outside D n w) 0) + ∑ v, max (arch D n v) 0) / Module.finrank ℚ D.F

theorem rest_le_positive (n : ℕ) : rest D n ≤ exteriorPositive D n := by
  have hs : (Function.support (fun w => max (outside D n w) 0)).Finite := by
    refine (outside_finite D n).subset ?_
    intro w hw h
    exact hw (by dsimp only; rw [h, max_self])
  exact div_le_div_of_nonneg_right (add_le_add
    (finsum_le_finsum' (outside_finite D n) hs (fun w => le_max_left _ _))
    (Finset.sum_le_sum fun v _ => le_max_left _ _)) (Nat.cast_nonneg _)

/-- A sufficient test involving the unselected and infinite places
and the mass of the selected support, with no outside overshoot assumed small
unless the displayed inequality is independently established. -/
theorem exterior_test (n : ℕ)
    (h : exteriorPositive D n ≤ 12/5 * mass D + 3 * Real.log 2 + 6 * Real.log Real.pi) :
    Corollary312Variant (concreteVariantData D) := by
  have hb := (rest_le_positive D n).trans h
  rw [rest, conservation] at hb
  have hu : 2 * (nC D : ℝ) + 1 = D.ℓ := by
    have hp : D.ℓ.Prime := D.prime.ℓ_prime
    have h5 : 5 ≤ D.ℓ := D.prime.five_le
    obtain ⟨r,hr⟩ := hp.odd_of_ne_two (by omega)
    exact_mod_cast (show 2*nC D + 1 = D.ℓ by unfold nC; omega)
  have hq := Wall.absLogQ_pos D
  have hv : D.qPilot.logQ = D.qPilot.absLogQ * (2 * (D.ℓ:ℝ)) := by
    have hp : (0:ℝ) < D.ℓ := by exact_mod_cast D.prime.ℓ_prime.pos
    rw [QPilotData.absLogQ,div_mul_cancel₀ _ (by positivity)]
  have hq' : 0 ≤ D.qPilot.logQ := by rw [hv]; positivity
  have hi := mul_le_mul_of_nonneg_left hb
    (show 0 ≤ ((nC D:ℝ)+3)/12 by positivity)
  apply residue312 D
  refine le_trans ?_ (le_add_of_nonneg_right
    ((EE.guaranteed_pos D).le.trans (sandwich D).1))
  unfold jointBudget
  rw [sFactor_eq (nC_pos D),hu]
  rw [hv] at hi hq'
  linarith only [hi,hq',hq]

end Iut.Scope17
end
#print axioms Iut.Scope17.target
#print axioms Iut.Scope17.exterior_test
#print axioms Iut.InitialThetaData.qOrder_conjugate17
#print axioms Iut.InitialThetaData.ell_dvd_relative17
#print axioms Iut.Scope17.unit_step
#print axioms Iut.Scope17.rest_le_positive


namespace Iut.Scope17
/-- This criterion uses only the step and the original order. It also
applies outside InitialThetaData, for example to synthetic records. -/
theorem repair (a L e : ℕ) (hL : ¬ 3 ∣ L) :
    (∃ k : ℕ, 6 ∣ a + 2*L*e*k) ↔ 2 ∣ a ∧ (3 ∣ e → 3 ∣ a) := by
  constructor
  · rintro ⟨k,h⟩
    constructor
    · have hb : 2 ∣ 2*L*e*k := by rw [mul_assoc 2,mul_assoc 2]; exact dvd_mul_right _ _
      exact (Nat.dvd_add_left hb).mp (dvd_trans (by decide : 2 ∣ 6) h)
    · intro he
      have hb : 3 ∣ 2*L*e*k := dvd_mul_of_dvd_left (dvd_mul_of_dvd_right he _) _
      exact (Nat.dvd_add_left hb).mp (dvd_trans (by decide : 3 ∣ 6) h)
  · rintro ⟨ha,he⟩
    generalize hn : 2*L*e = n
    have h2 : 2 ∣ n := by rw [← hn,mul_assoc]; exact dvd_mul_right _ _
    have h3 : 3 ∣ n → 3 ∣ a := by
      intro h
      rw [← hn] at h
      exact he ((Nat.prime_three.dvd_mul.mp h).resolve_left
        (fun h' => hL ((Nat.prime_three.dvd_mul.mp h').resolve_left (by decide))))
    by_cases h : 6 ∣ a
    · exact ⟨0,by simpa using h⟩
    by_cases h1 : 6 ∣ a+n
    · exact ⟨1,by simpa using h1⟩
    have hv : 3 ∣ a ∨ 3 ∣ a + 1 ∨ 3 ∣ a + 2 := by
      have := Nat.mod_add_div a 3
      have := Nat.mod_lt a (by decide : 0 < 3)
      rcases (show a % 3 = 0 ∨ a % 3 = 1 ∨ a % 3 = 2 by omega) with h|h|h <;> omega
    have hw : 3 ∣ n ∨ 3 ∣ n + 1 ∨ 3 ∣ n + 2 := by
      have := Nat.mod_add_div n 3
      have := Nat.mod_lt n (by decide : 0 < 3)
      rcases (show n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 by omega) with h|h|h <;> omega
    exact ⟨2,by rcases hv with h|h|h <;> rcases hw with r|r|r <;> omega⟩

theorem parity_barrier (a L e : ℕ) (ha : ¬ 2 ∣ a) (k : ℕ) :
    ¬ 6 ∣ a + 2*L*e*k := by
  intro h
  have hb : 2 ∣ 2*L*e*k := by rw [mul_assoc 2,mul_assoc 2]; exact dvd_mul_right _ _
  exact ha ((Nat.dvd_add_left hb).mp (dvd_trans (by decide : 2 ∣ 6) h))
end Iut.Scope17
#print axioms Iut.Scope17.repair
#print axioms Iut.Scope17.parity_barrier



noncomputable section
namespace Iut.Grid18
open NumberField Arakelov Source17 Scope17 Wall WallEquiv Joint
open scoped Classical
variable (D : InitialThetaData.{0})

abbrev dimF : ℕ := Module.finrank ℚ D.F
theorem dim_pos : 0 < (dimF D : ℝ) := by
  exact_mod_cast (Module.finrank_pos : 0 < Module.finrank ℚ D.F)

def finitePart (n : ℕ) : ℝ := ∑ᶠ w, outside D n w
def infinitePart (n : ℕ) : ℝ := ∑ v, arch D n v

theorem total (n : ℕ) :
    finitePart D n + infinitePart D n = (dimF D : ℝ) * D.qPilot.logQ := by
  rw [mul_comm]
  exact (div_eq_iff (dim_pos D).ne').mp (conservation D n)

def normValue (n : ℕ) : ℝ := (Algebra.norm ℚ ((n : D.F) - D.E.j) : ℝ)

theorem normValue_ne (n : ℕ) : normValue D n ≠ 0 := by
  have h : (n:D.F) - D.E.j ≠ 0 :=
    sub_ne_zero.mpr (sub_ne_zero.mp (translated_ne_zero D n)).symm
  unfold normValue
  exact_mod_cast (Algebra.norm_ne_zero_iff (R := ℚ)).mpr h

theorem inf_norm (n : ℕ) : infinitePart D n = -Real.log |normValue D n| := by
  let x := (n:D.F) - D.E.j
  have hx : x ≠ 0 := sub_ne_zero.mpr (sub_ne_zero.mp (translated_ne_zero D n)).symm
  rw [infinitePart, normValue, ← ArithLineBundle.sum_infDeg_principal x hx]
  refine Finset.sum_congr rfl fun v _ => ?_
  change -(v.mult * Real.log (v (D.E.j - n))) = -(v.mult * Real.log (v x))
  have he : v x = v (D.E.j - n) := by
    rw [show x = -(D.E.j - n) by unfold x; abel]
    exact v.1.map_neg _
  rw [he]

theorem sample (n : ℕ) :
    Real.exp (finitePart D n) = Real.exp ((dimF D:ℝ)*D.qPilot.logQ) * |normValue D n| := by
  have ha := total D n
  rw [inf_norm] at ha
  rw [show finitePart D n = (dimF D:ℝ)*D.qPilot.logQ + Real.log |normValue D n| by linarith only [ha],
      Real.exp_add,Real.exp_log (abs_pos.mpr (normValue_ne D n))]

def divisor (T : Finset ℕ) (i : ℕ) : ℝ := ∏ j ∈ T.erase i, ((i:ℝ)-j)

theorem interpolation (T : Finset ℕ) (hT : T.card = dimF D + 1) :
    (1:ℝ) = ∑ i ∈ T, normValue D i / divisor T i := by
  let f := Algebra.lmul ℚ D.F D.E.j
  have hm := LinearMap.charpoly_monic f
  have hd : (T.card : WithBot ℕ) = f.charpoly.degree + 1 := by
    rw [Polynomial.degree_eq_natDegree hm.ne_zero, LinearMap.charpoly_natDegree, hT]
    norm_cast
  have hj : Set.InjOn (fun i : ℕ => (i:ℚ)) ↑T := Nat.cast_injective.injOn
  have h := Lagrange.leadingCoeff_eq_sum hj hd
  rw [hm.leadingCoeff] at h
  have hc := congrArg (fun x : ℚ => (x:ℝ)) h
  simp only [Rat.cast_one,Rat.cast_sum,Rat.cast_div,Rat.cast_prod,Rat.cast_sub,Rat.cast_natCast] at hc
  refine hc.trans (Finset.sum_congr rfl fun i _ => ?_)
  rw [LinearMap.eval_charpoly, normValue, Algebra.norm_apply, map_sub (Algebra.lmul ℚ D.F),
    map_natCast (Algebra.lmul ℚ D.F), map_natCast (algebraMap ℚ (Module.End ℚ D.F)),divisor]

def score (T : Finset ℕ) (U : ℕ → ℝ) : ℝ := ∑ i ∈ T, Real.exp (U i) / |divisor T i|

theorem score_upper (T : Finset ℕ) (hT : T.card = dimF D + 1)
    (U : ℕ → ℝ) (hU : ∀ i ∈ T, finitePart D i ≤ U i) :
    Real.exp ((dimF D:ℝ)*D.qPilot.logQ) ≤ score T U := by
  have h := Finset.abs_sum_le_sum_abs (fun i => normValue D i / divisor T i) T
  rw [← interpolation D T hT,abs_one] at h
  have h' := mul_le_mul_of_nonneg_left h (Real.exp_pos ((dimF D:ℝ)*D.qPilot.logQ)).le
  rw [mul_one, Finset.mul_sum] at h'
  apply h'.trans
  refine Finset.sum_le_sum fun i hi => ?_
  rw [abs_div, ← mul_div_assoc, ← sample]
  exact div_le_div_of_nonneg_right (Real.exp_le_exp.mpr (hU i hi)) (abs_nonneg _)

end Iut.Grid18
end


noncomputable section
namespace Iut.Grid18
open NumberField Source17 Scope17
open scoped Classical
variable (D : InitialThetaData.{0})

/-- F has no real embeddings. The argument uses the square root from
   initial theta data, as in LANA, ArcPacketHaar.isComplex_sectInf. -/
theorem no_real (v : InfinitePlace D.F) : ¬ v.IsReal := by
  intro hv
  obtain ⟨r,hr⟩ := D.global.sqrt_neg_one
  have h := congrArg (InfinitePlace.embedding_of_isReal hv) hr
  simp only [map_neg,map_one,map_mul] at h
  nlinarith [mul_self_nonneg (InfinitePlace.embedding_of_isReal hv r)]

open InfinitePlace in
theorem signed_norm (x : D.F) :
    (Algebra.norm ℚ x : ℝ) = ∏ v : InfinitePlace D.F, (v x)^2 := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_ratCast, Complex.ofReal_prod]
  have H := Algebra.norm_eq_prod_embeddings ℚ ℂ x
  rw [show (algebraMap ℚ ℂ) (Algebra.norm ℚ x) = ((Algebra.norm ℚ x : ℚ):ℂ) by simp] at H
  rw [H]
  rw [← Fintype.prod_equiv RingHom.equivRatAlgHom (fun f => f x)
      (fun φ => φ x) fun _ => by simp [RingHom.equivRatAlgHom_apply],
      ← Finset.prod_fiberwise Finset.univ InfinitePlace.mk (fun φ => φ x)]
  refine Finset.prod_congr rfl fun w _ => ?_
  have he : (Finset.univ.filter (fun φ => InfinitePlace.mk φ = w)) =
      {embedding w, ComplexEmbedding.conjugate (embedding w)} := by
    ext φ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
    conv_lhs => rw [← mk_embedding w, mk_eq_iff, ComplexEmbedding.conjugate, star_involutive.eq_iff]
  have hn : embedding w ≠ ComplexEmbedding.conjugate (embedding w) := by
    rw [Ne,eq_comm, ← ComplexEmbedding.isReal_iff, ← isReal_iff]
    exact no_real D w
  rw [he,Finset.prod_pair hn, ComplexEmbedding.conjugate_coe_eq, Complex.mul_conj,
      Complex.normSq_eq_norm_sq, InfinitePlace.norm_embedding_eq]

theorem positive (n : ℕ) : 0 < normValue D n := by
  refine lt_of_le_of_ne ?_ (normValue_ne D n).symm
  rw [normValue, signed_norm D]
  exact Finset.prod_nonneg fun v _ => sq_nonneg _

theorem exact_score (T : Finset ℕ) (hT : T.card = dimF D + 1) :
    Real.exp ((dimF D:ℝ)*D.qPilot.logQ) =
      ∑ i ∈ T, Real.exp (finitePart D i) / divisor T i := by
  conv_lhs => rw [← mul_one (Real.exp _), interpolation D T hT, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [sample, abs_of_pos (positive D i), mul_div_assoc]

/-- Nonnegative measurements suffice on the positive-weight nodes only. -/
def upperGrid (T : Finset ℕ) := T.filter fun i => 0 < divisor T i
def halfScore (T : Finset ℕ) (U : ℕ → ℝ) := ∑ i ∈ upperGrid T, Real.exp (U i) / divisor T i

theorem reduced (T : Finset ℕ) (hT : T.card = dimF D + 1)
    (U : ℕ → ℝ) (hU : ∀ i ∈ upperGrid T, finitePart D i ≤ U i) :
    Real.exp ((dimF D:ℝ)*D.qPilot.logQ) ≤ halfScore T U := by
  rw [exact_score D T hT, halfScore, upperGrid, Finset.sum_filter]
  refine Finset.sum_le_sum fun i hi => ?_
  split_ifs with h
  · exact div_le_div_of_nonneg_right
      (Real.exp_le_exp.mpr (hU i (Finset.mem_filter.mpr ⟨hi,h⟩))) h.le
  · exact div_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (not_lt.mp h)

theorem reduced_le_score (T : Finset ℕ) (U : ℕ → ℝ) : halfScore T U ≤ score T U := by
  rw [halfScore,upperGrid, Finset.sum_filter,score]
  refine Finset.sum_le_sum fun i hi => ?_
  split_ifs with h
  · rw [abs_of_pos h]
  · positivity

end Iut.Grid18
end

noncomputable section
namespace Iut.Grid18
open NumberField Arakelov Source17 Scope17
open scoped Classical
variable (D : InitialThetaData.{0})

def finitePos (n : ℕ) := ∑ᶠ w, max (outside D n w) 0
def infinitePos (n : ℕ) := ∑ v, max (arch D n v) 0

theorem finitePos_support (n : ℕ) :
    (Function.support (fun w => max (outside D n w) 0)).Finite := by
  refine (outside_finite D n).subset ?_
  intro w hw h
  exact hw (by dsimp only; rw [h,max_self])

theorem part_le (n : ℕ) : finitePart D n ≤ finitePos D n :=
  finsum_le_finsum' (outside_finite D n) (finitePos_support D n) fun _ => le_max_left _ _

structure Model where
  a : 𝓞 D.F
  b : 𝓞 D.F
  nz : algebraMap (𝓞 D.F) D.F b ≠ 0
  eq : algebraMap (𝓞 D.F) D.F a = D.E.j * algebraMap (𝓞 D.F) D.F b

theorem available : Nonempty (Model D) := by
  obtain ⟨a,b,hb,h⟩ := IsFractionRing.div_surjective (𝓞 D.F) D.E.j
  have hn := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors (K := D.F) hb
  exact ⟨⟨a,b,hn,(div_eq_iff hn).mp h⟩⟩

variable {D} (z : Model D)
def denom := algebraMap (𝓞 D.F) D.F z.b
def num (n : ℕ) := algebraMap (𝓞 D.F) D.F (z.a - n * z.b)
def logN (x : D.F) := Real.log |(Algebra.norm ℚ x : ℝ)|

theorem num_formula (n : ℕ) : num z n = (D.E.j - n) * denom z := by
  rw [num, map_sub, z.eq,map_mul, map_natCast, denom, sub_mul]

theorem num_ne (n : ℕ) : num z n ≠ 0 := by
  rw [num_formula]
  exact mul_ne_zero (translated_ne_zero D n) z.nz

theorem finite_cap (n : ℕ) : finitePos D n ≤ logN (D := D) (num z n) := by
  rw [logN,← ArithLineBundle.finsum_finDeg_principal _ (num_ne z n)]
  apply finsum_le_finsum' (finitePos_support D n) (ArithLineBundle.finite_support_finDeg _)
  intro w
  rw [ArithLineBundle.finDeg_principal]
  have lo : 0 ≤ -Real.log (w (num z n)) := by
    apply neg_nonneg.mpr
    apply Real.log_nonpos (FinitePlace.pos_iff.mpr (num_ne z n)).le
    rw [← FinitePlace.norm_embedding_eq]
    exact FinitePlace.norm_le_one D.F w.maximalIdeal _
  refine max_le ?_ lo
  rw [outside]
  split_ifs
  · exact lo
  have h : w (denom z) ≤ 1 := by
    rw [← FinitePlace.norm_embedding_eq]
    exact FinitePlace.norm_le_one D.F w.maximalIdeal _
  have hx : 0 < w (D.E.j - n) := FinitePlace.pos_iff.mpr (translated_ne_zero D n)
  have hy : 0 < w (denom z) := FinitePlace.pos_iff.mpr z.nz
  rw [num_formula, map_mul,Real.log_mul hx.ne' hy.ne']
  have hb := Real.log_nonpos hy.le h
  linarith only [hb]


def archHeight (n : ℕ) : ℝ :=
  ∑ v : InfinitePlace D.F, max (v.mult * Real.log (v (num z n))) (v.mult * Real.log (v (denom z)))

theorem arch_formula (n : ℕ) :
    infinitePos D n = archHeight z n - logN (D := D) (num z n) := by
  rw [infinitePos,archHeight,logN]
  have h := ArithLineBundle.sum_infDeg_principal _ (num_ne z n)
  rw [sub_eq_add_neg,← h, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun v _ => ?_
  change max (-(v.mult * Real.log (v (D.E.j - n)))) 0 =
    max _ _ + -(v.mult * Real.log (v (num z n)))
  have hx : 0 < v (D.E.j - n) := InfinitePlace.pos_iff.mpr (translated_ne_zero D n)
  have hy : 0 < v (denom z) := InfinitePlace.pos_iff.mpr z.nz
  rw [num_formula,map_mul,Real.log_mul hx.ne' hy.ne',mul_add, ← max_add_add_right,
    add_neg_cancel, max_comm 0]
  congr 1
  ring

theorem joint_cap (n : ℕ) :
    exteriorPositive D n ≤ archHeight z n / dimF D := by
  have hu := finite_cap z n
  have hv := arch_formula z n
  change (finitePos D n + infinitePos D n) / (dimF D:ℝ) ≤ _
  exact div_le_div_of_nonneg_right (by linarith only [hu,hv]) (dim_pos D).le

theorem signed_cap (n : ℕ) :
    finitePart D n + infinitePart D n ≤ logN (D := D) (denom z) := by
  have hs : infinitePart D n = -logN (D := D) (D.E.j - n) :=
    ArithLineBundle.sum_infDeg_principal _ (translated_ne_zero D n)
  have ht := (part_le D n).trans (finite_cap z n)
  have hj : (Algebra.norm ℚ (D.E.j - n) : ℝ) ≠ 0 := by
    exact_mod_cast (Algebra.norm_ne_zero_iff (R := ℚ)).mpr (translated_ne_zero D n)
  have hb : (Algebra.norm ℚ (denom z) : ℝ) ≠ 0 := by
    exact_mod_cast (Algebra.norm_ne_zero_iff (R := ℚ) (x := denom z)).mpr z.nz
  rw [num_formula, logN, map_mul, Rat.cast_mul, abs_mul,
    Real.log_mul (abs_ne_zero.mpr hj) (abs_ne_zero.mpr hb)] at ht
  rw [hs,logN,logN]
  linarith only [ht]

end Iut.Grid18
end


namespace Iut.Scout18

open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum WeierstrassCurve

variable {F : Type*} [Field F] [NumberField F]

/-- The sign convention is positive at a zero. The totalized value at zero is zero. -/
noncomputable def ordAt (w : FinitePlace F) (x : F) : ℤ :=
  -WithZero.log (w.maximalIdeal.valuation F x)

omit [NumberField F] in
lemma j_sub_1728 (E : WeierstrassCurve F) [E.IsElliptic] :
    E.j - 1728 = E.Δ⁻¹ * E.c₆ ^ 2 := by
  have hΔ : E.Δ ≠ 0 := by rw [← coe_Δ']; exact E.Δ'.ne_zero
  rw [j_eq_inv_Δ_mul, eq_comm, eq_sub_iff_add_eq]
  calc
    _ = E.Δ⁻¹ * (E.c₆ ^ 2 + 1728 * E.Δ) := by
      rw [mul_add, mul_left_comm E.Δ⁻¹ (1728 : F), inv_mul_cancel₀ hΔ, mul_one]
    _ = _ := by rw [E.c_relation, add_comm (E.c₆ ^ 2), sub_add_cancel]

lemma divisibilities_at_integral_j (E : WeierstrassCurve F) [E.IsElliptic]
    (w : FinitePlace F) (hst : HasStableReductionAt E w)
    (hint : w.maximalIdeal.valuation F E.j ≤ 1) :
    (3 : ℤ) ∣ ordAt w E.j ∧ (2 : ℤ) ∣ ordAt w (E.j - 1728) := by
  have hg : HasGoodReductionAt E w :=
    hst.resolve_right (fun hm => (not_lt.mpr hint) (one_lt_valuation_j_of_mult E w hm))
  obtain ⟨C, hC⟩ := hg
  haveI : ((C • E).baseChange (w.maximalIdeal.adicCompletion F)).HasGoodReduction
    (w.maximalIdeal.adicCompletionIntegers F) := hC
  have hΔ : ‖((C • E).baseChange (w.maximalIdeal.adicCompletion F)).Δ‖ = 1 :=
    (valuation_eq_one_iff w _).1 HasGoodReduction.goodReduction
  rw [baseChange_adicCompletion_eq, map_Δ, norm_emb_eq_one_iff] at hΔ
  rw [← variableChange_j E C]
  constructor
  · refine ⟨ordAt w (C • E).c₄, ?_⟩
    unfold ordAt
    rw [j_eq_inv_Δ_mul, map_mul, map_inv₀, hΔ, inv_one, one_mul, map_pow,
      WithZero.log_pow, nsmul_eq_mul, mul_neg]
    norm_num
  · refine ⟨ordAt w (C • E).c₆, ?_⟩
    unfold ordAt
    rw [j_sub_1728, map_mul, map_inv₀, hΔ, inv_one, one_mul, map_pow,
      WithZero.log_pow, nsmul_eq_mul, mul_neg]
    norm_num

theorem theta_divisibilities (D : InitialThetaData) (w : FinitePlace D.F)
    (hint : w.maximalIdeal.valuation D.F D.E.j ≤ 1) :
    (3 : ℤ) ∣ ordAt w D.E.j ∧ (2 : ℤ) ∣ ordAt w (D.E.j - 1728) :=
  divisibilities_at_integral_j D.E w (D.global.stable_reduction w) hint

variable {k : Type*} [Field k] [NumberField k] [Algebra k F]
  {w : FinitePlace F} {v : FinitePlace k}

lemma ordAt_ext (hwv : FinitePlace.LiesOver w v) (x : k) :
    ordAt w (algebraMap k F x) =
      (v.maximalIdeal.asIdeal.ramificationIdx' w.maximalIdeal.asIdeal : ℤ) * ordAt v x := by
  unfold ordAt
  rw [valuation_algebraMap_eq_pow hwv, WithZero.log_pow, nsmul_eq_mul, mul_neg]

/-- A failure of either divisibility downstairs forces ramification upstairs. -/
theorem forced_ramification (E : WeierstrassCurve F) [E.IsElliptic]
    (hwv : FinitePlace.LiesOver w v) (hst : HasStableReductionAt E w)
    (x : k) (hx : algebraMap k F x = E.j) (hint : v.maximalIdeal.valuation k x ≤ 1) :
    (¬ (3 : ℤ) ∣ ordAt v x → 3 ∣ v.maximalIdeal.asIdeal.ramificationIdx' w.maximalIdeal.asIdeal) ∧
    (¬ (2 : ℤ) ∣ ordAt v (x - 1728) →
      2 ∣ v.maximalIdeal.asIdeal.ramificationIdx' w.maximalIdeal.asIdeal) := by
  have hi := (valuation_algebraMap_le_one_iff hwv x).mpr hint
  rw [hx] at hi
  obtain ⟨h3, h2⟩ := divisibilities_at_integral_j E w hst hi
  rw [← hx, ordAt_ext hwv] at h3
  rw [← hx, ← map_ofNat (algebraMap k F) 1728, ← map_sub, ordAt_ext hwv] at h2
  constructor
  · intro h
    exact_mod_cast (Int.prime_three.dvd_mul.mp h3).resolve_right h
  · intro h
    exact_mod_cast (Int.prime_two.dvd_mul.mp h2).resolve_right h

end Iut.Scout18


noncomputable section
namespace Iut.Scout18
open NumberField Wall WallEquiv LocalTheory Origin BlindA BlindB

set_option maxHeartbeats 1400000

/-- A divisor of the absolute index supplies a point of the shell even at wild primes. -/
theorem radius_of_dvd {K : Type} [Field K] [NumberField K]
    {v : FinitePlace K} {p : Nat.Primes} (hv : residueChar v = p)
    {q : ℕ} (hq : 0 < q) (hqp : q + 2 ≤ (p : ℕ)) (hd : q ∣ ramIdx K v) :
    1 - 1 / (q : ℝ) ≤ LocalConstruct.logShellRadius v p := by
  obtain ⟨b, hb⟩ := hd
  have he : (0 : ℝ) < ramIdx K v := by exact_mod_cast ramIdx_pos' v
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have hk : (b : ℝ) / ramIdx K v = 1 / (q : ℝ) := by
    rw [div_eq_div_iff he.ne' hq'.ne', hb, Nat.cast_mul, one_mul, mul_comm]
  have hlt : (q : ℝ) < (p : ℝ) - 1 := by
    have : (q : ℝ) + 2 ≤ (p : ℝ) := by exact_mod_cast hqp
    linarith
  rw [← hk]
  refine radius_ge_cut hv (p.2.odd_of_ne_two (by omega)) b ?_
  rw [hk]
  exact one_div_lt_one_div_of_lt hq' hlt

variable (D : InitialThetaData.{0})

/-- Integral places where the order at either elliptic value has a nonzero residue. -/
theorem forced_radius {p : Nat.Primes} (hp : 5 ≤ (p : ℕ))
    (v : FinitePlace D.Fmod) (hv : residueChar v = p)
    (hj : v.maximalIdeal.valuation D.Fmod D.jmod ≤ 1) :
    (¬ (3 : ℤ) ∣ ordAt v D.jmod →
      (2 : ℝ)/3 ≤ LocalConstruct.logShellRadius (D.V.sectFin v) p) ∧
    (¬ (2 : ℤ) ∣ ordAt v (D.jmod - 1728) →
      (1 : ℝ)/2 ≤ LocalConstruct.logShellRadius (D.V.sectFin v) p) := by
  let z := D.V.sectFin v
  let w : FinitePlace D.F := placeUnder (k := D.F) z
  have hzv : FinitePlace.LiesOver z v := D.V.sectFin_liesOver v
  have hzw : FinitePlace.LiesOver z w := liesOver_placeUnder z
  have hwv : FinitePlace.LiesOver w v := by
    haveI : z.maximalIdeal.asIdeal.LiesOver v.maximalIdeal.asIdeal := hzv
    haveI : z.maximalIdeal.asIdeal.LiesOver w.maximalIdeal.asIdeal := hzw
    exact Ideal.LiesOver.tower_bot z.maximalIdeal.asIdeal _ _
  have hz : residueChar z = p := (residueChar_eq_of_liesOver hzv).trans hv
  have hd : relRamIdx w v ∣ ramIdx D.Kt z := by
    rw [ramIdx_eq_mul hzw, ramIdx_eq_mul hwv]
    exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  have h := forced_ramification D.E hwv (D.global.stable_reduction w) D.jmod rfl hj
  constructor
  · intro h3
    have hdiv : 3 ∣ ramIdx D.Kt z := dvd_trans (h.1 h3) hd
    refine le_trans ?_ (radius_of_dvd hz (by decide : 0 < 3) hp hdiv)
    norm_num
  · intro h2
    have hdiv : 2 ∣ ramIdx D.Kt z := dvd_trans (h.2 h2) hd
    refine le_trans ?_ (radius_of_dvd hz (by decide : 0 < 2) (by omega) hdiv)
    norm_num

/-- Every selected bad place above p ≥ 5 gains at least 1/5 over the uniform 2/5. -/
theorem radius_bad_large {p : Nat.Primes} (hp : 5 ≤ (p : ℕ)) (v : FinitePlace D.Kt)
    (hv : residueChar v = p) (hb : IsBadK D v) :
    (3 : ℝ)/5 ≤ LocalConstruct.logShellRadius v p := by
  have h5 : 5 ≤ D.ℓ := D.prime.five_le
  obtain ⟨b, he⟩ := bad_ramification D v hb
  have hb0 : 0 < b := Nat.pos_of_ne_zero (fun h => by
    have hpos := ramIdx_pos' v
    rw [he,h,mul_zero] at hpos
    omega)
  let k := (D.ℓ/4+1)*b
  have hr : (0 : ℝ) < ramIdx D.Kt v := by exact_mod_cast ramIdx_pos' v
  have lo : (1 : ℝ)/4 < (k : ℝ) / ramIdx D.Kt v := by
    rw [div_lt_div_iff₀ (by norm_num) hr, one_mul]
    have hn : ramIdx D.Kt v < k*4 := by
      rw [he, show k*4 = ((D.ℓ/4+1)*4)*b by unfold k; ring]
      exact Nat.mul_lt_mul_of_pos_right (by omega) hb0
    exact_mod_cast hn
  have hi : (k : ℝ) / ramIdx D.Kt v ≤ 2/5 := by
    rw [div_le_div_iff₀ hr (by norm_num)]
    have hn : k*5 ≤ 2*ramIdx D.Kt v := by
      rw [he, show k*5 = ((D.ℓ/4+1)*5)*b by unfold k; ring, ← mul_assoc]
      exact Nat.mul_le_mul_right b (by omega)
    exact_mod_cast hn
  have hpr : (5 : ℝ) ≤ p := by exact_mod_cast hp
  have hcut : 1 / ((p : ℝ) - 1) < (k : ℝ) / ramIdx D.Kt v :=
    lt_of_le_of_lt (one_div_le_one_div_of_le (by norm_num) (by linarith)) lo
  exact le_trans (by linarith only [hi] : (3 : ℝ)/5 ≤ 1 - (k : ℝ) / ramIdx D.Kt v)
    (radius_ge_cut hv (p.2.odd_of_ne_two (by omega)) k hcut)

end Iut.Scout18
end

noncomputable section
namespace Iut.Scout18
open NumberField Wall WallEquiv LocalTheory Origin BlindA BlindB Joint
open scoped Classical
variable (D : InitialThetaData.{0})
set_option maxHeartbeats 1300000

/-- New-radius contribution for a base place. The branches are disjoint. -/
def extra (p : Nat.Primes) (w : EE.loc D p) : ℝ :=
  if 5 ≤ (p : ℕ) then
    if IsBadK D (sectPlace D.placeSect w) then 1/5
    else
      let v := fiberPlace D.Fmod w
      if v.maximalIdeal.valuation D.Fmod D.jmod ≤ 1 then
        if ¬ (3:ℤ) ∣ ordAt v D.jmod then 2/3
        else if ¬ (2:ℤ) ∣ ordAt v (D.jmod - 1728) then 1/2 else 0
      else 0
  else 0

theorem extra_nonneg (p : Nat.Primes) (w : EE.loc D p) : 0 ≤ extra D p w := by
  unfold extra
  dsimp only
  split_ifs <;> norm_num

theorem local_total (p : Nat.Primes) (w : EE.loc D p) :
    (2/5) * (if IsBadK D (sectPlace D.placeSect w) then Real.log p else 0) +
      extra D p w * Real.log p ≤
      LocalConstruct.logShellRadius (sectPlace D.placeSect w) p * Real.log p := by
  have hv := residueChar_sectPlace D.placeSect w
  have hl : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast p.2.one_lt.le)
  by_cases hb : IsBadK D (sectPlace D.placeSect w)
  · rw [if_pos hb, ← add_mul]
    apply mul_le_mul_of_nonneg_right _ hl
    unfold extra
    by_cases hp : 5 ≤ (p:ℕ)
    · rw [if_pos hp, if_pos hb]
      exact le_trans (by norm_num : (2:ℝ)/5 + 1/5 ≤ 3/5) (radius_bad_large D hp _ hv hb)
    · rw [if_neg hp, add_zero]
      exact radius_bad D _ hv hb
  rw [if_neg hb,mul_zero,zero_add]
  apply mul_le_mul_of_nonneg_right _ hl
  have hr : 0 ≤ LocalConstruct.logShellRadius (sectPlace D.placeSect w) p :=
    Origin.radius_nonneg hv
  unfold extra
  by_cases hp : 5 ≤ (p:ℕ)
  · rw [if_pos hp,if_neg hb]
    dsimp only
    split_ifs with hi h3 h2
    · exact hr
    · exact (forced_radius D hp _ (residueChar_fiberPlace D.Fmod w) hi).2 h2
    · exact (forced_radius D hp _ (residueChar_fiberPlace D.Fmod w) hi).1 h3
    · exact hr
  · rw [if_neg hp]
    exact hr

def bonusAt : RationalPlace → ℝ
  | .infinite => 0
  | .finite p => ∑ w : EE.loc D p, weight D.Fmod (.finite p) w * (extra D p w * Real.log p)

def twoAt (t : RationalPlace) : ℝ := if t = dyadic then (1/2)*Real.log 2 else 0

theorem bonusAt_nonneg (t : RationalPlace) : 0 ≤ bonusAt D t := by
  rcases t with p | _
  · refine Finset.sum_nonneg fun w _ => mul_nonneg (weight_pos _ _ _).le ?_
    exact mul_nonneg (extra_nonneg D p w) (Real.log_nonneg (by exact_mod_cast p.2.one_lt.le))
  · exact le_rfl

theorem row_total (t : RationalPlace) :
    (2/5) * massAt D t + twoAt t + bonusAt D t ≤ finiteRow D t := by
  by_cases ht : t = dyadic
  · subst t
    have hz : bonusAt D dyadic = 0 := by
      simp [bonusAt,extra,twoPrime]
    rw [dyadic_zero,hz, twoAt,if_pos rfl,mul_zero,zero_add,add_zero]
    let i : Fin (nC D) := ⟨0,nC_pos D⟩
    have h := packet_two D i
    rw [packet_factor] at h
    change _ ≤ primeMean D twoPrime
    norm_num [i] at h
    linarith only [h]
  rw [twoAt,if_neg ht,add_zero]
  rcases t with p | _
  · rw [massAt,bonusAt,finiteRow,primeMean,Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro w _
    rw [mul_left_comm (2/5),← mul_add]
    exact mul_le_mul_of_nonneg_left (local_total D p w) (weight_pos _ _ _).le
  · simp [massAt,bonusAt,finiteRow]


theorem two_nonneg (t : RationalPlace) : 0 ≤ twoAt t := by
  rw [twoAt]
  split_ifs
  · exact mul_nonneg (by norm_num) (Real.log_nonneg (by norm_num))
  · exact le_rfl

theorem bonus_support : (Function.support (bonusAt D)).Finite := by
  refine (finiteRow_support D).subset ?_
  intro t ht hz
  have hb : 0 < bonusAt D t := (bonusAt_nonneg D t).lt_of_ne ht.symm
  have ha := row_total D t
  rw [hz] at ha
  linarith only [massAt_nonneg D t, two_nonneg t, ha,hb]

def bonus : ℝ := ∑ᶠ t, bonusAt D t

theorem finite_improved :
    (2/5)*mass D + (1/2)*Real.log 2 + bonus D ≤ finiteMass D := by
  have hd : Function.HasFiniteSupport twoAt := by
    refine (Set.finite_singleton dyadic).subset ?_
    intro t ht
    by_contra h
    exact ht (if_neg h)
  have hs : ∑ᶠ t, twoAt t = (1/2)*Real.log 2 := by
    rw [finsum_eq_single twoAt dyadic (fun t ht => if_neg ht)]
    exact if_pos rfl
  have hm : Function.HasFiniteSupport (fun t => (2:ℝ)/5 * massAt D t) :=
    (mass_support D).subset (Function.support_mul_subset_right (fun _ => (2:ℝ)/5) (massAt D))
  have ha : Function.HasFiniteSupport (fun t => (2:ℝ)/5 * massAt D t + twoAt t) := hm.add hd
  have hb : Function.HasFiniteSupport (bonusAt D) := bonus_support D
  rw [mass,bonus,finiteMass, ← hs,mul_finsum, ← finsum_add_distrib hm hd, ← finsum_add_distrib ha hb]
  exact finsum_le_finsum' (ha.add hb) (finiteRow_support D) (row_total D)

def improved : ℝ := jointBudget D + meanLabels D * bonus D

theorem improved_ge : jointBudget D ≤ improved D := by
  apply le_add_of_nonneg_right
  exact mul_nonneg (by unfold meanLabels; positivity) (finsum_nonneg (bonusAt_nonneg D))

theorem improved_le : improved D ≤ logVol D (hullOf D (vcI D)) := by
  refine le_trans ?_ (volume_bounds D).1
  have h := mul_le_mul_of_nonneg_left (add_le_add_left (finite_improved D) (Real.log Real.pi))
    (show 0 ≤ meanLabels D by unfold meanLabels; positivity)
  unfold improved jointBudget
  unfold meanLabels at h ⊢
  linarith only [h]
end Iut.Scout18
end

noncomputable section
namespace Iut.Grid18
open NumberField Arakelov Source17 Scope17 Wall WallEquiv Joint Scout18 BlindB
open scoped Classical
variable (D : InitialThetaData.{0})

/-- A sufficient threshold independent of logQ, V and gap. -/
def threshold : ℝ :=
  (2*(D.ℓ:ℝ)) * (improved D + EE.guaranteed D) / (sFactor (nC D) - 1)

theorem threshold_le : threshold D ≤ ceiling312 D := by
  apply div_le_div_of_nonneg_right _ (sub_nonneg.mpr D.one_lt_wallS.le)
  exact mul_le_mul_of_nonneg_left (add_le_add (improved_le D)
    ((sandwich D).1.trans (sandwich D).2)) (by positivity)

theorem close (h : (dimF D:ℝ) * D.qPilot.logQ ≤ dimF D * threshold D) :
    Corollary312Variant (concreteVariantData D) := by
  apply (target D 0).mpr
  rw [rest,conservation]
  exact ((mul_le_mul_iff_right₀ (dim_pos D)).mp h).trans (threshold_le D)

/-- Measurement certificate. The negative coefficients need no observations. -/
theorem grid312 (T : Finset ℕ) (hT : T.card = dimF D + 1) (U : ℕ → ℝ)
    (hU : ∀ i ∈ upperGrid T, finitePart D i ≤ U i)
    (cap : halfScore T U ≤ Real.exp ((dimF D:ℝ)*threshold D)) :
    Corollary312Variant (concreteVariantData D) :=
  close D (Real.exp_le_exp.mp ((reduced D T hT U hU).trans cap))

theorem arch_bound (T : Finset ℕ) (hT : T.card = dimF D + 1) (U : ℕ → ℝ)
    (hU : ∀ i ∈ upperGrid T, finitePart D i ≤ U i) (n : ℕ) :
    infinitePart D n ≤ Real.log (halfScore T U) - finitePart D n := by
  have h := reduced D T hT U hU
  have hx := (Real.le_log_iff_exp_le (lt_of_lt_of_le (Real.exp_pos _) h)).mpr h
  linarith only [hx,total D n]

/-- This bound uses the positive finite observations only. -/
theorem positive_grid (T : Finset ℕ) (hT : T.card = dimF D + 1) (n : ℕ) :
    rest D n ≤ Real.log (halfScore T (finitePos D)) / dimF D := by
  have h := reduced D T hT (finitePos D) (fun i _ => part_le D i)
  rw [rest,conservation,le_div_iff₀ (dim_pos D), mul_comm]
  exact (Real.le_log_iff_exp_le (lt_of_lt_of_le (Real.exp_pos _) h)).mpr h

theorem integer_grid (z : Model D) (T : Finset ℕ) (hT : T.card = dimF D + 1)
    (cap : halfScore T (fun i => logN (D := D) (num z i)) ≤ Real.exp ((dimF D:ℝ)*threshold D)) :
    Corollary312Variant (concreteVariantData D) :=
  grid312 D T hT _ (fun i _ => (part_le D i).trans (finite_cap z i)) cap

theorem denominator312 (z : Model D)
    (cap : logN (D := D) (denom z) ≤ (dimF D:ℝ)*threshold D) :
    Corollary312Variant (concreteVariantData D) := by
  apply close
  rw [← total D 0]
  exact (signed_cap z 0).trans cap

theorem coordinate312 (z : Model D) (n : ℕ)
    (cap : archHeight z n ≤ (dimF D:ℝ)*threshold D) :
    Corollary312Variant (concreteVariantData D) := by
  apply close
  have h := (rest_le_positive D n).trans (joint_cap z n)
  rw [rest,conservation,le_div_iff₀ (dim_pos D),mul_comm] at h
  exact h.trans cap

/-- Exact decomposition of the remaining deficit. -/
theorem exact_test (T : Finset ℕ) (hT : T.card = dimF D + 1) :
    Corollary312Variant (concreteVariantData D) ↔
      ∑ i ∈ T, Real.exp (finitePart D i) / divisor T i ≤ Real.exp ((dimF D:ℝ)*ceiling312 D) := by
  rw [← exact_score D T hT,Real.exp_le_exp, mul_le_mul_iff_right₀ (dim_pos D),
    target D 0, rest,conservation]

end Iut.Grid18
end

noncomputable section
namespace Iut.Grid18
variable (D : InitialThetaData.{0})

/-- Formal specialization at degree 2. No existence at that degree is asserted. -/
theorem three_nodes (h : dimF D = 2) :
    Real.exp (2 * D.qPilot.logQ) =
      Real.exp (finitePart D 0) / 2 - Real.exp (finitePart D 1) + Real.exp (finitePart D 2) / 2 := by
  have he := exact_score D {0,1,2} (by rw [h]; decide)
  have h1 : ({0,1,2}:Finset ℕ).erase 1 = {0,2} := by decide
  have h2 : ({0,1,2}:Finset ℕ).erase 2 = {0,1} := by decide
  norm_num [divisor,h,h1,h2] at he
  linarith only [he]
end Iut.Grid18
end


noncomputable section
namespace Iut.Limit18
open NumberField Arakelov
open scoped Classical
variable {F : Type} [Field F] [NumberField F] (w : FinitePlace F)

/-- Signed exterior sum for the singleton support {w}. -/
def outsideOne (x : F) : ℝ :=
    (∑ᶠ v : FinitePlace F, if v = w then 0 else -Real.log (v x)) +
    ∑ v : InfinitePlace F, -(v.mult * Real.log (v x))

theorem product (x : F) (hx : x ≠ 0) : outsideOne w x = Real.log (w x) := by
  let B := ArithLineBundle.principal x hx
  let f := fun v : FinitePlace F => if v = w then B.finDeg v else 0
  have hs : Function.HasFiniteSupport f := by
    refine (Set.finite_singleton w).subset ?_
    intro v hv
    by_contra h
    exact hv (if_neg h)
  have he : ∑ᶠ v, f v = B.finDeg w := by
    rw [finsum_eq_single f w (fun v h => if_neg h)]
    exact if_pos rfl
  have hp : (fun v : FinitePlace F => if v = w then (0:ℝ) else -Real.log (v x)) =
      (fun v => B.finDeg v - f v) := by
    funext v
    simp only [f,B,ArithLineBundle.finDeg_principal]
    split_ifs <;> simp
  have h : (∑ᶠ v, B.finDeg v) + ∑ v : InfinitePlace F, -(v.mult * Real.log (v x)) = 0 :=
    ArithLineBundle.deg_principal x hx
  rw [outsideOne, hp, finsum_sub_distrib B.finite_support_finDeg hs, he,
      show B.finDeg w = _ from ArithLineBundle.finDeg_principal x hx w]
  linarith only [h]

def unitCost : ℝ :=
  ((localDeg F w : ℝ) * Real.log (residueChar w)) / ramIdx F w

theorem cost_pos : 0 < unitCost w := by
  have he : (0 : ℝ) < ramIdx F w := by exact_mod_cast ramIdx_pos' w
  have hl : 0 < Real.log (residueChar w) := Real.log_pos (by exact_mod_cast (residueChar_prime w).one_lt)
  have hd : (0 : ℝ) < localDeg F w := by exact_mod_cast LocalConstruct.localDeg_pos w
  unfold unitCost
  positivity

theorem common (E : WeierstrassCurve F) [E.IsElliptic] (hm : HasMultiplicativeReductionAt E w)
    (n : ℕ) : outsideOne w (E.j - n) = (qOrderAt E hm : ℝ) * unitCost w := by
  let t := tateParameterAt E hm
  have ht : t.tateJ = FinitePlace.embedding w.maximalIdeal E.j := tateParameterAt_tateJ E hm
  have h := t.norm_tateJ (twelve_ne_zero w)
  rw [ht,FinitePlace.norm_embedding_eq] at h
  have hn : w (n:F) < w E.j := by
    rw [h,← FinitePlace.norm_embedding_eq,map_natCast]
    exact (IsUltrametricDist.norm_natCast_le_one (localCompletion w) n).trans_lt
      ((one_lt_inv₀ t.norm_q_pos).mpr t.norm_lt_one)
  have hne := sub_ne_zero.mpr (fun he => hn.ne (congrArg (fun y : F => w y) he.symm))
  have heq : w (E.j - n) = w E.j := by
    rw [← FinitePlace.norm_embedding_eq,map_sub,sub_eq_add_neg, ← FinitePlace.norm_embedding_eq]
    have hneg : ‖-FinitePlace.embedding w.maximalIdeal (n:F)‖ <
        ‖FinitePlace.embedding w.maximalIdeal E.j‖ := by
      rw [norm_neg, FinitePlace.norm_embedding_eq,FinitePlace.norm_embedding_eq]
      exact hn
    rw [IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hneg.ne', max_eq_left hneg.le]
  have hov := ordp_tateParameter t (isUniformizer_unifAt w)
  rw [orderNat_eq_qOrderAt E hm ht,ordp] at hov
  have hl : 0 < Real.log (residueChar w) := Real.log_pos (by exact_mod_cast (residueChar_prime w).one_lt)
  have hd : (0 : ℝ) < localDeg F w := by exact_mod_cast LocalConstruct.localDeg_pos w
  rw [product w _ hne, heq,h,Real.log_inv,unitCost, (div_eq_iff (mul_pos hd hl).ne').mp hov]
  ring

/-- Every translate has arbitrarily large exterior total even with the
same field, same place, semistability everywhere and the complete
level-five residue pattern. No claim about full initial theta data. -/
theorem unbounded (B : ℝ) :
    ∃ (E : WeierstrassCurve F) (_ : E.IsElliptic) (hm : HasMultiplicativeReductionAt E w),
      (∀ v : FinitePlace F, HasStableReductionAt E v) ∧
      6 ∣ qOrderAt E hm ∧ Nat.Coprime 5 (qOrderAt E hm) ∧
      (∃ k : ℕ, qOrderAt E hm = 6 + 30 * ramIdx F w * k) ∧
      ∀ n : ℕ, B < outsideOne w (E.j - n) := by
  obtain ⟨k,hk⟩ := exists_nat_gt (B / unitCost w)
  let a := 6 + 30 * ramIdx F w * k
  obtain ⟨E,hE,hs,h⟩ := Realize.simultaneous {w} (Finset.singleton_nonempty w)
    (fun _ => a) (fun _ => by unfold a; omega)
  obtain ⟨hm,he⟩ := h ⟨w,by simp⟩
  change qOrderAt E hm = a at he
  refine ⟨E,hE,hm,hs,?_,?_,⟨k,he⟩,?_⟩
  · rw [he,show a = 6*(1+5*ramIdx F w*k) by unfold a; ring]
    exact dvd_mul_right _ _
  · rw [he,show a = 6+5*(6*ramIdx F w*k) by unfold a; ring,
      Nat.coprime_add_iff_left (dvd_mul_right _ _)]
    decide
  · intro n
    rw [common w E hm,he]
    have ha : k ≤ a := by
      have H := Nat.mul_le_mul_right k (show 1 ≤ 30*ramIdx F w by have := ramIdx_pos' w; omega)
      unfold a
      omega
    exact ((div_lt_iff₀ (cost_pos w)).mp hk).trans_le
      (mul_le_mul_of_nonneg_right (by exact_mod_cast ha) (cost_pos w).le)
end Iut.Limit18
end


/-!
Two product formulae and a truncated count.
All sums use normalized weights.  The two zero divisibility statements,
support identification, and specialization to D are separate inputs.
-/
namespace Test18.Measure

open Finset

/-- A weighted count with multiplicities dominates the truncated count
times the minimum positive multiplicity. -/
theorem truncation {ι : Type*} (T : Finset ι) (a wt : ι → ℝ) (k : ℝ)
    (hw : ∀ i ∈ T, 0 ≤ wt i) (ha : ∀ i ∈ T, k ≤ a i) :
    k * (∑ i ∈ T, wt i) ≤ ∑ i ∈ T, a i * wt i := by
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_right (ha i hi) (hw i hi)

/-- Only the external poles with order below six can have a negative contribution. -/
theorem external {ι : Type*} (T : Finset ι) (a wt : ι → ℝ)
    (hw : ∀ i ∈ T, 0 ≤ wt i) :
    6 * (∑ i ∈ T, wt i) - (∑ i ∈ T, a i * wt i) ≤
      ∑ i ∈ T, max 0 (6 - a i) * wt i := by
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_le_sum
  intro i hi
  rw [← sub_mul]
  exact mul_le_mul_of_nonneg_right (le_max_right _ _) (hw i hi)

/-- M is the archimedean mean of log max(1728, |J|, |J-1728|).
u and v are the respective means of the two logarithms. -/
theorem arch {ι : Type*} (T : Finset ι) (a b wt : ι → ℝ)
    (hw : ∀ i ∈ T, 0 ≤ wt i) (hs : (∑ i ∈ T, wt i) = 1) :
    Real.log 1728 ≤
      6 * (∑ i ∈ T, wt i * max (Real.log 1728) (max (a i) (b i))) -
        2 * (∑ i ∈ T, wt i * a i) - 3 * (∑ i ∈ T, wt i * b i) := by
  have hc : (∑ i ∈ T, wt i * Real.log 1728) = Real.log 1728 := by
    rw [← Finset.sum_mul, hs, one_mul]
  calc
    Real.log 1728 = ∑ i ∈ T, wt i * Real.log 1728 := hc.symm
    _ ≤ _ := by
      simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
      apply Finset.sum_le_sum
      intro i hi
      let m := max (Real.log 1728) (max (a i) (b i))
      have h₀ : Real.log 1728 ≤ m := le_max_left _ _
      have h₁ : a i ≤ m := (le_max_left _ _).trans (le_max_right _ _)
      have h₂ : b i ≤ m := (le_max_right _ _).trans (le_max_right _ _)
      linarith only [mul_le_mul_of_nonneg_left h₀ (hw i hi),
        mul_le_mul_of_nonneg_left h₁ (hw i hi), mul_le_mul_of_nonneg_left h₂ (hw i hi)]

/-- X,Y count pole orders on and off S.  Z,W count zero orders of J and J−1728.
R, R', R₀, R₁ truncate these four counts at multiplicity one. -/
theorem identity (X Y Z W R R' R₀ R₁ M u v : ℝ)
    (pf₀ : Z = X + Y + u) (pf₁ : W = X + Y + v) :
    6 * ((X + Y + M) - (R + R' + R₀ + R₁)) =
      (X - 6 * R) + (Y - 6 * R') + 2 * (Z - 3 * R₀) +
        3 * (W - 2 * R₁) + (6 * M - 2 * u - 3 * v) := by
  rw [pf₀, pf₁]
  ring

/-- No volume estimate is assumed. C is the external correction of 'external'. -/
theorem upper (X Y Z W R R' R₀ R₁ M u v C : ℝ)
    (pf₀ : Z = X + Y + u) (pf₁ : W = X + Y + v)
    (h₀ : 3 * R₀ ≤ Z) (h₁ : 2 * R₁ ≤ W) (he : 6 * R' - Y ≤ C)
    (ha : Real.log 1728 ≤ 6 * M - 2 * u - 3 * v) :
    X ≤ 6 * ((X + Y + M) - (R + R' + R₀ + R₁)) +
      6 * R + C - Real.log 1728 := by
  rw [identity X Y Z W R R' R₀ R₁ M u v pf₀ pf₁]
  linarith

end Test18.Measure
#print axioms Iut.Grid18.dim_pos
#print axioms Iut.Grid18.total
#print axioms Iut.Grid18.normValue_ne
#print axioms Iut.Grid18.inf_norm
#print axioms Iut.Grid18.sample
#print axioms Iut.Grid18.interpolation
#print axioms Iut.Grid18.score_upper
#print axioms Iut.Grid18.no_real
#print axioms Iut.Grid18.signed_norm
#print axioms Iut.Grid18.positive
#print axioms Iut.Grid18.exact_score
#print axioms Iut.Grid18.reduced
#print axioms Iut.Grid18.reduced_le_score
#print axioms Iut.Grid18.finitePos_support
#print axioms Iut.Grid18.part_le
#print axioms Iut.Grid18.available
#print axioms Iut.Grid18.num_formula
#print axioms Iut.Grid18.num_ne
#print axioms Iut.Grid18.finite_cap
#print axioms Iut.Grid18.arch_formula
#print axioms Iut.Grid18.joint_cap
#print axioms Iut.Grid18.signed_cap
#print axioms Iut.Scout18.j_sub_1728
#print axioms Iut.Scout18.divisibilities_at_integral_j
#print axioms Iut.Scout18.theta_divisibilities
#print axioms Iut.Scout18.ordAt_ext
#print axioms Iut.Scout18.forced_ramification
#print axioms Iut.Scout18.radius_of_dvd
#print axioms Iut.Scout18.forced_radius
#print axioms Iut.Scout18.radius_bad_large
#print axioms Iut.Scout18.extra_nonneg
#print axioms Iut.Scout18.local_total
#print axioms Iut.Scout18.bonusAt_nonneg
#print axioms Iut.Scout18.row_total
#print axioms Iut.Scout18.two_nonneg
#print axioms Iut.Scout18.bonus_support
#print axioms Iut.Scout18.finite_improved
#print axioms Iut.Scout18.improved_ge
#print axioms Iut.Scout18.improved_le
#print axioms Iut.Grid18.threshold_le
#print axioms Iut.Grid18.close
#print axioms Iut.Grid18.grid312
#print axioms Iut.Grid18.arch_bound
#print axioms Iut.Grid18.positive_grid
#print axioms Iut.Grid18.integer_grid
#print axioms Iut.Grid18.denominator312
#print axioms Iut.Grid18.coordinate312
#print axioms Iut.Grid18.exact_test
#print axioms Iut.Grid18.three_nodes
#print axioms Iut.Limit18.product
#print axioms Iut.Limit18.cost_pos
#print axioms Iut.Limit18.common
#print axioms Iut.Limit18.unbounded
#print axioms Test18.Measure.truncation
#print axioms Test18.Measure.external
#print axioms Test18.Measure.arch
#print axioms Test18.Measure.identity
#print axioms Test18.Measure.upper

/- PoleLedger module Pole -/
noncomputable section
namespace Iut.Pole19
open NumberField Grid18 Source17 Scope17
open scoped Classical
variable (D : InitialThetaData.{0})

def pole (w : FinitePlace D.F) : ℝ :=
  if w ∈ badPlacesOver D.F D.E D.VBad then 0 else max (Real.log (w D.E.j)) 0

theorem integral_shift {F : Type} [Field F] [NumberField F]
    (w : FinitePlace F) (x : F) (n : ℕ) :
    max (Real.log (w (x - n))) 0 = max (Real.log (w x)) 0 := by
  have hn : ‖-(n : localCompletion w)‖ ≤ 1 := by
    rw [norm_neg]
    exact IsUltrametricDist.norm_natCast_le_one _ n
  rw [← FinitePlace.norm_embedding_eq, ← FinitePlace.norm_embedding_eq,
      map_sub, map_natCast, sub_eq_add_neg]
  by_cases hx : ‖FinitePlace.embedding w.maximalIdeal x‖ ≤ 1
  · have ha := (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hx hn)
    rw [max_eq_right (Real.log_nonpos (norm_nonneg _) ha),
      max_eq_right (Real.log_nonpos (norm_nonneg _) hx)]
  · have hlt := hn.trans_lt (lt_of_not_ge hx)
    rw [IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hlt.ne',max_eq_left hlt.le]

theorem invariant (n : ℕ) (w : FinitePlace D.F) :
    max (-outside D n w) 0 = pole D w := by
  unfold outside pole
  split_ifs
  · simp
  · rw [neg_neg, integral_shift]

theorem pole_nonneg (w : FinitePlace D.F) : 0 ≤ pole D w := by
  rw [← invariant D 0 w]
  exact le_max_right _ _

theorem pole_iff (w : FinitePlace D.F) :
    0 < pole D w ↔ w ∉ badPlacesOver D.F D.E D.VBad ∧ 1 < w D.E.j := by
  have hx : D.E.j ≠ 0 := by simpa using translated_ne_zero D 0
  have ha : 0 < w D.E.j := FinitePlace.pos_iff.mpr hx
  unfold pole
  split_ifs with h
  · simp [h]
  · simp [h,Real.log_pos_iff ha.le]

theorem support : (Function.support (pole D)).Finite := by
  refine (outside_finite D 0).subset ?_
  intro w hw he
  exact hw (by rw [← invariant D 0 w, he]; simp)

def loss := ∑ᶠ w, pole D w
def poles := (support D).toFinset
def kept (M : Finset (FinitePlace D.F)) := ∑ w ∈ M, pole D w
def missed (M : Finset (FinitePlace D.F)) := ∑ w ∈ poles D \ M, pole D w

theorem local_balance (n : ℕ) (w : FinitePlace D.F) :
    outside D n w = max (outside D n w) 0 - pole D w := by
  rw [← invariant D n w]
  rcases le_total 0 (outside D n w) with h|h
  · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h),sub_zero]
  · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h),zero_sub,neg_neg]

theorem finite_balance (n : ℕ) :
    finitePart D n = finitePos D n - loss D := by
  rw [finitePos, loss,← finsum_sub_distrib (finitePos_support D n) (support D)]
  exact congrArg finsum (funext (local_balance D n))

theorem ledger (n : ℕ) :
    finitePos D n + infinitePart D n = (dimF D:ℝ) * D.qPilot.logQ + loss D := by
  have h := total D n
  rw [finite_balance] at h
  linarith only [h]

theorem decomposition (M : Finset (FinitePlace D.F)) : missed D M + kept D M = loss D := by
  let U := poles D ∪ M
  have sub : M ⊆ U := Finset.subset_union_right
  have hm : Function.support (pole D) ⊆ ↑U := by
    intro w hw
    exact Finset.mem_union_left _ ((Set.Finite.mem_toFinset _).mpr hw)
  have hu : U \ M = poles D \ M := by ext; simp [U]; tauto
  rw [loss, finsum_eq_sum_of_support_subset _ hm, missed, kept, ← hu, Finset.sum_sdiff sub]

theorem partial_upper (M : Finset (FinitePlace D.F)) (n : ℕ) :
    finitePos D n - kept D M + infinitePart D n =
      (dimF D:ℝ) * D.qPilot.logQ + missed D M := by
  linarith only [ledger D n, decomposition D M]

theorem missed_nonneg (M : Finset (FinitePlace D.F)) : 0 ≤ missed D M :=
  Finset.sum_nonneg fun w _ => pole_nonneg D w

theorem kept_le (M : Finset (FinitePlace D.F)) : kept D M ≤ loss D := by
  rw [← decomposition D M]
  exact le_add_of_nonneg_left (missed_nonneg D M)

theorem full_iff (M : Finset (FinitePlace D.F)) :
    kept D M = loss D ↔ poles D ⊆ M := by
  rw [← decomposition D M, eq_comm, add_eq_right]
  constructor
  · intro h w hw
    by_contra hn
    have hl : pole D w ≤ missed D M := Finset.single_le_sum (f := pole D) (fun w _ => pole_nonneg D w)
      (Finset.mem_sdiff.mpr ⟨hw,hn⟩)
    rw [h] at hl
    have he : pole D w ≠ 0 := (Set.Finite.mem_toFinset _).mp hw
    exact he (le_antisymm hl (pole_nonneg D w))
  · intro h
    rw [missed,Finset.sdiff_eq_empty_iff_subset.mpr h,Finset.sum_empty]

theorem kept_mono : Monotone (kept D) :=
  fun _ _ h => Finset.sum_le_sum_of_subset_of_nonneg h (fun w _ _ => pole_nonneg D w)

theorem complete_at (n : ℕ) (M : Finset (FinitePlace D.F)) :
    finitePos D n - kept D M = finitePart D n ↔ poles D ⊆ M := by
  rw [finite_balance, sub_right_inj, full_iff]

end Iut.Pole19
end

/- PoleLedger module Arch -/

noncomputable section
namespace Iut.Arch19
open NumberField Arakelov Source17 Grid18
open scoped Classical

variable (D : InitialThetaData.{0})

/-- Magnitude of precisely the negative infinite-place terms, before division by d. -/
def infiniteNeg (n : ℕ) : ℝ := ∑ v, max (-(arch D n v)) 0

theorem infiniteNeg_nonneg (n : ℕ) : 0 ≤ infiniteNeg D n :=
  Finset.sum_nonneg fun _ _ => le_max_right _ _

theorem split_arch (n : ℕ) :
    infinitePart D n = infinitePos D n - infiniteNeg D n := by
  rw [infinitePart, infinitePos, infiniteNeg, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun v _ => ?_
  rcases le_total 0 (arch D n v) with h | h
  · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h), sub_zero]
  · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h), zero_sub, neg_neg]

theorem negative_norm (n : ℕ) :
    infiniteNeg D n = infinitePos D n + Real.log (normValue D n) := by
  have h := split_arch D n
  rw [inf_norm, abs_of_pos (positive D n)] at h
  linarith only [h]

section
variable {D} (z : Model D)

/-- Exact counterpart of Grid18.arch_formula for the opposite sign. -/
theorem negative_formula (n : ℕ) :
    infiniteNeg D n = archHeight z n - logN (D := D) (denom z) := by
  rw [infiniteNeg, archHeight, logN]
  have h := ArithLineBundle.sum_infDeg_principal (denom z) z.nz
  rw [sub_eq_add_neg, ← h, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun v _ => ?_
  change max (-(-(v.mult * Real.log (v (D.E.j - n))))) 0 =
    max _ _ + -(v.mult * Real.log (v (denom z)))
  have hx : 0 < v (D.E.j - n) := InfinitePlace.pos_iff.mpr (translated_ne_zero D n)
  have hy : 0 < v (denom z) := InfinitePlace.pos_iff.mpr z.nz
  rw [neg_neg, num_formula, map_mul, Real.log_mul hx.ne' hy.ne', mul_add,
    ← max_add_add_right, add_neg_cancel, add_neg_cancel_right]

theorem signed_formula (n : ℕ) :
    infinitePart D n = logN (D := D) (denom z) - logN (D := D) (num z n) := by
  rw [split_arch, arch_formula z, negative_formula z]
  ring

end

theorem local_negative (n : ℕ) (v : InfinitePlace D.F) :
    max (-(arch D n v)) 0 = v.mult * Real.log (max 1 (v (D.E.j - n))) := by
  rw [arch, neg_neg]
  rcases le_total 1 (v (D.E.j - n)) with h | h
  · rw [max_eq_right h, max_eq_left (mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg h))]
  · have hx : 0 < v (D.E.j - n) := InfinitePlace.pos_iff.mpr (translated_ne_zero D n)
    rw [max_eq_left h, Real.log_one, mul_zero,
      max_eq_right (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (Real.log_nonpos hx.le h))]

/-- The two distances from J to m and m+k have sum at least k. -/
theorem separation (m k : ℕ) (v : InfinitePlace D.F) :
    (k : ℝ) ≤ v (D.E.j - m) + v (D.E.j - ↑(m+k)) := by
  let x := D.E.j - m
  let y := D.E.j - ↑(m+k)
  have h : v (x + -y) ≤ v x + v (-y) := v.1.add_le _ _
  have hy : v (-y) = v y := v.1.map_neg _
  rw [hy, show x + -y = (k : D.F) by unfold x y; rw [Nat.cast_add]; ring,
    InfinitePlace.map_natCast] at h
  exact h

/-- At every embedding the product of the distances truncated below at 1
is at least k-1. This estimate needs neither the model nor the finite places. -/
theorem pair_lower (m k : ℕ) (hk : 1 < k) :
    (dimF D : ℝ) * Real.log ((k : ℝ) - 1) ≤ infiniteNeg D m + infiniteNeg D (m+k) := by
  have hd : (dimF D : ℝ) = ∑ v : InfinitePlace D.F, (v.mult : ℝ) := by
    rw [← Nat.cast_sum, InfinitePlace.sum_mult_eq]
  rw [hd, Finset.sum_mul, infiniteNeg, infiniteNeg, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun v _ => ?_
  rw [local_negative, local_negative, ← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  let a := max 1 (v (D.E.j - m))
  let b := max 1 (v (D.E.j - ↑(m+k)))
  have ha : 1 ≤ a := le_max_left _ _
  have hb : 1 ≤ b := le_max_left _ _
  have hs : (k : ℝ) ≤ a + b :=
    (separation D m k v).trans (add_le_add (le_max_right _ _) (le_max_right _ _))
  have hp : (k : ℝ) - 1 ≤ a*b := by
    linarith only [hs, mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hb)]
  change _ ≤ Real.log a + Real.log b
  rw [← Real.log_mul (zero_lt_one.trans_le ha).ne' (zero_lt_one.trans_le hb).ne']
  exact Real.log_le_log (sub_pos.mpr (by exact_mod_cast hk)) hp

theorem one_of_pair (m k : ℕ) (hk : 1 < k) :
    (dimF D : ℝ) * Real.log ((k : ℝ) - 1) / 2 ≤
      max (infiniteNeg D m) (infiniteNeg D (m+k)) := by
  linarith only [pair_lower D m k hk,
    le_max_left (infiniteNeg D m) (infiniteNeg D (m+k)),
    le_max_right (infiniteNeg D m) (infiniteNeg D (m+k))]

/-- Translating by k increases the negative mass by at most d log(1+k). -/
theorem shift_upper (m k : ℕ) :
    infiniteNeg D (m+k) ≤ infiniteNeg D m + (dimF D : ℝ) * Real.log (1 + (k : ℝ)) := by
  have hd : (dimF D : ℝ) = ∑ v : InfinitePlace D.F, (v.mult : ℝ) := by
    rw [← Nat.cast_sum, InfinitePlace.sum_mult_eq]
  rw [hd, Finset.sum_mul, infiniteNeg, infiniteNeg, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun v _ => ?_
  rw [local_negative, local_negative, ← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  let a := max 1 (v (D.E.j - m))
  have ha : 1 ≤ a := le_max_left _ _
  have h : v ((D.E.j - m) + -(k : D.F)) ≤ v (D.E.j - m) + v (-(k : D.F)) :=
    v.1.add_le _ _
  have he : v (-(k : D.F)) = v (k : D.F) := v.1.map_neg _
  rw [he, InfinitePlace.map_natCast,
    show (D.E.j - m) + -(k : D.F) = D.E.j - ↑(m+k) by rw [Nat.cast_add]; ring] at h
  have hk : 0 ≤ (k : ℝ) := Nat.cast_nonneg _
  have hu : a + (k : ℝ) ≤ a * (1 + (k : ℝ)) := by
    linarith only [mul_le_mul_of_nonneg_right ha hk]
  change _ ≤ Real.log a + Real.log (1 + (k : ℝ))
  rw [← Real.log_mul (zero_lt_one.trans_le ha).ne' (show 1 + (k : ℝ) ≠ 0 by positivity)]
  apply Real.log_le_log (zero_lt_one.trans_le (le_max_left _ _))
  exact (max_le (ha.trans (le_add_of_nonneg_right hk))
    (h.trans (add_le_add (le_max_right _ _) le_rfl))).trans hu

/-- A direct criterion for the archimedean part to consist entirely of
nonpositive terms, with a quantitative bound on their total magnitude. -/
theorem large_shift (n : ℕ) (r : ℝ) (hr : 1 ≤ r)
    (hn : ∀ v : InfinitePlace D.F, v D.E.j + r ≤ (n : ℝ)) :
    infinitePos D n = 0 ∧ (dimF D : ℝ) * Real.log r ≤ infiniteNeg D n := by
  have h (v : InfinitePlace D.F) : r ≤ v (D.E.j - n) := by
    have ht := separation D 0 n v
    rw [Nat.cast_zero, sub_zero, zero_add] at ht
    linarith only [ht, hn v]
  constructor
  · rw [infinitePos]
    refine Finset.sum_eq_zero fun v _ => ?_
    rw [arch]
    exact max_eq_right
      (neg_nonpos.mpr (mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (hr.trans (h v)))))
  · have hd : (dimF D : ℝ) = ∑ v : InfinitePlace D.F, (v.mult : ℝ) := by
      rw [← Nat.cast_sum, InfinitePlace.sum_mult_eq]
    rw [hd, Finset.sum_mul, infiniteNeg]
    refine Finset.sum_le_sum fun v _ => ?_
    rw [local_negative]
    exact mul_le_mul_of_nonneg_left
      (Real.log_le_log (zero_lt_one.trans_le hr) ((h v).trans (le_max_right _ _)))
      (Nat.cast_nonneg _)

/-- For fixed D the negative mass becomes arbitrarily large as n grows. -/
theorem eventually_large (B : ℝ) :
    ∃ N : ℕ, ∀ n ≥ N, infinitePos D n = 0 ∧ B ≤ infiniteNeg D n := by
  let r := max 1 (Real.exp (B / (dimF D : ℝ)))
  let M := ∑ v : InfinitePlace D.F, v D.E.j
  obtain ⟨N,hN⟩ := exists_nat_gt (M + r)
  refine ⟨N, fun n hn => ?_⟩
  have hr : 1 ≤ r := le_max_left _ _
  have hs (v : InfinitePlace D.F) : v D.E.j + r ≤ (n : ℝ) := by
    have hv : v D.E.j ≤ M :=
      Finset.single_le_sum (f := fun w : InfinitePlace D.F => w D.E.j)
        (fun w _ => apply_nonneg w _) (Finset.mem_univ v)
    exact (add_le_add hv le_rfl).trans (hN.le.trans (Nat.cast_le.mpr hn))
  obtain ⟨hz,hl⟩ := large_shift D n r hr hs
  refine ⟨hz, le_trans ?_ hl⟩
  rw [mul_comm, ← div_le_iff₀ (dim_pos D)]
  exact (Real.le_log_iff_exp_le (zero_lt_one.trans_le hr)).mpr (le_max_right _ _)

end Iut.Arch19
end

/- PoleLedger module Content -/
noncomputable section
namespace Iut.Pole19
open NumberField Arakelov Grid18 Arch19 Source17 Scope17
open scoped Classical
variable {D : InitialThetaData.{0}} (z : Model D)

/-- Common local order on a logarithmic scale. It need not be the order
    of a global element, so we never choose a gcd generator. -/
def commonAt (w : FinitePlace D.F) : ℝ :=
  min (-Real.log (w (num z 0))) (-Real.log (w (denom z)))

def content := ∑ᶠ w, commonAt z w

theorem min_shift (n : ℕ) (w : FinitePlace D.F) :
    min (-Real.log (w (num z n))) (-Real.log (w (denom z))) =
      -Real.log (w (denom z)) - max (Real.log (w D.E.j)) 0 := by
  have hx : 0 < w (D.E.j - n) := FinitePlace.pos_iff.mpr (translated_ne_zero D n)
  have hy : 0 < w (denom z) := FinitePlace.pos_iff.mpr z.nz
  rw [num_formula,map_mul,Real.log_mul hx.ne' hy.ne',← integral_shift w D.E.j n]
  rcases le_total 0 (Real.log (w (D.E.j - n))) with h|h
  · rw [min_eq_left (by linarith only [h]),max_eq_left h]; ring
  · rw [min_eq_right (by linarith only [h]),max_eq_right h]; ring

theorem common_shift (n : ℕ) (w : FinitePlace D.F) :
    min (-Real.log (w (num z n))) (-Real.log (w (denom z))) = commonAt z w :=
  (min_shift z n w).trans (min_shift z 0 w).symm

theorem nonnegative (w : FinitePlace D.F) : 0 ≤ commonAt z w := by
  apply le_min
  · apply neg_nonneg.mpr
    refine Real.log_nonpos (FinitePlace.pos_iff.mpr (num_ne z 0)).le ?_
    rw [← FinitePlace.norm_embedding_eq]
    exact FinitePlace.norm_le_one D.F w.maximalIdeal _
  · apply neg_nonneg.mpr
    refine Real.log_nonpos (FinitePlace.pos_iff.mpr z.nz).le ?_
    rw [← FinitePlace.norm_embedding_eq]
    exact FinitePlace.norm_le_one D.F w.maximalIdeal _

theorem positive_read (n : ℕ) (w : FinitePlace D.F) :
    max (outside D n w) 0 = max (-Real.log (w (D.E.j - n))) 0 := by
  rw [outside]
  split_ifs with h
  · have ha := translated_norm D n w h
    rw [FinitePlace.norm_embedding_eq] at ha
    have hb : 1 < w (D.E.j - n) := by
      rw [ha]
      exact (one_lt_inv₀ (D.tateParam w h).norm_q_pos).mpr (D.tateParam w h).norm_lt_one
    rw [max_eq_right (neg_nonpos.mpr (Real.log_nonneg hb.le)),max_self]
  · rfl

theorem local_num (n : ℕ) (w : FinitePlace D.F) :
    -Real.log (w (num z n)) = max (outside D n w) 0 + commonAt z w := by
  have hx : 0 < w (D.E.j - n) := FinitePlace.pos_iff.mpr (translated_ne_zero D n)
  have hy : 0 < w (denom z) := FinitePlace.pos_iff.mpr z.nz
  rw [positive_read, ← common_shift z n w, num_formula, map_mul,Real.log_mul hx.ne' hy.ne']
  rcases le_total 0 (Real.log (w (D.E.j - n))) with h|h
  · rw [max_eq_right (neg_nonpos.mpr h), min_eq_left (by linarith only [h]), zero_add]
  · rw [max_eq_left (neg_nonneg.mpr h), min_eq_right (by linarith only [h])]; ring

theorem common_support : (Function.support (commonAt z)).Finite := by
  refine (ArithLineBundle.principal _ (num_ne z 0)).finite_support_finDeg.subset ?_
  intro w hw
  rw [Function.mem_support, ArithLineBundle.finDeg_principal,local_num]
  exact (add_pos_of_nonneg_of_pos (le_max_right _ _) ((nonnegative z w).lt_of_ne hw.symm)).ne'

theorem numerator (n : ℕ) : logN (D := D) (num z n) = finitePos D n + content z := by
  rw [logN,← ArithLineBundle.finsum_finDeg_principal _ (num_ne z n),finitePos,
      content,← finsum_add_distrib (finitePos_support D n) (common_support z)]
  congr 1
  funext w
  exact (ArithLineBundle.finDeg_principal _ _ w).trans (local_num z n w)

theorem denominator :
    logN (D := D) (denom z) = dimF D * D.qPilot.logQ + content z + loss D := by
  have h := ledger D 0
  rw [signed_formula z, numerator] at h
  linarith only [h]

theorem joint_exact (n : ℕ) :
    exteriorPositive D n = (archHeight z n - content z) / dimF D := by
  change (finitePos D n + infinitePos D n) / _ = _
  rw [arch_formula z, numerator]
  ring

theorem signed_exact (n : ℕ) :
    finitePart D n = logN (D := D) (num z n) - content z - loss D := by
  rw [finite_balance,numerator, add_sub_cancel_right]

theorem arch_finite (D : InitialThetaData.{0}) (n : ℕ) :
    finitePos D n + infinitePos D n - (loss D + infiniteNeg D n) =
      dimF D * D.qPilot.logQ := by
  have ha := ledger D n
  rw [split_arch] at ha
  linarith only [ha]
end Iut.Pole19
end

/- PoleLedger module Grid -/
noncomputable section
namespace Iut.Pole19
open NumberField Grid18 Source17 Scope17
open scoped Classical
variable (D : InitialThetaData.{0})
def value (i : ℕ) := Real.exp (finitePos D i)
def mainValue := Real.exp ((dimF D:ℝ) * D.qPilot.logQ)
def whole (T : Finset ℕ) := ∑ i ∈ T, value D i / divisor T i
def raw (T : Finset ℕ) (r : ℕ → ℝ) :=
  ∑ i ∈ T, (if divisor T i < 0 then r i else value D i) / divisor T i
def rounding (T : Finset ℕ) (r : ℕ → ℝ) :=
  ∑ i ∈ T, if divisor T i < 0 then (value D i - r i) / (-divisor T i) else 0
def upper (T : Finset ℕ) (r : ℕ → ℝ) (M : Finset (FinitePlace D.F)) :=
  raw D T r / Real.exp (kept D M)
variable (T : Finset ℕ) (hT : T.card = dimF D + 1) (r : ℕ → ℝ)
  (hr : ∀ i ∈ T, divisor T i < 0 → r i ≤ value D i) (M : Finset (FinitePlace D.F))
include hT in
theorem exact_raw :
    whole D T = Real.exp (loss D) * mainValue D := by
  rw [whole, mainValue, exact_score D T hT, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [value, ← mul_div_assoc, ← Real.exp_add, finite_balance, add_sub_cancel]

theorem raw_split : raw D T r = whole D T + rounding D T r := by
  rw [raw, whole, rounding, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs <;> ring

include hr in
theorem rounding_nonneg : 0 ≤ rounding D T r := by
  refine Finset.sum_nonneg fun i hi => ?_
  split_ifs with h
  · exact div_nonneg (sub_nonneg.mpr (hr i hi h)) (neg_nonneg.mpr h.le)
  · exact le_rfl

include hr in
theorem rounding_zero : rounding D T r = 0 ↔ ∀ i ∈ T, divisor T i < 0 → r i = value D i := by
  constructor
  · intro h i hi hh
    by_contra hn
    have hn' := lt_of_le_of_ne (hr i hi hh) hn
    have hp : 0 < rounding D T r := by
      apply Finset.sum_pos'
      · intro j hj
        split_ifs with hj'
        · exact div_nonneg (sub_nonneg.mpr (hr j hj hj')) (neg_nonneg.mpr hj'.le)
        · exact le_rfl
      · exact ⟨i,hi,by rw [if_pos hh]; exact div_pos (sub_pos.mpr hn') (neg_pos.mpr hh)⟩
    exact hp.ne' h
  · intro h
    apply Finset.sum_eq_zero
    intro i hi
    split_ifs with hh
    · simp [h i hi hh]
    · rfl

include hT in
theorem error_identity :
    upper D T r M = Real.exp (missed D M) * mainValue D +
      rounding D T r / Real.exp (kept D M) := by
  rw [upper, raw_split, exact_raw D T hT, ← decomposition D M, Real.exp_add]
  field_simp
include hT hr in
theorem comparison : mainValue D ≤ upper D T r M := by
  rw [error_identity D T hT]
  exact le_add_of_le_of_nonneg
    (le_mul_of_one_le_left (Real.exp_pos _).le (Real.one_le_exp_iff.mpr (missed_nonneg D M)))
    (div_nonneg (rounding_nonneg D T r hr) (Real.exp_pos _).le)

include hT hr in
theorem sharp :
    upper D T r M = mainValue D ↔
      poles D ⊆ M ∧ ∀ i ∈ T, divisor T i < 0 → r i = value D i := by
  rw [error_identity D T hT, ← full_iff, ← rounding_zero D T r hr]
  have hp : 0 < mainValue D := Real.exp_pos _
  have hm : kept D M = loss D ↔ missed D M = 0 := by
    rw [← decomposition D M, eq_comm, add_eq_right]
  rw [hm]
  constructor
  · intro h
    have he := div_nonneg (rounding_nonneg D T r hr) (Real.exp_pos (kept D M)).le
    have h0 : missed D M = 0 := by
      by_contra hn
      have ha := Real.one_lt_exp_iff.mpr (lt_of_le_of_ne (missed_nonneg D M) (Ne.symm hn))
      linarith only [h,he,mul_lt_mul_of_pos_right ha hp]
    rw [h0, Real.exp_zero, one_mul, add_eq_left] at h
    exact ⟨h0,(div_eq_zero_iff.mp h).resolve_right (Real.exp_pos _).ne'⟩
  · rintro ⟨h,k⟩
    simp [h,k]
end Iut.Pole19
end

/- PoleLedger module Recovery -/
noncomputable section
namespace Iut.Pole19
open NumberField Grid18 Source17 Scope17
open scoped Classical
variable (D : InitialThetaData.{0})

def selectedProduct : ℕ :=
  ∏ w : Selected D, residueChar w.val ^ (inertDeg D.F w.val * order D w)
def base : ℕ := ∏ w : Selected D, residueChar w.val
def exponent (w : FinitePlace D.F) : ℕ :=
  if h : HasMultiplicativeReductionAt D.E w then inertDeg D.F w * qOrderAt D.E h else 0
def factorAt (w : FinitePlace D.F) := residueChar w ^ exponent D w
def extProduct := ∏ w ∈ poles D, factorAt D w
def overlap (w : FinitePlace D.F) := residueChar w ∣ base D
def shared := ∏ w ∈ poles D with overlap D w, factorAt D w
def separate := ∏ w ∈ poles D with ¬overlap D w, factorAt D w

theorem selected_cast : mainValue D = (selectedProduct D : ℝ) := by
  rw [mainValue, logQ_sum, Finset.mul_sum, Real.exp_sum, selectedProduct, Nat.cast_prod]
  refine Finset.prod_congr rfl fun w _ => ?_
  have hp : (0:ℝ) < residueChar w.val := by exact_mod_cast (residueChar_prime w.val).pos
  have hd := dim_pos D
  rw [Nat.cast_pow, ← Real.exp_log hp, ← Real.exp_nat_mul, Real.exp_log hp]
  congr 1
  change (dimF D:ℝ) * ((inertDeg D.F w.val:ℝ) / dimF D * _ * _) = _
  push_cast
  field_simp

theorem factorAt_cast (w : FinitePlace D.F) (hw : w ∈ poles D) :
    Real.exp (pole D w) = (factorAt D w : ℝ) := by
  have hn : pole D w ≠ 0 := (Set.Finite.mem_toFinset _).mp hw
  obtain ⟨hs,hp⟩ := (pole_iff D w).mp (lt_of_le_of_ne (pole_nonneg D w) hn.symm)
  have hm : HasMultiplicativeReductionAt D.E w := by
    apply (hasMultiplicativeReductionAt_iff_of_stable D.E w (D.global.stable_reduction w)).mpr
    rw [← norm_emb_le_one_iff, FinitePlace.norm_embedding_eq]
    exact not_le.mpr hp
  have he := Limit18.common w D.E hm 0
  rw [Limit18.product w _ (translated_ne_zero D 0), Nat.cast_zero, sub_zero] at he
  have hq : (0:ℝ) < residueChar w := by exact_mod_cast (residueChar_prime w).pos
  have hr : (0:ℝ) < ramIdx D.F w := by exact_mod_cast LocalConstruct.ramIdx_pos w
  rw [pole, if_neg hs, max_eq_left (Real.log_pos hp).le, he, factorAt, exponent, dif_pos hm,
    Nat.cast_pow, ← Real.exp_log hq, ← Real.exp_nat_mul]
  congr 1
  rw [Limit18.unitCost,localDeg]
  push_cast
  field_simp

theorem ext_cast : Real.exp (loss D) = (extProduct D : ℝ) := by
  have h : Function.support (pole D) ⊆ ↑(poles D) := fun _ h => (Set.Finite.mem_toFinset _).mpr h
  rw [loss, finsum_eq_sum_of_support_subset _ h, Real.exp_sum, extProduct, Nat.cast_prod]
  exact Finset.prod_congr rfl (factorAt_cast D)

theorem ext_split : shared D * separate D = extProduct D :=
  Finset.prod_filter_mul_prod_filter_not (poles D) (overlap D) (factorAt D)

theorem whole_integer (T : Finset ℕ) (hT : T.card = dimF D + 1) :
    whole D T = ((selectedProduct D * shared D * separate D : ℕ) : ℝ) := by
  rw [exact_raw D T hT, selected_cast, ext_cast, mul_assoc, ext_split, Nat.cast_mul, mul_comm]

/-- Select the part of N supported at rational primes dividing B. -/
def extract (N B : ℕ) := Nat.gcd N (B ^ N)

theorem extract_lemma {B y m : ℕ} (hB : 0 < B) (h : 0 < y * m)
    (hy : ∀ p : ℕ, Nat.Prime p → p ∣ y → p ∣ B) (hm : m.Coprime B) :
    extract (y*m) B = y := by
  have yy := (Nat.pos_of_mul_pos_right h)
  have hp : y ∣ B ^ (y*m) := by
    apply (Nat.factorization_le_iff_dvd yy.ne' (pow_ne_zero _ hB.ne')).mp
    intro p
    rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
    by_cases hz : y.factorization p = 0
    · exact hz.le.trans (Nat.zero_le _)
    have ha := not_or.mp (mt (Nat.factorization_eq_zero_iff y p).mpr hz)
    have pp := not_not.mp ha.1
    have hd := not_not.mp (not_or.mp ha.2).1
    exact (Nat.factorization_lt p yy.ne').le.trans ((Nat.le_of_dvd h (dvd_mul_right _ _)).trans
      (Nat.le_mul_of_pos_right _ (pp.factorization_pos_of_dvd hB.ne' (hy p pp hd))))
  apply Nat.dvd_antisymm
  · exact ((hm.pow_right (y*m)).of_dvd_right (Nat.gcd_dvd_right _ _)).symm.dvd_of_dvd_mul_right
      (Nat.gcd_dvd_left _ _)
  · exact Nat.dvd_gcd (dvd_mul_right _ _) hp

theorem shared_support (p : ℕ) (hp : p.Prime) (h : p ∣ selectedProduct D * shared D) :
    p ∣ base D := by
  rcases hp.dvd_mul.mp h with h|h
  · obtain ⟨w,hw,hd⟩ := (hp.prime.dvd_finsetProd_iff _).mp h
    exact (hp.dvd_of_dvd_pow hd).trans (Finset.dvd_prod_of_mem _ hw)
  · obtain ⟨w,hw,hd⟩ := (hp.prime.dvd_finsetProd_iff _).mp h
    exact (hp.dvd_of_dvd_pow hd).trans (Finset.mem_filter.mp hw).2

theorem separate_coprime : (separate D).Coprime (base D) := by
  refine Nat.coprime_prod_left_iff.mpr fun w hw => ?_
  exact ((residueChar_prime w).coprime_iff_not_dvd.mpr (Finset.mem_filter.mp hw).2).pow_left _

theorem selected_pos : 0 < selectedProduct D := by
  exact Finset.prod_pos fun w _ => pow_pos (residueChar_prime w.val).pos _

theorem overlap_pos : 0 < shared D := by
  exact Finset.prod_pos fun w _ => pow_pos (residueChar_prime w).pos _

theorem recovery (T : Finset ℕ) (hT : T.card = dimF D + 1) (N : ℕ) (hn : whole D T = N) :
    extract N (base D) = selectedProduct D * shared D := by
  have he : N = selectedProduct D * shared D * separate D := by
    exact_mod_cast hn.symm.trans (whole_integer D T hT)
  rw [he]
  have hb : 0 < base D := Finset.prod_pos fun w _ => (residueChar_prime w.val).pos
  have hm : 0 < separate D := Finset.prod_pos fun w _ => pow_pos (residueChar_prime w).pos _
  exact extract_lemma hb (Nat.mul_pos (Nat.mul_pos (selected_pos D) (overlap_pos D)) hm)
    (shared_support D) (separate_coprime D)

theorem restore (T : Finset ℕ) (hT : T.card = dimF D + 1) (N : ℕ) (hn : whole D T = N) :
    Real.exp (loss D) = ((N / extract N (base D) * shared D : ℕ) : ℝ) := by
  have he : N = selectedProduct D * shared D * separate D := by
    exact_mod_cast hn.symm.trans (whole_integer D T hT)
  rw [recovery D T hT N hn, he, Nat.mul_div_cancel_left _ (Nat.mul_pos (selected_pos D) (overlap_pos D)),
    ext_cast, mul_comm, ext_split]

theorem without_overlap (T : Finset ℕ) (hT : T.card = dimF D + 1) (N : ℕ) (hn : whole D T = N)
    (hs : ∀ w ∈ poles D, ¬overlap D w) :
    extract N (base D) = selectedProduct D ∧ Real.exp (loss D) = ((N / extract N (base D) : ℕ) : ℝ) := by
  have h : shared D = 1 := by
    rw [shared, Finset.filter_eq_empty_iff.mpr hs, Finset.prod_empty]
  exact ⟨by simpa [h] using recovery D T hT N hn, by simpa [h] using restore D T hT N hn⟩
end Iut.Pole19
end

/- PoleLedger module Bridge -/

/- Adapts the Tate torsion argument in NormGrid and LANA Iut.Anabelian.LocalInputs
   (LANA Project, 2026, Apache-2.0). VBad itself is left unchanged. -/
noncomputable section
namespace Iut.Bridge19
open NumberField WeierstrassCurve Anabelian WithZero Scout18
open scoped Valued Classical
variable (D : InitialThetaData.{0})
set_option maxHeartbeats 1800000

/-- No assumption on the chosen bad set is needed to lift a pole to a multiplicative place. -/
theorem mult {a : FinitePlace D.Fmod} (ha : ¬ a.maximalIdeal.valuation D.Fmod D.jmod ≤ 1)
    (w : FinitePlace D.F) (hw : FinitePlace.LiesOver w a) :
    HasMultiplicativeReductionAt D.E w :=
  (hasMultiplicativeReductionAt_iff_of_stable D.E w (D.global.stable_reduction w)).mpr
    (fun h => ha ((valuation_algebraMap_le_one_iff hw D.jmod).mp h))

private lemma local_root {K : Type} [Field K] [NumberField K] [Algebra D.F K]
    {v : FinitePlace K} {w : FinitePlace D.F} (h : FinitePlace.LiesOver v w)
    (hm : HasMultiplicativeReductionAt D.E w) {n : ℕ} (hn : n ≠ 0) (x : localCompletion v)
    (hx : x ^ n = embedCompletion h ((tateParameterAt D.E hm).q : localCompletion w)) :
    n ∣ relRamIdx v w * qOrderAt D.E hm := by
  have hy : embedCompletion h ((tateParameterAt D.E hm).q : localCompletion w) ≠ 0 :=
    (map_ne_zero _).mpr (Units.ne_zero _)
  have hv := congrArg (fun z : localCompletion v => Valued.v z) hx
  have hz : Valued.v x ≠ 0 := by
    apply (Valuation.ne_zero_iff _).mpr
    intro h0
    rw [h0, zero_pow hn] at hx
    exact hy hx.symm
  rw [map_pow, ← exp_log hz, valued_embedCompletion, valued_tateParameter_q _
    (isUniformizer_unifAt w), ← exp_nsmul, ← exp_nsmul, exp_inj,
    nsmul_eq_mul, nsmul_eq_mul] at hv
  have hd : (n : ℤ) ∣ (relRamIdx v w : ℤ) * qOrderAt D.E hm := by
    unfold qOrderAt
    refine ⟨-log (Valued.v x), ?_⟩
    linear_combination hv
  exact_mod_cast hd


/-- At every pole of odd residue characteristic, including those outside VBad,
    the actual Tate order in F is a positive multiple of six. -/
theorem six {a : FinitePlace D.Fmod} (hp : residueChar a ≠ 2)
    (ha : ¬ a.maximalIdeal.valuation D.Fmod D.jmod ≤ 1)
    (w : FinitePlace D.F) (hw : FinitePlace.LiesOver w a) :
    6 ∣ qOrderAt D.E (mult D ha w hw) := by
  let K : IntermediateField D.F D.Fbar := ⊥
  letI : DecidableEq ↥K := fun x y => Classical.propDecidable (x = y)
  letI : FiniteDimensional D.F ↥K :=
    (IntermediateField.botEquiv D.F D.Fbar).symm.toLinearEquiv.finiteDimensional
  letI : NumberField ↥K := NumberField.of_module_finite D.F ↥K
  obtain ⟨v, hv⟩ := FinitePlace.exists_liesOver (K := ↥K) w
  have he : relRamIdx v w = 1 := by
    have hle := relRamIdx_le_finrank hv
    have hfin : Module.finrank D.F ↥K = 1 := IntermediateField.finrank_bot
    have hne := relRamIdx_ne_zero hv
    omega
  let T := AddSubgroup.torsionBy D.E.toAffine.Point ((3 : ℕ) : ℤ)
  let f : D.E.toAffine.Point →+ (curveK D.E K).toAffine.Point := pointMap D.E (algebraMap D.F ↥K)
  let TK : AddSubgroup (curveK D.E K).toAffine.Point := T.map f
  have ht : TK ≤ AddSubgroup.torsionBy (curveK D.E K).toAffine.Point ((3 : ℕ) : ℤ) := by
    rintro _ ⟨P,hP,rfl⟩
    change P ∈ AddSubgroup.torsionBy D.E.toAffine.Point ((3 : ℕ) : ℤ) at hP
    rw [AddSubgroup.torsionBy.nsmul_iff] at hP ⊢
    rw [← map_nsmul, hP, map_zero]
  have hc : 3 * 3 ≤ Nat.card ↥TK := by
    have hc' : Nat.card ↥T = Nat.card ↥TK :=
      Nat.card_congr (T.equivMapOfInjective f (pointMap_injective D.E (algebraMap D.F ↥K))).toEquiv
    rw [← hc']
    exact nine_le_card_torsionBy_three17 D.E D.global.six_torsion_rational

  have hodd : ∀ z ∈ ({a} : Set (FinitePlace D.Fmod)), residueChar z ≠ 2 := by
    rintro _ rfl
    exact hp
  have hmult : ∀ z ∈ ({a} : Set (FinitePlace D.Fmod)), ∀ y : FinitePlace D.F,
      FinitePlace.LiesOver y z → HasMultiplicativeReductionAt D.E y := by
    rintro _ rfl
    exact mult D ha
  have hb := isBadPlace_of_liesOver D.E K hv
    (show w ∈ badPlacesOver D.F D.E {a} from ⟨a,rfl,hw⟩)
  let S := tateStructureOfTorsion D.E K 3 hodd hmult
    Nat.prime_three (by decide) TK ht hc hb
  have h3 : 3 * 3 ≤ Nat.card ↥(TateStructure.torsion 3 (curveKw D.E K v)) := by
    haveI := S.finite_torsion 3
    let g : (curveK D.E K).toAffine.Point →+ (curveKw D.E K v).toAffine.Point := pointMap (curveK D.E K) (emb K v)
    have hg : ∀ P ∈ TK, g P ∈ TateStructure.torsion 3 (curveKw D.E K v) := by
      intro P hP
      have hP' := ht hP
      rw [AddSubgroup.torsionBy.nsmul_iff] at hP' ⊢
      rw [← map_nsmul, hP', map_zero]
    refine hc.trans (Nat.card_le_card_of_injective (fun P => ⟨g P.1, hg P.1 P.2⟩) ?_)
    intro P Q hpq
    exact Subtype.ext (pointMap_injective (curveK D.E K) (emb K v) (congrArg Subtype.val hpq))
  obtain ⟨x, hx⟩ := S.exists_pow_eq_q 3 (by decide) h3
    (four_le_card_torsion_two D.E K D.twoTorsionRational v S)

  let hm := mult D ha w hw
  rw [TateStructure.t_q_eq_embedCompletion hv S (tateParameterAt D.E hm)
    (tateParameterAt_tateJ D.E hm)] at hx
  have hd := local_root D hv hm (n := 2 * 3) (by decide) x hx
  rw [he, one_mul] at hd
  exact hd

/-- The full ℓ-torsion field is used here without assuming the pole order prime to ℓ. -/
theorem ell {a : FinitePlace D.Fmod} (hp : residueChar a ≠ 2)
    (ha : ¬ a.maximalIdeal.valuation D.Fmod D.jmod ≤ 1)
    (w : FinitePlace D.F) (hw : FinitePlace.LiesOver w a)
    (z : FinitePlace D.Kt) (hz : FinitePlace.LiesOver z w) :
    D.ℓ ∣ relRamIdx z w * qOrderAt D.E (mult D ha w hw) := by
  have hodd : ∀ u ∈ ({a} : Set (FinitePlace D.Fmod)), residueChar u ≠ 2 := by
    rintro _ rfl
    exact hp
  have hmult : ∀ u ∈ ({a} : Set (FinitePlace D.Fmod)), ∀ y : FinitePlace D.F,
      FinitePlace.LiesOver y u → HasMultiplicativeReductionAt D.E y := by
    rintro _ rfl
    exact mult D ha
  have hb := isBadPlace_of_liesOver D.E D.prime.torsionField hz
    (show w ∈ badPlacesOver D.F D.E {a} from ⟨a,rfl,hw⟩)
  have hne : D.prime.ℓ ≠ 2 := by have := D.prime.five_le; omega
  let S := tateStructureOfTorsion D.E D.prime.torsionField D.prime.ℓ hodd hmult
    D.prime.ℓ_prime hne D.prime.TK le_rfl
    ((sq D.prime.ℓ).symm.le.trans D.prime.card_TK.symm.le) hb
  letI : NeZero D.prime.ℓ := ⟨D.prime.ℓ_prime.ne_zero⟩
  have hc : D.prime.ℓ * D.prime.ℓ ≤
      Nat.card ↥(TateStructure.torsion D.prime.ℓ (curveKw D.E D.prime.torsionField z)) := by
    haveI := S.finite_torsion D.prime.ℓ
    rw [← TateFamily.card_imageTK D.prime (w := z)]
    exact AddSubgroup.card_le_of_le (TateFamily.imageTK_le_torsion D.prime)
  obtain ⟨x, hx⟩ := S.exists_pow_eq_q D.prime.ℓ (D.prime.ℓ_prime.odd_of_ne_two hne) hc
    (four_le_card_torsion_two D.E D.prime.torsionField D.twoTorsionRational z S)
  let hm := mult D ha w hw
  rw [TateStructure.t_q_eq_embedCompletion hz S (tateParameterAt D.E hm)
    (tateParameterAt_tateJ D.E hm)] at hx
  exact dvd_trans (dvd_mul_left D.ℓ 2) (local_root D hz hm (n := 2 * D.ℓ)
    (mul_ne_zero two_ne_zero D.prime.ℓ_prime.ne_zero) x hx)

/-- A missing factor downstairs has to be supplied by ramification. -/
theorem forced {a : FinitePlace D.Fmod} (hp : residueChar a ≠ 2)
    (ha : ¬ a.maximalIdeal.valuation D.Fmod D.jmod ≤ 1)
    (q : ℕ) (hprime : q.Prime) (hq : q ∣ 6 ∨ q = D.ℓ)
    (hmiss : ¬ (q : ℤ) ∣ Scout18.ordAt a D.jmod) :
    q ∣ ramIdx D.Kt (D.V.sectFin a) := by
  let z := D.V.sectFin a
  let w : FinitePlace D.F := placeUnder (k := D.F) z
  have hza : FinitePlace.LiesOver z a := D.V.sectFin_liesOver a
  have hzw : FinitePlace.LiesOver z w := liesOver_placeUnder z
  have hwa : FinitePlace.LiesOver w a := by
    haveI : z.maximalIdeal.asIdeal.LiesOver a.maximalIdeal.asIdeal := hza
    haveI : z.maximalIdeal.asIdeal.LiesOver w.maximalIdeal.asIdeal := hzw
    exact Ideal.LiesOver.tower_bot z.maximalIdeal.asIdeal _ _
  let hm := mult D ha w hwa
  have hd : q ∣ relRamIdx z w * qOrderAt D.E hm := by
    rcases hq with h6 | rfl
    · exact dvd_mul_of_dvd_right (dvd_trans h6 (six D hp ha w hwa)) _
    · exact ell D hp ha w hwa z hzw
  change q ∣ ramIdx D.Kt z
  rw [ramIdx_eq_mul hzw, ramIdx_eq_mul hwa]
  rcases hprime.dvd_mul.mp hd with hr | ht
  · exact dvd_mul_of_dvd_right hr _
  have hval : (relRamIdx w a : ℤ) * Scout18.ordAt a D.jmod = -(qOrderAt D.E hm : ℤ) := by
    rw [← show Scout18.ordAt w D.E.j = (relRamIdx w a : ℤ) * Scout18.ordAt a D.jmod from ordAt_ext hwa D.jmod]
    rw [Scout18.ordAt, Realize.tate_order D.E w hm, log_exp]
  have hdiv : (q : ℤ) ∣ (relRamIdx w a : ℤ) * Scout18.ordAt a D.jmod := by
    rw [hval, dvd_neg]
    exact_mod_cast ht
  have hi : q ∣ relRamIdx w a := by
    exact_mod_cast ((Nat.prime_iff_prime_int.mp hprime).dvd_mul.mp hdiv).resolve_right hmiss
  exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hi _) _

end Iut.Bridge19
end


noncomputable section
namespace Iut.Bridge19
open NumberField Wall WallEquiv LocalTheory Origin BlindA BlindB Joint Scout18 Grid18
open scoped Classical
variable (D : InitialThetaData.{0})
set_option maxHeartbeats 1800000

/-- Same shell cut as Scout18.radius_bad_large, using just the index divisibility. -/
theorem radius_ell {p : Nat.Primes} (hp : 5 ≤ (p : ℕ)) (v : FinitePlace D.Kt)
    (hv : residueChar v = p) (hd : D.ℓ ∣ ramIdx D.Kt v) :
    (3 : ℝ)/5 ≤ LocalConstruct.logShellRadius v p := by
  have h5 : 5 ≤ D.ℓ := D.prime.five_le
  obtain ⟨b, he⟩ := hd
  have hb0 : 0 < b := Nat.pos_of_ne_zero (fun h => by
    have hpos := ramIdx_pos' v
    rw [he,h,mul_zero] at hpos
    omega)
  let k := (D.ℓ/4+1)*b
  have hr : (0 : ℝ) < ramIdx D.Kt v := by exact_mod_cast ramIdx_pos' v
  have lo : (1 : ℝ)/4 < (k : ℝ) / ramIdx D.Kt v := by
    rw [div_lt_div_iff₀ (by norm_num) hr, one_mul]
    have hn : ramIdx D.Kt v < k*4 := by
      rw [he, show k*4 = ((D.ℓ/4+1)*4)*b by unfold k; ring]
      exact Nat.mul_lt_mul_of_pos_right (by omega) hb0
    exact_mod_cast hn
  have hi : (k : ℝ) / ramIdx D.Kt v ≤ 2/5 := by
    rw [div_le_div_iff₀ hr (by norm_num)]
    have hn : k*5 ≤ 2*ramIdx D.Kt v := by
      rw [he, show k*5 = ((D.ℓ/4+1)*5)*b by unfold k; ring, ← mul_assoc]
      exact Nat.mul_le_mul_right b (by omega)
    exact_mod_cast hn
  have hpr : (5 : ℝ) ≤ p := by exact_mod_cast hp
  have hcut : 1 / ((p : ℝ) - 1) < (k : ℝ) / ramIdx D.Kt v :=
    lt_of_le_of_lt (one_div_le_one_div_of_le (by norm_num) (by linarith)) lo
  exact le_trans (by linarith only [hi] : (3 : ℝ)/5 ≤ 1 - (k : ℝ) / ramIdx D.Kt v)
    (radius_ge_cut hv (p.2.odd_of_ne_two (by omega)) k hcut)


/-- Additional lower bound only at unselected poles. The strongest applicable
    lower bound is counted once, even if several primes divide the index. -/
def pole (p : Nat.Primes) (w : EE.loc D p) : ℝ :=
  if 5 ≤ (p : ℕ) then
    if IsBadK D (sectPlace D.placeSect w) then 0
    else
      let v := fiberPlace D.Fmod w
      if v.maximalIdeal.valuation D.Fmod D.jmod ≤ 1 then 0
      else if ¬ (3:ℤ) ∣ Scout18.ordAt v D.jmod then 2/3
      else if ¬ (D.ℓ:ℤ) ∣ Scout18.ordAt v D.jmod then 3/5
      else if ¬ (2:ℤ) ∣ Scout18.ordAt v D.jmod then 1/2 else 0
  else 0

theorem pole_nonneg (p : Nat.Primes) (w : EE.loc D p) : 0 ≤ pole D p w := by
  unfold pole
  dsimp only
  split_ifs <;> norm_num

theorem local_bound (p : Nat.Primes) (w : EE.loc D p) :
    (2/5) * (if IsBadK D (sectPlace D.placeSect w) then Real.log p else 0) +
      extra D p w * Real.log p + pole D p w * Real.log p ≤
      LocalConstruct.logShellRadius (sectPlace D.placeSect w) p * Real.log p := by
  have old := local_total D p w
  unfold pole
  by_cases hp : 5 ≤ (p:ℕ)
  swap
  · rw [if_neg hp, zero_mul, add_zero]
    exact old
  rw [if_pos hp]
  by_cases hb : IsBadK D (sectPlace D.placeSect w)
  · simp only [if_pos hb, zero_mul, add_zero] at old ⊢
    exact old
  simp only [if_neg hb] at old ⊢
  by_cases ha : (fiberPlace D.Fmod w).maximalIdeal.valuation D.Fmod D.jmod ≤ 1
  · rw [if_pos ha, zero_mul, add_zero]
    exact old
  rw [if_neg ha, extra, if_pos hp, if_neg hb]
  dsimp only
  rw [if_neg ha,zero_mul,mul_zero,zero_add,zero_add]
  apply mul_le_mul_of_nonneg_right _ (Real.log_nonneg (by exact_mod_cast p.2.one_lt.le))
  have hz := residueChar_sectPlace D.placeSect w
  have hn : residueChar (fiberPlace D.Fmod w) ≠ 2 := by
    rw [residueChar_fiberPlace]
    omega
  by_cases h3 : ¬ (3:ℤ) ∣ Scout18.ordAt (fiberPlace D.Fmod w) D.jmod
  · rw [if_pos h3]
    have hd := forced D hn ha 3 Nat.prime_three (Or.inl (by decide)) (by simpa using h3)
    refine le_trans ?_ (radius_of_dvd hz (by decide : 0 < 3) hp hd)
    norm_num
  rw [if_neg h3]
  by_cases hl : ¬ (D.ℓ:ℤ) ∣ Scout18.ordAt (fiberPlace D.Fmod w) D.jmod
  · rw [if_pos hl]
    exact radius_ell D hp _ hz (forced D hn ha D.ℓ D.prime.ℓ_prime (Or.inr rfl) hl)
  rw [if_neg hl]
  by_cases h2 : ¬ (2:ℤ) ∣ Scout18.ordAt (fiberPlace D.Fmod w) D.jmod
  · rw [if_pos h2]
    have hd := forced D hn ha 2 Nat.prime_two (Or.inl (by decide)) (by simpa using h2)
    refine le_trans ?_ (radius_of_dvd hz (by decide : 0 < 2) (by omega) hd)
    norm_num
  rw [if_neg h2]
  exact Origin.radius_nonneg hz

def poleAt : RationalPlace → ℝ
  | .infinite => 0
  | .finite p => ∑ w : EE.loc D p, weight D.Fmod (.finite p) w * (pole D p w * Real.log p)

theorem poleAt_nonneg (t : RationalPlace) : 0 ≤ poleAt D t := by
  rcases t with p | _
  · refine Finset.sum_nonneg fun w _ => mul_nonneg (weight_pos _ _ _).le ?_
    exact mul_nonneg (pole_nonneg D p w) (Real.log_nonneg (by exact_mod_cast p.2.one_lt.le))
  · exact le_rfl

theorem row_bound (t : RationalPlace) :
    (2/5) * massAt D t + twoAt t + bonusAt D t + poleAt D t ≤ finiteRow D t := by
  by_cases ht : t = dyadic
  · subst t
    have hz : poleAt D dyadic = 0 := by simp [poleAt,pole,twoPrime]
    rw [hz,add_zero]
    exact row_total D _
  rw [twoAt,if_neg ht,add_zero]
  rcases t with p | _
  · rw [massAt,bonusAt,poleAt,finiteRow,primeMean,Finset.mul_sum,← Finset.sum_add_distrib,
        ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro w _
    rw [mul_left_comm (2/5),← mul_add,← mul_add]
    exact mul_le_mul_of_nonneg_left (local_bound D p w) (weight_pos _ _ _).le
  · simp [massAt,bonusAt,poleAt,finiteRow]

theorem pole_support : (Function.support (poleAt D)).Finite := by
  refine (finiteRow_support D).subset ?_
  intro t ht hz
  have hb : 0 < poleAt D t := (poleAt_nonneg D t).lt_of_ne ht.symm
  have ha := row_bound D t
  rw [hz] at ha
  linarith only [massAt_nonneg D t, two_nonneg t, bonusAt_nonneg D t, ha,hb]

def poleSum : ℝ := ∑ᶠ t, poleAt D t

theorem finite_bound :
    (2/5)*mass D + (1/2)*Real.log 2 + bonus D + poleSum D ≤ finiteMass D := by
  have hd : Function.HasFiniteSupport twoAt := by
    refine (Set.finite_singleton dyadic).subset ?_
    intro t ht
    by_contra h
    exact ht (if_neg h)
  have hs : ∑ᶠ t, twoAt t = (1/2)*Real.log 2 := by
    rw [finsum_eq_single twoAt dyadic (fun t ht => if_neg ht)]
    exact if_pos rfl
  have hm : Function.HasFiniteSupport (fun t => (2:ℝ)/5 * massAt D t) :=
    (mass_support D).subset (Function.support_mul_subset_right (fun _ => (2:ℝ)/5) (massAt D))
  have ha : Function.HasFiniteSupport (fun t => (2:ℝ)/5 * massAt D t + twoAt t) := hm.add hd
  have hb : Function.HasFiniteSupport (bonusAt D) := bonus_support D

  have hc : Function.HasFiniteSupport (poleAt D) := pole_support D
  have hab : Function.HasFiniteSupport (fun t => (2:ℝ)/5 * massAt D t + twoAt t + bonusAt D t) := ha.add hb
  rw [mass,bonus,poleSum,finiteMass, ← hs,mul_finsum, ← finsum_add_distrib hm hd,
    ← finsum_add_distrib ha hb, ← finsum_add_distrib hab hc]
  exact finsum_le_finsum' ((ha.add hb).add hc) (finiteRow_support D) (row_bound D)

def budget : ℝ := improved D + meanLabels D * poleSum D

theorem improved_le_budget : improved D ≤ budget D := by
  apply le_add_of_nonneg_right
  exact mul_nonneg (by unfold meanLabels; positivity) (finsum_nonneg (poleAt_nonneg D))

theorem budget_le : budget D ≤ logVol D (hullOf D (vcI D)) := by
  refine le_trans ?_ (volume_bounds D).1
  have h := mul_le_mul_of_nonneg_left (add_le_add_left (finite_bound D) (Real.log Real.pi))
    (show 0 ≤ meanLabels D by unfold meanLabels; positivity)
  unfold budget improved jointBudget
  unfold meanLabels at h ⊢
  linarith only [h]

def limit : ℝ :=
  (2*(D.ℓ:ℝ)) * (budget D + EE.guaranteed D) / (sFactor (nC D) - 1)

theorem threshold_le : Grid18.threshold D ≤ limit D := by
  apply div_le_div_of_nonneg_right _ (sub_nonneg.mpr D.one_lt_wallS.le)
  exact mul_le_mul_of_nonneg_left (add_le_add (improved_le_budget D) le_rfl) (by positivity)

theorem limit_le : limit D ≤ Scope17.ceiling312 D := by
  apply div_le_div_of_nonneg_right _ (sub_nonneg.mpr D.one_lt_wallS.le)
  exact mul_le_mul_of_nonneg_left (add_le_add (budget_le D)
    ((sandwich D).1.trans (sandwich D).2)) (by positivity)

theorem close (h : (dimF D:ℝ) * D.qPilot.logQ ≤ dimF D * limit D) :
    Corollary312Variant (concreteVariantData D) := by
  apply (Scope17.target D 0).mpr
  rw [Scope17.rest,Source17.conservation]
  exact ((mul_le_mul_iff_right₀ (dim_pos D)).mp h).trans (limit_le D)

end Iut.Bridge19
end

/- PoleLedger module Support -/
noncomputable section
namespace Iut.Pole19
open NumberField Grid18 Source17 Scope17
open scoped Classical
variable (D : InitialThetaData.{0})

theorem at_overlap (w : FinitePlace D.F) :
    overlap D w ↔ ∃ u : Selected D, residueChar w = residueChar u.val := by
  rw [overlap,base,(residueChar_prime w).prime.dvd_finsetProd_iff]
  simp only [Finset.mem_univ,true_and]
  exact exists_congr fun u => Nat.prime_dvd_prime_iff_eq (residueChar_prime w) (residueChar_prime u.val)

theorem odd_overlap (w : FinitePlace D.F) (hs : overlap D w) : residueChar w ≠ 2 := by
  obtain ⟨u,hu⟩ := (at_overlap D w).mp hs
  obtain ⟨a,ha,hua⟩ := D.qPilot.mem_bad u.property
  rw [hu, residueChar_eq_of_liesOver hua]
  obtain ⟨k,hk⟩ := D.global.bad_odd a ha
  omega

def minOrder (w : FinitePlace D.F) : ℕ := if residueChar w = 2 then 1 else 6
def minFactor (w : FinitePlace D.F) := residueChar w ^ (inertDeg D.F w * minOrder D w)
def supportProduct (S : Finset (FinitePlace D.F)) := ∏ w ∈ S, minFactor D w
def sharedMin := supportProduct D ((poles D).filter (overlap D))

theorem order_constraint (w : FinitePlace D.F) (hw : w ∈ poles D) :
    inertDeg D.F w * minOrder D w ∣ exponent D w := by
  have hn : pole D w ≠ 0 := (Set.Finite.mem_toFinset _).mp hw
  have ht := ((pole_iff D w).mp (lt_of_le_of_ne (pole_nonneg D w) hn.symm)).2
  let a := placeUnder (k := D.Fmod) w
  have hu : FinitePlace.LiesOver w a := liesOver_placeUnder w
  have va : ¬ a.maximalIdeal.valuation D.Fmod D.jmod ≤ 1 := by
    intro he
    have hz : w.maximalIdeal.valuation D.F D.E.j ≤ 1 :=
      (valuation_algebraMap_le_one_iff hu D.jmod).mpr he
    rw [← norm_emb_le_one_iff, FinitePlace.norm_embedding_eq] at hz
    exact ht.not_ge hz
  rw [exponent, dif_pos (Bridge19.mult D va w hu)]
  apply Nat.mul_dvd_mul_left
  rw [minOrder]
  split_ifs with h
  · exact one_dvd _
  · exact Bridge19.six D (by rwa [← residueChar_eq_of_liesOver hu]) va w hu

theorem factor_large (w : FinitePlace D.F) (hw : w ∈ poles D) :
    1 < factorAt D w := by
  have hn : pole D w ≠ 0 := (Set.Finite.mem_toFinset _).mp hw
  have hp := Real.one_lt_exp_iff.mpr (lt_of_le_of_ne (pole_nonneg D w) hn.symm)
  rw [factorAt_cast D w hw] at hp
  exact_mod_cast hp

theorem minFactor_dvd (w : FinitePlace D.F) (hw : w ∈ poles D) :
    minFactor D w ∣ factorAt D w := by
  have hp : 0 < exponent D w := by
    by_contra! hz
    have h := factor_large D w hw
    rw [factorAt, Nat.eq_zero_of_le_zero hz, pow_zero] at h
    exact lt_irrefl _ h
  exact pow_dvd_pow _ (Nat.le_of_dvd hp (order_constraint D w hw))

theorem support_dvd (S : Finset (FinitePlace D.F)) (hs : S ⊆ poles D) :
    supportProduct D S ∣ extProduct D := by
  have hd : supportProduct D S ∣ ∏ w ∈ S, factorAt D w :=
    Finset.prod_dvd_prod_of_dvd _ _ fun w hw => minFactor_dvd D w (hs hw)
  exact hd.trans (Finset.prod_dvd_prod_of_subset _ _ _ hs)

theorem min_shared_dvd : sharedMin D ∣ shared D :=
  Finset.prod_dvd_prod_of_dvd _ _ fun w hw => minFactor_dvd D w (Finset.mem_filter.mp hw).1

theorem shared_formula : sharedMin D =
    ∏ w ∈ poles D with overlap D w, residueChar w ^ (inertDeg D.F w * 6) := by
  refine Finset.prod_congr rfl fun w hw => ?_
  rw [minFactor, minOrder, if_neg (odd_overlap D w (Finset.mem_filter.mp hw).2)]

theorem shared_one : shared D = 1 ↔ ∀ w ∈ poles D, ¬overlap D w := by
  constructor
  · intro h w hw hs
    have hd : factorAt D w ∣ shared D := Finset.dvd_prod_of_mem _ (Finset.mem_filter.mpr ⟨hw,hs⟩)
    rw [h] at hd
    exact (factor_large D w hw).not_ge (Nat.le_of_dvd (by decide) hd)
  · intro h
    rw [shared,Finset.filter_eq_empty_iff.mpr h, Finset.prod_empty]

theorem recovery_iff (T : Finset ℕ) (hT : T.card = dimF D + 1) (N : ℕ) (hn : whole D T = N) :
    extract N (base D) = selectedProduct D ↔ ∀ w ∈ poles D, ¬overlap D w := by
  rw [recovery D T hT N hn, ← shared_one]
  exact ⟨fun h => Nat.eq_of_mul_eq_mul_left (selected_pos D) (h.trans (mul_one _).symm),
    fun h => by rw [h,mul_one]⟩

theorem shared_upper (T : Finset ℕ) (hT : T.card = dimF D + 1) (N : ℕ) (hn : whole D T = N) :
    selectedProduct D * sharedMin D ≤ extract N (base D) := by
  rw [recovery D T hT N hn]
  exact Nat.mul_le_mul_left _ (Nat.le_of_dvd (overlap_pos D) (min_shared_dvd D))
end Iut.Pole19
end

/- PoleLedger module Final -/
noncomputable section
namespace Iut.Pole19
open NumberField Grid18 Source17 Scope17
open scoped Classical
variable (D : InitialThetaData.{0})

theorem denominator_iff (z : Model D) :
    Corollary312Variant (concreteVariantData D) ↔
      logN (D := D) (denom z) - content z - loss D ≤ dimF D * ceiling312 D := by
  rw [target D 0, rest, conservation, denominator,add_sub_right_comm,add_sub_cancel_right,
     add_sub_cancel_right, mul_le_mul_iff_right₀ (dim_pos D)]

theorem product_iff (T : Finset ℕ) (hT : T.card = dimF D + 1) (N : ℕ) (hn : whole D T = N) :
    Corollary312Variant (concreteVariantData D) ↔
      (extract N (base D):ℝ) ≤ Real.exp ((dimF D:ℝ) * ceiling312 D) * shared D := by
  have hp : (0:ℝ) < shared D := by exact_mod_cast overlap_pos D
  rw [recovery D T hT N hn,Nat.cast_mul, mul_le_mul_iff_left₀ hp,← selected_cast,mainValue,
    Real.exp_le_exp, mul_le_mul_iff_right₀ (dim_pos D),target D 0,rest,conservation]

theorem via_shared_min (T : Finset ℕ) (hT : T.card = dimF D + 1) (N : ℕ) (hn : whole D T = N)
    (h : (extract N (base D) : ℝ) ≤ Real.exp ((dimF D:ℝ) * Bridge19.limit D) * sharedMin D) :
    Corollary312Variant (concreteVariantData D) := by
  apply (product_iff D T hT N hn).mpr
  refine h.trans (mul_le_mul (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
    (Bridge19.limit_le D) (dim_pos D).le)) ?_ (Nat.cast_nonneg _) (Real.exp_pos _).le)
  exact_mod_cast Nat.le_of_dvd (overlap_pos D) (min_shared_dvd D)

theorem via_mask (z : Model D) (M : Finset (FinitePlace D.F))
    (h : logN (D := D) (denom z) - content z - kept D M ≤ dimF D * Bridge19.limit D) :
    Corollary312Variant (concreteVariantData D) := by
  apply Bridge19.close D
  linarith only [h,denominator z,kept_le D M]

theorem via_samples (T : Finset ℕ) (hT : T.card = dimF D + 1) (r : ℕ → ℝ)
    (hr : ∀ i ∈ T, divisor T i < 0 → r i ≤ value D i) (M : Finset (FinitePlace D.F))
    (h : upper D T r M ≤ Real.exp ((dimF D:ℝ) * Bridge19.limit D)) :
    Corollary312Variant (concreteVariantData D) :=
  Bridge19.close D (Real.exp_le_exp.mp ((comparison D T hT r hr M).trans h))

theorem via_counts (T : Finset ℕ) (hT : T.card = dimF D + 1)
    (S : Finset (FinitePlace D.F)) (hs : S ⊆ poles D)
    (h : whole D T ≤ (supportProduct D S:ℝ) * Real.exp ((dimF D:ℝ) * Bridge19.limit D)) :
    Corollary312Variant (concreteVariantData D) := by
  have hp : (0:ℝ) < extProduct D := by rw [← ext_cast]; exact Real.exp_pos _
  have hc : 0 < extProduct D := by exact_mod_cast hp
  have hi : (supportProduct D S:ℝ) ≤ extProduct D := by
    exact_mod_cast Nat.le_of_dvd hc (support_dvd D S hs)
  rw [exact_raw D T hT,ext_cast] at h
  exact Bridge19.close D (Real.exp_le_exp.mp ((mul_le_mul_iff_right₀ hp).mp
    (h.trans (mul_le_mul_of_nonneg_right hi (Real.exp_pos _).le))))
end Iut.Pole19
end

/- PoleLedger module Probe -/
noncomputable section
namespace Iut.Probe19
open NumberField Arakelov Grid18 Source17 Scope17 Pole19
open scoped Classical
variable (D : InitialThetaData.{0})

theorem swap (w : FinitePlace D.F) (a b : D.F) : w (a-b) = w (b-a) := w.1.map_sub a b

/-- A positive-part measurement at a shift from the ring of integers. -/
def entry (a : 𝓞 D.F) (w : FinitePlace D.F) : ℝ :=
  max (-Real.log (w ((a:D.F) - D.E.j))) 0
def readout (a : 𝓞 D.F) := ∑ᶠ w, entry D a w

theorem pole_fixed (a : 𝓞 D.F) (w : FinitePlace D.F) :
    max (Real.log (w ((a:D.F) - D.E.j))) 0 = max (Real.log (w D.E.j)) 0 := by
  rw [swap D]
  have ha : ‖-FinitePlace.embedding w.maximalIdeal (a:D.F)‖ ≤ 1 := by
    rw [norm_neg]
    exact FinitePlace.norm_le_one D.F w.maximalIdeal a
  rw [← FinitePlace.norm_embedding_eq, ← FinitePlace.norm_embedding_eq, map_sub, sub_eq_add_neg]
  by_cases hx : ‖FinitePlace.embedding w.maximalIdeal D.E.j‖ ≤ 1
  · have hh := (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hx ha)
    rw [max_eq_right (Real.log_nonpos (norm_nonneg _) hh),
      max_eq_right (Real.log_nonpos (norm_nonneg _) hx)]
  · have hlt := ha.trans_lt (lt_of_not_ge hx)
    rw [IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hlt.ne',max_eq_left hlt.le]

theorem selected_large (a : 𝓞 D.F) (w : FinitePlace D.F)
    (hw : w ∈ badPlacesOver D.F D.E D.VBad) : 1 < w ((a:D.F) - D.E.j) := by
  have hh := translated_norm D 0 w hw
  rw [FinitePlace.norm_embedding_eq, Nat.cast_zero,sub_zero] at hh
  have hz : 1 < w D.E.j := hh.symm ▸
    (one_lt_inv₀ (D.tateParam w hw).norm_q_pos).mpr (D.tateParam w hw).norm_lt_one
  by_contra! h
  have he := pole_fixed D a w
  rw [max_eq_right (Real.log_nonpos (apply_nonneg w _) h), max_eq_left (Real.log_pos hz).le] at he
  exact (Real.log_pos hz).ne he

theorem only_outside (a : 𝓞 D.F) (w : FinitePlace D.F)
    (hw : w ∈ badPlacesOver D.F D.E D.VBad) : entry D a w = 0 :=
  max_eq_right (neg_nonpos.mpr (Real.log_nonneg (selected_large D a w hw).le))

theorem nonzero (a : 𝓞 D.F) : (a:D.F) - D.E.j ≠ 0 := by
  obtain ⟨w,hw⟩ := D.badFinset_nonempty
  have h := selected_large D a w (D.qPilot.mem_bad hw)
  intro he
  rw [he,map_zero] at h
  norm_num at h

theorem at_zero : readout D 0 = finitePos D 0 := by
  rw [readout,finitePos]
  congr 1
  funext w
  rw [positive_read,entry,swap D]
  simp

theorem entry_support (a : 𝓞 D.F) : (Function.support (entry D a)).Finite := by
  refine (ArithLineBundle.principal _ (nonzero D a)).finite_support_finDeg.subset ?_
  intro w hw
  rw [Function.mem_support, ArithLineBundle.finDeg_principal]
  intro h
  exact hw (by rw [entry,h,max_self])

theorem shift_balance (a : 𝓞 D.F) :
    readout D a + Real.log |(Algebra.norm ℚ ((0:𝓞 D.F).val - D.E.j) : ℝ)| =
    readout D 0 + Real.log |(Algebra.norm ℚ ((a:D.F) - D.E.j) : ℝ)| := by
  rw [← ArithLineBundle.finsum_finDeg_principal _ (nonzero D 0),
      ← ArithLineBundle.finsum_finDeg_principal _ (nonzero D a),readout,readout,
      ← finsum_add_distrib (entry_support D a) (ArithLineBundle.principal _ (nonzero D 0)).finite_support_finDeg,
      ← finsum_add_distrib (entry_support D 0) (ArithLineBundle.principal _ (nonzero D a)).finite_support_finDeg]
  congr 1
  funext w
  simp only [ArithLineBundle.finDeg_principal,entry]
  have he := (pole_fixed D a w).trans (pole_fixed D 0 w).symm
  simp only [max_def] at he ⊢
  split_ifs at * <;> linarith

theorem measured (a : 𝓞 D.F) (T : Finset ℕ) (hT : T.card = dimF D + 1) :
    Real.exp (readout D a) = whole D T * (Algebra.norm ℚ ((a:D.F) - D.E.j) : ℝ) := by
  have h := shift_balance D a
  have h0 := ledger D 0
  rw [at_zero] at h
  rw [inf_norm, normValue] at h0
  have hn : (0:ℝ) < (Algebra.norm ℚ ((a:D.F) - D.E.j):ℝ) := by
    apply lt_of_le_of_ne
    · rw [signed_norm D]
      exact Finset.prod_nonneg fun v _ => sq_nonneg _
    · exact Ne.symm (by exact_mod_cast (Algebra.norm_ne_zero_iff (R := ℚ)).mpr (nonzero D a))
  rw [abs_of_pos hn] at h
  rw [show ((0:𝓞 D.F).val) = (0:D.F) by rfl] at h
  rw [Nat.cast_zero] at h0
  have hr : readout D a = loss D + (dimF D:ℝ) * D.qPilot.logQ +
      Real.log (Algebra.norm ℚ ((a:D.F) - D.E.j):ℝ) := by linarith only [h,h0]
  rw [hr, Real.exp_add, Real.exp_add, Real.exp_log hn, exact_raw D T hT, mainValue]

abbrev Index (D : InitialThetaData.{0}) := Module.Free.ChooseBasisIndex ℤ (𝓞 D.F)
def direction (i : Index D) := ∏ j ∈ Finset.univ.erase i, RingOfIntegers.basis D.F j
def scale := ∏ j : Index D, integralBasis D.F j

theorem scale_ne : scale D ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun j _ => (integralBasis D.F).ne_zero j

theorem dir_mul (i : Index D) :
    integralBasis D.F i * (direction D i : D.F) = scale D := by
  rw [direction,scale, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  congr 1
  change (algebraMap (𝓞 D.F) D.F) _ = _
  rw [map_prod]
  exact Finset.prod_congr rfl fun j _ => (integralBasis_apply D.F j).symm

theorem dir_ne (i : Index D) : (direction D i : D.F) ≠ 0 := by
  intro h
  exact scale_ne D (by rw [← dir_mul D i, h, mul_zero])

theorem trace_coeff (x : D.F) :
    Algebra.trace ℚ D.F x = -(Algebra.lmul ℚ D.F x).charpoly.nextCoeff := by
  change LinearMap.trace ℚ D.F (Algebra.lmul ℚ D.F x) = _
  rw [LinearMap.trace_eq_matrix_trace ℚ (integralBasis D.F),
      Matrix.trace_eq_neg_charpoly_nextCoeff,LinearMap.charpoly_toMatrix]

theorem eval_norm (x : D.F) (n : ℕ) :
    (Algebra.lmul ℚ D.F x).charpoly.eval (n:ℚ) = Algebra.norm ℚ ((n:D.F) - x) := by
  rw [LinearMap.eval_charpoly,Algebra.norm_apply,map_sub (Algebra.lmul ℚ D.F),
    map_natCast (Algebra.lmul ℚ D.F),map_natCast (algebraMap ℚ (Module.End ℚ D.F))]

theorem trace_along (x y u : D.F) (hu : u ≠ 0) (T : Finset ℕ) (hT : T.card = dimF D + 1)
    (h : ∀ n ∈ T, Algebra.norm ℚ (n*u - x) = Algebra.norm ℚ (n*u - y)) :
    Algebra.trace ℚ D.F (x/u) = Algebra.trace ℚ D.F (y/u) := by
  have hd (z : D.F) : (Algebra.lmul ℚ D.F z).charpoly.degree < (T.card : WithBot ℕ) := by
    rw [Polynomial.degree_eq_natDegree (LinearMap.charpoly_monic _).ne_zero,
        LinearMap.charpoly_natDegree,hT,dimF]
    exact_mod_cast Nat.lt_succ_self _
  rw [trace_coeff,trace_coeff]
  suffices he : (Algebra.lmul ℚ D.F (x/u)).charpoly = (Algebra.lmul ℚ D.F (y/u)).charpoly by rw [he]
  apply Polynomial.eq_of_degrees_lt_of_eval_index_eq (v := fun n : ℕ => (n:ℚ)) T
    Nat.cast_injective.injOn (hd _) (hd _)
  intro n hn
  have hh (z : D.F) : (n:D.F) - z/u = (n*u-z)/u := by field_simp
  rw [eval_norm,eval_norm, hh, hh]
  rw [div_eq_mul_inv, div_eq_mul_inv, map_mul, map_mul, h n hn]

theorem fingerprint (T : Finset ℕ) (hT : T.card = dimF D + 1) (x y : D.F)
    (h : ∀ i : Index D, ∀ n ∈ T, Algebra.norm ℚ (n*(direction D i:D.F) - x) =
      Algebra.norm ℚ (n*(direction D i:D.F) - y)) : x = y := by
  have ht : Algebra.traceForm ℚ D.F (x/scale D) = Algebra.traceForm ℚ D.F (y/scale D) := by
    refine (integralBasis D.F).ext fun i => ?_
    have hz (z : D.F) : (z/scale D) * integralBasis D.F i = z / (direction D i:D.F) := by
      rw [← dir_mul D i]
      have hu := dir_ne D i
      have hb := (integralBasis D.F).ne_zero i
      field_simp
    rw [Algebra.traceForm_apply, Algebra.traceForm_apply,hz,hz]
    exact trace_along D x y _ (dir_ne D i) T hT (h i)
  have he : x/scale D - y/scale D = 0 := by
    apply (traceForm_nondegenerate ℚ D.F).1
    intro z
    rw [map_sub,ht,sub_self]
    rfl
  exact (div_left_inj' (scale_ne D)).mp (sub_eq_zero.mp he)

def agrees (T : Finset ℕ) (x : D.F) : Prop :=
  ∀ i : Index D, ∀ n ∈ T, Real.exp (readout D (n * direction D i)) =
    whole D T * (Algebra.norm ℚ (n * (direction D i : D.F) - x) : ℝ)

theorem canonical (T : Finset ℕ) (hT : T.card = dimF D + 1) : agrees D T D.E.j := by
  intro i n _
  have h := measured D (n * direction D i) T hT
  change Real.exp _ = _ * ((Algebra.norm ℚ
    ((algebraMap (𝓞 D.F) D.F) (n * direction D i) - D.E.j)) : ℝ) at h
  rw [map_mul,map_natCast] at h
  exact h

theorem unique (T : Finset ℕ) (hT : T.card = dimF D + 1) (x : D.F) :
    agrees D T x ↔ x = D.E.j := by
  constructor
  · intro h
    have hp : 0 < whole D T := by
      rw [exact_raw D T hT,mainValue]
      exact mul_pos (Real.exp_pos _) (Real.exp_pos _)
    apply fingerprint D T hT
    intro i n hn
    have hz := mul_left_cancel₀ hp.ne' ((h i n hn).symm.trans (canonical D T hT i n hn))
    exact_mod_cast hz
  · rintro rfl
    exact canonical D T hT

theorem exact_local (T : Finset ℕ) (hT : T.card = dimF D + 1) (x : D.F) (hx : agrees D T x)
    (w : FinitePlace D.F) (hw : w ∉ badPlacesOver D.F D.E D.VBad) (n : ℕ) :
    max (-outside D n w) 0 = max (Real.log (w x)) 0 := by
  rw [invariant,pole,if_neg hw,(unique D T hT x).mp hx]

theorem exact_arch (T : Finset ℕ) (hT : T.card = dimF D + 1) (x : D.F) (hx : agrees D T x)
    (v : InfinitePlace D.F) (n : ℕ) :
    max (-(arch D n v)) 0 = v.mult * Real.log (max 1 (v (x - n))) := by
  rw [(unique D T hT x).mp hx,Arch19.local_negative]
end Iut.Probe19
end

/- PoleLedger module Decode -/
noncomputable section
namespace Iut.Probe19
open NumberField Grid18 Pole19
open scoped Classical
variable (D : InitialThetaData.{0})

/-- Each rational ordinate is a positive finite measurement divided by
    the common interpolation value and the norm of the known direction. -/
def normalized (T : Finset ℕ) (r : Index D → ℕ → ℚ) : Prop :=
  ∀ i : Index D, ∀ n ∈ T, Real.exp (readout D (n * direction D i)) =
    whole D T * ((Algebra.norm ℚ (direction D i : D.F) * r i n : ℚ) : ℝ)

def fit (T : Finset ℕ) (r : Index D → ℕ → ℚ) (i : Index D) :=
  Lagrange.interpolate T (fun n : ℕ => (n:ℚ)) (r i)

def decode (T : Finset ℕ) (r : Index D → ℕ → ℚ) : D.F :=
  (∑ i : Index D, (-(fit D T r i).nextCoeff) • (integralBasis D.F).traceDual i) * scale D

theorem available (T : Finset ℕ) (hT : T.card = dimF D + 1) :
    ∃ r : Index D → ℕ → ℚ, normalized D T r := by
  refine ⟨fun i n => Algebra.norm ℚ (n*(direction D i:D.F) - D.E.j) /
      Algebra.norm ℚ (direction D i:D.F), ?_⟩
  intro i n hn
  have hnz := (Algebra.norm_ne_zero_iff (R := ℚ)).mpr (dir_ne D i)
  dsimp only
  rw [mul_div_cancel₀ _ hnz]
  exact canonical D T hT i n hn

theorem fit_charpoly (T : Finset ℕ) (hT : T.card = dimF D + 1) (r : Index D → ℕ → ℚ)
    (hr : normalized D T r) (i : Index D) :
    (Algebra.lmul ℚ D.F (D.E.j / (direction D i : D.F))).charpoly = fit D T r i := by
  have hj : Set.InjOn (fun n : ℕ => (n:ℚ)) ↑T := Nat.cast_injective.injOn
  apply Lagrange.eq_interpolate_of_eval_eq _ hj
  · rw [Polynomial.degree_eq_natDegree (LinearMap.charpoly_monic _).ne_zero,
        LinearMap.charpoly_natDegree, hT, dimF]
    exact_mod_cast Nat.lt_succ_self _
  intro n hn
  have hp : 0 < whole D T := by
    rw [exact_raw D T hT, mainValue]
    exact mul_pos (Real.exp_pos _) (Real.exp_pos _)
  have h := mul_left_cancel₀ hp.ne' ((canonical D T hT i n hn).symm.trans (hr i n hn))
  have he : Algebra.norm ℚ (n*(direction D i:D.F) - D.E.j) =
      Algebra.norm ℚ (direction D i:D.F) * r i n := Rat.cast_injective h
  apply mul_left_cancel₀ ((Algebra.norm_ne_zero_iff (R := ℚ)).mpr (dir_ne D i))
  rw [eval_norm,← he,← map_mul]
  congr 1
  have hu := dir_ne D i
  field_simp

theorem decode_correct (T : Finset ℕ) (hT : T.card = dimF D + 1) (r : Index D → ℕ → ℚ)
    (hr : normalized D T r) : decode D T r = D.E.j := by
  have hc (i : Index D) : -(fit D T r i).nextCoeff =
      (integralBasis D.F).traceDual.repr (D.E.j / scale D) i := by
    rw [← fit_charpoly D T hT r hr,← trace_coeff,Module.Basis.traceDual_repr_apply,Algebra.traceForm_apply]
    congr 1
    rw [← dir_mul D i]
    have hu := dir_ne D i
    have hb := (integralBasis D.F).ne_zero i
    field_simp
  rw [decode]
  simp_rw [hc]
  rw [Module.Basis.sum_repr,div_mul_cancel₀ _ (scale_ne D)]
end Iut.Probe19
end

#print axioms Iut.Pole19.integral_shift
#print axioms Iut.Pole19.invariant
#print axioms Iut.Pole19.pole_nonneg
#print axioms Iut.Pole19.pole_iff
#print axioms Iut.Pole19.support
#print axioms Iut.Pole19.local_balance
#print axioms Iut.Pole19.finite_balance
#print axioms Iut.Pole19.ledger
#print axioms Iut.Pole19.decomposition
#print axioms Iut.Pole19.partial_upper
#print axioms Iut.Pole19.missed_nonneg
#print axioms Iut.Pole19.kept_le
#print axioms Iut.Pole19.full_iff
#print axioms Iut.Pole19.kept_mono
#print axioms Iut.Pole19.complete_at
#print axioms Iut.Arch19.infiniteNeg_nonneg
#print axioms Iut.Arch19.split_arch
#print axioms Iut.Arch19.negative_norm
#print axioms Iut.Arch19.negative_formula
#print axioms Iut.Arch19.signed_formula
#print axioms Iut.Arch19.local_negative
#print axioms Iut.Arch19.separation
#print axioms Iut.Arch19.pair_lower
#print axioms Iut.Arch19.one_of_pair
#print axioms Iut.Arch19.shift_upper
#print axioms Iut.Arch19.large_shift
#print axioms Iut.Arch19.eventually_large
#print axioms Iut.Pole19.min_shift
#print axioms Iut.Pole19.common_shift
#print axioms Iut.Pole19.nonnegative
#print axioms Iut.Pole19.positive_read
#print axioms Iut.Pole19.local_num
#print axioms Iut.Pole19.common_support
#print axioms Iut.Pole19.numerator
#print axioms Iut.Pole19.denominator
#print axioms Iut.Pole19.joint_exact
#print axioms Iut.Pole19.signed_exact
#print axioms Iut.Pole19.arch_finite
#print axioms Iut.Pole19.exact_raw
#print axioms Iut.Pole19.raw_split
#print axioms Iut.Pole19.rounding_nonneg
#print axioms Iut.Pole19.rounding_zero
#print axioms Iut.Pole19.error_identity
#print axioms Iut.Pole19.comparison
#print axioms Iut.Pole19.sharp
#print axioms Iut.Pole19.selected_cast
#print axioms Iut.Pole19.factorAt_cast
#print axioms Iut.Pole19.ext_cast
#print axioms Iut.Pole19.ext_split
#print axioms Iut.Pole19.whole_integer
#print axioms Iut.Pole19.extract_lemma
#print axioms Iut.Pole19.shared_support
#print axioms Iut.Pole19.separate_coprime
#print axioms Iut.Pole19.selected_pos
#print axioms Iut.Pole19.overlap_pos
#print axioms Iut.Pole19.recovery
#print axioms Iut.Pole19.restore
#print axioms Iut.Pole19.without_overlap
#print axioms Iut.Bridge19.mult
#print axioms Iut.Bridge19.six
#print axioms Iut.Bridge19.ell
#print axioms Iut.Bridge19.forced
#print axioms Iut.Bridge19.radius_ell
#print axioms Iut.Bridge19.pole_nonneg
#print axioms Iut.Bridge19.local_bound
#print axioms Iut.Bridge19.poleAt_nonneg
#print axioms Iut.Bridge19.row_bound
#print axioms Iut.Bridge19.pole_support
#print axioms Iut.Bridge19.finite_bound
#print axioms Iut.Bridge19.improved_le_budget
#print axioms Iut.Bridge19.budget_le
#print axioms Iut.Bridge19.threshold_le
#print axioms Iut.Bridge19.limit_le
#print axioms Iut.Bridge19.close
#print axioms Iut.Pole19.at_overlap
#print axioms Iut.Pole19.odd_overlap
#print axioms Iut.Pole19.order_constraint
#print axioms Iut.Pole19.factor_large
#print axioms Iut.Pole19.minFactor_dvd
#print axioms Iut.Pole19.support_dvd
#print axioms Iut.Pole19.min_shared_dvd
#print axioms Iut.Pole19.shared_formula
#print axioms Iut.Pole19.shared_one
#print axioms Iut.Pole19.recovery_iff
#print axioms Iut.Pole19.shared_upper
#print axioms Iut.Pole19.denominator_iff
#print axioms Iut.Pole19.product_iff
#print axioms Iut.Pole19.via_shared_min
#print axioms Iut.Pole19.via_mask
#print axioms Iut.Pole19.via_samples
#print axioms Iut.Pole19.via_counts
#print axioms Iut.Probe19.swap
#print axioms Iut.Probe19.pole_fixed
#print axioms Iut.Probe19.selected_large
#print axioms Iut.Probe19.only_outside
#print axioms Iut.Probe19.nonzero
#print axioms Iut.Probe19.at_zero
#print axioms Iut.Probe19.entry_support
#print axioms Iut.Probe19.shift_balance
#print axioms Iut.Probe19.measured
#print axioms Iut.Probe19.scale_ne
#print axioms Iut.Probe19.dir_mul
#print axioms Iut.Probe19.dir_ne
#print axioms Iut.Probe19.trace_coeff
#print axioms Iut.Probe19.eval_norm
#print axioms Iut.Probe19.trace_along
#print axioms Iut.Probe19.fingerprint
#print axioms Iut.Probe19.canonical
#print axioms Iut.Probe19.unique
#print axioms Iut.Probe19.exact_local
#print axioms Iut.Probe19.exact_arch
#print axioms Iut.Probe19.available
#print axioms Iut.Probe19.fit_charpoly
#print axioms Iut.Probe19.decode_correct
