/-
Epistemic Exoskeleton · Family §§1–4 · Lean 4.32.0
Target: Family.family_explicit.  The point is identified in Family.point_coordinates.
This file needs LANA at 684d7466511692c69f7c5fe4e5a206d55c694320 and its pinned mathlib.
Adaptations of the LANA count lemmas are credited below. See LICENSE-LANA.
-/
import Iut.Torsion.Count
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.FieldSimp
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.AlgebraicGeometry.EllipticCurve.Weierstrass
import Mathlib.Tactic.Linarith

/-! ## The level-six curve and its coordinate polynomials -/

noncomputable section

namespace Family

def curve (K : Type) [CommRing K] : WeierstrassCurve K := ⟨0,0,0,0,1⟩
def B (K : Type) [Field K] (n : ℕ) : K := ((curve K).ΨSq n).eval 78
def C (K : Type) [Field K] (n : ℕ) : K := ((curve K).Φ n).eval 78
def f (K : Type) [CommRing K] := (curve K).preΨ' 169

end Family
end

/-! ## Division polynomials over fields of characteristic different from two -/

/-
Copyright (c) 2026 LANA Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-LANA.
Authors: LANA Project
-/

noncomputable section
namespace Family
open WeierstrassCurve WeierstrassCurve.Affine Polynomial
open scoped Classical
open Iut.Torsion
set_option maxHeartbeats 800000
section Geom
variable {K : Type} [Field K] [NeZero (2 : K)] {W : Affine K} (ha₁ : W.a₁ = 0) (ha₃ : W.a₃ = 0)
variable {x y : K} (h : W.Nonsingular x y)
include ha₁ ha₃ h
-- Adapted from Iut.Torsion.Count. Work at any smooth point in odd characteristic.
theorem smulZero (n : ℕ) :
    n • Point.some x y h = 0 ↔ (W.ΨSq n).eval x = 0 := by
  rw [smul_eq_zero_iff_eds ha₁ ha₃ h, ← eds_sq_eq ha₁ ha₃ h, pow_eq_zero_iff two_ne_zero]

open scoped Classical in
/-- If `ΨSqₙ(x) ≠ 0`, then `n • P = (X, Y)` is affine with `X ΨSqₙ(x) = Φₙ(x)`. -/
theorem smulAffine (n : ℕ) (hne : (W.ΨSq n).eval x ≠ 0) :
    ∃ (X Y : K) (hXY : W.Nonsingular X Y), n • Point.some x y h = Point.some X Y hXY ∧
      X * (W.ΨSq n).eval x = (W.Φ n).eval x := by
  have he : eds W x y n ≠ 0 := by
    intro h0; apply hne; rw [← eds_sq_eq ha₁ ha₃ h, h0]; ring
  obtain ⟨X, Y, hXY, hn, hX, -⟩ := (good ha₁ ha₃ h n).2 he
  refine ⟨X, Y, hXY, hn, ?_⟩
  rw [Φ_eval ha₁ ha₃ h, ← eds_sq_eq ha₁ ha₃ h, hX]

theorem noCommon (n : ℕ) (hn : n ≠ 0) (hΨ : (W.ΨSq n).eval x = 0) :
    (W.Φ n).eval x ≠ 0 := by
  intro hΦ
  have hnP : n • Point.some x y h = 0 := (smulZero ha₁ ha₃ h n).mpr hΨ
  rw [Φ_eval ha₁ ha₃ h, hΨ, mul_zero, zero_sub, neg_eq_zero, mul_eq_zero] at hΦ
  rcases hΦ with h0 | h0
  · have : (n + 1) • Point.some x y h = 0 :=
      (smul_eq_zero_iff_eds ha₁ ha₃ h (n + 1)).mpr (by push_cast; exact h0)
    rw [succ_nsmul, hnP, zero_add] at this
    exact Point.some_ne_zero h this
  · have : (n - 1) • Point.some x y h = 0 :=
      (smul_eq_zero_iff_eds ha₁ ha₃ h (n - 1)).mpr
        (by push_cast [Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr hn)]; exact h0)
    rw [smul_pred h (Nat.one_le_iff_ne_zero.mpr hn), hnP, zero_sub, neg_eq_zero] at this
    exact Point.some_ne_zero h this

end Geom

section Maps
variable {K L : Type} [Field K] [Field L]
def T (K : Type) [Field K] (n : ℕ) : K := C K n / B K n

def g (R : Type) [CommRing R] := (curve R).Φ 169
def xNum (n : ℕ) : ℤ := ((curve ℤ).Φ n).eval 78
def xDen (n : ℕ) : ℤ := ((curve ℤ).ΨSq n).eval 78

lemma map_curve {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) :
    (curve R).map φ = curve S := by ext <;> simp [curve, WeierstrassCurve.map]

lemma map_f {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) :
    (f R).map φ = f S := by rw [f, ← map_preΨ', map_curve]; rfl
lemma map_g {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) :
    (g R).map φ = g S := by rw [g, ← map_Φ, map_curve]; rfl
lemma map_B (φ : K →+* L) (n : ℕ) : φ (B K n) = B L n := by
  rw [B, ← eval_map_apply, ← map_ΨSq, map_curve, map_ofNat]; rfl
lemma map_C (φ : K →+* L) (n : ℕ) : φ (C K n) = C L n := by
  rw [C, ← eval_map_apply, ← map_Φ, map_curve, map_ofNat]; rfl
lemma map_T (φ : K →+* L) (n : ℕ) : φ (T K n) = T L n := by
  rw [T, map_div₀, map_C, map_B]; rfl
lemma cast_num (K : Type) [Field K] (n : ℕ) : (xNum n : K) = C K n := by
  change Int.castRingHom K _ = _
  rw [xNum, ← eval_map_apply, ← map_Φ, map_curve, map_ofNat]; rfl
lemma cast_den (K : Type) [Field K] (n : ℕ) : (xDen n : K) = B K n := by
  change Int.castRingHom K _ = _
  rw [xDen, ← eval_map_apply, ← map_ΨSq, map_curve, map_ofNat]; rfl

lemma psi169 (x : K) : ((curve K).ΨSq (↑(169:ℕ))).eval x = ((f K).eval x)^2 := by
  rw [ΨSq_ofNat, if_neg (by decide : ¬Even (169:ℕ)), mul_one, eval_pow]; rfl

variable [NeZero (2 : K)]

lemma base_ns {y : K} (hy : y^2 = 78^3 + 1) : (curve K).toAffine.Nonsingular 78 y := by
  rw [nonsingular_iff', equation_iff₀ (by rfl) (by rfl)]
  simp only [curve, toAffine, zero_mul, mul_zero, add_zero, zero_sub, neg_ne_zero]
  refine ⟨hy, ?_⟩
  by_cases h : y = 0
  · left
    rw [h,zero_pow (by decide)] at hy
    intro h0
    rcases mul_eq_zero.mp h0 with h3|h78
    · have e : (78:K) = 0 := by linear_combination 26 * h3
      rw [e, zero_pow (by decide), zero_add] at hy
      exact zero_ne_one hy
    · rw [(pow_eq_zero_iff two_ne_zero).mp h78, zero_pow (by decide), zero_add] at hy
      exact zero_ne_one hy
  · exact Or.inr (mul_ne_zero two_ne_zero h)

lemma base_exists (K : Type) [Field K] [IsAlgClosed K] [NeZero (2 : K)] :
    ∃ y : K, (curve K).toAffine.Nonsingular 78 y := by
  obtain ⟨y,hy⟩ := IsAlgClosed.exists_pow_nat_eq ((78:K)^3+1) (n:=2) (by decide)
  exact ⟨y, base_ns hy⟩
variable {y : K} (h : (curve K).toAffine.Nonsingular 78 y)
include h

theorem mul_zero_B (n : ℕ) : n • Point.some 78 y h = 0 ↔ B K n = 0 :=
  smulZero rfl rfl h n

theorem mul_T (n : ℕ) (hn : B K n ≠ 0) :
    ∃ (Y : K) (hY : (curve K).toAffine.Nonsingular (T K n) Y),
    n • Point.some 78 y h = Point.some _ Y hY := by
  obtain ⟨X,Y,hXY,e,hX⟩ := smulAffine rfl rfl h n hn
  have hXT : X = T K n := (eq_div_iff hn).mpr hX
  subst X
  exact ⟨Y,hXY,e⟩
end Maps
end Family
end

/-! ## Kernel checks of the residue tests -/

namespace Family
open WeierstrassCurve Polynomial
set_option maxHeartbeats 500000
local instance : Fact (Nat.Prime 3) := ⟨by norm_num⟩
local instance : Fact (Nat.Prime 11) := ⟨by norm_num⟩
local instance : Fact (Nat.Prime 13) := ⟨by norm_num⟩
local instance : Fact (Nat.Prime 191) := ⟨by norm_num⟩
variable {K : Type} [Field K]
private def sq (x : K) := 4*(x^3+1)
private def reducedEDS (x : K) (n : ℕ) := preNormEDS' ((sq x)^2) (3*x^4 + 12*x) (2*(x^6 + 20*x^3 - 8)) n
private theorem sq_eq (x : K) : (curve K).Ψ₂Sq.eval x = sq x := by
  simp [Ψ₂Sq, b₂,b₄,b₆,curve,sq]
  ring
private theorem u_eq (x : K) (n : ℕ) : ((curve K).preΨ' n).eval x = reducedEDS x n := by
  rw [preΨ', ← coe_evalRingHom, map_preNormEDS', coe_evalRingHom, eval_pow, sq_eq]
  unfold reducedEDS
  congr 1
  · simp only [Ψ₃,b₂,b₄,b₆,b₈,curve, eval_add,eval_mul,eval_ofNat,eval_pow,eval_C,eval_X]; ring
  · simp [preΨ₄,b₂,b₄,b₆,b₈,curve]; ring
private theorem f_eq (x : K) : (f K).eval x = reducedEDS x 169 := u_eq x 169
private def bval (K : Type) [Field K] (k : ℕ) : K := (reducedEDS (78:K) k)^2 * if Even k then sq 78 else 1
private def cval (K : Type) [Field K] (k : ℕ) : K := 78 * bval K k - reducedEDS (78:K) (k+1) * reducedEDS 78 (k-1) * if Even k then 1 else sq 78
private theorem b_eq (k : ℕ) : B K k = bval K k := by
  rw [B, ΨSq_ofNat, eval_mul,eval_pow,u_eq,apply_ite (eval 78),sq_eq,eval_one]
  rfl
private theorem c_eq {k : ℕ} (hk : 0 < k) : C K k = cval K k := by
  rw [C, WeierstrassCurve.Φ, eval_sub, eval_mul,eval_X,show ((curve K).ΨSq k).eval 78 = bval K k from b_eq _,
    eval_mul,eval_mul,←Nat.cast_add_one,show (k : ℤ) - 1 = ↑(k-1) by omega,preΨ_ofNat,preΨ_ofNat,u_eq,u_eq,apply_ite (eval 78),eval_one,sq_eq]
  simp [cval]

theorem b11 : B (ZMod 11) 6 = 0 := by rw [b_eq]; decide +kernel
theorem b191 : B (ZMod 191) 32 = 0 := by rw [b_eq]; decide +kernel
theorem b191_16 : B (ZMod 191) 16 ≠ 0 := by rw [b_eq]; decide +kernel
theorem b11_2 : B (ZMod 11) 2 ≠ 0 := by rw [b_eq]; decide +kernel
theorem b3 : B (ZMod 3) 3 = 0 := by rw [b_eq]; decide +kernel
theorem b13 : B (ZMod 13) 3 = 0 := by rw [b_eq]; decide +kernel
theorem f3 : (f (ZMod 3)).eval 0 ≠ 0 := by rw [f_eq]; decide +kernel
theorem f13 : (f (ZMod 13)).eval 0 ≠ 0 := by rw [f_eq]; decide +kernel

theorem table11 (k : ℕ) (hk : k < 6) (hc : Nat.Coprime k 6) :
    B (ZMod 11) k ≠ 0 ∧ ((f (ZMod 11)).eval (C (ZMod 11) k / B (ZMod 11) k)) ^ 2 = 1 := by
  have hp : 0 < k := by by_contra! h; interval_cases k; revert hc; decide
  rw [b_eq, c_eq hp, f_eq]
  interval_cases k <;> revert hc <;> decide +kernel

theorem table191 (k : ℕ) (hk : k < 32) (ho : Odd k) :
    B (ZMod 191) k ≠ 0 ∧ ((f (ZMod 191)).eval (C (ZMod 191) k / B (ZMod 191) k)) ^ 38 ≠ 1 ∧
      (f (ZMod 191)).eval (C (ZMod 191) k / B (ZMod 191) k) ≠ 0 := by
  rw [b_eq, c_eq ho.pos, f_eq]
  interval_cases k <;> revert ho <;> decide +kernel
end Family

/-! ## Order at 191 and non-torsion in characteristic zero -/

noncomputable section
namespace Family
open WeierstrassCurve WeierstrassCurve.Affine
open scoped Classical
set_option maxHeartbeats 900000
local instance pr11 : Fact (Nat.Prime 11) := ⟨by norm_num⟩
local instance pr191 : Fact (Nat.Prime 191) := ⟨by norm_num⟩
local instance two191 : NeZero ((2 : ℕ) : ZMod 191) := ⟨by decide +kernel⟩
local instance two11 : NeZero ((2 : ℕ) : ZMod 11) := ⟨by decide +kernel⟩

/-- Rational vanishing of the denominator descends to every characteristic. -/
private lemma descends (K : Type) [Field K] {n : ℕ} (h : B ℚ n = 0) : B K n = 0 := by
  rw [← cast_den] at h ⊢
  have he : xDen n = 0 := by exact_mod_cast h
  rw [he, Int.cast_zero]

/-- The reduction of the marked point modulo 191 has order 32. -/
theorem order191 {y : AlgebraicClosure (ZMod 191)}
    (hp : (curve (AlgebraicClosure (ZMod 191))).toAffine.Nonsingular 78 y) :
    addOrderOf (Point.some 78 y hp) = 32 := by
  let K := AlgebraicClosure (ZMod 191)
  haveI : NeZero (2 : K) :=
    NeZero.nat_of_injective (algebraMap (ZMod 191) K).injective (n:=2)
  let P := Point.some 78 y hp
  have hb : B K 32 = 0 := by
    rw [← map_B (algebraMap (ZMod 191) K), b191, map_zero]
  have hb' : B K 16 ≠ 0 := by
    rw [← map_B (algebraMap (ZMod 191) K)]
    exact (map_ne_zero_iff _ (algebraMap (ZMod 191) K).injective).mpr b191_16
  have h32 : addOrderOf P ∣ 32 := addOrderOf_dvd_iff_nsmul_eq_zero.mpr
    ((mul_zero_B hp 32).mpr hb)
  have h16 : ¬ addOrderOf P ∣ 16 := fun h => hb'
    ((mul_zero_B hp 16).mp (addOrderOf_dvd_iff_nsmul_eq_zero.mp h))
  have aux : ∀ k : Fin 33, k.val ∣ 32 → ¬ k.val ∣ 16 → k.val = 32 := by decide
  exact aux ⟨addOrderOf P, Nat.lt_succ_of_le (Nat.le_of_dvd (by decide) h32)⟩ h32 h16

/-- A finite point annihilated by 2 has vanishing cubic. -/
private theorem cubic_vanish {k : ℕ} (h : B ℚ (2 * k) = 0) (hk : B ℚ k ≠ 0) :
    xNum k ^ 3 + xDen k ^ 3 = 0 := by
  obtain ⟨y, hy⟩ := base_exists (AlgebraicClosure ℚ)
  have hc : B (AlgebraicClosure ℚ) k ≠ 0 := by
    rw [← map_B (algebraMap ℚ (AlgebraicClosure ℚ))]
    exact (map_ne_zero_iff _ (algebraMap ℚ (AlgebraicClosure ℚ)).injective).mpr hk
  obtain ⟨Y, hY, he⟩ := mul_T hy k hc
  have hd := (mul_zero_B hy _).mpr (descends (AlgebraicClosure ℚ) h)
  rw [mul_smul, he, smulZero rfl rfl hY] at hd
  change ((curve (AlgebraicClosure ℚ)).ΨSq 2).eval (T (AlgebraicClosure ℚ) k) = 0 at hd
  rw [ΨSq_two, Iut.Torsion.Ψ₂Sq_eval rfl rfl] at hd
  simp [curve, T, div_pow] at hd
  have hh : C (AlgebraicClosure ℚ) k ^ 3 + B (AlgebraicClosure ℚ) k ^ 3 = 0 := by
    field_simp at hd
    linear_combination hd
  rw [← cast_num, ← cast_den] at hh
  exact_mod_cast hh

/-- If the point were torsion, halve a putative vanishing index. Its half
still vanishes modulo 11, contradicting the homogeneous cubic for 2-torsion. -/
theorem nontorsion (n : ℕ) (hn : 0 < n) : B ℚ n ≠ 0 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro h
    have hm : 32 ∣ n := by
      let L := AlgebraicClosure (ZMod 191)
      haveI : NeZero (2 : L) :=
        NeZero.nat_of_injective (algebraMap (ZMod 191) L).injective (n:=2)
      obtain ⟨y, hp⟩ := base_exists L
      rw [← order191 hp, addOrderOf_dvd_iff_nsmul_eq_zero, mul_zero_B hp]
      exact descends _ h
    obtain ⟨a, rfl⟩ := hm
    have hk : B ℚ (16*a) ≠ 0 := ih _ (by omega) (by omega)
    have hh := cubic_vanish (k := 16*a) (by rw [show 2*(16*a) = 32*a by omega]; exact h) hk
    let K := AlgebraicClosure (ZMod 11)
    haveI : NeZero (2 : K) :=
      NeZero.nat_of_injective (algebraMap (ZMod 11) K).injective (n:=2)
    obtain ⟨y, hy⟩ := base_exists K
    let P := Point.some 78 y hy
    have h6 : 6 • P = 0 := (mul_zero_B hy 6).mpr (by
      rw [← map_B (algebraMap (ZMod 11) K), b11, map_zero])
    have h32 : (32*a) • P = 0 := (mul_zero_B hy _).mpr (descends K h)
    have h16 : (16*a) • P = 0 := by
      have hs : (8*a*6) • P = 0 := by rw [mul_smul, h6, smul_zero]
      rwa [show 8*a*6 = 32*a + 16*a by omega, add_smul, h32, zero_add] at hs
    have hd := (mul_zero_B hy _).mp h16
    have hc : C K (16*a) ≠ 0 := noCommon rfl rfl hy (16*a) (by omega) hd
    have he : (xNum (16*a) : K) ^ 3 + (xDen (16*a) : K) ^ 3 = 0 := by
      have hx := congrArg (Int.castRingHom K) hh
      simpa only [map_add, map_pow, map_zero, Int.coe_castRingHom] using hx
    rw [cast_num, cast_den, hd, zero_pow (by decide), add_zero] at he
    exact hc ((pow_eq_zero_iff (by decide : 3 ≠ 0)).mp he)

end Family
end

/-! ## Exact order at 11 -/

namespace Family
open scoped Classical
open WeierstrassCurve WeierstrassCurve.Affine
local instance pr11' : Fact (Nat.Prime 11) := ⟨by norm_num⟩
local instance two11' : NeZero ((2 : ℕ) : ZMod 11) := ⟨by decide +kernel⟩

/-- Either choice of square root at 11 gives order exactly six. -/
theorem order11 {y : AlgebraicClosure (ZMod 11)}
    (hp : (curve (AlgebraicClosure (ZMod 11))).toAffine.Nonsingular 78 y) :
    addOrderOf (Point.some 78 y hp) = 6 := by
  let K := AlgebraicClosure (ZMod 11)
  haveI : NeZero (2 : K) :=
    NeZero.nat_of_injective (algebraMap (ZMod 11) K).injective (n:=2)
  let P := Point.some 78 y hp
  have hb : B K 6 = 0 := by
    rw [← map_B (algebraMap (ZMod 11) K), b11, map_zero]
  have hb2 : B K 2 ≠ 0 := by
    rw [← map_B (algebraMap (ZMod 11) K)]
    exact (map_ne_zero_iff _ (algebraMap (ZMod 11) K).injective).mpr b11_2
  have hb3 : B K 3 ≠ 0 := by
    rw [← map_B (algebraMap (ZMod 11) K)]
    apply (map_ne_zero_iff _ (algebraMap (ZMod 11) K).injective).mpr
    change ((curve (ZMod 11)).ΨSq 3).eval 78 ≠ 0
    rw [ΨSq_three, Polynomial.eval_pow, Iut.Torsion.Ψ₃_eval rfl rfl]
    simp only [curve, Iut.Torsion.Ident.Ψ₃v]
    decide +kernel
  have h6 : addOrderOf P ∣ 6 := addOrderOf_dvd_iff_nsmul_eq_zero.mpr
    ((mul_zero_B hp 6).mpr hb)
  have h2 : ¬ addOrderOf P ∣ 2 := fun h => hb2
    ((mul_zero_B hp 2).mp (addOrderOf_dvd_iff_nsmul_eq_zero.mp h))
  have h3 : ¬ addOrderOf P ∣ 3 := fun h => hb3
    ((mul_zero_B hp 3).mp (addOrderOf_dvd_iff_nsmul_eq_zero.mp h))
  have aux : ∀ k : Fin 7, k.val ∣ 6 → ¬ k.val ∣ 2 → ¬ k.val ∣ 3 → k.val = 6 := by decide
  exact aux ⟨addOrderOf P, Nat.lt_succ_of_le (Nat.le_of_dvd (by decide) h6)⟩ h6 h2 h3

end Family

/-! ## Homogeneous evaluation and the order estimate -/

namespace Family

open Polynomial

/-- The integral homogeneous form of a univariate integer polynomial. -/
noncomputable def homogen (P : Polynomial ℤ) (x z : ℤ) : ℤ :=
  ∑ i ∈ Finset.range (P.natDegree+1), P.coeff i * x^i * z^(P.natDegree-i)

/-- Dehomogenization at every finite point, including after reduction. -/
theorem homogen_eval (K : Type) [Field K] (P : Polynomial ℤ) (x z : ℤ) (hz : (z : K) ≠ 0) :
    (homogen P x z : K) = (P.map (Int.castRingHom K)).eval ((x:K)/(z:K)) * (z:K)^P.natDegree := by
  rw [homogen, Int.cast_sum, eval_map, eval₂_eq_sum_range, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  simp only [Int.cast_mul, Int.cast_pow, Int.coe_castRingHom, div_pow]
  conv_rhs => rhs; rw [← Nat.add_sub_of_le hi', pow_add]
  rw [← mul_assoc, mul_assoc _ (_ / _), div_mul_cancel₀ _ (pow_ne_zero _ hz)]

/-- The point at infinity gives the leading coefficient, up to scaling. -/
theorem homogen_zero (K : Type) [Field K] (P : Polynomial ℤ) (x z : ℤ) (hz : (z : K) = 0) :
    (homogen P x z : K) = (P.leadingCoeff : K) * (x:K)^P.natDegree := by
  rw [homogen, Int.cast_sum, Finset.sum_eq_single P.natDegree]
  · simp
  · intro i hi hne
    have hlt := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ (Finset.mem_range.mp hi)) hne
    simp [hz, zero_pow (Nat.sub_ne_zero_iff_lt.mpr hlt)]
  · simp

/-- An order killed by 169 j but not by j needs an extra factor 13. -/
theorem order_bound {j k : ℕ} (hk : 0 < k) (hd : k ∣ 169*j) (hn : ¬k ∣ j) :
    13^(padicValNat 13 j + 1) ≤ k := by
  have hj : j ≠ 0 := fun hzero => hn (by rw [hzero]; exact dvd_zero k)
  have p13 : Nat.Prime 13 := by decide
  apply Nat.le_of_dvd hk
  rw [p13.pow_dvd_iff_le_factorization hk.ne', ← Nat.factorization_def j p13]
  apply Nat.succ_le_of_lt
  apply lt_of_not_ge
  intro h13
  apply hn
  rw [← Nat.factorization_prime_le_iff_dvd hk.ne' hj]
  intro p hp
  by_cases heq : p = 13
  · rw [heq]; exact h13
  have hfac := (Nat.factorization_prime_le_iff_dvd hk.ne'
    (mul_ne_zero (by decide : 169 ≠ 0) hj)).mpr hd p hp
  rw [Nat.factorization_mul (by decide : 169 ≠ 0) hj, Finsupp.add_apply,
    show 169 = 13 ^ 2 by decide, p13.factorization_pow, Finsupp.single_eq_of_ne heq,
    zero_add] at hfac
  exact hfac

end Family

/-! ## The fifth-power obstruction over the integers -/

namespace Family

local instance eleven : Fact (Nat.Prime 11) := ⟨by decide⟩
local instance p191 : Fact (Nat.Prime 191) := ⟨by norm_num⟩

/-- Factor out all fifth powers, leaving a power of 2. -/
theorem factor_at_two {n : ℕ} (hn : n ≠ 0)
    (h : ∀ r : ℕ, r.Prime → r ≠ 2 → 5 ∣ padicValNat r n) :
    ∃ e z : ℕ, n = 2 ^ e * z ^ 5 := by
  let f (p : ℕ) := p ^ n.factorization p
  let S := n.primeFactors.erase 2
  refine ⟨n.factorization 2, ∏ p ∈ S, p ^ (n.factorization p / 5), ?_⟩
  have hp : (∏ p ∈ S, p ^ (n.factorization p / 5)) ^ 5 = ∏ p ∈ S, f p := by
    rw [← Finset.prod_pow]
    refine Finset.prod_congr rfl fun p hp => ?_
    obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hp
    have hprime := (Nat.mem_primeFactors.mp hmem).1
    have hdiv : 5 ∣ n.factorization p := by
      rw [Nat.factorization_def n hprime]
      exact h p hprime hne
    rw [← pow_mul, Nat.div_mul_cancel hdiv]
  rw [hp]
  change n = f 2 * ∏ p ∈ n.primeFactors.erase 2, f p
  have heq : n = ∏ p ∈ n.primeFactors, f p := Nat.prod_primeFactors_pow_factorization hn
  by_cases htwo : 2 ∈ n.primeFactors
  · rw [Finset.mul_prod_erase _ f htwo]
    exact heq
  · have hndvd : ¬ 2 ∣ n := fun hd => htwo (Nat.mem_primeFactors.mpr ⟨Nat.prime_two, hd, hn⟩)
    have hf : f 2 = 1 := by simp [f, Nat.factorization_eq_zero_of_not_dvd hndvd]
    rw [Finset.erase_eq_of_notMem htwo, hf, one_mul]
    exact heq

private theorem fifth_at_two {A : ℤ} (h11 : (A : ZMod 11)^2 = 1)
    (e : ℕ) (z : ℤ) (he : A = 2 ^ e * z ^ 5) : 5 ∣ e := by
  rw [he] at h11
  push_cast at h11
  have hz : (z : ZMod 11) ≠ 0 := by
    intro h
    simp [h] at h11
  have hz10 : (z : ZMod 11) ^ 10 = 1 := ZMod.pow_card_sub_one_eq_one hz
  have h4 : (4 : ZMod 11) ^ e = 1 := by
    rw [mul_pow, ← pow_mul, ← pow_mul, Nat.mul_comm e 2, pow_mul, show (2 : ZMod 11) ^ 2 = 4 by decide,
      show 5 * 2 = 10 by rfl, hz10, mul_one] at h11
    exact h11
  have hr : (4 : ZMod 11) ^ (e % 5) = 1 := by
    conv_lhs at h4 => rw [← Nat.mod_add_div e 5]
    rw [pow_add, pow_mul, show (4 : ZMod 11)^5 = 1 by decide, one_pow, mul_one] at h4
    exact h4
  apply Nat.dvd_of_mod_eq_zero
  have hbound : e % 5 < 5 := Nat.mod_lt _ (by decide)
  interval_cases e % 5 <;> first | rfl | exact False.elim ((by decide : ¬ _) hr)

/-- The two residue tests give an odd prime with exponent not divisible by 5. -/
theorem fifth_prime (A : ℤ) (h11 : (A : ZMod 11)^2 = 1)
    (h191 : (A : ZMod 191)^38 ≠ 1) (hnz : (A : ZMod 191) ≠ 0) :
    ∃ r : ℕ, r.Prime ∧ r ≠ 2 ∧ ¬ (5 : ℕ) ∣ padicValNat r A.natAbs := by
  by_contra! h
  have ha : A ≠ 0 := by intro h0; simp [h0] at h11
  obtain ⟨e, b, hb⟩ := factor_at_two (Int.natAbs_ne_zero.mpr ha) h
  obtain ⟨z, hz⟩ : ∃ z : ℤ, A = 2 ^ e * z ^ 5 := by
    have hab : (A.natAbs : ℤ) = 2 ^ e * (b : ℤ) ^ 5 := by exact_mod_cast hb
    rcases Int.natAbs_eq A with hpos | hneg
    · exact ⟨b, hpos.trans hab⟩
    · refine ⟨-(b : ℤ), ?_⟩
      rw [hneg, hab, neg_pow, show (-1 : ℤ)^5 = -1 by decide, neg_one_mul, mul_neg]
  obtain ⟨k, hk⟩ := fifth_at_two h11 e z hz
  have hA : A = (2 ^ k * z) ^ 5 := by
    rw [hz, hk, mul_pow, ← pow_mul, Nat.mul_comm k]
  have hz191 : ((2 ^ k * z : ℤ) : ZMod 191) ≠ 0 := by
    rw [hA, Int.cast_pow] at hnz
    exact fun hzero => hnz (by rw [hzero, zero_pow (by decide : 5 ≠ 0)])
  apply h191
  rw [hA, Int.cast_pow, ← pow_mul]
  exact ZMod.pow_card_sub_one_eq_one hz191

end Family

/-! ## The invariants of the second curve at a pole -/

/-! The second curve in Family, §§1 and 4. We verify its invariants directly and
compute their valuations by Horner evaluation at the pole. -/

namespace Family

def curveA (t : ℚ) : ℚ := -2 * (t^6 + 20*t^3 - 8)
def curveC (t : ℚ) : ℚ := t^3 * (t^3 - 8)^3
def E (t : ℚ) : WeierstrassCurve ℚ := ⟨0, curveA t, 0, curveC t, 0⟩
def curveC4 (t : ℚ) : ℚ := 16 * (curveA t ^ 2 - 3 * curveC t)
def curveDisc (t : ℚ) : ℚ := 4096 * t^6 * (t^3 - 8)^6 * (1 + t^3)^3
noncomputable def J (t : ℚ) : ℚ := curveC4 t ^ 3 / curveDisc t

open WeierstrassCurve

theorem E_c4 (t : ℚ) : (E t).c₄ = curveC4 t := by
  simp only [E, c₄, b₂, b₄, curveC4]
  ring

theorem E_disc (t : ℚ) : (E t).Δ = curveDisc t := by
  simp only [E, Δ, b₂, b₄, b₆, b₈, curveA, curveC, curveDisc]
  ring

theorem E_j (t : ℚ) [(E t).IsElliptic] : (E t).j = J t := by
  rw [WeierstrassCurve.j, Units.val_inv_eq_inv_val, coe_Δ', E_disc, E_c4, J,
    div_eq_mul_inv, mul_comm]

variable {r : ℕ} [Fact r.Prime]

omit [Fact r.Prime] in
private lemma pole_nz {x : ℚ} (h : padicValRat r x < 0) : x ≠ 0 := by
  rintro rfl
  simp at h

private lemma pole_add_int {x : ℚ} (hx : padicValRat r x < 0) (b : ℤ) :
    padicValRat r (x + (b : ℚ)) = padicValRat r x := by
  by_cases hb : (b : ℚ) = 0
  · simp [hb]
  have h : padicValRat r x < padicValRat r (b : ℚ) := hx.trans_le (by simp)
  apply padicValRat.add_eq_of_lt _ (pole_nz hx) hb h
  intro hs
  rw [add_eq_zero_iff_eq_neg.mp hs, padicValRat.neg] at h
  exact (lt_irrefl _ h)

private lemma pole_step {x y : ℚ} (hx : padicValRat r x < 0)
    (hy : padicValRat r y < 0) (b : ℤ) :
    padicValRat r (x*y + (b : ℚ)) = padicValRat r x + padicValRat r y := by
  have hm := padicValRat.mul (p := r) (pole_nz hx) (pole_nz hy)
  rw [pole_add_int (hm.trans_lt (add_neg hx hy)), hm]

private lemma two_unit (hr : r ≠ 2) : padicValRat r 2 = 0 := by
  have h := padicValNat_primes hr
  simpa only [padicValRat_of_nat, Nat.cast_ofNat, Nat.cast_zero] using
    congrArg (fun x : ℕ => (x : ℤ)) h

lemma c4_val (hr : r ≠ 2) (t : ℚ) (ht : padicValRat r t < 0) :
    padicValRat r (curveC4 t) = 12 * padicValRat r t := by
  let q := t ^ 3
  have hq : padicValRat r q = 3 * padicValRat r t := by simp [q]
  have h0 : padicValRat r q < 0 := by omega
  have h1 := pole_add_int h0 232
  norm_num only [Int.cast_ofNat] at h1
  have h2 := pole_step (h1.trans_lt h0) h0 960
  norm_num only [Int.cast_ofNat] at h2
  have h3 := pole_step (h2.trans_lt (add_neg (h1.trans_lt h0) h0)) h0 256
  norm_num only [Int.cast_ofNat] at h3
  have h4 := pole_step (h3.trans_lt (by omega)) h0 256
  norm_num only [Int.cast_ofNat] at h4
  have hc : curveC4 t = 2^4 * ((((q + 232)*q + 960)*q + 256)*q + 256) := by
    unfold curveC4 curveA curveC q
    ring
  rw [hc, padicValRat.mul (by norm_num) (pole_nz (h4.trans_lt (by omega))),
    padicValRat.pow, two_unit hr, mul_zero]
  omega

lemma disc_val (hr : r ≠ 2) (t : ℚ) (ht : padicValRat r t < 0) :
    padicValRat r (curveDisc t) = 33 * padicValRat r t := by
  have h0 : padicValRat r (t^3) < 0 := by simp; omega
  have h1 := pole_add_int h0 (-8)
  have h2 := pole_add_int h0 1
  norm_num only [Int.cast_neg, Int.cast_ofNat, ← sub_eq_add_neg, Int.cast_one] at h1 h2
  have h3 := pole_nz (h1.trans_lt h0)
  have h4 := pole_nz (h2.trans_lt h0)
  have h5 := pole_nz ht
  rw [curveDisc, show (4096 : ℚ) = 2^12 by norm_num, add_comm (1 : ℚ),
    padicValRat.mul (by positivity) (pow_ne_zero _ h4),
    padicValRat.mul (by positivity) (pow_ne_zero _ h3),
    padicValRat.mul (by norm_num) (pow_ne_zero _ h5)]
  simp only [padicValRat.pow, h1, h2, two_unit hr]
  norm_num
  ring

theorem E_elliptic (hr : r ≠ 2) (t : ℚ) (ht : padicValRat r t < 0) : (E t).IsElliptic := by
  refine ⟨?_⟩
  rw [E_disc, isUnit_iff_ne_zero]
  exact pole_nz ((disc_val hr t ht).trans_lt (by omega))

theorem jval (hr : r ≠ 2) (t : ℚ) (ht : padicValRat r t < 0) :
    padicValRat r (J t) = 3 * padicValRat r t := by
  have hc := c4_val hr t ht
  have hd := disc_val hr t ht
  rw [J, padicValRat.div (pow_ne_zero _ (pole_nz (hc.trans_lt (by omega))))
    (pole_nz (hd.trans_lt (by omega))), padicValRat.pow, hc, hd]
  norm_num
  ring





end Family

/-! ## The original arithmetic progression -/

/-! The indices in §1 of Family: the 3-periodic factors, shift, and pole scale. -/

namespace Family

def u (n : ℕ) : ℕ := if n % 3 = 0 then 1 else if n % 3 = 1 then 31 else 7
def mIndex (n b : ℕ) : ℕ := 13 ^ (5*n) * u n * b
def shift (n : ℕ) : ℕ := 3*n

theorem u_initial : u 0 = 1 ∧ u 1 = 31 ∧ u 2 = 7 := by decide

theorem u_period (n : ℕ) : u (n+3) = u n := by
  simp [u]

theorem u_spec (n : ℕ) : 0 < u n ∧ (u n).Coprime 6 ∧ ¬13 ∣ u n := by
  unfold u
  split_ifs <;> decide

theorem index_pos (n : ℕ) {b : ℕ} (hb : 0 < b) : 0 < mIndex n b :=
  Nat.mul_pos (Nat.mul_pos (pow_pos (by decide) _) (u_spec n).1) hb

theorem index_coprime (n : ℕ) {b : ℕ} (hb : b % 18 = 1) : (mIndex n b).Coprime 6 := by
  have h : b.Coprime 6 := by
    rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_comm, Nat.gcd_rec, show b % 6 = 1 by omega]
    decide
  have h13 : Nat.Coprime 13 6 := by decide
  rw [mIndex, Nat.coprime_mul_iff_left, Nat.coprime_mul_iff_left]
  exact ⟨⟨h13.pow_left _, (u_spec n).2.1⟩, h⟩

theorem index_val (n : ℕ) {b : ℕ} (hb : ¬13 ∣ b) : padicValNat 13 (mIndex n b) = 5*n := by
  haveI : Fact (Nat.Prime 13) := ⟨by decide⟩
  have hb0 : b ≠ 0 := fun h => hb (h.symm ▸ dvd_zero _)
  have hu := (u_spec n).1.ne'
  have ht : (13 : ℕ)^(5*n) ≠ 0 := pow_ne_zero _ (by decide)
  rw [mIndex, padicValNat.mul (mul_ne_zero ht hu) hb0, padicValNat.mul ht hu,
    padicValNat.prime_pow, padicValNat.eq_zero_of_not_dvd (u_spec n).2.2,
    padicValNat.eq_zero_of_not_dvd hb, add_zero, add_zero]

theorem index_conditions {n b : ℕ} (hn : n ≠ 0) (hb : 0 < b)
    (h18 : b % 18 = 1) (h13 : ¬13 ∣ b) :
    0 < mIndex n b ∧ (mIndex n b).Coprime 6 ∧ 2 ≤ padicValNat 13 (mIndex n b) ∧
    padicValNat 13 (mIndex n b) = 5*n ∧ shift n = 3*n := by
  refine ⟨index_pos n hb, index_coprime n h18, ?_, index_val n h13, rfl⟩
  rw [index_val n h13]
  omega

theorem index_bound {n r : ℕ} (hn : n ≠ 0) (hr : 13^(5*n-1) ≤ 2*r + 1) :
    13^(shift n) < r := by
  have h : 13^(shift n + 1) ≤ (13:ℕ)^(5*n-1) :=
    Nat.pow_le_pow_right (by decide) (by unfold shift; omega)
  rw [pow_succ] at h
  have hpos : 0 < (13:ℕ)^(shift n) := pow_pos (by decide) _
  omega




end Family

/-! ## Periodicity and the special reductions at 3 and 13 -/

noncomputable section
namespace Family
open WeierstrassCurve WeierstrassCurve.Affine Polynomial
open scoped Classical
set_option maxHeartbeats 800000

section
variable {K : Type} [Field K] [NeZero (2:K)]
local notation "L" => AlgebraicClosure K
local notation "ι" => algebraMap K L

omit [NeZero (2:K)] in
lemma B_map_iff (j : ℕ) : B L j = 0 ↔ B K j = 0 := by
  rw [← map_B ι, map_eq_zero_iff ι (ι).injective]

lemma B_C_ne {j : ℕ} (hj : 0 < j) (hB : B K j = 0) : C K j ≠ 0 := by
  haveI : NeZero (2:L) := NeZero.nat_of_injective (ι).injective (n:=2)
  obtain ⟨y,h⟩ := base_exists L
  intro hc
  have he : B L j = 0 := (B_map_iff j).mpr hB
  have hx : C L j = 0 := by rw [← map_C ι, hc, map_zero]
  exact noCommon rfl rfl h j hj.ne' he hx

lemma per {j k : ℕ} (hk : B K k = 0) (hb : B K (j%k) ≠ 0) :
    B K j ≠ 0 ∧ T K j = T K (j%k) := by
  haveI : NeZero (2:L) := NeZero.nat_of_injective (ι).injective (n:=2)
  obtain ⟨y,h⟩ := base_exists L
  let P := Point.some 78 y h
  have h0 : k • P = 0 := (mul_zero_B h k).mpr ((B_map_iff k).mpr hk)
  have hp : j • P = (j%k) • P := by
    calc
      _ = (j%k + k*(j/k)) • P := by rw [Nat.mod_add_div]
      _ = _ := by rw [add_smul, mul_comm k, mul_smul, h0, smul_zero, add_zero]
  have hb' := mt (B_map_iff (K:=K) (j%k)).mp hb
  have hn : B L j ≠ 0 := by
    rw [Ne, ← mul_zero_B h]
    show j • P ≠ 0
    rw [hp]
    exact mt (mul_zero_B h _).mp hb'
  refine ⟨mt (B_map_iff j).mpr hn, (ι).injective ?_⟩
  rw [map_T, map_T]
  obtain ⟨_,_,h1⟩ := mul_T h j hn
  obtain ⟨_,_,h2⟩ := mul_T h _ hb'
  exact (Point.some.inj (h1.symm.trans (hp.trans h2))).1
lemma threeZero {j : ℕ} (hc : Nat.Coprime j 6) (h3 : B K 3 = 0)
    (hx : (78:K) = 0) : B K j ≠ 0 ∧ T K j = 0 := by
  haveI : NeZero (2:L) := NeZero.nat_of_injective (ι).injective (n:=2)
  obtain ⟨y,h⟩ := base_exists L
  let P := Point.some 78 y h
  have h0 : (3:ℕ) • P = 0 := (mul_zero_B h 3).mpr ((B_map_iff 3).mpr h3)
  have hm : j%3 = 1 ∨ j%3 = 2 := by
    have h1 := Nat.coprime_iff_gcd_eq_one.mp hc.symm
    rw [Nat.gcd_rec] at h1
    have hi := Nat.mod_lt j (by decide : 0 < 6)
    rw [← Nat.mod_mod_of_dvd j (by decide : 3 ∣ 6)]
    generalize j%6 = i at *
    interval_cases i <;> first | decide | contradiction
  have hp : j • P = (j%3) • P := by
    calc
      _ = (j%3 + 3*(j/3)) • P := by rw [Nat.mod_add_div]
      _ = _ := by rw [add_smul, mul_comm 3, mul_smul, h0, smul_zero, add_zero]
  have ht : j • P = P ∨ j • P = -P := by
    rcases hm with he|he
    · left; rw [hp, he, one_smul]
    · right; rw [hp, he, eq_neg_iff_add_eq_zero]
      exact (succ_nsmul P 2).symm.trans h0
  have hb : B L j ≠ 0 := by
    rw [Ne, ← mul_zero_B h]
    show j • P ≠ 0
    rcases ht with e|e
    · rw [e]; exact Point.some_ne_zero h
    · rw [e]; exact neg_ne_zero.mpr (Point.some_ne_zero h)
  obtain ⟨Y,hY,e⟩ := mul_T h j hb
  refine ⟨mt (B_map_iff j).mpr hb, (ι).injective ?_⟩
  rw [map_T, ← hx, map_ofNat]
  rcases ht with ht|ht
  · exact (Point.some.inj (e.symm.trans ht)).1
  · have hh := e.symm.trans ht
    unfold P at hh
    rw [Point.neg_some] at hh
    exact (Point.some.inj hh).1

end
end Family
end

/-! ## One prime gives the order and size bounds -/

noncomputable section
namespace Family
open WeierstrassCurve WeierstrassCurve.Affine Polynomial
open scoped Classical
set_option maxHeartbeats 1000000
variable {r : ℕ} [Fact r.Prime]
local notation "K" => ZMod r
local notation "L" => AlgebraicClosure (ZMod r)

lemma sameX {F : Type} [Field F] {x x' y y' : F} {h : (curve F).toAffine.Nonsingular x y}
    {h' : (curve F).toAffine.Nonsingular x' y'} (hx : x = x') :
    Point.some x y h = Point.some x' y' h' ∨ Point.some x y h = -Point.some x' y' h' := by
  subst x'
  have eq : y^2 = y'^2 := (Iut.Torsion.hQ_of rfl rfl h).trans
    (Iut.Torsion.hQ_of rfl rfl h').symm
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp eq with e|e
  · subst y'; exact Or.inl rfl
  · right
    rw [Point.neg_some]
    have eh : y = (curve F).toAffine.negY x y' := by
      rw [Iut.Torsion.negY_eq rfl rfl]; exact e
    simp only [eh]

theorem small_period [NeZero (2:K)] {y : L} (h : (curve L).toAffine.Nonsingular 78 y) :
    addOrderOf (Point.some 78 y h) ≤ 2*r + 1 := by
  let P := Point.some 78 y h
  haveI : NeZero (2:L) := NeZero.nat_of_injective (algebraMap K L).injective (n:=2)
  by_cases he : ∃ a : ℕ, 0 < a ∧ a ≤ r+1 ∧ a • P = 0
  · obtain ⟨a,ha,hb,e⟩ := he
    exact (addOrderOf_le_of_nsmul_eq_zero ha e).trans (by omega)
  obtain ⟨i,j,hij,e⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun i : Fin (r+1) => T K (i.val + 1)) (by simp [ZMod.card])
  have hall (i : Fin (r+1)) : B L (i.val+1) ≠ 0 := fun hh =>
    he ⟨i.val+1, by omega, i.isLt, (mul_zero_B h _).mpr hh⟩
  obtain ⟨_,_,e1⟩ := mul_T h _ (hall i)
  obtain ⟨_,_,e2⟩ := mul_T h _ (hall j)
  have ht := congrArg (algebraMap K L) e
  simp only [map_T] at ht
  have hne : i.val ≠ j.val := fun eq => hij (Fin.ext eq)
  have hor : (i.val+1) • P = (j.val+1) • P ∨ (i.val+1) • P = -((j.val+1) • P) := by
    unfold P; rw [e1,e2]; exact sameX ht
  rcases hor with hq|hq
  · rcases lt_or_gt_of_ne hne with hl|hl
    · have hd : (j.val+1-(i.val+1)) • P = 0 := by
        rw [sub_nsmul _ (by omega), hq, add_neg_cancel]
      exact (addOrderOf_le_of_nsmul_eq_zero (by omega) hd).trans (by omega)
    · have hd : (i.val+1-(j.val+1)) • P = 0 := by
        rw [sub_nsmul _ (by omega), hq, add_neg_cancel]
      exact (addOrderOf_le_of_nsmul_eq_zero (by omega) hd).trans (by omega)
  · have hd : ((i.val+1)+(j.val+1)) • P = 0 := by rw [add_smul,hq,neg_add_cancel]
    exact (addOrderOf_le_of_nsmul_eq_zero (by omega) hd).trans (by omega)

-- An r dividing the new division polynomial kills [169]Q while Q is finite.
-- No twist is needed: x lives in the prime field even if y does not.
theorem root_bound [NeZero (2:K)] {j : ℕ} (hj : 0 < j)
    (hb : B K j ≠ 0) (hf : (f K).eval (T K j) = 0) :
    (g K).eval (T K j) ≠ 0 ∧ 13^(padicValNat 13 j+1) ≤ 2*r+1 := by
  let ι := algebraMap K L
  haveI : NeZero (2:L) := NeZero.nat_of_injective ι.injective (n:=2)
  obtain ⟨y,h⟩ := base_exists L
  let P := Point.some 78 y h
  have hB := mt (B_map_iff («K» := K) j).mp hb
  obtain ⟨Y,hY,eq⟩ := mul_T h _ hB
  have hΨ : ((curve L).ΨSq (↑(169:ℕ))).eval (T L j) = 0 := by
    rw [psi169, ← map_T ι, ← map_f ι, eval_map_apply, hf, map_zero, zero_pow (by decide)]
  have hn : addOrderOf P ∣ 169*j := by
    rw [addOrderOf_dvd_iff_nsmul_eq_zero, mul_smul]
    unfold P
    rw [eq]
    exact (smulZero rfl rfl hY 169).mpr hΨ
  have hnj : ¬ addOrderOf P ∣ j := fun hd =>
    hB ((mul_zero_B h j).mp (addOrderOf_dvd_iff_nsmul_eq_zero.mp hd))
  constructor
  · intro hz
    have he := congrArg ι hz
    rw [← eval_map_apply, map_g, map_T, map_zero] at he
    exact noCommon rfl rfl hY 169 (by decide) hΨ he
  · have hp : 0 < addOrderOf P := Nat.pos_of_dvd_of_pos hn (by omega)
    exact (order_bound hp hn hnj).trans (small_period h)

end Family
end

/-! ## Composition of multiplication maps, degree and leading coefficient -/

noncomputable section
namespace Family
open WeierstrassCurve WeierstrassCurve.Affine Polynomial
open scoped Classical
set_option maxHeartbeats 1000000

def A (j : ℕ) := homogen (f ℤ) (xNum j) (xDen j)
def G (j : ℕ) := homogen (g ℤ) (xNum j) (xDen j)

lemma df : (f ℤ).natDegree = 14280 := by
  rw [f, natDegree_preΨ' _ (by norm_num : ((169:ℕ) : ℤ) ≠ 0)]
  decide

lemma lf : (f ℤ).leadingCoeff = 169 := by
  rw [f, leadingCoeff_preΨ' _ (by norm_num : ((169:ℕ) : ℤ) ≠ 0)]
  norm_num; decide

lemma dg : (g ℤ).natDegree = 28561 := by
  rw [g, natDegree_Φ]; decide

section
variable {K : Type} [Field K] {j : ℕ}
lemma A_eval (hb : B K j ≠ 0) :
    (A j : K) = (f K).eval (T K j) * B K j ^ 14280 := by
  have hz : (xDen j : K) ≠ 0 := by rwa [cast_den]
  rw [A, homogen_eval K _ _ _ hz, map_f, cast_num, cast_den, df]; rfl
lemma A_infty (hb : B K j = 0) :
    (A j : K) = 169 * C K j ^ 14280 := by
  have hz : (xDen j : K) = 0 := by rwa [cast_den]
  rw [A, homogen_zero K _ _ _ hz, cast_num, df, lf, Int.cast_ofNat]
lemma G_eval (hb : B K j ≠ 0) :
    (G j : K) = (g K).eval (T K j) * B K j ^ 28561 := by
  have hz : (xDen j : K) ≠ 0 := by rwa [cast_den]
  rw [G, homogen_eval K _ _ _ hz, map_g, cast_num, cast_den, dg]; rfl
end

-- Compose [j] and [169] without assuming the coordinates are coprime.
theorem Tcomp {j : ℕ} (hb : B ℚ j ≠ 0) (ha : A j ≠ 0) :
    T ℚ (169*j) = (G j : ℚ) / ((A j : ℚ)^2 * (xDen j : ℚ)) := by
  have hf : (f ℚ).eval (T ℚ j) ≠ 0 := by
    intro he
    have hq : (A j : ℚ) ≠ 0 := by exact_mod_cast ha
    exact hq (by rw [A_eval hb, he, zero_mul])
  have ht : T ℚ (169*j) * (f ℚ).eval (T ℚ j)^2 = (g ℚ).eval (T ℚ j) := by
    let L := AlgebraicClosure ℚ
    let ι := algebraMap ℚ L
    apply ι.injective
    rw [map_mul, map_pow, ← eval_map_apply, ← eval_map_apply, map_f, map_g, map_T, map_T]
    obtain ⟨y,h⟩ := base_exists L
    obtain ⟨Y,hY,ej⟩ := mul_T h _ (mt (B_map_iff (K:=ℚ) _).mp hb)
    have hz : ((curve L).ΨSq (↑(169:ℕ))).eval (T L j) ≠ 0 := by
      rw [psi169, ← map_T ι, ← map_f ι, eval_map_apply]
      exact pow_ne_zero _ ((map_ne_zero_iff ι ι.injective).mpr hf)
    obtain ⟨X,Z,hZ,eZ,eX⟩ := smulAffine rfl rfl hY 169 hz
    rw [psi169] at eX
    have em : (169*j) • Point.some 78 y h = Point.some X Z hZ := by
      rw [mul_smul, ej, eZ]
    have he : B L (169*j) ≠ 0 := by
      rw [Ne, ← mul_zero_B h, em]
      exact Point.some_ne_zero hZ
    obtain ⟨_,_,e⟩ := mul_T h _ he
    rw [(Point.some.inj (e.symm.trans em)).1]
    exact eX
  rw [G_eval hb, A_eval hb, cast_den, eq_div_iff (mul_ne_zero (pow_ne_zero _ (mul_ne_zero hf
    (pow_ne_zero _ hb))) hb), ← ht, mul_pow, ← pow_mul]
  ring
end Family
end

/-! ## Excluding all possible fifth powers -/

noncomputable section
namespace Family
open WeierstrassCurve WeierstrassCurve.Affine Polynomial
open scoped Classical
set_option maxHeartbeats 1000000
local instance : Fact (Nat.Prime 3) := ⟨by decide⟩
local instance : Fact (Nat.Prime 11) := ⟨by decide⟩
local instance : Fact (Nat.Prime 13) := ⟨by decide⟩
local instance : Fact (Nat.Prime 191) := ⟨by norm_num⟩
local instance : NeZero (2:ZMod 3) := ⟨by decide⟩
local instance : NeZero (2:ZMod 11) := ⟨by decide⟩
local instance : NeZero (2:ZMod 13) := ⟨by decide⟩
local instance : NeZero (2:ZMod 191) := ⟨by decide⟩

lemma A_units {j : ℕ} (hc : j.Coprime 6) :
    (A j : ZMod 3) ≠ 0 ∧ (A j : ZMod 13) ≠ 0 := by
  obtain ⟨hb,ht⟩ := threeZero hc b3 (by decide)
  obtain ⟨hb',ht'⟩ := threeZero hc b13 (by decide)
  rw [A_eval hb, A_eval hb', ht, ht']
  exact ⟨mul_ne_zero f3 (pow_ne_zero _ hb),mul_ne_zero f13 (pow_ne_zero _ hb')⟩

lemma A_eleven {j : ℕ} (hc : j.Coprime 6) : (A j : ZMod 11)^2 = 1 := by
  have hcm : Nat.Coprime (j%6) 6 := by
    rw [Nat.coprime_iff_gcd_eq_one, ← Nat.gcd_rec]
    exact hc.symm
  obtain ⟨hb,hf⟩ := table11 _ (Nat.mod_lt _ (by decide)) hcm
  obtain ⟨hn,e⟩ := per (j:=j) b11 hb
  have huv : B (ZMod 11) j ^ 10 = 1 := ZMod.pow_card_sub_one_eq_one hn
  rw [A_eval hn, e, mul_pow, ← pow_mul, show 14280*2 = 10*2856 by decide, pow_mul, huv,
      one_pow, mul_one]
  exact hf

lemma A_191 {j : ℕ} (hc : j.Coprime 6) :
    (A j : ZMod 191)^38 ≠ 1 ∧ (A j : ZMod 191) ≠ 0 := by
  have ho : Odd (j%32) := by
    rw [Nat.odd_iff, Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 32), ← Nat.odd_iff]
    exact Nat.coprime_two_right.mp (Nat.Coprime.coprime_dvd_right (by decide) hc)
  obtain ⟨hb,hf,hz⟩ := table191 _ (Nat.mod_lt _ (by decide)) ho
  obtain ⟨hn,e⟩ := per (j:=j) b191 hb
  have huv : B (ZMod 191) j ^ 190 = 1 := ZMod.pow_card_sub_one_eq_one hn
  rw [A_eval hn, e, mul_pow, ← pow_mul, show 14280*38 = 190*2856 by decide, pow_mul, huv,
      one_pow, mul_one]
  exact ⟨hf,mul_ne_zero hz (pow_ne_zero _ hn)⟩

lemma val_zero {r : ℕ} {a : ℤ} (ha : (a : ZMod r) ≠ 0) : padicValNat r a.natAbs = 0 :=
  padicValNat.eq_zero_of_not_dvd fun hd =>
    ha ((ZMod.intCast_zmod_eq_zero_iff_dvd a r).mpr (Int.natCast_dvd.mpr hd))

theorem prime_step {j : ℕ} (hc : j.Coprime 6) :
    ∃ r : ℕ, r.Prime ∧ r ≠ 2 ∧ r ≠ 3 ∧ r ≠ 13 ∧ ¬ 5 ∣ padicValNat r (A j).natAbs := by
  obtain ⟨h3,h13⟩ := A_units hc
  obtain ⟨h1,h2⟩ := A_191 hc
  obtain ⟨r,hr,hn,he⟩ := fifth_prime _ (A_eleven hc) h1 h2
  refine ⟨r,hr,hn,?_,?_,he⟩
  · rintro rfl; exact he (by rw [val_zero h3]; exact dvd_zero _)
  · rintro rfl; exact he (by rw [val_zero h13]; exact dvd_zero _)

end Family
end

/-! ## The unconditional theorem and its interpretation as point coordinates -/

noncomputable section
namespace Family
open WeierstrassCurve WeierstrassCurve.Affine
open scoped Classical
set_option maxHeartbeats 950000

theorem noZeroCast {r : ℕ} [Fact r.Prime] {a : ℤ} (h : (a : ZMod r) ≠ 0) :
    (a : ℚ) ≠ 0 := by
  intro he
  have hx : a = 0 := by exact_mod_cast he
  exact h (by rw [hx, Int.cast_zero])

theorem at_root {j r : ℕ} [hr : Fact r.Prime] (h2 : r ≠ 2) (h13 : r ≠ 13)
    (hj : 0 < j) (hnz : A j ≠ 0) (ha : (A j : ZMod r) = 0) :
    padicValRat r (T ℚ (169*j)) = -2 * (padicValNat r (A j).natAbs : ℤ) ∧
    13^(padicValNat 13 j+1) ≤ 2*r+1 := by
  have h2' : ¬r ∣ 2 := mt (Nat.prime_dvd_prime_iff_eq hr.out (by decide)).mp h2
  haveI : NeZero (2:ZMod r) := ⟨by
    simpa using (mt (CharP.cast_eq_zero_iff (ZMod r) r 2).mp h2')⟩
  have hb : B (ZMod r) j ≠ 0 := by
    intro hb0
    have h13' : ¬ r ∣ 13 := mt (Nat.prime_dvd_prime_iff_eq hr.out (by decide)).mp h13
    have h169 : (169:ZMod r) ≠ 0 := by
      have hn : ¬ r ∣ 169 := fun he => h13' (hr.out.dvd_of_dvd_pow (n:=2) he)
      simpa using (mt (CharP.cast_eq_zero_iff (ZMod r) r 169).mp hn)
    rw [A_infty hb0] at ha
    exact mul_ne_zero h169 (pow_ne_zero _ (B_C_ne hj hb0)) ha
  rw [A_eval hb] at ha
  have hf := (mul_eq_zero.mp ha).resolve_right (pow_ne_zero _ hb)
  obtain ⟨hg,lo⟩ := root_bound hj hb hf
  have hz : (G j : ZMod r) ≠ 0 := by
    rw [G_eval hb]; exact mul_ne_zero hg (pow_ne_zero _ hb)
  have hd : (xDen j : ZMod r) ≠ 0 := by rwa [cast_den]
  have hn : (A j : ℚ) ≠ 0 := by exact_mod_cast hnz
  refine ⟨?_,lo⟩
  rw [Tcomp (nontorsion j hj) hnz,
    padicValRat.div (noZeroCast hz) (mul_ne_zero (pow_ne_zero _ hn) (noZeroCast hd)),
    padicValRat.mul (pow_ne_zero _ hn) (noZeroCast hd), padicValRat.pow,
    padicValRat.of_int, padicValRat.of_int, padicValRat.of_int]
  simp only [padicValInt, val_zero hd, val_zero hz]
  push_cast
  ring

/-- Both bounds and the nondivisibility are for the very same rational prime. -/
def Simultaneous (m r : ℕ) : Prop :=
  r.Prime ∧ r ≠ 2 ∧ r ≠ 3 ∧ r ≠ 13 ∧ 13^(padicValNat 13 m-1) ≤ 2*r+1 ∧
  padicValRat r (T ℚ m) < 0 ∧
  padicValRat r (J (T ℚ m)) = 3 * padicValRat r (T ℚ m) ∧
  padicValRat r (J (T ℚ m)) < 0 ∧ ¬ (5:ℤ) ∣ padicValRat r (J (T ℚ m))

theorem simultaneous_of_factor {j r : ℕ} (hj : 0 < j) (hr : r.Prime)
    (h2 : r ≠ 2) (h3 : r ≠ 3) (h13 : r ≠ 13)
    (he : ¬ 5 ∣ padicValNat r (A j).natAbs) : Simultaneous (169*j) r := by
  haveI : Fact r.Prime := ⟨hr⟩
  haveI : Fact (Nat.Prime 13) := ⟨by decide⟩
  have hnz : A j ≠ 0 := by
    intro e; exact he (by rw [e,Int.natAbs_zero,padicValNat_zero_right]; exact dvd_zero _)
  have ha : (A j : ZMod r) = 0 := by
    by_contra hh
    exact he (by rw [val_zero hh]; exact dvd_zero _)
  obtain ⟨hv,lo⟩ := at_root h2 h13 hj hnz ha
  have ht : padicValRat r (T ℚ (169*j)) < 0 := by omega
  have hJ := jval h2 _ ht
  refine ⟨hr,h2,h3,h13,?_,ht,hJ,by omega,by omega⟩
  have hw : padicValNat 13 169 = 2 := padicValNat.prime_pow (p:=13) 2
  rw [padicValNat.mul (by decide) hj.ne',hw,show 2+padicValNat 13 j-1 = padicValNat 13 j+1 by omega]
  exact lo

theorem family_prime (m : ℕ) (hm : 0 < m) (hc : m.Coprime 6) (hw : 2 ≤ padicValNat 13 m) :
    ∃ r : ℕ, Simultaneous m r := by
  haveI : Fact (Nat.Prime 13) := ⟨by decide⟩
  have hd : 169 ∣ m := (padicValNat_dvd_iff_le hm.ne').mpr hw
  obtain ⟨j,rfl⟩ := hd
  obtain ⟨r,hr,h2,h3,h13,he⟩ := prime_step (Nat.coprime_mul_iff_left.mp hc).2
  exact ⟨r, simultaneous_of_factor (by omega) hr h2 h3 h13 he⟩

theorem family_explicit (m : ℕ) (hm : 0 < m) (hc : m.Coprime 6) (hw : 2 ≤ padicValNat 13 m) :
    ∃ r : ℕ, r.Prime ∧ r ≠ 2 ∧ r ≠ 3 ∧ r ≠ 13 ∧ 13^(padicValNat 13 m-1) ≤ 2*r+1 ∧
      padicValRat r (T ℚ m) < 0 ∧
      padicValRat r (J (T ℚ m)) = 3 * padicValRat r (T ℚ m) ∧
      padicValRat r (J (T ℚ m)) < 0 ∧ ¬ (5:ℤ) ∣ padicValRat r (J (T ℚ m)) :=
  family_prime m hm hc hw

/-- The t used in the conclusion is the actual first coordinate of [m]P
for either square root, in every characteristic-zero field containing it. -/
theorem point_coordinates {K : Type} [Field K] [CharZero K] (y : K)
    (hy : y^2 = 474553) (m : ℕ) (hm : 0 < m) :
    ∃ (h : (curve K).toAffine.Nonsingular 78 y) (Y : K)
      (hY : (curve K).toAffine.Nonsingular (T ℚ m : K) Y),
      m • Point.some 78 y h = Point.some _ Y hY := by
  have h := base_ns (y:=y) (by rw [hy]; norm_num)
  have hm' : B K m ≠ 0 := by
    rw [← map_B (Rat.castHom K)]
    exact (map_ne_zero_iff _ (Rat.castHom K).injective).mpr (nontorsion _ hm)
  refine ⟨h,?_⟩
  rw [show (T ℚ m : K) = T K m from map_T (Rat.castHom K) m]
  exact mul_T h m hm'

/-- Original progression from §1, without any initial-theta assumption. -/
theorem progression {n b : ℕ} (hn : n ≠ 0) (hb : 0 < b)
    (h18 : b % 18 = 1) (h13 : ¬13 ∣ b) :
    ∃ r : ℕ, Simultaneous (mIndex n b) r ∧ 13^(3*n) < r := by
  obtain ⟨hp,hc,hw,hv,_⟩ := index_conditions hn hb h18 h13
  obtain ⟨r,H⟩ := family_prime _ hp hc hw
  have Hlo := H.2.2.2.2.1
  rw [hv] at Hlo
  exact ⟨r,H,index_bound hn Hlo⟩

end Family
end

#print axioms Family.smulZero
#print axioms Family.smulAffine
#print axioms Family.noCommon
#print axioms Family.table11
#print axioms Family.table191
#print axioms Family.order11
#print axioms Family.order191
#print axioms Family.nontorsion
#print axioms Family.df
#print axioms Family.lf
#print axioms Family.Tcomp
#print axioms Family.threeZero
#print axioms Family.A_units
#print axioms Family.fifth_prime
#print axioms Family.prime_step
#print axioms Family.root_bound
#print axioms Family.at_root
#print axioms Family.jval
#print axioms Family.E_elliptic
#print axioms Family.E_j
#print axioms Family.point_coordinates
#print axioms Family.family_explicit
#print axioms Family.progression

/-! ## Relating the integral proof to the rational A of §2 -/

noncomputable section
namespace Family
open WeierstrassCurve WeierstrassCurve.Affine
open scoped Classical
set_option maxHeartbeats 1000000

/-- The rational A of the manuscript (before clearing denominators). -/
def rawA (j : ℕ) : ℚ := (f ℚ).eval (T ℚ j)

lemma degree13 : ((curve ℤ).preΨ' 13).natDegree = 84 := by
  rw [natDegree_preΨ' _ (by norm_num : ((13:ℕ) : ℤ) ≠ 0)]
  decide

lemma rawA_formula {j : ℕ} (hj : 0 < j) :
    (A j : ℚ) = rawA j * (xDen j : ℚ)^14280 := by
  rw [cast_den]; exact A_eval (nontorsion _ hj)

theorem rawA_nonzero {j : ℕ} (hj : 0 < j) (hc : j.Coprime 6) : rawA j ≠ 0 := by
  intro he
  have hz := rawA_formula hj
  rw [he, zero_mul] at hz
  exact noZeroCast (A_units hc).1 hz

theorem rawA_val {j r : ℕ} [Fact r.Prime] (hj : 0 < j) (hc : j.Coprime 6) :
    (padicValNat r (A j).natAbs : ℤ) = padicValRat r (rawA j) +
      14280 * padicValRat r (xDen j : ℚ) := by
  have hz : (xDen j : ℚ) ≠ 0 := by rw [cast_den]; exact nontorsion _ hj
  have hh := congrArg (padicValRat r) (rawA_formula hj)
  rw [padicValRat.of_int, padicValRat.mul (rawA_nonzero hj hc) (pow_ne_zero _ hz), padicValRat.pow] at hh
  simpa only [padicValInt,Nat.cast_ofNat] using hh

local instance : Fact (Nat.Prime 3) := ⟨by decide⟩
local instance : Fact (Nat.Prime 13) := ⟨by decide⟩
local instance : NeZero (2:ZMod 3) := ⟨by decide⟩
local instance : NeZero (2:ZMod 13) := ⟨by decide⟩

theorem rawA_units {j : ℕ} (hj : 0 < j) (hc : j.Coprime 6) :
    padicValRat 3 (rawA j) = 0 ∧ padicValRat 13 (rawA j) = 0 := by
  have h3 := rawA_val (r:=3) hj hc
  have h13 := rawA_val (r:=13) hj hc
  have hu3 : (xDen j : ZMod 3) ≠ 0 := by
    rw [cast_den]; exact (threeZero hc b3 (by decide)).1
  have hu13 : (xDen j : ZMod 13) ≠ 0 := by
    rw [cast_den]; exact (threeZero hc b13 (by decide)).1
  rw [padicValRat.of_int,padicValInt,val_zero hu3,val_zero (A_units hc).1] at h3
  rw [padicValRat.of_int,padicValInt,val_zero hu13,val_zero (A_units hc).2] at h13
  omega

theorem odd_prime_raw {j : ℕ} (hj : 0 < j) (hc : j.Coprime 6) :
    ∃ r : ℕ, r.Prime ∧ r ≠ 2 ∧ r ≠ 3 ∧ r ≠ 13 ∧
    ¬ (5:ℤ) ∣ padicValRat r (rawA j) ∧ Simultaneous (169*j) r := by
  obtain ⟨r,hr,h2,h3,h13,he⟩ := prime_step hc
  haveI : Fact r.Prime := ⟨hr⟩
  have hv := rawA_val (r:=r) hj hc
  exact ⟨r,hr,h2,h3,h13,by omega,simultaneous_of_factor hj hr h2 h3 h13 he⟩
end Family


namespace Family
open WeierstrassCurve WeierstrassCurve.Affine
open scoped Classical

lemma order13_or_169 {F : Type} [Field F] [NeZero (2:F)] {x y : F}
    (h : (curve F).toAffine.Nonsingular x y) (hf : (f F).eval x = 0) :
    addOrderOf (Point.some x y h) = 13 ∨ addOrderOf (Point.some x y h) = 169 := by
  have he : addOrderOf (Point.some x y h) ∣ 169 := by
    rw [addOrderOf_dvd_iff_nsmul_eq_zero, smulZero rfl rfl h, psi169, hf, zero_pow (by decide)]
  have hn : addOrderOf (Point.some x y h) ≠ 1 := by
    intro ht
    have hu := addOrderOf_nsmul_eq_zero (Point.some x y h)
    rw [ht, one_smul] at hu
    exact Point.some_ne_zero h hu
  obtain ⟨k,hk,hke⟩ := (Nat.dvd_prime_pow (by decide : Nat.Prime 13)).mp
    (show addOrderOf (Point.some x y h) ∣ 13^2 from he)
  interval_cases k
  · exact False.elim (hn hke)
  · exact Or.inl hke
  · exact Or.inr hke
end Family
end

/-! ## Calculation modulo the square of the example prime -/

/-! # A completely explicit prime and residue for the first positive shift

All residues are checked by the Lean kernel.  Each row in the computation
below follows from the earlier rows by the normalized division recurrences.
Using the ring modulo r² keeps track of the exact multiplicity at r.
-/
namespace Family

open WeierstrassCurve Polynomial

set_option maxHeartbeats 2500000
set_option maxRecDepth 4096

theorem examplePrime : Nat.Prime 3770051 := by norm_num

private abbrev M := ZMod (3770051^2)

private def cert_sq (x : M) := 4*(x^3+1)
private def cert_u (x : M) : ℕ → M :=
  preNormEDS' ((cert_sq x)^2) (3*x^4 + 12*x) (2*(x^6 + 20*x^3 - 8))
private theorem cert_sq_eq (x : M) : (curve M).Ψ₂Sq.eval x = cert_sq x := by
  simp [Ψ₂Sq, b₂, b₄, b₆, curve, cert_sq]
  ring
private theorem cert_u_eq (x : M) (n : ℕ) : ((curve M).preΨ' n).eval x = cert_u x n := by
  rw [preΨ', ← coe_evalRingHom, map_preNormEDS', coe_evalRingHom, eval_pow, cert_sq_eq]
  unfold cert_u
  congr 1
  · simp only [Ψ₃, b₂, b₄, b₆, b₈, curve, eval_add, eval_mul, eval_ofNat, eval_pow,
      eval_C, eval_X]
    ring
  · simp [preΨ₄, b₂, b₄, b₆, b₈, curve]
    ring

private theorem ev (m : ℕ) {x a b c d e t : M}
    (ha : cert_u x (m+1) = a) (hb : cert_u x (m+2) = b) (hc : cert_u x (m+3) = c)
    (hd : cert_u x (m+4) = d) (he : cert_u x (m+5) = e)
    (ht : b^2*c*e - a*c*d^2 = t) :
    cert_u x (2*(m+3)) = t := by
  calc
    _ = cert_u x (m+2)^2 * cert_u x (m+3) * cert_u x (m+5) - cert_u x (m+1) * cert_u x (m+3) * cert_u x (m+4)^2 :=
      preNormEDS'_even _ _ _ m
    _ = _ := by rw [ha, hb, hc, hd, he, ht]

private theorem od (m : ℕ) {x a b c d t : M}
    (ha : cert_u x (m+1) = a) (hb : cert_u x (m+2) = b) (hc : cert_u x (m+3) = c)
    (hd : cert_u x (m+4) = d)
    (ht : d*b^3*(if Even m then cert_sq x ^ 2 else 1) -
      a*c^3*(if Even m then 1 else cert_sq x ^ 2) = t) :
    cert_u x (2*(m+2)+1) = t := by
  calc
    _ = cert_u x (m+4) * cert_u x (m+2)^3 * (if Even m then cert_sq x ^ 2 else 1) -
      cert_u x (m+1) * cert_u x (m+3)^3 * (if Even m then 1 else cert_sq x ^ 2) :=
      preNormEDS'_odd _ _ _ m
    _ = _ := by rw [ha, hb, hc, hd, ht]

private theorem triple :
    cert_u 78 68106 = 8214276428897 ∧ cert_u 78 68107 = 1954076977065 ∧
    cert_u 78 68108 = 10196817821167 := by
  have h1 : cert_u 78 1 = 1 := by decide +kernel
  have h2 : cert_u 78 2 = 1 := by decide +kernel
  have h3 : cert_u 78 3 = 111046104 := by decide +kernel
  have h4 : cert_u 78 4 = 450418183472 := by decide +kernel
  have h5 : cert_u 78 5 = 406635079071 := od 0 h1 h2 h3 h4 (by decide +kernel)
  have h6 : cert_u 78 6 = 11513681397573 := ev 0 h1 h2 h3 h4 h5 (by decide +kernel)
  have h7 : cert_u 78 7 = 12313656947288 := od 1 h2 h3 h4 h5 (by decide +kernel)
  have h8 : cert_u 78 8 = 6668990383198 := ev 1 h2 h3 h4 h5 h6 (by decide +kernel)
  have h9 : cert_u 78 9 = 8340087914956 := od 2 h3 h4 h5 h6 (by decide +kernel)
  have h10 : cert_u 78 10 = 3755676645944 := ev 2 h3 h4 h5 h6 h7 (by decide +kernel)
  have h11 : cert_u 78 11 = 9256932294963 := od 3 h4 h5 h6 h7 (by decide +kernel)
  have h12 : cert_u 78 12 = 7817830480154 := ev 3 h4 h5 h6 h7 h8 (by decide +kernel)
  have h13 : cert_u 78 13 = 1730656662970 := od 4 h5 h6 h7 h8 (by decide +kernel)
  have h14 : cert_u 78 14 = 3909649875621 := ev 4 h5 h6 h7 h8 h9 (by decide +kernel)
  have h15 : cert_u 78 15 = 11483837176496 := od 5 h6 h7 h8 h9 (by decide +kernel)
  have h16 : cert_u 78 16 = 13616636392645 := ev 5 h6 h7 h8 h9 h10 (by decide +kernel)
  have h17 : cert_u 78 17 = 2061552242670 := od 6 h7 h8 h9 h10 (by decide +kernel)
  have h18 : cert_u 78 18 = 6639701356695 := ev 6 h7 h8 h9 h10 h11 (by decide +kernel)
  have h19 : cert_u 78 19 = 49042529389 := od 7 h8 h9 h10 h11 (by decide +kernel)
  have h20 : cert_u 78 20 = 7894267704112 := ev 7 h8 h9 h10 h11 h12 (by decide +kernel)
  have h30 : cert_u 78 30 = 12866655882361 := ev 12 h13 h14 h15 h16 h17 (by decide +kernel)
  have h31 : cert_u 78 31 = 3305697719861 := od 13 h14 h15 h16 h17 (by decide +kernel)
  have h32 : cert_u 78 32 = 4420395130670 := ev 13 h14 h15 h16 h17 h18 (by decide +kernel)
  have h33 : cert_u 78 33 = 7171367000779 := od 14 h15 h16 h17 h18 (by decide +kernel)
  have h34 : cert_u 78 34 = 3859797462780 := ev 14 h15 h16 h17 h18 h19 (by decide +kernel)
  have h35 : cert_u 78 35 = 8416016687733 := od 15 h16 h17 h18 h19 (by decide +kernel)
  have h36 : cert_u 78 36 = 6843478888991 := ev 15 h16 h17 h18 h19 h20 (by decide +kernel)
  have h37 : cert_u 78 37 = 5580392597926 := od 16 h17 h18 h19 h20 (by decide +kernel)
  have h63 : cert_u 78 63 = 6805231244064 := od 29 h30 h31 h32 h33 (by decide +kernel)
  have h64 : cert_u 78 64 = 2282540902464 := ev 29 h30 h31 h32 h33 h34 (by decide +kernel)
  have h65 : cert_u 78 65 = 3413798908318 := od 30 h31 h32 h33 h34 (by decide +kernel)
  have h66 : cert_u 78 66 = 9373623558240 := ev 30 h31 h32 h33 h34 h35 (by decide +kernel)
  have h67 : cert_u 78 67 = 12914284525502 := od 31 h32 h33 h34 h35 (by decide +kernel)
  have h68 : cert_u 78 68 = 584258736959 := ev 31 h32 h33 h34 h35 h36 (by decide +kernel)
  have h69 : cert_u 78 69 = 6534766313738 := od 32 h33 h34 h35 h36 (by decide +kernel)
  have h70 : cert_u 78 70 = 13417442120568 := ev 32 h33 h34 h35 h36 h37 (by decide +kernel)
  have h130 : cert_u 78 130 = 2009359849848 := ev 62 h63 h64 h65 h66 h67 (by decide +kernel)
  have h131 : cert_u 78 131 = 10352816686501 := od 63 h64 h65 h66 h67 (by decide +kernel)
  have h132 : cert_u 78 132 = 6551562243950 := ev 63 h64 h65 h66 h67 h68 (by decide +kernel)
  have h133 : cert_u 78 133 = 11269200025859 := od 64 h65 h66 h67 h68 (by decide +kernel)
  have h134 : cert_u 78 134 = 12524574736006 := ev 64 h65 h66 h67 h68 h69 (by decide +kernel)
  have h135 : cert_u 78 135 = 3757075789637 := od 65 h66 h67 h68 h69 (by decide +kernel)
  have h136 : cert_u 78 136 = 3517991987656 := ev 65 h66 h67 h68 h69 h70 (by decide +kernel)
  have h137 : cert_u 78 137 = 2934120431303 := od 66 h67 h68 h69 h70 (by decide +kernel)
  have h263 : cert_u 78 263 = 1173677443254 := od 129 h130 h131 h132 h133 (by decide +kernel)
  have h264 : cert_u 78 264 = 7700862774533 := ev 129 h130 h131 h132 h133 h134 (by decide +kernel)
  have h265 : cert_u 78 265 = 2436330828397 := od 130 h131 h132 h133 h134 (by decide +kernel)
  have h266 : cert_u 78 266 = 1916083567028 := ev 130 h131 h132 h133 h134 h135 (by decide +kernel)
  have h267 : cert_u 78 267 = 1307402341505 := od 131 h132 h133 h134 h135 (by decide +kernel)
  have h268 : cert_u 78 268 = 9810475511496 := ev 131 h132 h133 h134 h135 h136 (by decide +kernel)
  have h269 : cert_u 78 269 = 7574833477432 := od 132 h133 h134 h135 h136 (by decide +kernel)
  have h270 : cert_u 78 270 = 11400624074987 := ev 132 h133 h134 h135 h136 h137 (by decide +kernel)
  have h529 : cert_u 78 529 = 13795527433603 := od 262 h263 h264 h265 h266 (by decide +kernel)
  have h530 : cert_u 78 530 = 2912459869879 := ev 262 h263 h264 h265 h266 h267 (by decide +kernel)
  have h531 : cert_u 78 531 = 3968125462664 := od 263 h264 h265 h266 h267 (by decide +kernel)
  have h532 : cert_u 78 532 = 5397633166273 := ev 263 h264 h265 h266 h267 h268 (by decide +kernel)
  have h533 : cert_u 78 533 = 5058581359117 := od 264 h265 h266 h267 h268 (by decide +kernel)
  have h534 : cert_u 78 534 = 771897726263 := ev 264 h265 h266 h267 h268 h269 (by decide +kernel)
  have h535 : cert_u 78 535 = 75552369356 := od 265 h266 h267 h268 h269 (by decide +kernel)
  have h536 : cert_u 78 536 = 4909534719133 := ev 265 h266 h267 h268 h269 h270 (by decide +kernel)
  have h1061 : cert_u 78 1061 = 3396897695626 := od 528 h529 h530 h531 h532 (by decide +kernel)
  have h1062 : cert_u 78 1062 = 5105391289070 := ev 528 h529 h530 h531 h532 h533 (by decide +kernel)
  have h1063 : cert_u 78 1063 = 5848087567496 := od 529 h530 h531 h532 h533 (by decide +kernel)
  have h1064 : cert_u 78 1064 = 13313014104586 := ev 529 h530 h531 h532 h533 h534 (by decide +kernel)
  have h1065 : cert_u 78 1065 = 3796140132927 := od 530 h531 h532 h533 h534 (by decide +kernel)
  have h1066 : cert_u 78 1066 = 11119678178499 := ev 530 h531 h532 h533 h534 h535 (by decide +kernel)
  have h1067 : cert_u 78 1067 = 6966169554250 := od 531 h532 h533 h534 h535 (by decide +kernel)
  have h1068 : cert_u 78 1068 = 4064427136796 := ev 531 h532 h533 h534 h535 h536 (by decide +kernel)
  have h2125 : cert_u 78 2125 = 13244588622422 := od 1060 h1061 h1062 h1063 h1064 (by decide +kernel)
  have h2126 : cert_u 78 2126 = 4068585314149 := ev 1060 h1061 h1062 h1063 h1064 h1065 (by decide +kernel)
  have h2127 : cert_u 78 2127 = 13543523521288 := od 1061 h1062 h1063 h1064 h1065 (by decide +kernel)
  have h2128 : cert_u 78 2128 = 7823827817362 := ev 1061 h1062 h1063 h1064 h1065 h1066 (by decide +kernel)
  have h2129 : cert_u 78 2129 = 7696865777399 := od 1062 h1063 h1064 h1065 h1066 (by decide +kernel)
  have h2130 : cert_u 78 2130 = 10213345957987 := ev 1062 h1063 h1064 h1065 h1066 h1067 (by decide +kernel)
  have h2131 : cert_u 78 2131 = 789791068917 := od 1063 h1064 h1065 h1066 h1067 (by decide +kernel)
  have h2132 : cert_u 78 2132 = 5765177900355 := ev 1063 h1064 h1065 h1066 h1067 h1068 (by decide +kernel)
  have h4253 : cert_u 78 4253 = 11865929984389 := od 2124 h2125 h2126 h2127 h2128 (by decide +kernel)
  have h4254 : cert_u 78 4254 = 12730288146937 := ev 2124 h2125 h2126 h2127 h2128 h2129 (by decide +kernel)
  have h4255 : cert_u 78 4255 = 642482766243 := od 2125 h2126 h2127 h2128 h2129 (by decide +kernel)
  have h4256 : cert_u 78 4256 = 4094888012402 := ev 2125 h2126 h2127 h2128 h2129 h2130 (by decide +kernel)
  have h4257 : cert_u 78 4257 = 5938719395934 := od 2126 h2127 h2128 h2129 h2130 (by decide +kernel)
  have h4258 : cert_u 78 4258 = 3594041966999 := ev 2126 h2127 h2128 h2129 h2130 h2131 (by decide +kernel)
  have h4259 : cert_u 78 4259 = 5704433259501 := od 2127 h2128 h2129 h2130 h2131 (by decide +kernel)
  have h4260 : cert_u 78 4260 = 670779474345 := ev 2127 h2128 h2129 h2130 h2131 h2132 (by decide +kernel)
  have h8510 : cert_u 78 8510 = 14091207150854 := ev 4252 h4253 h4254 h4255 h4256 h4257 (by decide +kernel)
  have h8511 : cert_u 78 8511 = 8334098501846 := od 4253 h4254 h4255 h4256 h4257 (by decide +kernel)
  have h8512 : cert_u 78 8512 = 13999046787935 := ev 4253 h4254 h4255 h4256 h4257 h4258 (by decide +kernel)
  have h8513 : cert_u 78 8513 = 8136840816704 := od 4254 h4255 h4256 h4257 h4258 (by decide +kernel)
  have h8514 : cert_u 78 8514 = 3540870632759 := ev 4254 h4255 h4256 h4257 h4258 h4259 (by decide +kernel)
  have h8515 : cert_u 78 8515 = 1460483657517 := od 4255 h4256 h4257 h4258 h4259 (by decide +kernel)
  have h8516 : cert_u 78 8516 = 6989973390175 := ev 4255 h4256 h4257 h4258 h4259 h4260 (by decide +kernel)
  have h8517 : cert_u 78 8517 = 6251104265992 := od 4256 h4257 h4258 h4259 h4260 (by decide +kernel)
  have h17024 : cert_u 78 17024 = 11194446325307 := ev 8509 h8510 h8511 h8512 h8513 h8514 (by decide +kernel)
  have h17025 : cert_u 78 17025 = 11563007806354 := od 8510 h8511 h8512 h8513 h8514 (by decide +kernel)
  have h17026 : cert_u 78 17026 = 12757096815494 := ev 8510 h8511 h8512 h8513 h8514 h8515 (by decide +kernel)
  have h17027 : cert_u 78 17027 = 9053733566025 := od 8511 h8512 h8513 h8514 h8515 (by decide +kernel)
  have h17028 : cert_u 78 17028 = 5826593764752 := ev 8511 h8512 h8513 h8514 h8515 h8516 (by decide +kernel)
  have h17029 : cert_u 78 17029 = 12517415972766 := od 8512 h8513 h8514 h8515 h8516 (by decide +kernel)
  have h17030 : cert_u 78 17030 = 688356775805 := ev 8512 h8513 h8514 h8515 h8516 h8517 (by decide +kernel)
  have h34051 : cert_u 78 34051 = 6638249920525 := od 17023 h17024 h17025 h17026 h17027 (by decide +kernel)
  have h34052 : cert_u 78 34052 = 8160275481879 := ev 17023 h17024 h17025 h17026 h17027 h17028 (by decide +kernel)
  have h34053 : cert_u 78 34053 = 1651938282961 := od 17024 h17025 h17026 h17027 h17028 (by decide +kernel)
  have h34054 : cert_u 78 34054 = 11843042066081 := ev 17024 h17025 h17026 h17027 h17028 h17029 (by decide +kernel)
  have h34055 : cert_u 78 34055 = 5140782268796 := od 17025 h17026 h17027 h17028 h17029 (by decide +kernel)
  have h34056 : cert_u 78 34056 = 12268756626598 := ev 17025 h17026 h17027 h17028 h17029 h17030 (by decide +kernel)
  have h68106 : cert_u 78 68106 = 8214276428897 := ev 34050 h34051 h34052 h34053 h34054 h34055 (by decide +kernel)
  have h68107 : cert_u 78 68107 = 1954076977065 := od 34051 h34052 h34053 h34054 h34055 (by decide +kernel)
  have h68108 : cert_u 78 68108 = 10196817821167 := ev 34051 h34052 h34053 h34054 h34055 h34056 (by decide +kernel)
  exact ⟨h68106,h68107,h68108⟩

private theorem denOdd (n : ℕ) (hn : ¬Even n) :
    (xDen n : M) = cert_u 78 n ^ 2 := by
  change Int.castRingHom M _ = _
  rw [xDen, ← eval_map_apply, ← map_ΨSq, map_curve, map_ofNat,
    ΨSq_ofNat, if_neg hn, mul_one, eval_pow, cert_u_eq]

private theorem numOdd (n : ℕ) (hn : Even n) :
    (xNum (n+1) : M) = 78 * cert_u 78 (n+1)^2 - cert_u 78 (n+2) * cert_u 78 n * cert_sq 78 := by
  change Int.castRingHom M _ = _
  rw [xNum, ← eval_map_apply, ← map_Φ, map_curve, map_ofNat,
    Nat.cast_add_one, Φ_ofNat, if_pos hn, if_pos hn, mul_one]
  simp only [eval_sub, eval_mul, eval_pow, eval_X, cert_u_eq, cert_sq_eq]

private theorem den2 : (xDen 68107 : M) = 3259922287631 :=
  (denOdd 68107 (by decide +kernel)).trans <| (congrArg (· ^ 2) triple.2.1).trans
    (by decide +kernel)

theorem exampleDen : (xDen 68107 : ZMod 3770051) ≠ 0 := by
  have h := congrArg (ZMod.castHom (show 3770051 ∣ 3770051^2 by exact dvd_pow_self _ (by decide))
    (ZMod 3770051)) den2
  rw [map_intCast, map_ofNat] at h
  rw [h]
  decide +kernel

theorem exampleCoord : (xNum 68107 : ZMod (3770051^2)) =
    9920709833069 * (xDen 68107 : ZMod (3770051^2)) := by
  refine (numOdd 68106 (by decide +kernel)).trans ?_
  change 78 * cert_u 78 68107^2 - cert_u 78 68108 * cert_u 78 68106 * cert_sq 78 = _
  rw [triple.2.1, triple.2.2, triple.1, den2]
  decide +kernel

theorem exampleResidue : (f (ZMod (3770051^2))).eval 9920709833069 = 3099925 * 3770051 := by
  rw [f, cert_u_eq]
  have h1 : cert_u 9920709833069 1 = 1 := by decide +kernel
  have h2 : cert_u 9920709833069 2 = 1 := by decide +kernel
  have h3 : cert_u 9920709833069 3 = 2495663451671 := by decide +kernel
  have h4 : cert_u 9920709833069 4 = 6279150998314 := by decide +kernel
  have h5 : cert_u 9920709833069 5 = 12132123402870 := od 0 h1 h2 h3 h4 (by decide +kernel)
  have h6 : cert_u 9920709833069 6 = 9770353663951 := ev 0 h1 h2 h3 h4 h5 (by decide +kernel)
  have h7 : cert_u 9920709833069 7 = 1283210026295 := od 1 h2 h3 h4 h5 (by decide +kernel)
  have h8 : cert_u 9920709833069 8 = 2494242609334 := ev 1 h2 h3 h4 h5 h6 (by decide +kernel)
  have h9 : cert_u 9920709833069 9 = 12009185496208 := od 2 h3 h4 h5 h6 (by decide +kernel)
  have h10 : cert_u 9920709833069 10 = 861306679777 := ev 2 h3 h4 h5 h6 h7 (by decide +kernel)
  have h11 : cert_u 9920709833069 11 = 3196794663879 := od 3 h4 h5 h6 h7 (by decide +kernel)
  have h12 : cert_u 9920709833069 12 = 415847821863 := ev 3 h4 h5 h6 h7 h8 (by decide +kernel)
  have h13 : cert_u 9920709833069 13 = 7297921463862 := od 4 h5 h6 h7 h8 (by decide +kernel)
  have h14 : cert_u 9920709833069 14 = 11468262670922 := ev 4 h5 h6 h7 h8 h9 (by decide +kernel)
  have h18 : cert_u 9920709833069 18 = 9539358099537 := ev 6 h7 h8 h9 h10 h11 (by decide +kernel)
  have h19 : cert_u 9920709833069 19 = 6712858545196 := od 7 h8 h9 h10 h11 (by decide +kernel)
  have h20 : cert_u 9920709833069 20 = 2653814512595 := ev 7 h8 h9 h10 h11 h12 (by decide +kernel)
  have h21 : cert_u 9920709833069 21 = 6003897252587 := od 8 h9 h10 h11 h12 (by decide +kernel)
  have h22 : cert_u 9920709833069 22 = 1654403762919 := ev 8 h9 h10 h11 h12 h13 (by decide +kernel)
  have h23 : cert_u 9920709833069 23 = 6082437019955 := od 9 h10 h11 h12 h13 (by decide +kernel)
  have h24 : cert_u 9920709833069 24 = 8647148404072 := ev 9 h10 h11 h12 h13 h14 (by decide +kernel)
  have h40 : cert_u 9920709833069 40 = 12029689198431 := ev 17 h18 h19 h20 h21 h22 (by decide +kernel)
  have h41 : cert_u 9920709833069 41 = 26742084992 := od 18 h19 h20 h21 h22 (by decide +kernel)
  have h42 : cert_u 9920709833069 42 = 6923822575618 := ev 18 h19 h20 h21 h22 h23 (by decide +kernel)
  have h43 : cert_u 9920709833069 43 = 13711834713616 := od 19 h20 h21 h22 h23 (by decide +kernel)
  have h44 : cert_u 9920709833069 44 = 10755896453803 := ev 19 h20 h21 h22 h23 h24 (by decide +kernel)
  have h45 : cert_u 9920709833069 45 = 12202504393240 := od 20 h21 h22 h23 h24 (by decide +kernel)
  have h83 : cert_u 9920709833069 83 = 4348248315714 := od 39 h40 h41 h42 h43 (by decide +kernel)
  have h84 : cert_u 9920709833069 84 = 10472366380706 := ev 39 h40 h41 h42 h43 h44 (by decide +kernel)
  have h85 : cert_u 9920709833069 85 = 12909623673889 := od 40 h41 h42 h43 h44 (by decide +kernel)
  have h86 : cert_u 9920709833069 86 = 12503972970282 := ev 40 h41 h42 h43 h44 h45 (by decide +kernel)
  have h169 : cert_u 9920709833069 169 = 11686875346175 := od 82 h83 h84 h85 h86 (by decide +kernel)
  rw [h169]
  decide +kernel
end Family

/-! ## Exact orders of the two poles in §4 -/

noncomputable section
namespace Family
open Polynomial
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096

-- This step works over Z/(r²), which is not a field.
theorem homogen_at {R : Type} [CommRing R] (P : Polynomial ℤ) (x z : ℤ) (t : R)
    (ht : (x:R) = t * (z:R)) :
    (homogen P x z : R) = (P.map (Int.castRingHom R)).eval t * (z:R)^P.natDegree := by
  rw [homogen, Int.cast_sum, eval_map, eval₂_eq_sum_range, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i hi => ?_
  have h := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  simp only [Int.cast_mul, Int.cast_pow, Int.coe_castRingHom, ht, mul_pow]
  rw [← mul_assoc _ (t^i),mul_assoc _ ((z:R)^i),← pow_add,Nat.add_sub_of_le h]

lemma square_unit {p : ℕ} (hp : p.Prime) (z : ℤ) (hz : (z : ZMod p) ≠ 0) :
    IsUnit (z : ZMod (p^2)) := by
  have h : ¬p ∣ z.natAbs := fun hd =>
    hz ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (Int.natCast_dvd.mpr hd))
  have hu := (ZMod.isUnit_iff_coprime z.natAbs (p^2)).mpr
    ((hp.coprime_iff_not_dvd.mpr h).symm.pow_right 2)
  rcases Int.natAbs_eq z with he|he
  · rw [he, Int.cast_natCast]; exact hu
  · rw [he, Int.cast_neg, Int.cast_natCast]; exact hu.neg

theorem sample_order : padicValNat 3770051 (A 68107).natAbs = 1 := by
  haveI : Fact (Nat.Prime 3770051) := ⟨examplePrime⟩
  have ha : (A 68107 : ZMod (3770051^2)) =
      (3099925 * 3770051) * (xDen 68107 : ZMod (3770051^2))^14280 := by
    rw [A, homogen_at (f ℤ) _ _ _ exampleCoord, map_f, exampleResidue, df]
  have hn : ¬3770051^2 ∣ (A 68107).natAbs := by
    rw [← Int.natCast_dvd, ← ZMod.intCast_zmod_eq_zero_iff_dvd, ha,
      ((square_unit examplePrime _ exampleDen).pow 14280).mul_left_eq_zero]
    decide +kernel
  have h0 : (A 68107).natAbs ≠ 0 := fun he => hn (he.symm ▸ dvd_zero _)
  have hd : 3770051^1 ∣ (A 68107).natAbs := by
    rw [pow_one, ← Int.natCast_dvd, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
    have he := congrArg (ZMod.castHom (show 3770051 ∣ 3770051^2 by exact dvd_pow_self _ (by decide))
      (ZMod 3770051)) ha
    rw [map_intCast, map_mul, map_mul, map_ofNat, map_ofNat,
      show (3770051:ZMod 3770051) = 0 by exact CharP.cast_eq_zero _ _, mul_zero, zero_mul] at he
    exact he
  rw [padicValNat_dvd_iff_le h0] at hn hd
  omega

theorem sample :
    mIndex 1 1 = 11510083 ∧ Simultaneous 11510083 3770051 ∧
    padicValRat 3770051 (T ℚ 11510083) = -2 ∧
    padicValRat 3770051 (J (T ℚ 11510083)) = -6 := by
  haveI : Fact (Nat.Prime 3770051) := ⟨examplePrime⟩
  have ha : A 68107 ≠ 0 := by
    have hh := sample_order
    intro h; rw [h,Int.natAbs_zero,padicValNat_zero_right] at hh; exact Nat.zero_ne_one hh
  have hz : (A 68107 : ZMod 3770051) = 0 := by
    by_contra he
    have hh := val_zero he
    rw [sample_order] at hh
    exact Nat.one_ne_zero hh
  have hs := simultaneous_of_factor (j:=68107) (by decide) examplePrime (by decide)
    (by decide) (by decide) (by rw [sample_order]; decide)
  have ht := (at_root (by decide : 3770051 ≠ 2) (by decide) (by decide) ha hz).1
  rw [sample_order, show 169*68107 = 11510083 by decide] at ht
  rw [show 169*68107 = 11510083 by decide] at hs
  refine ⟨by decide, hs, ht, ?_⟩
  rw [hs.2.2.2.2.2.2.1, ht]
  norm_num
end Family
end
#print axioms Family.degree13
#print axioms Family.rawA_val
#print axioms Family.rawA_nonzero
#print axioms Family.rawA_units
#print axioms Family.odd_prime_raw
#print axioms Family.order13_or_169
#print axioms Family.examplePrime
#print axioms Family.exampleDen
#print axioms Family.exampleCoord
#print axioms Family.exampleResidue
#print axioms Family.sample_order
#print axioms Family.sample
