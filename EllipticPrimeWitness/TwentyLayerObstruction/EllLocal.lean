import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Tactic.Ring

/-!
Finite simultaneous tests on the 13-chain. This is the arithmetic and
polynomial portion of EllLocal.md, not the reduction theory of a curve.
-/
namespace EllLocal

def safe (n : ℕ) : Prop := ¬2 ∣ n ∧ ¬3 ∣ n

lemma safe_iff (n : ℕ) : safe n ↔ n.Coprime 6 := by
  rw [Nat.coprime_comm, show (6:ℕ) = 2*3 by decide,
    Nat.coprime_mul_iff_left,Nat.prime_two.coprime_iff_not_dvd,
    Nat.prime_three.coprime_iff_not_dvd]
  rfl

lemma safe_mul {a b : ℕ} (h : safe a) (k : safe b) : safe (a*b) := by
  rw [safe_iff, Nat.coprime_mul_iff_left]
  exact ⟨(safe_iff a).mp h,(safe_iff b).mp k⟩

def strip (h : ℕ) : ℕ :=
  if 12 ∣ h then h/12 else if 6 ∣ h then h/6 else if 4 ∣ h then h/4
  else if 3 ∣ h then h/3 else if 2 ∣ h then h/2 else h

lemma strip_safe {h : ℕ} (a : ¬8 ∣ h) (b : ¬9 ∣ h) :
    safe (strip h) ∧ h ∣ 12 * strip h ∧ (safe h → h ∣ strip h) := by
  unfold strip safe
  split_ifs with f g j k m
  · exact ⟨by omega, ⟨1, by omega⟩, by omega⟩
  · exact ⟨by omega, ⟨2, by omega⟩, by omega⟩
  · exact ⟨by omega, ⟨3, by omega⟩, by omega⟩
  · exact ⟨by omega, ⟨4, by omega⟩, by omega⟩
  · exact ⟨by omega, ⟨6, by omega⟩, by omega⟩
  · exact ⟨by omega, ⟨12, by omega⟩, fun _ => dvd_refl _⟩

-- One n works simultaneously for all orders and for every chain length.
-- The index in the paper is j = l*n. 13^A clears the other small primes.
theorem simultaneous (H : Finset ℕ) (A l : ℕ)
    (hl : l.Coprime 6)
    (hall : ∀ h ∈ H, ¬8 ∣ h ∧ ¬9 ∣ h) :
    ∃ n : ℕ, 0 < n ∧ n.Coprime 6 ∧ 13^A ∣ n ∧
      ∀ i : ℕ, ∀ h ∈ H, h ∣ 12 * (13^i*n) ∧
        (h.Coprime 6 → h ∣ 13^i*n) ∧
        (¬h.Coprime 6 → ¬h ∣ 13^i*n ∧ ¬h ∣ l*(13^i*n)) := by
  have hs : safe (∏ h ∈ H, strip h) := by
    induction H using Finset.induction_on with
    | empty => simp [safe]
    | @insert a S ha ih =>
      rw [Finset.prod_insert ha]
      have e := hall a (by simp)
      exact safe_mul (strip_safe e.1 e.2).1 (ih (fun h hh => hall h (by simp [hh])))
  have pow13 : ∀ i : ℕ, safe (13^i) :=
    fun i => (safe_iff _).mpr ((by decide : Nat.Coprime 13 6).pow_left i)
  let n := 13^A * ∏ h ∈ H, strip h
  have hn : safe n := safe_mul (pow13 A) hs
  refine ⟨n, by unfold safe at hn; omega, (safe_iff _).mp hn, dvd_mul_right _ _, ?_⟩
  intro i h hh
  have h₁ := hall h hh
  obtain ⟨_,h₂,h₃⟩ := strip_safe h₁.1 h₁.2
  have hd : strip h ∣ 13^i*n :=
    dvd_trans (Finset.dvd_prod_of_mem strip hh)
      (dvd_trans (dvd_mul_left _ _) (dvd_mul_left _ _))
  refine ⟨dvd_trans h₂ (Nat.mul_dvd_mul_left _ hd),
    fun h0 => dvd_trans (h₃ ((safe_iff _).mpr h0)) hd, ?_⟩
  intro h0
  have nn : safe (l*(13^i*n)) := safe_mul ((safe_iff _).mpr hl) (safe_mul (pow13 i) hn)
  have bad : ¬ h ∣ l*(13^i*n) := by
    intro he
    exact h0 ((safe_iff _).mp ⟨fun a => nn.1 (dvd_trans a he),fun a => nn.2 (dvd_trans a he)⟩)
  exact ⟨fun hd' => bad (dvd_trans hd' (dvd_mul_left _ _)),bad⟩

section
open Polynomial
variable {R : Type*} [CommRing R]

-- In Z/(l^2), take e = l, x = t_n, y = t_(13n), g = psi_l.
theorem flat_lift (g : R[X]) {e x y : R} (he : e^2 = 0)
    (hy : e ∣ y-x) (hd : e ∣ g.derivative.eval x) :
    g.eval y = g.eval x := by
  obtain ⟨a,ha⟩ := hy
  obtain ⟨b,hb⟩ := hd
  have h : y = x + e*a := by rw [← ha]; ring
  rw [h, eval_add_of_sq_eq_zero _ _ _ (by rw [mul_pow,he,zero_mul]),hb,
    show e*b*(e*a) = e^2*(b*a) by ring,he,zero_mul,add_zero]

theorem projected_power {F G a b : R} (l : ℕ)
    (comp : a * G = b * F^(l^2)) (hu : IsUnit a) (eq : b = a) :
    ∃ z : R, G = z^l := by
  refine ⟨F^l, hu.mul_left_cancel ?_⟩
  rw [comp,eq,sq,pow_mul]

theorem infinity_power {F G c : R} (l : ℕ)
    (comp : G = c * F^(l^2)) (hc : ∃ z : R, c = z^l) :
    ∃ z : R, G = z^l := by
  obtain ⟨z,hz⟩ := hc
  exact ⟨z*F^l, by rw [comp,hz,sq,pow_mul,mul_pow]⟩
end

#print axioms strip_safe
#print axioms simultaneous
#print axioms flat_lift
#print axioms projected_power
#print axioms infinity_power
end EllLocal

namespace EllLocal
-- Exact integer values at x=-1 and x=2. Normalized even terms
-- are psi_n/(2y) after the polynomial division, including at y=0.
def psi13 (x : ℤ) : ℤ :=
  let t := (4*(x^3+1))^2
  let a := 3*x^4+12*x
  let b := 2*(x^6+20*x^3-8)
  let c := t*b-a^3
  let d := a*(c-b^2)
  let e := c*a^3-t*b^3
  let f := b*(d*a^2-c^2)
  t*f*d^3-c*e^3

def g (x : ℤ) : ℤ := 256+1024*x^3+1536*x^6+52*x^9+13*x^12

theorem split_values :
    g (-1)=729 ∧ psi13 (-1)=g (-1)^7 ∧
    g 2=186624 ∧ psi13 2=g 2^7 := by decide +kernel

theorem extract {A : Type*} [CommGroup A] {x z : A} {l a b : ℕ}
    (h : x^7 = z^l) (e : 7*a = 1+b*l) : ∃ y : A, x = y^l := by
  refine ⟨z^a / x^b, ?_⟩
  rw [div_pow, ←pow_mul, Nat.mul_comm a l, pow_mul, ←h, ←pow_mul, e, pow_add, pow_one,
    pow_mul, mul_div_cancel_right]

#print axioms split_values
#print axioms extract
end EllLocal
