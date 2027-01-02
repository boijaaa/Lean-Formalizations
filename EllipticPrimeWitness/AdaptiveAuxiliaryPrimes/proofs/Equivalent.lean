import Parity
import Separate
noncomputable section
namespace Family.Split
open Family.Balance
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

variable {j l p : ℕ}
private lemma vmul (hp : p.Prime) {x y : ℤ} (hx : x ≠ 0) (hy : y ≠ 0) :
    padicValNat p (x*y).natAbs =
      padicValNat p x.natAbs + padicValNat p y.natAbs := by
  haveI : Fact p.Prime := ⟨hp⟩
  rw [Int.natAbs_mul,padicValNat.mul (Int.natAbs_ne_zero.mpr hx) (Int.natAbs_ne_zero.mpr hy)]
private lemma vpow (hp : p.Prime) (x : ℤ) (k : ℕ) :
    padicValNat p (x^k).natAbs = k * padicValNat p x.natAbs := by
  haveI : Fact p.Prime := ⟨hp⟩
  rw [Int.natAbs_pow,padicValNat.pow]

theorem forward (hj : 0 < j) (hc : j.Coprime 6) (hl : l.Prime) (hl5 : 5 ≤ l)
    (ha : PowerAt l j) : obs l j := by
  obtain ⟨ng,nh⟩ := inputs hj hc
  have na := mul_ne_zero ng nh
  have ho := hl.odd_of_ne_two (by omega)
  obtain ⟨e,_,z,hz⟩ := ha
  rw [factor hj] at hz
  have zn : z ≠ 0 := by
    intro eq
    rw [eq,zero_pow hl.ne_zero,mul_zero] at hz
    exact na hz
  have hv (p : ℕ) (hp : p.Prime) (h2 : p ≠ 2) :
      l ∣ padicValNat p (G j).natAbs ∧ l ∣ padicValNat p (H j).natAbs := by
    haveI : Fact p.Prime := ⟨hp⟩
    have ht : (2:ZMod p) ≠ 0 := by simpa using nonzero_num Nat.prime_two h2
    have v : padicValNat p (G j).natAbs + padicValNat p (H j).natAbs =
        l * padicValNat p z.natAbs := by
      rw [←vmul hp ng nh,hz,vmul hp (by norm_num) (pow_ne_zero _ zn), vpow hp, vpow hp,
        val_zero (show ((2:ℤ):ZMod p) ≠ 0 by simpa using ht),mul_zero,zero_add]
    rcases separate hj hc hp h2 with h|h
    · rw [h,zero_add] at v
      rw [h,v]
      exact ⟨dvd_zero _,dvd_mul_right _ _⟩
    · rw [h,add_zero] at v
      rw [h,v]
      exact ⟨dvd_mul_right _ _,dvd_zero _⟩
  obtain ⟨a,ga⟩ := oddValue ng ho (fun p hp h2 => (hv p hp h2).1)
  obtain ⟨b,hb⟩ := oddValue nh ho (fun p hp h2 => (hv p hp h2).2)
  have hn : xDen j ≠ 0 := by
    intro eq
    have eq' := cast_den ℚ j
    rw [eq,Int.cast_zero] at eq'
    exact nontorsion j hj eq'.symm
  have bal : padicValNat 2 (H j).natAbs = 6 * padicValNat 2 (G j).natAbs :=
    balancedTwo _ _ hn
  have an : a ≠ 0 := by
    intro eq
    rw [eq,zero_pow hl.ne_zero,mul_zero] at ga
    exact ng ga
  refine ⟨b,a^6,pow_ne_zero _ an,?_⟩
  rw [ga,hb,bal,mul_pow,←pow_mul,←pow_mul,←pow_mul]
  ring

theorem backward (hj : 0 < j) (hc : j.Coprime 6) (hl : l.Prime) (hl5 : 5 ≤ l)
    (ha : obs l j) : PowerAt l j := by
  obtain ⟨ng,nh⟩ := inputs hj hc
  obtain ⟨a,b,bn,e⟩ := ha
  have an : a ≠ 0 := by
    intro eq
    rw [eq,zero_pow hl.ne_zero,mul_zero] at e
    exact mul_ne_zero nh (pow_ne_zero _ bn) e
  have ns : ¬l ∣ 6 := by
    intro hh
    have := Nat.le_of_dvd (by decide) hh
    interval_cases l <;> contradiction
  unfold PowerAt
  rw [factor hj]
  suffices ht : ∀ p : ℕ, p.Prime → p ≠ 2 → l ∣ padicValNat p (G j * H j).natAbs by
    obtain ⟨d,t,dd,dt⟩ := signed_class (hl.odd_of_ne_two (by omega)) (mul_ne_zero ng nh) ht
    exact ⟨d,dd,t,dt⟩
  intro p hp h2
  have v := congrArg (fun x : ℤ => padicValNat p x.natAbs) e

  rw [vmul hp nh (pow_ne_zero _ bn), vpow hp,
    vmul hp (pow_ne_zero _ ng) (pow_ne_zero _ an),vpow hp,vpow hp] at v
  rw [vmul hp ng nh]
  rcases separate hj hc hp h2 with h|h
  · rw [h,mul_zero,zero_add] at v
    rw [h,zero_add]
    apply (Nat.dvd_add_iff_left (dvd_mul_right l (padicValNat p b.natAbs))).mpr
    rw [v]
    exact dvd_mul_right _ _
  · rw [h,zero_add] at v
    rw [h,add_zero]
    have hd : l ∣ 6 * padicValNat p (G j).natAbs + l * padicValNat p a.natAbs := by
      rw [←v]
      exact dvd_mul_right _ _
    exact (hl.dvd_mul.mp ((Nat.dvd_add_iff_left (dvd_mul_right l _)).mpr hd)).resolve_left ns

theorem exact_test (hj : 0 < j) (hc : j.Coprime 6) (hl : l.Prime) (hl5 : 5 ≤ l) :
    PowerAt l j ↔ obs l j := ⟨forward hj hc hl hl5,backward hj hc hl hl5⟩

theorem twenty (hj : 0 < j) (hc : j.Coprime 6) (hl : l.Prime) (hl5 : 5 ≤ l) :
    (∀ i : ℕ, i < 20 → PowerAt l (13^i*j)) ↔
      (∀ i : ℕ, i < 20 → obs l (13^i*j)) := by
  have test (i : ℕ) := exact_test (j:=13^i*j) (by positivity)
    (Nat.Coprime.mul_left ((by decide : Nat.Coprime 13 6).pow_left _) hc) hl hl5
  exact ⟨fun h i hi => (test i).mp (h i hi), fun h i hi => (test i).mpr (h i hi)⟩

#print axioms exact_test
#print axioms twenty
end Family.Split
