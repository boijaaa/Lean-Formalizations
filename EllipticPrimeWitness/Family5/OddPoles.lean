import Family

/-! Two poles forced by the fixed quadratic twist, independently of the level. -/
noncomputable section
namespace Family
open WeierstrassCurve WeierstrassCurve.Affine Iut.Torsion
open scoped Classical
set_option maxHeartbeats 1500000

private theorem doubleB {m : ℕ} (hm : 0 < m) :
    B ℚ (2*m) = 4 * (1 + (T ℚ m)^3) * B ℚ m ^ 4 := by
  let L := AlgebraicClosure ℚ
  let ι := algebraMap ℚ L
  apply ι.injective
  rw [map_mul,map_mul,map_add,map_pow,map_pow,map_B,map_B,map_T,map_ofNat,map_one]
  obtain ⟨y,h⟩ := base_exists L
  have hB : B L m ≠ 0 := by
    rw [← map_B ι]
    exact (map_ne_zero_iff _ ι.injective).mpr (nontorsion m hm)
  have he : eds (curve L) 78 y m ≠ 0 := by
    intro he
    apply hB
    rw [B, ← eds_sq_eq rfl rfl h, he, zero_pow (by decide)]
  obtain ⟨X,Y,hXY,hp,hx,hy⟩ := (good rfl rfl h m).2 he
  obtain ⟨Y',hY',hp'⟩ := mul_T h m hB
  have ht : T L m = X := (Point.some.inj (hp'.symm.trans hp)).1
  have eq : 1 + X^3 = Y^2 := by
    rw [hQ_of rfl rfl hXY]
    simp only [curve,toAffine,zero_mul,add_zero,add_comm]
  rw [ht,eq,B,B,←eds_sq_eq rfl rfl h,←eds_sq_eq rfl rfl h,
      Nat.cast_mul,Nat.cast_ofNat,←eds_mul_edsC,←hy]
  ring

theorem twist_square {m : ℕ} (hm : 0 < m) :
    ∃ y : ℚ, y ≠ 0 ∧ 1 + (T ℚ m)^3 = 474553 * y^2 := by
  let w := ((curve ℚ).preΨ' (2*m)).eval 78
  have hd : B ℚ (2*m) = 4 * 474553 * w ^ 2 := by
    rw [B, ΨSq_ofNat, if_pos (show Even (2*m) by exact even_two_mul _),
        Polynomial.eval_mul,Polynomial.eval_pow,Ψ₂Sq_eval rfl rfl]
    change w^2 * (4*(78^3+0*78^2+0*78+1)) = _
    ring
  have hw : w ≠ 0 := by
    intro hz
    apply nontorsion (2*m) (by omega)
    rw [hd,hz]; ring
  refine ⟨w / B ℚ m^2, div_ne_zero hw (pow_ne_zero _ (nontorsion m hm)), ?_⟩
  have hB := nontorsion m hm
  have h := (doubleB hm).symm.trans hd
  rw [div_pow, ← pow_mul, ← mul_div_assoc, eq_div_iff (pow_ne_zero _ hB)]
  change (1 + (T ℚ m)^3)*B ℚ m ^ 4 = _
  linear_combination h / 4

section
variable {p : ℕ} [Fact p.Prime]

private lemma unit_add {x z : ℚ} (hx : x ≠ 0) (vx : padicValRat p x = 0)
    (vz : 0 < padicValRat p z) :
    x + z ≠ 0 ∧ padicValRat p (x + z) = 0 := by
  have nz : z ≠ 0 := by rintro rfl; simp at vz
  have neq : x + z ≠ 0 := by
    intro h
    rw [add_eq_zero_iff_eq_neg.mp h, padicValRat.neg] at vx
    exact vz.ne' vx
  exact ⟨neq, (padicValRat.add_eq_of_lt neq hx nz (by omega)).trans vx⟩

private lemma bump {x : ℚ} (vx : 0 ≤ padicValRat p x) (n : ℤ) :
    0 ≤ padicValRat p ((n:ℚ) + x) := by
  by_cases h : (n:ℚ) + x = 0
  · simp [h]
  exact (le_min (by simp) vx).trans (padicValRat.min_le_padicValRat_add h)

private lemma lift_step {x z : ℚ} (vx : 0 ≤ padicValRat p x)
    (vz : 0 < padicValRat p z) (n : ℤ) :
    0 ≤ padicValRat p ((n:ℚ) + z * x) := by
  apply bump
  by_cases h : x = 0
  · simp [h]
  have hz : z ≠ 0 := by rintro rfl; simp at vz
  rw [padicValRat.mul hz h]; omega

private theorem near_c4 {t : ℚ} (vz : 0 < padicValRat p (1+t^3))
    (h2 : padicValRat p 2 = 0) (h3 : padicValRat p 3 = 0) :
    curveC4 t ≠ 0 ∧ padicValRat p (curveC4 t) = 0 := by
  let z := 1+t^3
  have v0 : 0 < padicValRat p z := vz
  let a : ℚ := -972 + z*(270+z*(228+z))
  have h0 := bump v0.le 228
  have h1 := lift_step h0 v0 270
  have h2' := lift_step h1 v0 (-972)
  have ha : 0 ≤ padicValRat p a := by
    norm_num only [Int.cast_neg,Int.cast_ofNat] at h2'
    exact h2'
  have hc : curveC4 t = 2^4 * (3^6 + z*a) := by
    unfold curveC4 curveA curveC a z
    ring
  have hu : 3^6 + z*a ≠ 0 ∧ padicValRat p (3^6 + z*a) = 0 := by
    by_cases h : a = 0
    · simp [h, h3]
    have hz : z ≠ 0 := by intro he; rw [he] at v0; simp at v0
    apply unit_add (by norm_num) (by simp [h3])
    rw [padicValRat.mul hz h]; omega
  rw [hc]
  refine ⟨mul_ne_zero (by norm_num) hu.1,?_⟩
  rw [padicValRat.mul (by norm_num) hu.1, padicValRat.pow, h2, hu.2]; ring

private theorem near_j {t : ℚ} (vz : 0 < padicValRat p (1+t^3))
    (h2 : padicValRat p 2 = 0) (h3 : padicValRat p 3 = 0) :
    padicValRat p (J t) = -3 * padicValRat p (1+t^3) := by
  have vz0 : 1+t^3 ≠ 0 := by
    intro hz
    rw [hz] at vz; simp at vz
  have h1 := unit_add (x:= -1) (by norm_num) (by simp) vz
  have h9 := unit_add (x:= -(3^2)) (by norm_num) (by simp [h3]) vz
  rw [show -1+(1+t^3)=t^3 by ring] at h1
  rw [show -(3^2)+(1+t^3)=t^3-8 by ring] at h9
  have hd : curveDisc t ≠ 0 := by
    rw [curveDisc, show t^6=(t^3)^2 by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ h1.1))
      (pow_ne_zero _ h9.1)) (pow_ne_zero _ vz0)
  have hc := near_c4 vz h2 h3
  rw [J, padicValRat.div (pow_ne_zero _ hc.1) hd, padicValRat.pow, hc.2,
    curveDisc, show (4096 : ℚ) = 2^12 by norm_num,show t^6=(t^3)^2 by ring,
    padicValRat.mul (by have := h1.1; have := h9.1; positivity) (pow_ne_zero _ vz0),
    padicValRat.mul (by have := h1.1; positivity) (pow_ne_zero _ h9.1),
    padicValRat.mul (by norm_num) (pow_ne_zero _ h1.1),
    padicValRat.pow, h2, padicValRat.pow, h1.2, padicValRat.pow, h9.2,
    padicValRat.pow]
  norm_num

/-- A prime > 3 occurring just once in the twist gives a pole of odd order
at every positive index, even if the index itself is divisible by the prime. -/
theorem twist_prime {m : ℕ} (hm : 0 < m)
    (hp : 3 < p) (hd : padicValRat p 474553 = 1) :
    padicValRat p (J (T ℚ m)) < 0 ∧ ¬ (2:ℤ) ∣ padicValRat p (J (T ℚ m)) := by
  obtain ⟨y,hy,he⟩ := twist_square hm
  let t := T ℚ m
  have vz : padicValRat p (1+t^3) = 1 + 2*padicValRat p y := by
    unfold t
    rw [he,padicValRat.mul (by norm_num) (pow_ne_zero _ hy),hd,padicValRat.pow]
    norm_num
  have zne : 1+t^3 ≠ 0 := by
    unfold t
    rw [he]; exact mul_ne_zero (by norm_num) (pow_ne_zero _ hy)
  by_cases ht : padicValRat p t < 0
  · have ht0 : t ≠ 0 := by intro h; rw [h] at ht; simp at ht
    have hlt : padicValRat p (t^3) < padicValRat p 1 := by
      simp; omega
    rw [add_comm, padicValRat.add_eq_of_lt (by rwa [add_comm]) (pow_ne_zero _ ht0)
      one_ne_zero hlt,padicValRat.pow] at vz
    norm_num only [Nat.cast_ofNat] at vz
    rw [jval (r := p) (by omega) t ht]
    omega
  have hge := padicValRat.min_le_padicValRat_add (p:=p) zne
  simp only [padicValRat.one,padicValRat.pow,Nat.cast_ofNat] at hge
  have hpos : 0 < padicValRat p (1+t^3) := by omega
  have hu2 : padicValRat p 2 = 0 := by
    have hn := padicValNat.eq_zero_of_not_dvd (Nat.not_dvd_of_pos_of_lt (by decide : 0 < 2)
      (show 2 < p by omega))
    simpa only [padicValRat_of_nat, Nat.cast_ofNat, Nat.cast_zero] using
      congrArg (fun x : ℕ => (x : ℤ)) hn
  have hu3 : padicValRat p 3 = 0 := by
    have hn := padicValNat.eq_zero_of_not_dvd (Nat.not_dvd_of_pos_of_lt (by decide : 0 < 3) hp)
    simpa only [padicValRat_of_nat, Nat.cast_ofNat, Nat.cast_zero] using
      congrArg (fun x : ℕ => (x : ℤ)) hn
  rw [near_j hpos hu2 hu3]
  omega

end

theorem pole79 [Fact (Nat.Prime 79)] {m : ℕ} (hm : 0 < m) (_hc : m.Coprime 6) :
    padicValRat 79 (J (T ℚ m)) < 0 ∧ ¬ (2:ℤ) ∣ padicValRat 79 (J (T ℚ m)) := by
  apply twist_prime hm (by decide)
  have h1 := padicValRat.self (by decide : 1 < 79)
  have h2 := congrArg (fun x : ℕ => (x : ℤ))
    (padicValNat.eq_zero_of_not_dvd (by decide : ¬79 ∣ 6007))
  norm_num only [padicValRat_of_nat,Nat.cast_ofNat,Nat.cast_zero] at h1 h2
  rw [show (474553:ℚ) = 79 * 6007 by norm_num,
    padicValRat.mul (by norm_num) (by norm_num), h1,h2, add_zero]

theorem pole6007 [Fact (Nat.Prime 6007)] {m : ℕ} (hm : 0 < m) (_hc : m.Coprime 6) :
    padicValRat 6007 (J (T ℚ m)) < 0 ∧ ¬ (2:ℤ) ∣ padicValRat 6007 (J (T ℚ m)) := by
  apply twist_prime hm (by decide)
  have h1 := padicValRat.self (by decide : 1 < 6007)
  have h2 := congrArg (fun x : ℕ => (x : ℤ))
    (padicValNat.eq_zero_of_not_dvd (by decide : ¬6007 ∣ 79))
  norm_num only [padicValRat_of_nat,Nat.cast_ofNat,Nat.cast_zero] at h1 h2
  rw [show (474553:ℚ) = 6007 * 79 by norm_num,
    padicValRat.mul (by norm_num) (by norm_num), h1,h2, add_zero]

end Family
end
#print axioms Family.twist_square
#print axioms Family.twist_prime
#print axioms Family.pole79
#print axioms Family.pole6007
