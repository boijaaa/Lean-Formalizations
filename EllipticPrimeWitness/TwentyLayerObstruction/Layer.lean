import Family

/-! The lemmas for [13] adapt the [169] argument of Family.lean. -/
noncomputable section
namespace Family.Layer
open WeierstrassCurve WeierstrassCurve.Affine Polynomial
open scoped Classical
set_option maxHeartbeats 1000000

def f (K : Type) [CommRing K] := (curve K).preΨ' 13
def g (R : Type) [CommRing R] := (curve R).Φ 13
lemma map_f {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) :
    (f R).map φ = f S := by rw [f, ← map_preΨ', map_curve]; rfl
lemma map_g {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) :
    (g R).map φ = g S := by rw [g, ← map_Φ, map_curve]; rfl
lemma psi13 {K : Type} [Field K] (x : K) : ((curve K).ΨSq (↑(13:ℕ))).eval x = ((f K).eval x)^2 := by
  rw [ΨSq_ofNat, if_neg (by decide : ¬Even (13:ℕ)), mul_one, eval_pow]; rfl

section
variable {r : ℕ} [Fact r.Prime]
local notation "K" => ZMod r
local notation "L" => AlgebraicClosure (ZMod r)
theorem root_bound [NeZero (2:K)] {j : ℕ} (hj : 0 < j)
    (hb : B K j ≠ 0) (hf : (f K).eval (T K j) = 0) :
    (g K).eval (T K j) ≠ 0 ∧ 13^(padicValNat 13 j+1) ≤ 2*r+1 := by
  let ι := algebraMap K L
  haveI : NeZero (2:L) := NeZero.nat_of_injective ι.injective (n:=2)
  obtain ⟨y,h⟩ := base_exists L
  let P := Point.some 78 y h
  have hB := mt (B_map_iff («K» := K) j).mp hb
  obtain ⟨Y,hY,eq⟩ := mul_T h _ hB
  have hΨ : ((curve L).ΨSq (↑(13:ℕ))).eval (T L j) = 0 := by
    rw [psi13, ← map_T ι, ← map_f ι, eval_map_apply, hf, map_zero, zero_pow (by decide)]
  have hn : addOrderOf P ∣ 13*j := by
    rw [addOrderOf_dvd_iff_nsmul_eq_zero, mul_smul]
    unfold P
    rw [eq]
    exact (smulZero rfl rfl hY 13).mpr hΨ
  have hnj : ¬ addOrderOf P ∣ j := fun hd =>
    hB ((mul_zero_B h j).mp (addOrderOf_dvd_iff_nsmul_eq_zero.mp hd))
  constructor
  · intro hz
    have he := congrArg ι hz
    rw [← eval_map_apply, map_g, map_T, map_zero] at he
    exact noCommon rfl rfl hY 13 (by decide) hΨ he
  · have hp : 0 < addOrderOf P := Nat.pos_of_dvd_of_pos hn (by omega)
    exact (order_bound hp (dvd_trans hn (by exact ⟨13, by ring⟩)) hnj).trans (small_period h)
end

def A (j : ℕ) := homogen (f ℤ) (xNum j) (xDen j)
def G (j : ℕ) := homogen (g ℤ) (xNum j) (xDen j)

lemma df : (f ℤ).natDegree = 84 := by
  rw [f, natDegree_preΨ' _ (by norm_num : ((13:ℕ) : ℤ) ≠ 0)]
  decide

lemma lf : (f ℤ).leadingCoeff = 13 := by
  rw [f, leadingCoeff_preΨ' _ (by norm_num : ((13:ℕ) : ℤ) ≠ 0)]
  norm_num; decide

lemma dg : (g ℤ).natDegree = 169 := by
  rw [g, natDegree_Φ]; decide

section
variable {K : Type} [Field K] {j : ℕ}
lemma A_eval (hb : B K j ≠ 0) :
    (A j : K) = (f K).eval (T K j) * B K j ^ 84 := by
  have hz : (xDen j : K) ≠ 0 := by rwa [cast_den]
  rw [A, homogen_eval K _ _ _ hz, map_f, cast_num, cast_den, df]; rfl
lemma A_infty (hb : B K j = 0) :
    (A j : K) = 13 * C K j ^ 84 := by
  have hz : (xDen j : K) = 0 := by rwa [cast_den]
  rw [A, homogen_zero K _ _ _ hz, cast_num, df, lf, Int.cast_ofNat]
lemma G_eval (hb : B K j ≠ 0) :
    (G j : K) = (g K).eval (T K j) * B K j ^ 169 := by
  have hz : (xDen j : K) ≠ 0 := by rwa [cast_den]
  rw [G, homogen_eval K _ _ _ hz, map_g, cast_num, cast_den, dg]; rfl
end

-- Compose [j] and [13] without assuming the coordinates are coprime.
theorem Tcomp {j : ℕ} (hb : B ℚ j ≠ 0) (ha : A j ≠ 0) :
    T ℚ (13*j) = (G j : ℚ) / ((A j : ℚ)^2 * (xDen j : ℚ)) := by
  have hf : (f ℚ).eval (T ℚ j) ≠ 0 := by
    intro he
    have hq : (A j : ℚ) ≠ 0 := by exact_mod_cast ha
    exact hq (by rw [A_eval hb, he, zero_mul])
  have ht : T ℚ (13*j) * (f ℚ).eval (T ℚ j)^2 = (g ℚ).eval (T ℚ j) := by
    let L := AlgebraicClosure ℚ
    let ι := algebraMap ℚ L
    apply ι.injective
    rw [map_mul, map_pow, ← eval_map_apply, ← eval_map_apply, map_f, map_g, map_T, map_T]
    obtain ⟨y,h⟩ := base_exists L
    obtain ⟨Y,hY,ej⟩ := mul_T h _ (mt (B_map_iff (K:=ℚ) _).mp hb)
    have hz : ((curve L).ΨSq (↑(13:ℕ))).eval (T L j) ≠ 0 := by
      rw [psi13, ← map_T ι, ← map_f ι, eval_map_apply]
      exact pow_ne_zero _ ((map_ne_zero_iff ι ι.injective).mpr hf)
    obtain ⟨X,Z,hZ,eZ,eX⟩ := smulAffine rfl rfl hY 13 hz
    rw [psi13] at eX
    have em : (13*j) • Point.some 78 y h = Point.some X Z hZ := by
      rw [mul_smul, ej, eZ]
    have he : B L (13*j) ≠ 0 := by
      rw [Ne, ← mul_zero_B h, em]
      exact Point.some_ne_zero hZ
    obtain ⟨_,_,e⟩ := mul_T h _ he
    rw [(Point.some.inj (e.symm.trans em)).1]
    exact eX
  rw [G_eval hb, A_eval hb, cast_den, eq_div_iff (mul_ne_zero (pow_ne_zero _ (mul_ne_zero hf
    (pow_ne_zero _ hb))) hb), ← ht, mul_pow, ← pow_mul]
  ring

theorem at_root {j r : ℕ} [hr : Fact r.Prime] (h2 : r ≠ 2) (h13 : r ≠ 13)
    (hj : 0 < j) (hnz : A j ≠ 0) (ha : (A j : ZMod r) = 0) :
    padicValRat r (T ℚ (13*j)) = -2 * (padicValNat r (A j).natAbs : ℤ) ∧
    13^(padicValNat 13 j+1) ≤ 2*r+1 := by
  have h2' : ¬r ∣ 2 := mt (Nat.prime_dvd_prime_iff_eq hr.out (by decide)).mp h2
  haveI : NeZero (2:ZMod r) := ⟨by
    simpa using (mt (CharP.cast_eq_zero_iff (ZMod r) r 2).mp h2')⟩
  have hb : B (ZMod r) j ≠ 0 := by
    intro hb0
    have h13' : ¬ r ∣ 13 := mt (Nat.prime_dvd_prime_iff_eq hr.out (by decide)).mp h13
    have hu : (13:ZMod r) ≠ 0 := by
      simpa using (mt (CharP.cast_eq_zero_iff (ZMod r) r 13).mp h13')
    rw [A_infty hb0] at ha
    exact mul_ne_zero hu (pow_ne_zero _ (B_C_ne hj hb0)) ha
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

/-- A pole persists under [13] away from 2 and 13. -/
theorem persist {j r : ℕ} [hr : Fact r.Prime] (h2 : r ≠ 2) (h13 : r ≠ 13)
    (hj : 0 < j) (ht : padicValRat r (T ℚ j) < 0) :
    padicValRat r (T ℚ (13*j)) = padicValRat r (T ℚ j) := by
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
  have ha : (A j : ZMod r) ≠ 0 := by
    have h13' : ¬ r ∣ 13 := mt (Nat.prime_dvd_prime_iff_eq hr.out (by decide)).mp h13
    have hu : (13:ZMod r) ≠ 0 := by
      simpa using (mt (CharP.cast_eq_zero_iff (ZMod r) r 13).mp h13')
    rw [A_infty hb]
    exact mul_ne_zero hu (pow_ne_zero _ hc)
  have hg : (G j : ZMod r) ≠ 0 := by
    have hl : (g ℤ).leadingCoeff = 1 := by rw [g, leadingCoeff_Φ]
    rw [G, homogen_zero (ZMod r) _ _ _ hz, hl, Int.cast_one, one_mul, cast_num]
    exact pow_ne_zero _ hc
  have hu := noZeroCast ha
  rw [←cast_num] at hc
  rw [Tcomp (nontorsion j hj) (by exact_mod_cast hu), hv, val_zero hc,
    padicValRat.div (noZeroCast hg) (mul_ne_zero (pow_ne_zero _ hu) hd),
    padicValRat.mul (pow_ne_zero _ hu) hd, padicValRat.pow,
    padicValRat.of_int, padicValRat.of_int, padicValRat.of_int]
  simp only [padicValInt, val_zero ha, val_zero hg]
  push_cast
  ring

end Family.Layer
end
#print axioms Family.Layer.at_root
#print axioms Family.Layer.persist
