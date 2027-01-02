import Equivalent
noncomputable section
namespace Family.Split
open Family.Balance
open scoped Classical
set_option maxHeartbeats 6000000
set_option maxRecDepth 12000
variable {j l p k c : ℕ}
section
variable [pp : Fact p.Prime]
local notation "K" => ZMod p

theorem character (e : l*c=p-1) (x y : ℤ) (hx : (x : K) ≠ 0) (hy : (y : K) ≠ 0)
    (a b : ℤ) (hb : b ≠ 0) (eq : y*b^l = x^6*a^l) (hl : 0 < l) :
    (y:K)^c = (x:K)^(6*c) := by
  have heq := congrArg (fun t:ℤ => (t:K)) eq
  push_cast at heq
  by_cases bz : (b:K) = 0
  · have az : (a:K) = 0 := by
      by_contra anz
      rw [bz,zero_pow hl.ne',mul_zero] at heq
      exact mul_ne_zero (pow_ne_zero _ hx) (pow_ne_zero _ anz) heq.symm
    obtain ⟨u,eu⟩ := (CharP.intCast_eq_zero_iff K p a).mp az
    obtain ⟨v,ev⟩ := (CharP.intCast_eq_zero_iff K p b).mp bz
    have hpz : (p:ℤ) ≠ 0 := by exact_mod_cast pp.out.ne_zero
    have hv : v ≠ 0 := fun h => hb (by rw [ev,h,mul_zero])
    have hh : y*v^l = x^6*u^l := by
      apply mul_left_cancel₀ (pow_ne_zero l hpz)
      rw [ev,eu,mul_pow,mul_pow] at eq
      rw [mul_left_comm y, mul_left_comm (x^6)] at eq
      exact eq
    exact character e x y hx hy u v hv hh hl
  · have az : (a:K) ≠ 0 := by
      intro ha
      rw [ha,zero_pow hl.ne',mul_zero] at heq
      exact mul_ne_zero hy (pow_ne_zero _ bz) heq
    have he := congrArg (fun v : K => v^c) heq
    rw [mul_pow,mul_pow,←pow_mul,←pow_mul,←pow_mul,e,
      ZMod.pow_card_sub_one_eq_one bz,ZMod.pow_card_sub_one_eq_one az,mul_one,mul_one] at he
    exact he
termination_by b.natAbs
decreasing_by
  rw [ev, Int.natAbs_mul,Int.natAbs_natCast]
  simpa using (Nat.mul_lt_mul_of_pos_right pp.out.one_lt (Int.natAbs_pos.mpr hv))

def rejects (d : ℕ) (x z : K) : Prop :=
  g x z ≠ 0 ∧ h x z ≠ 0 ∧ h x z ^ d ≠ g x z ^ (6*d)

instance decReject (d : ℕ) (x z : K) : Decidable (rejects d x z) := by
  unfold rejects
  infer_instance

lemma ratio_reject {x z : K} (hz : z ≠ 0) (d : ℕ) :
    rejects d x z ↔ rejects d (x/z) 1 := by
  unfold rejects
  rw [←scaleG _ _ hz, ←scaleH _ _ hz, mul_pow, mul_pow,←pow_mul,←pow_mul,
    show 12*(6*d) = 72*d by omega]
  simp only [ne_eq, mul_eq_zero, pow_ne_zero _ hz, or_false,
    mul_left_inj' (pow_ne_zero (72*d) hz)]

lemma infinity (x : K) (hx : x ≠ 0) (hc : (13:K) ≠ 0)
    (bad : (13:K)^(6*c) ≠ 1) : rejects c x 0 := by
  have gg : g x 0 = 13*x^12 := by simp [g]
  have hh : h x 0 = x^72 := by simp [h]
  unfold rejects
  rw [gg,hh]
  refine ⟨mul_ne_zero hc (pow_ne_zero _ hx),pow_ne_zero _ hx,?_⟩
  rw [mul_pow,←pow_mul,←pow_mul,show 12*(6*c) = 72*c by omega]
  exact fun e => bad (mul_right_cancel₀ (pow_ne_zero (72*c) hx) (e.symm.trans (one_mul _).symm))

theorem exclude (hj : 0 < j) (hc : j.Coprime 6) (hl : l.Prime) (hl5 : 5 ≤ l)
    (e : l*c = p-1) (hr : rejects c (Family.C K j) (B K j)) : ¬PowerAt l j := by
  intro ha
  obtain ⟨a,b,hb,eq⟩ := forward hj hc hl hl5 ha
  have hg : (G j : K) = g (Family.C K j) (B K j) := by rw [G,castG,cast_num,cast_den]
  have hh : (H j : K) = h (Family.C K j) (B K j) := by rw [H,castH,cast_num,cast_den]
  have h0 := character e (G j) (H j) (by rw [hg]; exact hr.1)
    (by rw [hh]; exact hr.2.1) a b hb eq hl.pos
  rw [hg,hh] at h0
  exact hr.2.2 h0

lemma period_zero [NeZero (2:K)] (hk : B K k = 0) (hj : k ∣ j) : B K j = 0 := by
  let L := AlgebraicClosure K
  haveI : NeZero (2:L) := NeZero.nat_of_injective (algebraMap K L).injective (n:=2)
  obtain ⟨y,h⟩ := base_exists L
  have h0 := (mul_zero_B h k).mpr ((B_map_iff («K»:=K) k).mpr hk)
  apply (B_map_iff j).mp
  apply (mul_zero_B h _).mp
  exact addOrderOf_dvd_iff_nsmul_eq_zero.mp (dvd_trans (addOrderOf_dvd_iff_nsmul_eq_zero.mpr h0) hj)

theorem single_table [NeZero (2:K)] (hl : l.Prime) (hl5 : 5 ≤ l)
    (e : l*c=p-1) (hk : 0 < k) (period : bval K k = 0) (h13 : (13:K) ≠ 0)
    (bad : (13:K)^(6*c) ≠ 1)
    (table : ∀ i : ℕ, 0 < i → i < k → bval K i ≠ 0 ∧ rejects c (cval K i) (bval K i))
    (hj : 0 < j) (hc : j.Coprime 6) : ¬PowerAt l j := by
  rw [←b_eq] at period
  apply exclude hj hc hl hl5 e
  by_cases hd : j%k = 0
  · have hb := period_zero period (Nat.dvd_of_mod_eq_zero hd)
    rw [hb]
    exact infinity _ (B_C_ne hj hb) h13 bad
  · obtain ⟨h1,h2⟩ := table (j%k) (by omega) (Nat.mod_lt _ hk)
    rw [← b_eq] at h1 h2
    rw [← c_eq (by omega)] at h2
    obtain ⟨nz,t⟩ := per (j:=j) period h1
    rw [ratio_reject nz]
    rw [ratio_reject h1] at h2
    change rejects c (T K j) 1
    rw [t]
    exact h2
end
#print axioms single_table
end Family.Split
