import NoCutoff
import OneLevel
noncomputable section
namespace AdaptiveAuxiliaryPrimes
open Family Family.Split Family.Balance
variable {p l K n : ℕ}
set_option maxHeartbeats 1200000

lemma unit_at_power {x : ℤ} (hp : p.Prime) (hx : (x : ZMod p) ≠ 0) (e : ℕ) :
    IsUnit (x : ZMod (p^(e+1))) := by
  have hc : x.natAbs.Coprime p := by
    rw [Nat.coprime_comm,hp.coprime_iff_not_dvd]
    intro hd
    exact hx ((CharP.intCast_eq_zero_iff (ZMod p) p x).mpr (Int.natCast_dvd.mpr hd))
  have hz := (ZMod.isUnit_iff_coprime x.natAbs _).mpr (hc.pow_right (e+1))
  rcases Int.natAbs_eq x with he|he
  · rw [he, Int.cast_natCast]; exact hz
  · rw [he,Int.cast_neg,Int.cast_natCast]
    exact hz.neg

lemma lift_units {m : ℕ} (hc : l.Coprime m.totient) (hm : 1 < m.totient)
    {x : ZMod m} (hx : IsUnit x) : ∃ y : ZMod m, y^l = x := by
  obtain ⟨z,rfl⟩ := hx
  obtain ⟨a,_,ha⟩ := Nat.exists_mul_mod_eq_one_of_coprime hc hm
  have he : a*l ≡ 1 [MOD m.totient] := by
    rw [mul_comm]; exact ha.trans (Nat.mod_eq_of_lt hm).symm
  refine ⟨(↑(z^a) : ZMod m),?_⟩
  have eq : (z^a)^l = z := by
    rw [←pow_mul,pow_eq_pow_of_modEq he (ZMod.pow_totient z),pow_one]
  exact congrArg (fun u : (ZMod m)ˣ => (u : ZMod m)) eq

lemma units_power (hl : l.Prime) (hp : p.Prime) (h2 : 2 < p) (hc : l.Coprime (p-1))
    {x : ℤ} (hx : (x : ZMod p) ≠ 0) (e : ℕ) (he : p ≠ l ∨ e = 0) :
    ∃ y : ZMod (p^(e+1)), y^l = (x : ZMod (p^(e+1))) := by
  apply lift_units _ _ (unit_at_power hp hx e)
  · rw [Nat.totient_prime_pow_succ hp,Nat.coprime_mul_iff_right]
    refine ⟨?_,hc⟩
    rcases he with hn|rfl
    · exact ((Nat.coprime_primes hl hp).mpr (Ne.symm hn)).pow_right e
    · simp
  · rw [Nat.totient_prime_pow_succ hp]
    exact lt_of_lt_of_le (show 1 < p-1 by omega)
      (Nat.le_mul_of_pos_left _ (pow_pos hp.pos _))

lemma nonzero_at {a : ℕ} (hp : p.Prime) (h2 : 2 < p) (hn : 0 < n) (hc : n.Coprime 6)
    (hd : 13^a ∣ n) (big : 2*p+1 < 13^(a+1)) : (Layer.A n : ZMod p) ≠ 0 := by
  haveI : Fact p.Prime := ⟨hp⟩
  haveI : Fact (Nat.Prime 13) := ⟨by decide⟩
  by_cases hp13 : p = 13
  · subst p; exact (units hc).2
  intro hz
  have ha : Layer.A n ≠ 0 := by exact_mod_cast noZeroCast (units hc).1
  have h := (Layer.at_root (by omega) hp13 hn ha hz).2
  have hv := (padicValNat_dvd_iff_le hn.ne').mp hd
  exact (not_lt_of_ge h) (big.trans_le
    (Nat.pow_le_pow_right (by decide : 0 < 13) (by omega)))

def Seen (l K j : ℕ) : Prop :=
  ∀ i p : ℕ, p.Prime → 2 < p → p ≤ l*K+1 →
    ∀ e : ℕ, p ≠ l ∨ e = 0 →
      ∃ x y : ZMod (p^(e+1)), x^l = (Split.G (13^i*j) : ZMod (p^(e+1))) ∧
        y^l = (Split.H (13^i*j) : ZMod (p^(e+1)))

theorem passes_at {j a : ℕ} (hl : l.Prime) (blind : Blind l K)
    (hj : 0 < j) (hc : j.Coprime 6) (hd : 13^a ∣ j)
    (big : 2*(l*K+1)+1 < 13^(a+1)) : Seen l K j := by
  intro i p hp h2 hsmall e he
  let n := 13^i*j
  have hn : 0 < n := by unfold n; positivity
  have cn : n.Coprime 6 := ((show Nat.Coprime 13 6 by decide).pow_left i).mul_left hc
  have dn : 13^a ∣ n := dvd_mul_of_dvd_right hd _
  have nz := nonzero_at hp h2 hn cn dn (by omega)
  rw [factor hn, Int.cast_mul] at nz
  obtain ⟨x,hx⟩ := units_power hl hp h2 (blind p hp hsmall) (left_ne_zero_of_mul nz) e he
  obtain ⟨y,hy⟩ := units_power hl hp h2 (blind p hp hsmall) (right_ne_zero_of_mul nz) e he
  exact ⟨x,y,hx,hy⟩

theorem passes {j : ℕ} (hl : l.Prime) (blind : Blind l K)
    (hj : 0 < j) (hc : j.Coprime 6) (hd : 13^(2*(l*K+1)+1) ∣ j) : Seen l K j := by
  apply passes_at hl blind hj hc hd
  exact Nat.lt_two_pow_self.trans_le
    ((Nat.pow_le_pow_left (by decide : 2 ≤ 13) _).trans
        (Nat.pow_le_pow_right (by decide : 0 < 13) (by omega)))

theorem all_stages (K N : ℕ) :
    ∃ l > N, l.Prime ∧ 13 < l ∧ l ≡ 2847317 [MOD 17083908] ∧
      ∀ d : ℕ, 0 < d → d.Coprime 6 →
        ∃ j : ℕ, 0 < j ∧ j.Coprime 6 ∧ d ∣ j ∧ Seen l K j := by
  obtain ⟨l,hl,pr,hl13,ha,b⟩ := levels K N
  refine ⟨l,hl,pr,hl13,ha,?_⟩
  intro d hd cd
  let a := 2*(l*K+1)+1
  have h : 0 < 13^a*d := by positivity
  have c := ((show Nat.Coprime 13 6 by decide).pow_left a).mul_left cd
  exact ⟨13^a*d,h,c,dvd_mul_left _ _,passes pr b h c (dvd_mul_right _ _)⟩
#print axioms all_stages
end AdaptiveAuxiliaryPrimes
