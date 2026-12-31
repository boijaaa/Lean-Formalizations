import Balance

/-! What fixed finite fields can and cannot establish. -/
namespace Family.Balance
variable {l p : ℕ}

/-- A fixed multiplicative residue test becomes vacuous outside finitely many levels. -/
theorem all_powers [Fact p.Prime] (hp : 2 < p) (hc : l.Coprime (p-1))
    (x : ZMod p) (hx : x ≠ 0) : ∃ z : ZMod p, z^l = x := by
  obtain ⟨m,_,h⟩ := Nat.exists_mul_mod_eq_one_of_coprime hc (by omega)
  refine ⟨x^m,?_⟩
  have he := Nat.mod_add_div (l*m) (p-1)
  rw [h] at he
  rw [← pow_mul,Nat.mul_comm m,←he,pow_add,pow_mul,
      ZMod.pow_card_sub_one_eq_one hx,one_pow,mul_one,pow_one]

theorem fixed_family (S : Finset ℕ) (hl : l.Prime)
    (hlarge : ∀ p ∈ S, p ≤ l) :
    ∀ p ∈ S, ∀ [Fact p.Prime], 2 < p → ∀ x : ZMod p, x ≠ 0 → ∃ z : ZMod p, z^l = x := by
  intro p h hp h2 x hx
  exact all_powers h2 (hl.coprime_iff_not_dvd.mpr
    (Nat.not_dvd_of_pos_of_lt (by omega) (by have := hlarge p h; omega))) x hx

theorem fixed_pair (hl : l.Prime) (h5 : 5 ≤ l) (hn : l ≠ 5) (h19 : l ≠ 19) :
    (∀ x : ZMod 11, x ≠ 0 → ∃ z : ZMod 11, z^l = x) ∧
    (∀ y : ZMod 191, y ≠ 0 → ∃ z : ZMod 191, z^l = y) := by
  haveI : Fact (Nat.Prime 11) := ⟨by decide⟩
  haveI : Fact (Nat.Prime 191) := ⟨by norm_num⟩
  have ht : ¬l ∣ 10 := by
    rw [show 10=2*5 by rfl,hl.dvd_mul,Nat.prime_dvd_prime_iff_eq hl (by decide),
        Nat.prime_dvd_prime_iff_eq hl (by decide)]
    omega
  have ht' : ¬l ∣ 190 := by
    rw [show 190=10*19 by rfl,hl.dvd_mul,Nat.prime_dvd_prime_iff_eq hl (by decide : Nat.Prime 19)]
    exact not_or.mpr ⟨ht,h19⟩
  exact ⟨all_powers (by decide) (hl.coprime_iff_not_dvd.mpr ht),
    all_powers (by decide) (hl.coprime_iff_not_dvd.mpr ht')⟩

/-- The integer obstruction for a *single* multiplication by 13. -/
def Single (l : ℕ) : Prop :=
  ∀ j : ℕ, j.Coprime 6 → ∀ a : ℕ, a < l → ∀ z : ℤ, Layer.A j ≠ 2^a * z^l

theorem single_witness (hl : l.Prime) (hl5 : 5 ≤ l) (cert : Single l)
    {m : ℕ} (hm : 0 < m) (hc : m.Coprime 6) (hw : 1 ≤ padicValNat 13 m) :
    ∃ r, PrimeAt l m r ∧ 13^padicValNat 13 m ≤ 2*r+1 := by
  haveI : Fact (Nat.Prime 13) := ⟨by decide⟩
  have hm' : 13^1 ∣ m := (padicValNat_dvd_iff_le hm.ne').mpr hw
  rw [pow_one] at hm'
  obtain ⟨j,rfl⟩ := hm'
  have h6 := (Nat.coprime_mul_iff_left.mp hc).2
  have ha : Layer.A j ≠ 0 := by exact_mod_cast noZeroCast (units h6).1
  have hex : ∃ r : ℕ, r.Prime ∧ r ≠ 2 ∧ ¬ l ∣ padicValNat r (Layer.A j).natAbs := by
    by_contra! h
    obtain ⟨a,z,ha',he⟩ := signed_class (hl.odd_of_ne_two (by omega)) ha h
    exact cert j h6 a ha' z he
  obtain ⟨r,hr,h2,hd⟩ := hex
  haveI : Fact r.Prime := ⟨hr⟩
  have h3 : r ≠ 3 := by rintro rfl; exact hd (by rw [val_zero (units h6).1]; exact dvd_zero _)
  have h13 : r ≠ 13 := by rintro rfl; exact hd (by rw [val_zero (units h6).2]; exact dvd_zero _)
  have h5 : 5 ≤ r := by by_contra! he; interval_cases r <;> contradiction
  have hz : (Layer.A j : ZMod r) = 0 := by
    by_contra h0
    exact hd (by rw [val_zero h0]; exact dvd_zero _)
  have hpos : padicValNat r (Layer.A j).natAbs ≠ 0 := fun e => hd (by rw [e]; exact dvd_zero _)
  obtain ⟨hv,lo⟩ := Layer.at_root h2 h13 (by omega) ha hz
  have ht := hv.trans_lt (show -2*(padicValNat r (Layer.A j).natAbs : ℤ) < 0 by omega)
  have hJ := jval h2 _ ht
  have hlo : 13^padicValNat 13 (13*j) ≤ 2*r+1 := by
    rw [padicValNat.mul (by decide) (by omega : j ≠ 0),
      padicValNat.self (by decide : 1 < 13),Nat.add_comm]
    exact lo
  refine ⟨r, ⟨hr,h5,h13,(Nat.pow_le_pow_right (by decide : 0 < 13) (Nat.sub_le _ 1)).trans hlo,
    ht,hJ,by omega,?_⟩,hlo⟩
  let e := padicValNat r (Layer.A j).natAbs
  rw [hJ,hv,show (3:ℤ)*(-2*e) = -((↑(6*e:ℕ)):ℤ) by push_cast; ring, dvd_neg,
      Int.natCast_dvd_natCast,hl.dvd_mul]
  have h6' : ¬ l ∣ 6 := by
    intro hh
    have := Nat.le_of_dvd (by decide : 0 < 6) hh
    interval_cases l <;> contradiction
  exact not_or.mpr ⟨h6',hd⟩

end Family.Balance
#print axioms Family.Balance.fixed_family
#print axioms Family.Balance.fixed_pair
#print axioms Family.Balance.single_witness
