import Balance

/-!
A potential counterexample has to defeat five consecutive layers.
Used separately from the two-layer residue certificates.
-/
noncomputable section
namespace Family.Balance
variable {l j m k r : ℕ}

def PowerAt (l j : ℕ) : Prop := ∃ a : ℕ, a < l ∧ ∃ z : ℤ, Layer.A j = 2^a * z^l

def FiveAt (l j : ℕ) : Prop := ∀ i : ℕ, i ≤ 4 → PowerAt l (13^i*j)

lemma repeat_pole (hr : r.Prime) (h2 : r ≠ 2) (h13 : r ≠ 13)
    (hj : 0 < j) (ht : padicValRat r (T ℚ j) < 0) (k : ℕ) :
    padicValRat r (T ℚ (13^k*j)) = padicValRat r (T ℚ j) := by
  haveI : Fact r.Prime := ⟨hr⟩
  induction k with
  | zero => simp
  | succ k ih =>
      rw [pow_succ',mul_assoc,Layer.persist h2 h13 (by positivity) (ih.trans_lt ht),ih]

theorem earlier (hl : l.Prime) (hl5 : 5 ≤ l) (hj : 0 < j) (hc : j.Coprime 6)
    (hn : ¬ PowerAt l j) (hk : k ≤ 4) (he : m = 13^k*(13*j)) :
    ∃ r : ℕ, r.Prime ∧ 5 ≤ r ∧ r ≠ 13 ∧
      padicValRat r (J (T ℚ m)) < 0 ∧ ¬ (l:ℤ) ∣ padicValRat r (J (T ℚ m)) ∧
      (2:ℤ) ∣ padicValRat r (J (T ℚ m)) ∧ 13^(padicValNat 13 m-4) ≤ 8*r := by
  haveI : Fact (Nat.Prime 13) := ⟨by decide⟩
  have ha : Layer.A j ≠ 0 := by exact_mod_cast noZeroCast (units hc).1
  have hex : ∃ r : ℕ, r.Prime ∧ r ≠ 2 ∧ ¬ l ∣ padicValNat r (Layer.A j).natAbs := by
    by_contra! h
    obtain ⟨a,z,ha',e⟩ := signed_class (hl.odd_of_ne_two (by omega)) ha h
    exact hn ⟨a,ha',z,e⟩
  obtain ⟨r,hr,h2,hd⟩ := hex
  haveI : Fact r.Prime := ⟨hr⟩
  have h3 : r ≠ 3 := by rintro rfl; exact hd (by rw [val_zero (units hc).1]; exact dvd_zero _)
  have h13 : r ≠ 13 := by rintro rfl; exact hd (by rw [val_zero (units hc).2]; exact dvd_zero _)
  have h5 : 5 ≤ r := by by_contra! h; interval_cases r <;> contradiction
  have hz : (Layer.A j : ZMod r) = 0 := by
    by_contra h0
    exact hd (by rw [val_zero h0]; exact dvd_zero _)
  have hpos : padicValNat r (Layer.A j).natAbs ≠ 0 := fun e => hd (by rw [e]; exact dvd_zero _)
  obtain ⟨hv,lo⟩ := Layer.at_root h2 h13 hj ha hz
  let e := padicValNat r (Layer.A j).natAbs
  have ht : padicValRat r (T ℚ m) = -2*(e:ℤ) := by
    rw [he, repeat_pole hr h2 h13 (by omega) (hv.trans_lt (by omega)) k, hv]
  have he0 : e ≠ 0 := hpos
  have hJ := jval h2 _ (ht.trans_lt (by omega))
  rw [ht,show (3:ℤ)*(-2*e) = -((↑(6*e:ℕ)):ℤ) by push_cast; ring] at hJ
  refine ⟨r,hr,h5,h13,by omega,?_,by omega,?_⟩
  · rw [hJ,dvd_neg,Int.natCast_dvd_natCast,hl.dvd_mul]
    have h6' : ¬ l ∣ 6 := by
      intro hh
      have := Nat.le_of_dvd (by decide : 0 < 6) hh
      interval_cases l <;> contradiction
    exact not_or.mpr ⟨h6',hd⟩
  · rw [he, padicValNat.mul (by positivity) (by positivity),
        padicValNat.prime_pow, padicValNat.mul (by decide) hj.ne',
        padicValNat.self (by decide : 1 < 13)]
    exact le_trans (Nat.pow_le_pow_right (by decide : 0 < 13)
      (show k + (1 + padicValNat 13 j) - 4 ≤ padicValNat 13 j+1 by omega)) (by omega)

theorem decompose (hm : 0 < m) (hc : m.Coprime 6) (hw : 5 ≤ padicValNat 13 m) :
    ∃ j : ℕ, 0 < j ∧ j.Coprime 6 ∧ m = 13^5*j := by
  haveI : Fact (Nat.Prime 13) := ⟨by decide⟩
  obtain ⟨j,hj⟩ := (padicValNat_dvd_iff_le hm.ne').mpr hw
  subst m
  exact ⟨j,by omega,(Nat.coprime_mul_iff_left.mp hc).2,rfl⟩

theorem block (hl : l.Prime) (hl5 : 5 ≤ l) (hm : 0 < m) (hc : m.Coprime 6)
    (he : m = 13^5*j) (hn : ¬ FiveAt l j) :
    ∃ r : ℕ, r.Prime ∧ 5 ≤ r ∧ r ≠ 13 ∧
      padicValRat r (J (T ℚ m)) < 0 ∧ ¬ (l:ℤ) ∣ padicValRat r (J (T ℚ m)) ∧
      (2:ℤ) ∣ padicValRat r (J (T ℚ m)) ∧ 13^(padicValNat 13 m-4) ≤ 8*r := by
  unfold FiveAt at hn
  push Not at hn
  obtain ⟨i,hi,hn⟩ := hn
  have he' : m = 13^(4-i)*(13*(13^i*j)) := by
    rw [←mul_assoc,←mul_assoc,←pow_succ,←pow_add,
        show 4-i+1+i=5 by omega,←he]
  rw [he'] at hc
  exact earlier hl hl5 (by by_contra! hh; simp [Nat.eq_zero_of_le_zero hh] at he'; omega)
    (Nat.coprime_mul_iff_left.mp (Nat.coprime_mul_iff_left.mp hc).2).2 hn (by omega) he'
end Family.Balance
end
#print axioms Family.Balance.earlier
#print axioms Family.Balance.block
