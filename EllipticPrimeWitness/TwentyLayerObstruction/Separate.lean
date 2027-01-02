import Forms
noncomputable section
namespace Family.Split
open Family.Balance
set_option maxHeartbeats 2500000
variable {j p l : ℕ}

lemma inputs (hj : 0 < j) (hc : j.Coprime 6) :
    G j ≠ 0 ∧ H j ≠ 0 := by
  have na : Layer.A j ≠ 0 := by exact_mod_cast noZeroCast (units hc).1
  rwa [factor hj, mul_ne_zero_iff] at na

lemma nonzero_num {a : ℕ} [Fact p.Prime] (ha : a.Prime) (hne : p ≠ a) :
    (a : ZMod p) ≠ 0 :=
  mt (CharP.cast_eq_zero_iff _ p a).mp (mt (Nat.prime_dvd_prime_iff_eq Fact.out ha).mp hne)

lemma separate (hj : 0 < j) (hc : j.Coprime 6) (hp : p.Prime) (hp2 : p ≠ 2) :
    padicValNat p (G j).natAbs = 0 ∨ padicValNat p (H j).natAbs = 0 := by
  haveI : Fact p.Prime := ⟨hp⟩
  by_cases zero : (Layer.A j : ZMod p) = 0
  · have h3 : p ≠ 3 := by rintro rfl; exact (units hc).1 zero
    have h13 : p ≠ 13 := by rintro rfl; exact (units hc).2 zero
    have ht : (2 : ZMod p) ≠ 0 := by simpa using nonzero_num Nat.prime_two hp2
    haveI : NeZero (2 : ZMod p) := ⟨ht⟩
    have ht3 : (3 : ZMod p) ≠ 0 := by simpa using nonzero_num Nat.prime_three h3
    have ht13 : (13 : ZMod p) ≠ 0 := by simpa using nonzero_num (by decide : Nat.Prime 13) h13
    have ha : B (ZMod p) j ≠ 0 := by
      intro hb
      rw [Layer.A_infty hb] at zero
      exact mul_ne_zero ht13 (pow_ne_zero _ (B_C_ne hj hb)) zero
    have hz : (xDen j : ZMod p) ≠ 0 := by rwa [cast_den]
    by_cases hh : (G j : ZMod p) = 0
    · refine Or.inr (val_zero (r:=p) ?_)
      intro hv
      rw [G,castG] at hh
      rw [H,castH] at hv
      have b := bezout (xNum j : ZMod p) (xDen j : ZMod p)
      rw [hh,hv,mul_zero,mul_zero,add_zero] at b
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero _ ht)
        (pow_ne_zero _ ht3)) ht13) (pow_ne_zero _ hz) b.symm
    · exact Or.inl (val_zero hh)
  · rw [factor hj,Int.cast_mul] at zero
    exact Or.inl (val_zero (left_ne_zero_of_mul zero))

def obs (l j : ℕ) : Prop := ∃ a b : ℤ, b ≠ 0 ∧ H j * b^l = G j ^ 6 * a^l

private theorem extractTwo {n : ℕ} (hn : n ≠ 0)
    (h : ∀ r : ℕ, r.Prime → r ≠ 2 → l ∣ padicValNat r n) :
    ∃ z : ℕ, n = 2 ^ padicValNat 2 n * z ^ l := by
  let f (p : ℕ) := p ^ n.factorization p
  let S := n.primeFactors.erase 2
  rw [← Nat.factorization_def n Nat.prime_two]
  refine ⟨ ∏ p ∈ S, p ^ (n.factorization p / l), ?_⟩
  have hp : (∏ p ∈ S, p ^ (n.factorization p / l)) ^ l = ∏ p ∈ S, f p := by
    rw [← Finset.prod_pow]
    refine Finset.prod_congr rfl fun p hp => ?_
    obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hp
    have hprime := (Nat.mem_primeFactors.mp hmem).1
    have hdiv : l ∣ n.factorization p := by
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

lemma oddValue {x : ℤ} (hx : x ≠ 0) (hl : Odd l)
    (hval : ∀ p : ℕ, p.Prime → p ≠ 2 → l ∣ padicValNat p x.natAbs) :
    ∃ z : ℤ, x = 2 ^ padicValNat 2 x.natAbs * z ^ l := by
  obtain ⟨z,h⟩ := extractTwo (Int.natAbs_ne_zero.mpr hx) hval
  have h' : (x.natAbs : ℤ) = 2^(padicValNat 2 x.natAbs) * (z:ℤ)^l := by exact_mod_cast h
  rcases Int.natAbs_eq x with hp|hn
  · exact ⟨_,hp.trans h'⟩
  · exact ⟨-((z:ℤ)),by rw [hl.neg_pow,mul_neg,←h']; exact hn⟩
end Family.Split
