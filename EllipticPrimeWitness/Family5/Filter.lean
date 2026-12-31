import Chain

/-! The implication behind LayerSieve.py. The valuation formula, periodic table
and finite exclusions are inputs here. They have separate, non-Lean proofs. -/
noncomputable section
namespace Family.Balance
variable {l p h d j : ℕ} [Fact p.Prime]

def TwoFormula : Prop := ∀ n : ℕ, 0 < n → n.Coprime 6 →
  padicValNat 2 (Layer.A n).natAbs = 56 * n^2

structure Table (l p d h : ℕ) [Fact p.Prime] (g : ZMod p) (C : ℕ → ZMod p) : Prop where
  exponent : l*d = p-1
  positive : 0 < h
  unit : g ≠ 0
  nonzero : ∀ n : ℕ, 0 < n → n.Coprime 6 → (Layer.A n : ZMod p) ≠ 0
  table : ∀ n : ℕ, 0 < n → n.Coprime 6 →
    (Layer.A n : ZMod p)^d = C (n%h) * g^(n^2)
  empty : ∀ b : ℕ, b < h → b.Coprime (h.gcd 6) → ∃ i : ℕ, i < 4 ∧
    C ((13^(i+1)*b)%h) ≠ C ((13^i*b)%h)^169

lemma value_of_power (h2 : TwoFormula) (hl : 0 < l) (hp : (2:ZMod p) ≠ 0) (he : l*d = p-1)
    (hj : 0 < j) (hc : j.Coprime 6) (hv : (Layer.A j : ZMod p) ≠ 0)
    (ha : PowerAt l j) :
    (Layer.A j : ZMod p)^d = ((2 : ZMod p)^d)^(56*j^2) := by
  have hv' : Layer.A j ≠ 0 := fun e => hv (by rw [e, Int.cast_zero])
  obtain ⟨a,ha,z,hz⟩ := ha
  have e := h2 j hj hc
  rw [hz] at hv hv' e
  push_cast at hv
  have hn : z ≠ 0 := by
    intro h
    rw [h,zero_pow hl.ne',mul_zero] at hv'
    exact hv' rfl
  have hnp : (z:ZMod p) ≠ 0 := by
    intro h
    rw [h,zero_pow hl.ne',mul_zero] at hv
    exact hv rfl
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_pow,
    show (2:ℤ).natAbs = 2 by decide, padicValNat.mul (by positivity)
      (pow_ne_zero _ (Int.natAbs_ne_zero.mpr hn)), padicValNat.prime_pow, padicValNat.pow] at e
  rw [hz,←e]
  push_cast
  rw [mul_pow,← pow_mul,← pow_mul,he,ZMod.pow_card_sub_one_eq_one hnp,
    mul_one, pow_add, pow_mul _ l, ←pow_mul _ d l, Nat.mul_comm d l, he,
    ZMod.pow_card_sub_one_eq_one hp,one_pow,mul_one,←pow_mul, Nat.mul_comm a d]

theorem table_excludes {g : ZMod p} {C : ℕ → ZMod p} (h2 : TwoFormula)
    (hl : 0 < l) (hp : (2:ZMod p) ≠ 0) (ht : Table l p d h g C)
    (hj : 0 < j) (hc : j.Coprime 6) : ¬ FiveAt l j := by
  intro hf
  obtain ⟨i,hi,hbad⟩ := ht.empty (j%h) (Nat.mod_lt _ ht.positive) (mod_good hc)
  have roweq (k : ℕ) (hk : k ≤ 4) :
      C ((13^k*(j%h))%h) * g^((13^k*j)^2) = ((2 : ZMod p)^d)^(56*(13^k*j)^2) := by
    have hn : 0 < 13^k*j := by positivity
    have hcop : (13^k*j).Coprime 6 :=
      Nat.coprime_mul_iff_left.mpr ⟨(show Nat.Coprime 13 6 by decide).pow_left k,hc⟩
    rw [Nat.mul_mod_mod, ←ht.table _ hn hcop]
    exact value_of_power h2 hl hp ht.exponent hn hcop (ht.nonzero _ hn hcop) (hf k hk)
  have hprev := congrArg (fun x : ZMod p => x^169) (roweq i (by omega))
  rw [mul_pow,←pow_mul,←pow_mul,mul_assoc 56,
      show (13^i*j)^2 * 169 = (13^(i+1)*j)^2 by rw [pow_succ]; ring] at hprev
  apply hbad
  exact mul_right_cancel₀ (pow_ne_zero _ ht.unit)
    ((roweq (i+1) (by omega)).trans hprev.symm)

/-- The explicitly cross-multiplied identity used in the larger range.
    C(b) is the character of ψ₁₃(t_b) in the finite field. -/
structure Orbit (l p d h : ℕ) [Fact p.Prime] (C : ℕ → ZMod p) : Prop where
  exponent : l*d = p-1
  positive : 0 < h
  nonzero : ∀ n : ℕ, 0 < n → n.Coprime 6 → (Layer.A n : ZMod p) ≠ 0
  step : ∀ n : ℕ, 0 < n → n.Coprime 6 →
    (Layer.A (13*n) : ZMod p)^d * C (n%h) =
      ((Layer.A n : ZMod p)^d)^169 * C ((13*n)%h)
  empty : ∀ b : ℕ, b < h → b.Coprime (h.gcd 6) → ∃ i : ℕ, i < 4 ∧
    C ((13^i*b)%h) ≠ C ((13^(i+1)*b)%h)

theorem orbit_excludes {C : ℕ → ZMod p} (h2 : TwoFormula)
    (hl : 0 < l) (hp : (2:ZMod p) ≠ 0) (ht : Orbit l p d h C)
    (hj : 0 < j) (hc : j.Coprime 6) : ¬ FiveAt l j := by
  intro hf
  obtain ⟨i,hi,hbad⟩ := ht.empty (j%h) (Nat.mod_lt _ ht.positive) (mod_good hc)
  have hc' (k : ℕ) : (13^k*j).Coprime 6 :=
    Nat.coprime_mul_iff_left.mpr ⟨(show Nat.Coprime 13 6 by decide).pow_left k,hc⟩
  have roweq (k : ℕ) (hk : k ≤ 4) :
      (Layer.A (13^k*j) : ZMod p)^d = ((2 : ZMod p)^d)^(56*(13^k*j)^2) :=
    value_of_power h2 hl hp ht.exponent (by positivity) (hc' k)
      (ht.nonzero _ (by positivity) (hc' k)) (hf k hk)
  have step := ht.step _ (by positivity : 0 < 13^i*j) (hc' i)
  rw [←mul_assoc,←pow_succ',roweq (i+1) (by omega),roweq i (by omega),
    ←pow_mul _ _ 169,show 56*(13^i*j)^2 * 169 = 56*(13^(i+1)*j)^2 by rw [pow_succ]; ring] at step
  apply hbad
  rw [Nat.mul_mod_mod,Nat.mul_mod_mod]
  exact mul_left_cancel₀ (pow_ne_zero _ (pow_ne_zero _ hp)) step

end Family.Balance
end
#print axioms Family.Balance.value_of_power
#print axioms Family.Balance.table_excludes
#print axioms Family.Balance.orbit_excludes
