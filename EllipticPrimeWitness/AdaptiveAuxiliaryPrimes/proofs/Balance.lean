import Layer

/-!
For m = 169*j, use the integral product D = A₁₆₉ A₁₃^c.
Its degree is a multiple of the level when c ≡ -170 mod ℓ.
Hence the class of its reduction can be checked using just the point [j]P.
-/
noncomputable section
namespace Family.Balance
open WeierstrassCurve Polynomial
set_option maxHeartbeats 1500000
variable {l j c : ℕ}
/-- Factor out all l-th powers, leaving a power of 2. -/
theorem factor_at_two {n : ℕ} (hn : n ≠ 0)
    (h : ∀ r : ℕ, r.Prime → r ≠ 2 → l ∣ padicValNat r n) :
    ∃ e z : ℕ, n = 2 ^ e * z ^ l := by
  let f (p : ℕ) := p ^ n.factorization p
  let S := n.primeFactors.erase 2
  refine ⟨n.factorization 2, ∏ p ∈ S, p ^ (n.factorization p / l), ?_⟩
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

theorem signed_class {x : ℤ} (ho : Odd l) (hx : x ≠ 0)
    (h : ∀ r : ℕ, r.Prime → r ≠ 2 → l ∣ padicValNat r x.natAbs) :
    ∃ e z, e < l ∧ x = 2 ^ e * (z:ℤ) ^ l := by
  obtain ⟨a,b,hb⟩ := factor_at_two (Int.natAbs_ne_zero.mpr hx) h
  have hab : (x.natAbs : ℤ) = 2 ^ (a%l) * ((2:ℤ)^(a/l)*b)^l := by
    have hh : (x.natAbs : ℤ) = 2 ^ a * (b:ℤ)^l := by exact_mod_cast hb
    rw [hh, mul_pow, ← pow_mul, ← mul_assoc, ← pow_add, Nat.mul_comm (a/l), Nat.mod_add_div]
  rcases Int.natAbs_eq x with hp|hn
  · exact ⟨_,_,Nat.mod_lt a ho.pos, hp.trans hab⟩
  · exact ⟨_, -((2:ℤ)^(a/l)*b), Nat.mod_lt a ho.pos, by rw [hn, hab, ho.neg_pow, mul_neg]⟩

def blend (c j : ℕ) : ℤ := A j * Layer.A j ^ c

section
local instance : Fact (Nat.Prime 3) := ⟨by decide⟩
local instance : Fact (Nat.Prime 13) := ⟨by decide⟩
local instance : NeZero (2:ZMod 3) := ⟨by decide⟩
local instance : NeZero (2:ZMod 13) := ⟨by decide⟩
variable {K : Type} [Field K]
def sq (x : K) := 4*(x^3+1)
def reducedEDS (x : K) (n : ℕ) := preNormEDS' ((sq x)^2) (3*x^4 + 12*x) (2*(x^6 + 20*x^3 - 8)) n
theorem sq_eq (x : K) : (curve K).Ψ₂Sq.eval x = sq x := by
  simp [Ψ₂Sq, b₂,b₄,b₆,curve,sq]
  ring
theorem u_eq (x : K) (n : ℕ) : ((curve K).preΨ' n).eval x = reducedEDS x n := by
  rw [preΨ', ← coe_evalRingHom, map_preNormEDS', coe_evalRingHom, eval_pow, sq_eq]
  unfold reducedEDS
  congr 1
  · simp only [Ψ₃,b₂,b₄,b₆,b₈,curve, eval_add,eval_mul,eval_ofNat,eval_pow,eval_C,eval_X]; ring
  · simp [preΨ₄,b₂,b₄,b₆,b₈,curve]; ring
def bval (K : Type) [Field K] (k : ℕ) : K := (reducedEDS (78:K) k)^2 * if Even k then sq 78 else 1
def cval (K : Type) [Field K] (k : ℕ) : K := 78 * bval K k - reducedEDS (78:K) (k+1) * reducedEDS 78 (k-1) * if Even k then 1 else sq 78
theorem b_eq (k : ℕ) : B K k = bval K k := by
  rw [B, ΨSq_ofNat, eval_mul,eval_pow,u_eq,apply_ite (eval 78),sq_eq,eval_one]
  rfl
theorem c_eq {k : ℕ} (hk : 0 < k) : C K k = cval K k := by
  rw [C, WeierstrassCurve.Φ, eval_sub, eval_mul,eval_X,show ((curve K).ΨSq k).eval 78 = bval K k from b_eq _,
    eval_mul,eval_mul,←Nat.cast_add_one,show (k : ℤ) - 1 = ↑(k-1) by omega,preΨ_ofNat,preΨ_ofNat,u_eq,u_eq,apply_ite (eval 78),eval_one,sq_eq]
  simp [cval]

lemma units (hc : j.Coprime 6) :
    (Layer.A j : ZMod 3) ≠ 0 ∧ (Layer.A j : ZMod 13) ≠ 0 := by
  obtain ⟨hb,ht⟩ := threeZero hc b3 (by decide)
  obtain ⟨hb',ht'⟩ := threeZero hc b13 (by decide)
  rw [Layer.A_eval hb, Layer.A_eval hb', ht, ht', Layer.f, Layer.f, u_eq, u_eq]
  exact ⟨mul_ne_zero (by decide +kernel) (pow_ne_zero _ hb),
    mul_ne_zero (by decide +kernel) (pow_ne_zero _ hb')⟩
lemma blend_units (c : ℕ) (hc : j.Coprime 6) :
    (blend c j : ZMod 3) ≠ 0 ∧ (blend c j : ZMod 13) ≠ 0 := by
  unfold blend
  push_cast
  exact ⟨mul_ne_zero (A_units hc).1 (pow_ne_zero _ (units hc).1),
    mul_ne_zero (A_units hc).2 (pow_ne_zero _ (units hc).2)⟩
end

/-- The conclusion needed by the volume theorem. -/
def PrimeAt (l m r : ℕ) : Prop :=
  r.Prime ∧ 5 ≤ r ∧ r ≠ 13 ∧ 13^(padicValNat 13 m-1) ≤ 2*r+1 ∧
  padicValRat r (T ℚ m) < 0 ∧
  padicValRat r (J (T ℚ m)) = 3 * padicValRat r (T ℚ m) ∧
  padicValRat r (J (T ℚ m)) < 0 ∧ ¬ (l:ℤ) ∣ padicValRat r (J (T ℚ m))

theorem transfer (hl : l.Prime) (hl5 : 5 ≤ l) (hj : 0 < j) (hc : j.Coprime 6)
    {r : ℕ} (hr : r.Prime) (h2 : r ≠ 2)
    (hd : ¬l ∣ padicValNat r (blend c j).natAbs) : PrimeAt l (169*j) r := by
  haveI : Fact r.Prime := ⟨hr⟩
  haveI : Fact (Nat.Prime 13) := ⟨by decide⟩
  have h3 : r ≠ 3 := by rintro rfl; exact hd (by rw [val_zero (blend_units c hc).1]; exact dvd_zero _)
  have h13 : r ≠ 13 := by rintro rfl; exact hd (by rw [val_zero (blend_units c hc).2]; exact dvd_zero _)
  have h5 : 5 ≤ r := by by_contra! he; interval_cases r <;> contradiction
  have hA : A j ≠ 0 := by exact_mod_cast noZeroCast (A_units hc).1
  have ha : Layer.A j ≠ 0 := by exact_mod_cast noZeroCast (units hc).1
  rw [blend, Int.natAbs_mul, Int.natAbs_pow, padicValNat.mul
    (Int.natAbs_ne_zero.mpr hA) (pow_ne_zero c (Int.natAbs_ne_zero.mpr ha)), padicValNat.pow] at hd
  have aux : ∃ e : ℕ, ¬l ∣ e ∧ padicValRat r (T ℚ (169*j)) = -2 * (e : ℤ) ∧
      13^(padicValNat 13 j+1) ≤ 2*r+1 := by
    by_cases h : l ∣ padicValNat r (A j).natAbs
    · have hn : ¬ l ∣ padicValNat r (Layer.A j).natAbs := fun hh =>
        hd (dvd_add h (dvd_mul_of_dvd_right hh _))
      have hz : (Layer.A j : ZMod r) = 0 := by
        by_contra h0
        exact hn (by rw [val_zero h0]; exact dvd_zero _)
      have hpos : padicValNat r (Layer.A j).natAbs ≠ 0 := fun e => hn (by rw [e]; exact dvd_zero _)
      obtain ⟨hv,lo⟩ := Layer.at_root h2 h13 hj ha hz
      rw [show 169*j = 13*(13*j) by ring, Layer.persist h2 h13 (by omega) (hv.trans_lt (by omega))]
      exact ⟨_,hn,hv,lo⟩
    · have hz : (A j : ZMod r) = 0 := by
        by_contra h0
        exact h (by rw [val_zero h0]; exact dvd_zero _)
      exact ⟨_,h,at_root h2 h13 hj hA hz⟩
  obtain ⟨e,he,hv,lo⟩ := aux
  have he0 : e ≠ 0 := by rintro rfl; exact he (dvd_zero _)
  have ht : padicValRat r (T ℚ (169*j)) < 0 := by omega
  have hJ := jval h2 _ ht
  refine ⟨hr,h5,h13,?_,ht,hJ,by omega,?_⟩
  · have hw : padicValNat 13 169 = 2 := padicValNat.prime_pow (p:=13) 2
    rwa [padicValNat.mul (by decide) hj.ne',hw,show 2+padicValNat 13 j-1 = padicValNat 13 j+1 by omega]
  · rw [hJ,hv,show (3:ℤ)*(-2*e) = -((↑(6*e:ℕ)):ℤ) by push_cast; ring, dvd_neg,
      Int.natCast_dvd_natCast,hl.dvd_mul]
    have h6 : ¬ l ∣ 6 := by
      intro hh
      have := Nat.le_of_dvd (by decide : 0 < 6) hh
      interval_cases l <;> contradiction
    exact not_or.mpr ⟨h6,he⟩

def Balanced (l c : ℕ) := l ∣ 14280 + 84*c

theorem exists_balance (l : ℕ) (hp : 0 < l) : ∃ c, Balanced l c := by
  refine ⟨170*(l-1), 14280, ?_⟩
  rw [Nat.mul_comm l]
  omega

def evalClass {K : Type} [Field K] (c : ℕ) (t : K) :=
  (f K).eval t * ((Layer.f K).eval t)^c

/-- A complete list of *possible* character values in the prime field. -/
def Local (l c p d k : ℕ) [Fact p.Prime] (S : List (ZMod p)) : Prop :=
  l*d = p-1 ∧ 0 < k ∧ B (ZMod p) k = 0 ∧
  ∀ i : ℕ, i < k → i.Coprime (Nat.gcd k 6) →
    B (ZMod p) i ≠ 0 ∧ evalClass c (T (ZMod p) i) ^ d ∈ S

lemma mod_good {k : ℕ} (hc : j.Coprime 6) : (j%k).Coprime (Nat.gcd k 6) := by
  let g := Nat.gcd k 6
  have h : j.Coprime g := hc.of_dvd_right (Nat.gcd_dvd_right k 6)
  change (j%k).Coprime g
  rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_comm, Nat.gcd_rec g (j%k),
    Nat.mod_mod_of_dvd j (show g ∣ k from Nat.gcd_dvd_left _ _), ← Nat.gcd_rec, Nat.gcd_comm]
  exact h

lemma test {p d k : ℕ} [Fact p.Prime] [NeZero (2 : ZMod p)] {S : List (ZMod p)}
    (hu : Balanced l c) (hh : Local l c p d k S) (hc : j.Coprime 6) :
    (blend c j : ZMod p)^d ∈ S := by
  obtain ⟨he,hk,hb,hs⟩ := hh
  obtain ⟨hn,ht⟩ := hs (j%k) (Nat.mod_lt _ hk) (mod_good hc)
  obtain ⟨h1,h2⟩ := per (j:=j) hb hn
  obtain ⟨t,ht'⟩ := hu
  have exp : (14280+84*c)*d = (p-1)*t := by rw [ht',←he]; ring
  have hz : (blend c j : ZMod p) = evalClass c (T (ZMod p) j) *
      (B (ZMod p) j)^(14280+84*c) := by
    rw [blend, Int.cast_mul, Int.cast_pow, A_eval h1, Layer.A_eval h1,
      evalClass, mul_pow, ← pow_mul, pow_add]
    ring
  rw [hz, mul_pow, ← pow_mul, exp, pow_mul, ZMod.pow_card_sub_one_eq_one h1, one_pow, mul_one, h2]
  exact ht

theorem restrict_class {p d k a : ℕ} [Fact p.Prime] [NeZero (2 : ZMod p)]
    {S : List (ZMod p)} (hu : Balanced l c) (hh : Local l c p d k S)
    (h0 : 0 ∉ S) (hc : j.Coprime 6) {z : ℤ} (he : blend c j = 2^a * z^l) :
    ((2:ZMod p)^a)^d ∈ S := by
  have ha := test hu hh hc
  rw [he,Int.cast_mul,Int.cast_pow,Int.cast_pow,Int.cast_ofNat,mul_pow,
    ← pow_mul (z:ZMod p),hh.1] at ha
  have hn : (z : ZMod p) ≠ 0 := by
    intro hz
    have hp : p-1 ≠ 0 := by have := (Fact.out : p.Prime).two_le; omega
    rw [hz,zero_pow hp,mul_zero] at ha
    exact h0 ha
  rwa [ZMod.pow_card_sub_one_eq_one hn,mul_one] at ha

def NoClass (l c : ℕ) : Prop :=
  ∀ j : ℕ, j.Coprime 6 → ∀ a : ℕ, a < l → ∀ z : ℤ, blend c j ≠ 2^a * z^l

theorem from_no_class (hl : l.Prime) (hl5 : 5 ≤ l) (hn : NoClass l c)
    {m : ℕ} (hm : 0 < m) (hc : m.Coprime 6) (hw : 2 ≤ padicValNat 13 m) :
    ∃ r, PrimeAt l m r := by
  haveI : Fact (Nat.Prime 13) := ⟨by decide⟩
  have hm' : 169 ∣ m := (padicValNat_dvd_iff_le hm.ne').mpr hw
  obtain ⟨j,rfl⟩ := hm'
  have h6 := (Nat.coprime_mul_iff_left.mp hc).2
  by_contra! h
  have hdiv : ∀ r : ℕ, r.Prime → r ≠ 2 → l ∣ padicValNat r (blend c j).natAbs := by
    intro r hr h2
    by_contra hd
    exact h r (transfer hl hl5 (by omega) h6 hr h2 hd)
  have hz : blend c j ≠ 0 := by exact_mod_cast noZeroCast (blend_units c h6).1
  obtain ⟨a,z,ha,he⟩ := signed_class (hl.odd_of_ne_two (by omega)) hz hdiv
  exact hn j h6 a ha z he
/-- Two auxiliary primes with disjoint sets of allowed 2-classes suffice. -/
theorem pair {p d k q b h : ℕ} [Fact p.Prime] [Fact q.Prime]
    [NeZero (2 : ZMod p)] [NeZero (2 : ZMod q)]
    {S : List (ZMod p)} {U : List (ZMod q)}
    (hu : Balanced l c) (hp : Local l c p d k S) (hq : Local l c q b h U)
    (z1 : 0 ∉ S) (z2 : 0 ∉ U)
    (empty : ∀ a : Fin l, ¬ (((2:ZMod p)^a.val)^d ∈ S ∧ ((2:ZMod q)^a.val)^b ∈ U)) :
    NoClass l c := by
  intro j hc a ha z he
  exact empty ⟨a,ha⟩ ⟨restrict_class hu hp z1 hc he,restrict_class hu hq z2 hc he⟩

def row {p : ℕ} [Fact p.Prime] (c d i : ℕ) (S : List (ZMod p)) : Prop :=
  bval (ZMod p) i ≠ 0 ∧
  (reducedEDS (cval (ZMod p) i / bval (ZMod p) i) 169 *
    reducedEDS (cval (ZMod p) i / bval (ZMod p) i) 13 ^ c) ^ d ∈ S

instance rowDec {p : ℕ} [Fact p.Prime] (c d i : ℕ) (S : List (ZMod p)) :
    Decidable (row c d i S) := by unfold row; infer_instance

theorem make_local {p d k : ℕ} [Fact p.Prime] {S : List (ZMod p)}
    (he : l*d = p-1) (hk : 0 < k) (hb : bval (ZMod p) k = 0)
    (hs : ∀ i : ℕ, i < k → i.Coprime (Nat.gcd k 6) → 0 < i ∧ row c d i S) :
    Local l c p d k S := by
  refine ⟨he,hk, by rwa [b_eq], ?_⟩
  intro i hi hc
  obtain ⟨h0,ht⟩ := hs i hi hc
  rw [evalClass,T,f,Layer.f, u_eq,u_eq,b_eq,c_eq h0]
  exact ht

end Family.Balance
end
#print axioms Family.Balance.transfer
#print axioms Family.Balance.from_no_class
#print axioms Family.Balance.restrict_class
#print axioms Family.Balance.pair
#print axioms Family.Balance.exists_balance
