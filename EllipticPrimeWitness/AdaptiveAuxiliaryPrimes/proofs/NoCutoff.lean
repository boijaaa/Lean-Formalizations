import Mathlib.NumberTheory.LSeries.PrimesInAP

namespace AdaptiveAuxiliaryPrimes
def mesh (a m : ℕ) : ℕ → ℕ
  | 0 => m
  | c+1 => mesh a m c * (a*(c+1)+1)

lemma mesh_base (a m K : ℕ) : m ∣ mesh a m K := by
  induction K with
  | zero => exact dvd_refl _
  | succ k ih => exact dvd_mul_of_dvd_left ih _

lemma mesh_coprime {a m : ℕ} (h : a.Coprime m) (K : ℕ) : a.Coprime (mesh a m K) := by
  induction K with
  | zero => exact h
  | succ k ih =>
    rw [mesh,Nat.coprime_mul_iff_right,Nat.coprime_mul_left_add_right]
    exact ⟨ih,Nat.coprime_one_right _⟩

lemma mesh_div (a m K c : ℕ) (hc : 0 < c) (hk : c ≤ K) : a*c+1 ∣ mesh a m K := by
  induction K with
  | zero => omega
  | succ k ih =>
    rw [mesh]
    rcases Nat.eq_or_lt_of_le hk with h | h
    · subst c; exact dvd_mul_left _ _
    · exact dvd_mul_of_dvd_left (ih (by omega)) _

/-- Even if we prescribe a reduced residue class for the level, no fixed
cofactor budget can guarantee a usable prime. -/
theorem escape {a m : ℕ} (ha : 0 < a) (hm : m ≠ 0) (h : a.Coprime m) (K N : ℕ) :
    ∃ l > N, l.Prime ∧ l ≡ a [MOD m] ∧
      ∀ c : ℕ, 0 < c → c ≤ K → ¬ (l*c+1).Prime := by
  have hn : mesh a m K ≠ 0 := by
    induction K with
    | zero => exact hm
    | succ k ih => rw [mesh]; exact mul_ne_zero ih (Nat.succ_ne_zero _)
  obtain ⟨l,hl,hpr,he⟩ := Nat.forall_exists_prime_gt_and_modEq (N+a) hn (mesh_coprime h K)
  refine ⟨l,by omega,hpr,he.of_dvd (mesh_base a m K),?_⟩
  intro c hc hk hp
  have hd := ((he.of_dvd (mesh_div a m K c hc hk)).mul_right c).add_right 1
  have div : a*c+1 ∣ l*c+1 := Nat.modEq_zero_iff_dvd.mp
    (hd.trans (Nat.modEq_zero_iff_dvd.mpr (dvd_refl _)))
  rcases (Nat.dvd_prime hp).mp div with h1|h2
  · have := Nat.mul_pos ha hc; omega
  · have := Nat.mul_lt_mul_of_pos_right (show a < l by omega) hc; omega

def Blind (l K : ℕ) : Prop :=
  ∀ q : ℕ, q.Prime → q ≤ l*K+1 → l.Coprime (q-1)

theorem blind {l K : ℕ} (hl : l.Prime)
    (skip : ∀ c : ℕ, 0 < c → c ≤ K → ¬ (l*c+1).Prime) : Blind l K := by
  intro q hp hq
  apply hl.coprime_iff_not_dvd.mpr
  rintro ⟨c,hc⟩
  have h2 := hp.two_le
  have hc0 : 0 < c := by by_contra! h; rw [show c=0 by omega,mul_zero] at hc; omega
  have hcK : c ≤ K := Nat.le_of_mul_le_mul_left (by omega) hl.pos
  exact skip c hc0 hcK (by rwa [show l*c+1 = q by omega])

theorem levels (K N : ℕ) :
    ∃ l > N, l.Prime ∧ 13 < l ∧ l ≡ 2847317 [MOD 17083908] ∧ Blind l K := by
  obtain ⟨l,hl,hp,he,hs⟩ := escape (a:=2847317) (m:=17083908) (by decide)
    (by decide) (by decide) K (N+13)
  exact ⟨l,by omega,hp,by omega,he,blind hp hs⟩
#print axioms levels
end AdaptiveAuxiliaryPrimes
