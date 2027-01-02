import OneLevel
noncomputable section
namespace Family.Split
open Family.Balance
set_option maxHeartbeats 12000000
set_option maxRecDepth 12000

-- A local test fails only if both factors are units and the character disagrees.
local notation "K" => ZMod 47
local instance : Fact (Nat.Prime 47) := ⟨by decide⟩
local instance : NeZero (2:K) := ⟨by decide⟩
def rejected (n : ℕ) : Prop := rejects 2 (Family.C K n) (B K n)
def cell (i : ℕ) : Prop := bval K i ≠ 0 ∧ rejects 2 (cval K i) (bval K i)
instance (i : ℕ) : Decidable (cell i) := by unfold cell; infer_instance
lemma period47 : B K 48 = 0 := by rw [b_eq]; decide +kernel
lemma table47 : ∀ i : ℕ, i < 48 → i.Coprime 6 →
    cell i ∨ cell (13*i%48) := by
  intro i hi
  interval_cases i <;> decide +kernel
lemma positive47 {i : ℕ} (h : cell i) : 0 < i := by
  by_contra! hn
  have : i=0 := by omega
  subst i
  exact (by decide +kernel : ¬cell 0) h
lemma lift47 {j : ℕ} (h : cell (j%48)) : rejected j := by
  have hn := positive47 h
  obtain ⟨h1,h2⟩ := h
  rw [← b_eq] at h1 h2
  rw [← c_eq hn] at h2
  obtain ⟨nz,t⟩ := per (j:=j) period47 h1
  unfold rejected
  rw [ratio_reject nz]
  rw [ratio_reject h1] at h2
  change rejects 2 (T K j) 1
  rw [t]
  exact h2

theorem pair47 {j : ℕ} (hc : j.Coprime 6) :
    rejected j ∨ rejected (13*j) := by
  have hh : (j%48).Coprime 6 := by
    have h' := mod_good (k:=48) hc
    exact h'
  rcases table47 _ (Nat.mod_lt j (by decide)) hh with h|h
  · exact Or.inl (lift47 h)
  · have eq : 13*(j%48)%48 = 13*j%48 := by omega
    rw [eq] at h
    exact Or.inr (lift47 h)

lemma survives {n : ℕ} (h : n%48 = 5) : ¬rejected n := by
  have ht : bval K (n%48) ≠ 0 ∧
      ¬ rejects 2 (cval K (n%48)) (bval K (n%48)) := by rw [h]; decide +kernel
  rw [←b_eq,← c_eq (by omega)] at ht
  obtain ⟨nz,t⟩ := per (j:=n) period47 ht.1
  intro hr
  unfold rejected at hr
  rw [ratio_reject nz] at hr
  change rejects 2 (T K n) 1 at hr
  rw [t] at hr
  exact ht.2 ((ratio_reject ht.1 _).mpr hr)

-- Whichever ONE stage is chosen, a legal index survives.
theorem every_single_fails (i : ℕ) :
    ∃ j : ℕ, 0 < j ∧ j.Coprime 6 ∧ ¬rejected (13^i*j) := by
  refine ⟨37^i*5,by positivity,
    Nat.Coprime.mul_left ((by decide : Nat.Coprime 37 6).pow_left _) (by decide),survives ?_⟩
  rw [←mul_assoc,←mul_pow]
  have he : Nat.ModEq 48 ((13*37)^i) (1^i) := (by decide : Nat.ModEq 48 (13*37) 1).pow i
  simpa only [Nat.ModEq,one_pow,one_mul] using he.mul_right 5

theorem exact_minimum :
    (∀ j : ℕ, 0 < j → j.Coprime 6 → rejected j ∨ rejected (13*j)) ∧
    (∀ i : ℕ, ∃ j : ℕ, 0 < j ∧ j.Coprime 6 ∧ ¬rejected (13^i*j)) :=
  ⟨fun _ _ hc => pair47 hc, every_single_fails⟩

theorem no_pair23 {j : ℕ} (hj : 0 < j) (hc : j.Coprime 6) :
    ¬(PowerAt 23 j ∧ PowerAt 23 (13*j)) := by
  rintro ⟨a,b⟩
  rcases pair47 hc with u|v
  · exact exclude (l:=23) (p:=47) (c:=2) hj hc (by decide) (by decide) (by decide) u a
  · exact exclude (l:=23) (p:=47) (c:=2) (by positivity : 0 < 13*j)
      (Nat.Coprime.mul_left (by decide) hc) (by decide) (by decide) (by decide) v b

#print axioms exact_minimum
#print axioms no_pair23
end Family.Split
