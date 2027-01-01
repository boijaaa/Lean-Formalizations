import Lean
namespace Panel
structure Table where
  x1E : Nat
  x1U : Nat
  x1P : Nat
  x1G : Nat
  x2E : Nat
  x2U : Nat
  x2P : Nat
  x2G : Nat
  x3E : Nat
  x3U : Nat
  x3P : Nat
  x3G : Nat
def target : Table := ⟨1, 0, 1, 1, 0, 1, 1, 1, 0, 0, 1, 0⟩
def binary (t : Table) := t.x1E ≤ 1 ∧ t.x1U ≤ 1 ∧ t.x1P ≤ 1 ∧ t.x1G ≤ 1 ∧ t.x2E ≤ 1 ∧ t.x2U ≤ 1 ∧ t.x2P ≤ 1 ∧ t.x2G ≤ 1 ∧ t.x3E ≤ 1 ∧ t.x3U ≤ 1 ∧ t.x3P ≤ 1 ∧ t.x3G ≤ 1
def legal (t : Table) := binary t ∧ t.x1E ≤ t.x1G ∧ t.x1U ≤ t.x1G ∧ t.x1G ≤ t.x1P ∧ t.x2E ≤ t.x2G ∧ t.x2U ≤ t.x2G ∧ t.x2G ≤ t.x2P ∧ t.x3E ≤ t.x3G ∧ t.x3U ≤ t.x3G ∧ t.x3G ≤ t.x3P
def constrained (t : Table) := legal t ∧ t.x1P = 1 ∧ t.x1E + t.x1U = t.x1G ∧ t.x2P = 1 ∧ t.x2E + t.x2U = t.x2G ∧ t.x3P = 1 ∧ t.x3E + t.x3U = t.x3G
def separates (t : Table) :=
    (t.x1E ≠ t.x1U ∨ t.x2E ≠ t.x2U ∨ t.x3E ≠ t.x3U) ∧
    (t.x1E ≠ t.x1P ∨ t.x2E ≠ t.x2P ∨ t.x3E ≠ t.x3P) ∧
    (t.x1E ≠ t.x1G ∨ t.x2E ≠ t.x2G ∨ t.x3E ≠ t.x3G) ∧
    (t.x1U ≠ t.x1P ∨ t.x2U ≠ t.x2P ∨ t.x3U ≠ t.x3P) ∧
    (t.x1U ≠ t.x1G ∨ t.x2U ≠ t.x2G ∨ t.x3U ≠ t.x3G) ∧
    (t.x1P ≠ t.x1G ∨ t.x2P ≠ t.x2G ∨ t.x3P ≠ t.x3G)
def cost (m : Table) := m.x1E + m.x1U + m.x1P + m.x1G + m.x2E + m.x2U + m.x2P + m.x2G + m.x3E + m.x3U + m.x3P + m.x3G
def agrees (m t : Table) :=
    (m.x1E > 0 → t.x1E = target.x1E) ∧
    (m.x1U > 0 → t.x1U = target.x1U) ∧
    (m.x1P > 0 → t.x1P = target.x1P) ∧
    (m.x1G > 0 → t.x1G = target.x1G) ∧
    (m.x2E > 0 → t.x2E = target.x2E) ∧
    (m.x2U > 0 → t.x2U = target.x2U) ∧
    (m.x2P > 0 → t.x2P = target.x2P) ∧
    (m.x2G > 0 → t.x2G = target.x2G) ∧
    (m.x3E > 0 → t.x3E = target.x3E) ∧
    (m.x3U > 0 → t.x3U = target.x3U) ∧
    (m.x3P > 0 → t.x3P = target.x3P) ∧
    (m.x3G > 0 → t.x3G = target.x3G)
def safe (ok : Table → Prop) (m : Table) := ∀ t, ok t → agrees m t → separates t
def legal223 (t : Table) := legal t ∧ t.x1P = t.x1G ∧ t.x2P = t.x2G
def pairs223 (t : Table) := constrained t ∧ t.x1P = t.x1G ∧ t.x2P = t.x2G
def legal223Mask : Table := ⟨1, 1, 0, 0, 1, 1, 0, 0, 0, 0, 1, 1⟩
theorem legal223_upper : safe legal223 legal223Mask := by
  intro t ht he
  simp only [pairs223, legal223, constrained, legal, binary] at ht
  simp [agrees, legal223Mask, target] at he
  unfold separates
  repeat' apply And.intro
  all_goals omega
theorem legal223_lower (m : Table) (hs : safe legal223 m) : 6 ≤ cost m := by
  have need0 : 1 ≤ m.x1U := by
    have h := hs ⟨1, 1, 1, 1, 0, 1, 1, 1, 0, 0, 1, 0⟩ (by unfold legal223; simp [pairs223, legal223, constrained, legal, binary])
    simp [agrees, target, separates] at h
    omega
  have need1 : 1 ≤ m.x2E := by
    have h := hs ⟨1, 0, 1, 1, 1, 1, 1, 1, 0, 0, 1, 0⟩ (by unfold legal223; simp [pairs223, legal223, constrained, legal, binary])
    simp [agrees, target, separates] at h
    omega
  have need2 : 1 ≤ m.x3P := by
    have h := hs ⟨1, 0, 1, 1, 0, 1, 1, 1, 0, 0, 0, 0⟩ (by unfold legal223; simp [pairs223, legal223, constrained, legal, binary])
    simp [agrees, target, separates] at h
    omega
  have need3 : 1 ≤ m.x3G := by
    have h := hs ⟨1, 0, 1, 1, 0, 1, 1, 1, 0, 0, 1, 1⟩ (by unfold legal223; simp [pairs223, legal223, constrained, legal, binary])
    simp [agrees, target, separates] at h
    omega
  have need4 : 1 ≤ m.x1E + m.x1P + m.x1G := by
    have h := hs ⟨0, 0, 0, 0, 0, 1, 1, 1, 0, 0, 1, 0⟩ (by unfold legal223; simp [pairs223, legal223, constrained, legal, binary])
    simp [agrees, target, separates] at h
    omega
  have need5 : 1 ≤ m.x2U + m.x2P + m.x2G := by
    have h := hs ⟨1, 0, 1, 1, 0, 0, 0, 0, 0, 0, 1, 0⟩ (by unfold legal223; simp [pairs223, legal223, constrained, legal, binary])
    simp [agrees, target, separates] at h
    omega
  unfold cost
  omega
theorem legal223_minimum : (∀ m, safe legal223 m → 6 ≤ cost m) ∧ ∃ m, safe legal223 m ∧ cost m = 6 :=
  ⟨legal223_lower, legal223Mask, legal223_upper, rfl⟩
#print axioms legal223_minimum
def pairs223Mask : Table := ⟨1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1⟩
theorem pairs223_upper : safe pairs223 pairs223Mask := by
  intro t ht he
  simp only [pairs223, legal223, constrained, legal, binary] at ht
  simp [agrees, pairs223Mask, target] at he
  unfold separates
  repeat' apply And.intro
  all_goals omega
theorem pairs223_lower (m : Table) (hs : safe pairs223 m) : 3 ≤ cost m := by
  have need0 : 1 ≤ m.x1E + m.x1U := by
    have h := hs ⟨0, 1, 1, 1, 0, 1, 1, 1, 0, 0, 1, 0⟩ (by unfold pairs223; simp [pairs223, legal223, constrained, legal, binary])
    simp [agrees, target, separates] at h
    omega
  have need1 : 1 ≤ m.x2E + m.x2U := by
    have h := hs ⟨1, 0, 1, 1, 1, 0, 1, 1, 0, 0, 1, 0⟩ (by unfold pairs223; simp [pairs223, legal223, constrained, legal, binary])
    simp [agrees, target, separates] at h
    omega
  have need2 : 1 ≤ m.x3E + m.x3G := by
    have h := hs ⟨1, 0, 1, 1, 0, 1, 1, 1, 1, 0, 1, 1⟩ (by unfold pairs223; simp [pairs223, legal223, constrained, legal, binary])
    simp [agrees, target, separates] at h
    omega
  unfold cost
  omega
theorem pairs223_minimum : (∀ m, safe pairs223 m → 3 ≤ cost m) ∧ ∃ m, safe pairs223 m ∧ cost m = 3 :=
  ⟨pairs223_lower, pairs223Mask, pairs223_upper, rfl⟩
#print axioms pairs223_minimum
def binaryMask : Table := ⟨1, 1, 1, 1, 1, 0, 1, 1, 0, 0, 1, 1⟩
theorem binary_upper : safe binary binaryMask := by
  intro t ht he
  simp only [pairs223, legal223, constrained, legal, binary] at ht
  simp [agrees, binaryMask, target] at he
  unfold separates
  repeat' apply And.intro
  all_goals omega
theorem binary_lower (m : Table) (hs : safe binary m) : 9 ≤ cost m := by
  have need0 : 1 ≤ m.x1U := by
    have h := hs ⟨1, 1, 1, 1, 0, 1, 1, 1, 0, 0, 1, 0⟩ (by unfold binary; simp [pairs223, legal223, constrained, legal, binary])
    simp [agrees, target, separates] at h
    omega
  have need1 : 1 ≤ m.x1G := by
    have h := hs ⟨1, 0, 1, 0, 0, 1, 1, 1, 0, 0, 1, 0⟩ (by unfold binary; simp [pairs223, legal223, constrained, legal, binary])
    simp [agrees, target, separates] at h
    omega
  have need2 : 1 ≤ m.x2E := by
    have h := hs ⟨1, 0, 1, 1, 1, 1, 1, 1, 0, 0, 1, 0⟩ (by unfold binary; simp [pairs223, legal223, constrained, legal, binary])
    simp [agrees, target, separates] at h
    omega
  have need3 : 1 ≤ m.x2G := by
    have h := hs ⟨1, 0, 1, 1, 0, 1, 1, 0, 0, 0, 1, 0⟩ (by unfold binary; simp [pairs223, legal223, constrained, legal, binary])
    simp [agrees, target, separates] at h
    omega
  have need4 : 1 ≤ m.x3P := by
    have h := hs ⟨1, 0, 1, 1, 0, 1, 1, 1, 0, 0, 0, 0⟩ (by unfold binary; simp [pairs223, legal223, constrained, legal, binary])
    simp [agrees, target, separates] at h
    omega
  have need5 : 1 ≤ m.x3G := by
    have h := hs ⟨1, 0, 1, 1, 0, 1, 1, 1, 0, 0, 1, 1⟩ (by unfold binary; simp [pairs223, legal223, constrained, legal, binary])
    simp [agrees, target, separates] at h
    omega
  have need6 : 1 ≤ m.x1E + m.x2U := by
    have h := hs ⟨0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 1, 0⟩ (by unfold binary; simp [pairs223, legal223, constrained, legal, binary])
    simp [agrees, target, separates] at h
    omega
  have need7 : 1 ≤ m.x1P + m.x3U := by
    have h := hs ⟨1, 0, 0, 1, 0, 1, 1, 1, 0, 1, 1, 0⟩ (by unfold binary; simp [pairs223, legal223, constrained, legal, binary])
    simp [agrees, target, separates] at h
    omega
  have need8 : 1 ≤ m.x2P + m.x3E := by
    have h := hs ⟨1, 0, 1, 1, 0, 1, 0, 1, 1, 0, 1, 0⟩ (by unfold binary; simp [pairs223, legal223, constrained, legal, binary])
    simp [agrees, target, separates] at h
    omega
  unfold cost
  omega
theorem binary_minimum : (∀ m, safe binary m → 9 ≤ cost m) ∧ ∃ m, safe binary m ∧ cost m = 9 :=
  ⟨binary_lower, binaryMask, binary_upper, rfl⟩
#print axioms binary_minimum
def legalMask : Table := ⟨1, 1, 0, 0, 1, 1, 0, 0, 0, 0, 1, 1⟩
theorem legal_upper : safe legal legalMask := by
  intro t ht he
  simp only [pairs223, legal223, constrained, legal, binary] at ht
  simp [agrees, legalMask, target] at he
  unfold separates
  repeat' apply And.intro
  all_goals omega
theorem legal_lower (m : Table) (hs : safe legal m) : 6 ≤ cost m := by
  have need0 : 1 ≤ m.x1U := by
    have h := hs ⟨1, 1, 1, 1, 0, 1, 1, 1, 0, 0, 1, 0⟩ (by unfold legal; simp [pairs223, legal223, constrained, legal, binary])
    simp [agrees, target, separates] at h
    omega
  have need1 : 1 ≤ m.x2E := by
    have h := hs ⟨1, 0, 1, 1, 1, 1, 1, 1, 0, 0, 1, 0⟩ (by unfold legal; simp [pairs223, legal223, constrained, legal, binary])
    simp [agrees, target, separates] at h
    omega
  have need2 : 1 ≤ m.x3P := by
    have h := hs ⟨1, 0, 1, 1, 0, 1, 1, 1, 0, 0, 0, 0⟩ (by unfold legal; simp [pairs223, legal223, constrained, legal, binary])
    simp [agrees, target, separates] at h
    omega
  have need3 : 1 ≤ m.x3G := by
    have h := hs ⟨1, 0, 1, 1, 0, 1, 1, 1, 0, 0, 1, 1⟩ (by unfold legal; simp [pairs223, legal223, constrained, legal, binary])
    simp [agrees, target, separates] at h
    omega
  have need4 : 1 ≤ m.x1E + m.x1G := by
    have h := hs ⟨0, 0, 1, 0, 0, 1, 1, 1, 0, 0, 1, 0⟩ (by unfold legal; simp [pairs223, legal223, constrained, legal, binary])
    simp [agrees, target, separates] at h
    omega
  have need5 : 1 ≤ m.x2U + m.x2G := by
    have h := hs ⟨1, 0, 1, 1, 0, 0, 1, 0, 0, 0, 1, 0⟩ (by unfold legal; simp [pairs223, legal223, constrained, legal, binary])
    simp [agrees, target, separates] at h
    omega
  unfold cost
  omega
theorem legal_minimum : (∀ m, safe legal m → 6 ≤ cost m) ∧ ∃ m, safe legal m ∧ cost m = 6 :=
  ⟨legal_lower, legalMask, legal_upper, rfl⟩
#print axioms legal_minimum
def constrainedMask : Table := ⟨1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1⟩
theorem constrained_upper : safe constrained constrainedMask := by
  intro t ht he
  simp only [pairs223, legal223, constrained, legal, binary] at ht
  simp [agrees, constrainedMask, target] at he
  unfold separates
  repeat' apply And.intro
  all_goals omega
theorem constrained_lower (m : Table) (hs : safe constrained m) : 3 ≤ cost m := by
  have need0 : 1 ≤ m.x1E + m.x1U := by
    have h := hs ⟨0, 1, 1, 1, 0, 1, 1, 1, 0, 0, 1, 0⟩ (by unfold constrained; simp [pairs223, legal223, constrained, legal, binary])
    simp [agrees, target, separates] at h
    omega
  have need1 : 1 ≤ m.x2E + m.x2U := by
    have h := hs ⟨1, 0, 1, 1, 1, 0, 1, 1, 0, 0, 1, 0⟩ (by unfold constrained; simp [pairs223, legal223, constrained, legal, binary])
    simp [agrees, target, separates] at h
    omega
  have need2 : 1 ≤ m.x3E + m.x3G := by
    have h := hs ⟨1, 0, 1, 1, 0, 1, 1, 1, 1, 0, 1, 1⟩ (by unfold constrained; simp [pairs223, legal223, constrained, legal, binary])
    simp [agrees, target, separates] at h
    omega
  unfold cost
  omega
theorem constrained_minimum : (∀ m, safe constrained m → 3 ≤ cost m) ∧ ∃ m, safe constrained m ∧ cost m = 3 :=
  ⟨constrained_lower, constrainedMask, constrained_upper, rfl⟩
#print axioms constrained_minimum

-- All counterexamples surviving these five checks must flip three entries.
def five : Table := ⟨1,1,0,0,1,0,0,0,0,0,1,1⟩
theorem invisible (t : Table) (ht : legal223 t) (ha : agrees five t)
    (hn : ¬ separates t) : t.x2U = 0 ∧ t.x2P = 0 ∧ t.x2G = 0 := by
  simp only [legal223, legal, binary] at ht
  simp [agrees,five,target] at ha
  unfold separates at hn
  omega
def trap : Table := ⟨1,0,1,1,0,0,0,0,0,0,1,0⟩
theorem witness : legal223 trap ∧ agrees five trap ∧ ¬ separates trap := by
  simp [legal223,legal,binary,trap,agrees,five,target,separates]
#print axioms invisible
#print axioms witness
end Panel
