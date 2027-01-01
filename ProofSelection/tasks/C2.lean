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

def five : Table := ⟨1,1,0,0,1,0,0,0,0,0,1,1⟩

theorem invisible (t : Table) (ht : legal223 t) (ha : agrees five t)
    (hn : ¬ separates t) : t.x2U = 0 ∧ t.x2P = 0 ∧ t.x2G = 0 := by
  sorry
