import Lean
namespace Selection
variable {X I : Type} (ok : X → Prop) (goal : X → Prop)
  (test : I → X → Prop) (s : I → Prop)

def Safe := ∀ x, ok x → (∀ i, s i → test i x) → goal x
def Hits := ∀ x, ok x → ¬ goal x → ∃ i, s i ∧ ¬ test i x

theorem unavoidable (j : I) :
    (∀ t, Safe ok goal test t → t j) ↔
    ∃ x, ok x ∧ ¬ goal x ∧ ∀ i, i ≠ j → test i x := by
  sorry
