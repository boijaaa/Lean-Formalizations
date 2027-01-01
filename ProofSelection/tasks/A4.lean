import Lean
namespace Selection
variable {X I : Type} (ok : X → Prop) (goal : X → Prop)
  (test : I → X → Prop) (s : I → Prop)

def Safe := ∀ x, ok x → (∀ i, s i → test i x) → goal x
def Hits := ∀ x, ok x → ¬ goal x → ∃ i, s i ∧ ¬ test i x

theorem after_check (t : I → Prop) :
    Safe ok goal test (fun i => s i ∨ t i) ↔
    Safe (fun x => ok x ∧ ∀ i, s i → test i x) goal test t := by
  sorry
