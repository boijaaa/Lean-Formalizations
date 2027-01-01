import Lean
namespace Selection
variable {X I : Type} (ok : X → Prop) (goal : X → Prop)
  (test : I → X → Prop) (s : I → Prop)

def Safe := ∀ x, ok x → (∀ i, s i → test i x) → goal x
def Hits := ∀ x, ok x → ¬ goal x → ∃ i, s i ∧ ¬ test i x


end Selection
namespace Selection

theorem sufficient_search_iff {X I : Type} (ok goal seen : X → Prop)
    (test : I → X → Prop) :
    (∀ s, Safe (fun x => ok x ∧ seen x) goal test s → Safe ok goal test s) ↔
    (∀ x, ok x → ¬ goal x → ∃ y, ok y ∧ seen y ∧ ¬ goal y ∧
      ∀ i, test i x → test i y) := by
  sorry
