import Lean
namespace Selection
variable {X I : Type} (ok : X → Prop) (goal : X → Prop)
  (test : I → X → Prop) (s : I → Prop)

def Safe := ∀ x, ok x → (∀ i, s i → test i x) → goal x
def Hits := ∀ x, ok x → ¬ goal x → ∃ i, s i ∧ ¬ test i x

theorem safe_iff_hits : Safe ok goal test s ↔ Hits ok goal test s := by
  constructor
  · intro h x hx hn
    apply Classical.byContradiction
    intro he
    apply hn
    apply h x hx
    intro i hi
    exact Classical.byContradiction (fun hneg => he ⟨i,hi,hneg⟩)
  · intro h x hx ht
    apply Classical.byContradiction
    intro hn
    obtain ⟨i,hi,hf⟩ := h x hx hn
    exact hf (ht i hi)

-- Which individual checks are in every sufficient collection?
theorem unavoidable (j : I) :
    (∀ t, Safe ok goal test t → t j) ↔
    ∃ x, ok x ∧ ¬ goal x ∧ ∀ i, i ≠ j → test i x := by
  constructor
  · intro h
    apply Classical.byContradiction
    intro he
    apply (h (fun i => i ≠ j) ?_) rfl
    intro x hx ht
    exact Classical.byContradiction (fun ng => he ⟨x,hx,ng,ht⟩)
  · rintro ⟨x,hx,ng,ht⟩ t h
    apply Classical.byContradiction
    intro hn
    apply ng
    apply h x hx
    exact fun i hi => ht i (fun e => hn (e ▸ hi))

-- Removing a test is unsafe exactly if a counterexample survives all others.
theorem deletion (j : I) :
    ¬ Safe ok goal test (fun i => s i ∧ i ≠ j) ↔
    ∃ x, ok x ∧ ¬ goal x ∧ ∀ i, s i → i ≠ j → test i x := by
  constructor
  · intro h
    apply Classical.byContradiction
    intro he
    apply h
    intro x hx ht
    exact Classical.byContradiction (fun ng => he ⟨x,hx,ng,fun i hi ne => ht i ⟨hi,ne⟩⟩)
  · rintro ⟨x,hx,ng,ht⟩ h
    exact ng (h x hx (fun i hi => ht i hi.1 hi.2))

-- Failures visible only after conditioning on the checks already passed.
theorem after_check (t : I → Prop) :
    Safe ok goal test (fun i => s i ∨ t i) ↔
    Safe (fun x => ok x ∧ ∀ i, s i → test i x) goal test t := by
  constructor
  · intro h x hx ht
    exact h x hx.1 (fun i hi => hi.elim (hx.2 i) (ht i))
  · intro h x hx ht
    exact h x ⟨hx,fun i hi => ht i (Or.inl hi)⟩ (fun i hi => ht i (Or.inr hi))
#print axioms safe_iff_hits
#print axioms unavoidable
#print axioms deletion
#print axioms after_check
end Selection

namespace Selection
-- 'seen' restricts the possible worlds searched for counterexamples.
-- A restricted search is exact for every choice of checks iff every bad
-- world has a searched bad world failing a subset of its tests.
theorem sufficient_search_iff {X I : Type} (ok goal seen : X → Prop)
    (test : I → X → Prop) :
    (∀ s, Safe (fun x => ok x ∧ seen x) goal test s → Safe ok goal test s) ↔
    (∀ x, ok x → ¬ goal x → ∃ y, ok y ∧ seen y ∧ ¬ goal y ∧
      ∀ i, test i x → test i y) := by
  constructor
  · intro h x hx ng
    apply Classical.byContradiction
    intro hnone
    apply ng
    apply h (fun i => test i x) _ x hx (fun _ hi => hi)
    intro y hy ht
    exact Classical.byContradiction (fun ny => hnone ⟨y,hy.1,hy.2,ny,ht⟩)
  · intro h s partialSafe x hx ht
    apply Classical.byContradiction
    intro ng
    obtain ⟨y,hy,sy,ny,inc⟩ := h x hx ng
    exact ny (partialSafe y ⟨hy,sy⟩ (fun i hi => inc i (ht i hi)))
#print axioms sufficient_search_iff
end Selection
