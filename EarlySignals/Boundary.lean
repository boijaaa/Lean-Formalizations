import Std

/-! For one nonempty group of states sharing the same record.
"same" requires identical answer sets, "unique" a unique common answer,
"pairs" any two to agree on some answer, "shared" one answer for all.
This file states no premise about a human being or a text. -/
namespace Boundary
universe u v
variable {X : Type u} {A : Type v}
def same (ok : X → A → Prop) := ∀ i j a, ok i a ↔ ok j a
def unique (ok : X → A → Prop) :=
  ∃ a, (∀ i, ok i a) ∧ ∀ b, (∀ i, ok i b) → b = a
def pairs (ok : X → A → Prop) := ∀ i j, ∃ a, ok i a ∧ ok j a
def shared (ok : X → A → Prop) := ∃ a, ∀ i, ok i a
def one (f : X → A) (i : X) (a : A) := a = f i
def constant (f : X → A) := ∀ i j, f i = f j

theorem indistinguishable [Nonempty X] (f : X → A) :
    (same (one f) ↔ constant f) ∧
    (unique (one f) ↔ constant f) ∧
    (pairs (one f) ↔ constant f) ∧
    (shared (one f) ↔ constant f) := by
  obtain ⟨x⟩ := ‹Nonempty X›
  have lift : shared (one f) → constant f := by
    rintro ⟨a, h⟩ i j
    exact (Eq.symm (h i : a = f i)).trans (h j)
  refine ⟨?_, ?_, ?_, ?_⟩
  · constructor
    · exact fun h i j => (h i j (f i)).mp rfl
    · intro h i j a
      unfold one
      rw [h i j]
  · constructor
    · rintro ⟨a, h, _⟩
      exact lift ⟨a, h⟩
    · exact fun h => ⟨f x, h x, fun _ hb => hb x⟩
  · constructor
    · intro h i j
      obtain ⟨a, hi, hj⟩ := h i j
      exact (Eq.symm (hi : a = f i)).trans hj
    · exact fun h i j => ⟨f i, rfl, h i j⟩
  · exact ⟨lift, fun h => ⟨f x, h x⟩⟩

-- Three alternatives, each allowing two actions. Every pair succeeds.
def triangle (i a : Fin 3) := a ≠ i
theorem triangle_case : pairs triangle ∧ ¬ shared triangle := by
  constructor
  · intro i j
    unfold triangle
    by_cases h : i ≠ 0 ∧ j ≠ 0
    · exact ⟨0, Ne.symm h.1, Ne.symm h.2⟩
    by_cases k : i ≠ 1 ∧ j ≠ 1
    · exact ⟨1, Ne.symm k.1, Ne.symm k.2⟩
    exact ⟨2, by omega, by omega⟩
  · rintro ⟨a,h⟩
    exact h a rfl

-- Two distinct sets with two common actions.
def overlap (i : Bool) (a : Fin 3) := a.val < 2 ∨ i = true
theorem overlap_case : shared overlap ∧ ¬ same overlap ∧ ¬ unique overlap := by
  refine ⟨⟨0,fun _ => Or.inl (by decide)⟩,?_,?_⟩
  · intro h
    have no : ¬ overlap false 2 := by unfold overlap; decide
    exact no ((h true false 2).mp (Or.inr rfl))
  · rintro ⟨a,_,h⟩
    have z := h 0 (fun _ => Or.inl (by decide))
    have o := h 1 (fun _ => Or.inl (by decide))
    exact (by decide : (0 : Fin 3) ≠ 1) (z.trans o.symm)

#print axioms indistinguishable
#print axioms triangle_case
#print axioms overlap_case
end Boundary
