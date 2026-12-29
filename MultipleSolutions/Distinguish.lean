import Std

/-! Four tests for one record. All states admit at least one successful action. -/
namespace Check
def Equal {X A : Type} (ok : X → A → Prop) := ∀ x y a, ok x a ↔ ok y a
def Unique {X A : Type} (ok : X → A → Prop) :=
  ∃ a, (∀ x, ok x a) ∧ ∀ b, (∀ x, ok x b) → b = a
def Pair {X A : Type} (ok : X → A → Prop) := ∀ x y, ∃ a, ok x a ∧ ok y a
def AllOK {X A : Type} (ok : X → A → Prop) := ∃ a, ∀ x, ok x a

theorem valid {X A : Type} [Nonempty X] (ok : X → A → Prop) (h : ∀ x, ∃ a, ok x a) :
    (Equal ok → AllOK ok) ∧ (Unique ok → AllOK ok) ∧ (AllOK ok → Pair ok) := by
  refine ⟨?_,?_,?_⟩
  · intro e
    obtain ⟨x⟩ := ‹Nonempty X›
    obtain ⟨a,ha⟩ := h x
    exact ⟨a,fun y => (e x y a).mp ha⟩
  · rintro ⟨a,ha,_⟩
    exact ⟨a,ha⟩
  · rintro ⟨a,ha⟩ x y
    exact ⟨a, ha x, ha y⟩

-- A fixed two-question battery cannot separate all four decision rules.
-- e, u, p, g are their yes/no responses. Every legal response
-- satisfies e → g, u → g, g → p by the preceding lemma.
theorem no_two (e u p g e' u' p' g' : Prop)
    (x : (e → g) ∧ (u → g) ∧ (g → p))
    (y : (e' → g') ∧ (u' → g') ∧ (g' → p')) :
    ((e ↔ u) ∧ (e' ↔ u')) ∨ ((e ↔ g) ∧ (e' ↔ g')) ∨
    ((u ↔ g) ∧ (u' ↔ g')) ∨ ((p ↔ g) ∧ (p' ↔ g')) := by
  by_cases ha : g
  · by_cases hb : g'
    · exact Or.inr (Or.inr (Or.inr ⟨iff_of_true (x.2.2 ha) ha,iff_of_true (y.2.2 hb) hb⟩))
    · by_cases he : e
      · exact Or.inr (Or.inl ⟨iff_of_true he ha,iff_of_false (mt y.1 hb) hb⟩)
      · by_cases hu : u
        · exact Or.inr (Or.inr (Or.inl ⟨iff_of_true hu ha,iff_of_false (mt y.2.1 hb) hb⟩))
        · exact Or.inl ⟨iff_of_false he hu,iff_of_false (mt y.1 hb) (mt y.2.1 hb)⟩
  · by_cases hb : g'
    · by_cases he : e'
      · exact Or.inr (Or.inl ⟨iff_of_false (mt x.1 ha) ha,iff_of_true he hb⟩)
      · by_cases hu : u'
        · exact Or.inr (Or.inr (Or.inl ⟨iff_of_false (mt x.2.1 ha) ha,iff_of_true hu hb⟩))
        · exact Or.inl ⟨iff_of_false (mt x.1 ha) (mt x.2.1 ha),iff_of_false he hu⟩
    · exact Or.inl ⟨iff_of_false (mt x.1 ha) (mt x.2.1 ha),iff_of_false (mt y.1 hb) (mt y.2.1 hb)⟩

-- Index 0 = C2, 1 = C3, 2 = C5. The other 12 moves never win in this panel.
-- Success masks were obtained from the bit strings by analyze.py.
abbrev Moves := Fin 3 → Bool
def a : Moves := fun j => j != 1
def b : Moves := fun j => j != 0
def c : Moves := fun j => j != 2
def cells : List (Fin 3) := [0,1,2]
def answer (ss : List Moves) : List Bool :=
  let common := cells.filter (fun j => ss.all (fun s => s j))
  [ss.all (fun s => ss.all (fun t => cells.all (fun j => s j == t j))),
   common.length == 1,
   ss.all (fun s => ss.all (fun t => cells.any (fun j => s j && t j))),
   !common.isEmpty]

theorem panel :
    answer [a,a] = [true,false,true,true] ∧
    answer [a,b] = [false,true,true,true] ∧
    answer [a,b,c] = [false,false,true,false] := by decide
def signature (i : Fin 4) : List Bool :=
  [[a,a],[a,b],[a,b,c]].map (fun q => (answer q)[i.val]!)
theorem separated : ∀ i j : Fin 4, signature i = signature j → i = j := by decide
#print axioms valid
#print axioms no_two
#print axioms panel
#print axioms separated
end Check
