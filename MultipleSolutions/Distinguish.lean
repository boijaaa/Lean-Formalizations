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

-- The panel uses the Boolean function `answer`. This theorem ties it to the four
-- rules defined at the top: for every list of success masks, the four entries of
-- `answer` are Equal, Unique, Pair and AllOK, in this order. State i is the i-th
-- mask of the list, and `ok i j` means that move j succeeds in state i.
theorem answer_iff (ss : List Moves) :
    let ok := fun (i : Fin ss.length) (j : Fin 3) => ss.get i j = true
    ∃ e u p g, answer ss = [e, u, p, g] ∧
      (e = true ↔ Equal ok) ∧ (u = true ↔ Unique ok) ∧
      (p = true ↔ Pair ok) ∧ (g = true ↔ AllOK ok) := by
  intro ok
  have mem : ∀ j : Fin 3, j ∈ cells := by decide
  have all : ∀ f : Moves → Bool, ss.all f = true ↔ ∀ i, f (ss.get i) = true := fun f =>
    List.all_eq_true.trans ⟨fun h i => h _ (List.get_mem ss i.val i.isLt), fun h s hs => by
      obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hs
      exact h i⟩
  let q : Fin 3 → Bool := fun j => ss.all (fun s => s j)
  have hq : ∀ j, q j = true ↔ ∀ i, ok i j := fun j => all (fun s => s j)
  have hu : ((cells.filter q).length == 1) =
      cells.any (fun j => q j && cells.all (fun k => !q k || k == j)) := by
    simp only [cells, List.filter, List.any, List.all]
    cases q 0 <;> cases q 1 <;> cases q 2 <;> rfl
  have hg : (!(cells.filter q).isEmpty) = cells.any q := by
    simp only [cells, List.filter, List.any]
    cases q 0 <;> cases q 1 <;> cases q 2 <;> rfl
  refine ⟨_, _, _, _, rfl, ?_, ?_, ?_, ?_⟩
  · simp only [all, List.all_eq_true, beq_iff_eq]
    exact ⟨fun h x y j => Iff.of_eq (congrArg (· = true) (h x y j (mem j))),
      fun h x y j _ => Bool.eq_iff_iff.mpr (h x y j)⟩
  · refine (show _ = _ from hu) ▸ ?_
    simp only [List.any_eq_true, List.all_eq_true, Bool.and_eq_true, Bool.or_eq_true,
      Bool.not_eq_true', beq_iff_eq]
    constructor
    · rintro ⟨j, _, hj, h⟩
      refine ⟨j, (hq j).mp hj, fun k hk => (h k (mem k)).resolve_left ?_⟩
      rw [(hq k).mpr hk]; decide
    · rintro ⟨j, hj, h⟩
      refine ⟨j, mem j, (hq j).mpr hj, fun k _ => ?_⟩
      cases hk : q k with
      | false => exact Or.inl rfl
      | true => exact Or.inr (h k ((hq k).mp hk))
  · simp only [all, List.any_eq_true, Bool.and_eq_true]
    exact ⟨fun h x y => (h x y).imp fun j hj => hj.2, fun h x y => (h x y).imp fun j hj => ⟨mem j, hj⟩⟩
  · refine (show _ = _ from hg) ▸ ?_
    simp only [List.any_eq_true]
    exact ⟨fun ⟨j, _, hj⟩ => ⟨j, (hq j).mp hj⟩, fun ⟨j, hj⟩ => ⟨j, mem j, (hq j).mpr hj⟩⟩

theorem panel :
    answer [a,a] = [true,false,true,true] ∧
    answer [a,b] = [false,true,true,true] ∧
    answer [a,b,c] = [false,false,true,false] := by decide
def signature (i : Fin 4) : List Bool :=
  [[a,a],[a,b],[a,b,c]].map (fun q => (answer q)[i.val]!)
theorem separated : ∀ i j : Fin 4, signature i = signature j → i = j := by decide
#print axioms valid
#print axioms no_two
#print axioms answer_iff
#print axioms panel
#print axioms separated
end Check
