import Std

/-!
# Shanti　完成した結果と、次の人にも渡せる変換

https://github.com/boijaaa/shanti-shanti-shanti の experiments/yada/Yada-Relay/ が出典。
* yada.rs（blob 12fc87856825313ab337df721a6f8c3a12501f2d）
  window, mark, Machine, feature, fit, designed
* relay.rs（blob 18a1e743206598de2bd08025c012c9a5262cd411）
  make_tasks の compact5, respond, record, replay
* README.md（blob 3884a9e209c39cf12e4ec04da94a6182fc3b7e95）

受け手が実演と完全に一致する変換を得たときの一意性を証明する。
教師の正しさは前提にしない。誤った規則の継承にも適用できる。
受け手が一致すること自体は条件とし、Rust の fit、乱数生成、試行件数は検証しない。
-/

set_option autoImplicit false
namespace Shanti

abbrev Bit := Fin 8
abbrev Feature := Fin 18
abbrev Word := Bit → Bool
abbrev Ring := Fin 13 → Bool

/-- 小さい桁から数える。0,1 は定数、残る16種は入力の一桁かその反転。
    Bool に対する != は排他的論理和。 -/
def origin (f : Feature) : Bit := ⟨(f.val - 2) / 2, by omega⟩

def evalFeature (f : Feature) (x : Word) : Bool :=
  if f.val < 2 then f.val == 1
  else x (origin f) != (f.val % 2 == 1)

structure Machine where
  rule : Fin 8 → Bool
  word : Bit → Feature

def predict (m : Machine) (x : Word) : Word := fun j => evalFeature (m.word j) x

def identityBit (j : Bit) : Feature := ⟨2 + 2*j.val, by omega⟩

/-- record で complete と記録される条件。規則254の点灯条件と恒等変換。 -/
def Complete (m : Machine) : Prop :=
  (∀ k, m.rule k = (k.val != 0)) ∧ (∀ j, m.word j = identityBit j)

def keys : List Word :=
  ([0x00, 0x55, 0x66, 0x78, 0x80] : List Nat).map (fun w j => w.testBit j.val)

def seed : Ring := fun i =>
  i.val == 3 || i.val == 5 || i.val == 6 || i.val == 7

def window (r : Ring) (i : Fin 13) : Fin 8 :=
  ⟨4 * (r (i - 1)).toNat + 2 * (r i).toNat + (r (i + 1)).toNat, by
    cases r (i - 1) <;> cases r i <;> cases r (i + 1) <;> decide⟩

/-- 設計した13点の環には局所配置8種すべてが現れる。 -/
def witness (k : Fin 8) : Fin 13 := ([0,2,3,5,8,4,7,6] : List (Fin 13))[k.val]!

theorem full_cover : ∀ k : Fin 8, window seed (witness k) = k := by decide

/- 5行で18種類の候補のどの二つも区別できる。 -/
set_option maxHeartbeats 4000000 in
theorem distinct_columns : ∀ f g : Feature,
    keys.map (evalFeature f) = keys.map (evalFeature g) → f = g := by decide

def mix (rot : Bit) (mask x : Word) : Word := fun j => x (j - rot) != mask j

def literal (j : Bit) (neg : Bool) : Feature :=
  ⟨2 + 2*j.val + neg.toNat, by cases neg <;> simp <;> omega⟩

def reindex (r : Bit) (mask : Word) (f : Feature) : Feature :=
  if f.val < 2 then f else
  literal (origin f - r) (mask (origin f) != (f.val % 2 == 1))

private theorem unpack : ∀ j : Bit, ∀ b : Bool,
    ¬ (literal j b).val < 2 ∧ origin (literal j b) = j ∧
    ((literal j b).val % 2 == 1) = b := by decide

private theorem pullback (r : Bit) (mask x : Word) (f : Feature) :
    evalFeature (reindex r mask f) x = evalFeature f (mix r mask x) := by
  unfold reindex
  split
  · next h => simp only [evalFeature, if_pos h]
  · next h =>
    have xor_assoc (a b c : Bool) : (a != (b != c)) = ((a != b) != c) := by
      cases a <;> cases b <;> cases c <;> rfl
    simp only [evalFeature, if_neg h, if_neg (unpack _ _).1, (unpack _ _).2.1,
      (unpack _ _).2.2, mix, xor_assoc]

private theorem unmix (r : Bit) (mask y : Word) :
    mix r mask (fun j => y (j + r) != mask (j + r)) = y := by
  have cancellation : ∀ i k : Bit, i - k + k = i := by decide
  funext j
  simp only [mix, cancellation]
  cases y j <;> cases mask j <;> rfl

/-- 課題の8桁を回転して一定のマスクを適用しても、同じ五つの例で区別できる。 -/
theorem mixed_columns (r : Bit) (mask : Word) (f g : Feature)
    (h : ∀ x ∈ keys, evalFeature f (mix r mask x) = evalFeature g (mix r mask x)) :
    f = g := by
  have same : reindex r mask f = reindex r mask g := by
    apply distinct_columns
    apply List.map_congr_left
    intro x hx
    rw [pullback, pullback, h x hx]
  apply distinct_columns
  apply List.map_congr_left
  intro y _
  let x : Word := fun j => y (j + r) != mask (j + r)
  have e := congrArg (fun k => evalFeature k x) same
  change evalFeature _ x = evalFeature _ x at e
  rw [pullback, pullback, show mix r mask x = y from unmix _ _ _] at e
  exact e

def shifted (r : Fin 13) : Ring := fun i => seed (i+r)

private theorem shift_window (r i : Fin 13) : window (shifted r) i = window seed (i+r) := by
  have left : ∀ a b : Fin 13, a-1+b = a+b-1 := by decide
  have right : ∀ a b : Fin 13, a+1+b = a+b+1 := by decide
  apply Fin.ext
  simp only [window, shifted, left i r, right i r]

/-- 実演の一つの環と五つの記号で親子の結果が一致する条件。
    各環が別々に回転しても、一つの環だけで点灯規則を識別できる。 -/
def Matches (a b : Machine) (r : Bit) (mask : Word) (shift : Fin 13) : Prop :=
  (∀ i, a.rule (window (shifted shift) i) = b.rule (window (shifted shift) i)) ∧
  (∀ x ∈ keys, predict a (mix r mask x) = predict b (mix r mask x))

theorem compact5_exact (a b : Machine) (r : Bit) (mask : Word) (shift : Fin 13)
    (h : Matches a b r mask shift) : a = b := by
  have hr : a.rule = b.rule := by
    funext k
    have cancel : ∀ i j : Fin 13, i-j+j = i := by decide
    have e := h.1 (witness k - shift)
    rw [shift_window, cancel, full_cover] at e
    exact e
  have hw : a.word = b.word := by
    funext j
    apply mixed_columns r mask
    intro x hx
    exact congrFun (h.2 x hx) j
  cases a
  cases b
  simp_all only [Machine.mk.injEq, and_self]

/-- 第 n 世代まで、毎回異なる回転・マスクで実演してよい。 -/
def Chain (line : Nat → Machine) (n : Nat) : Prop :=
  ∀ i, i < n → ∃ r mask shift, Matches (line i) (line (i+1)) r mask shift

/-- 任意の有限経路で、起点が退場しても変換が変わらない。 -/
theorem relay_exact (line : Nat → Machine) (n : Nat) (h : Chain line n) :
    line n = line 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    obtain ⟨r, mask, shift, step⟩ := h n (Nat.lt_succ_self n)
    exact (compact5_exact _ _ r mask shift step).symm.trans
      (ih (fun i hi => h i (Nat.lt_succ_of_lt hi)))

/-- 伝達の忠実さだけでは、誤りは修正されない。 -/
theorem relay_complete_iff (line : Nat → Machine) (n : Nat) (h : Chain line n) :
    Complete (line n) ↔ Complete (line 0) := by rw [relay_exact line n h]

theorem correct_word (m : Machine) (h : Complete m) (x : Word) : predict m x = x := by
  funext j
  unfold predict
  rw [h.2 j]
  have e : identityBit j = literal j false := by rfl
  rw [e]
  simp only [evalFeature, if_neg (unpack _ _).1, (unpack _ _).2.1, (unpack _ _).2.2]
  cases x j <;> rfl

/-- relay.rs の replay は、次の人の入力に関係なく最後の完成形を返す。
    異なる二記号に同じ記号を返した実演と一致する受け手は、全記号を保てない。
    この結論には実演を何件渡すか、同点をどう解消するかは関係しない。 -/
theorem replay_not_complete (m : Machine) (x y last : Word)
    (different : x ≠ y) (hx : predict m x = last) (hy : predict m y = last) :
    ¬ Complete m := by
  intro h
  rw [correct_word m h x] at hx
  rw [correct_word m h y] at hy
  exact different (hx.trans hy.symm)

/-- どの完成形も、固定して返すだけでは全入力を正しく返せない。 -/
theorem fixed_result_fails (last : Word) : ¬ (∀ x : Word, last = x) := by
  intro h
  have e := (h (fun _ => false)).symm.trans (h (fun _ => true))
  exact Bool.false_ne_true (congrFun e 0)

#print axioms full_cover
#print axioms distinct_columns
#print axioms compact5_exact
#print axioms relay_exact
#print axioms relay_complete_iff
#print axioms replay_not_complete
#print axioms fixed_result_fails

end Shanti
