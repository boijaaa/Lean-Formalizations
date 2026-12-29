import Std

/-!
# Epistemic Exoskeleton　演算の限界と観測の限界

出典 https://github.com/boijaaa/Epistemic-Exoskeleton（以下は Git blob SHA）
* experiments/v02_monotonicity/run.py  6e0297a5bb1a448f83c57d535a28bead9385909a
* experiments/v02_monotonicity/README.md  39eb6a0897fc86e232a4f56d129dd0077282b885
* experiments/v03_operator_synthesis/engine.py  a04923d91c8c485ad1402034a351006066af7ff3
* experiments/v03_operator_synthesis/data.py  bcfc8c7ac03b37639265c24923c0b16bd5962e90
* experiments/v03_operator_synthesis/README.md  e40baedfafd650f93fe517b6b664bd6c13b18d9c

任意の有限式で AND・OR の単調性を証明する。定数を初めから許しても成立する
強い不可能性を扱う。追加できる非定数の表は1種類の単項演算に限る。
XOR の構成には定数を使わない。観測ラベルは無誤りとする。
4ゲート以内の探索順、実験の発見頻度、学習器そのものは対象外。
-/

set_option autoImplicit false
namespace Epistemic

variable {n : Nat}
abbrev Sample (n : Nat) := Fin n → Bool
def Below (x y : Sample n) : Prop := ∀ i, x i = true → y i = true
def Rising (g : Bool → Bool) : Prop := g false = true → g true = true

/-- u は追加した単項演算の共通の表。恒等写像を使えば追加の効果はない。 -/
inductive Expr (n : Nat) where
  | bit (i : Fin n)
  | constB (b : Bool)
  | meet (l r : Expr n)
  | join (l r : Expr n)
  | unary (e : Expr n)

def eval (u : Bool → Bool) (x : Sample n) : Expr n → Bool
  | .bit i => x i
  | .constB b => b
  | .meet e f => eval u x e && eval u x f
  | .join e f => eval u x e || eval u x f
  | .unary e => u (eval u x e)

theorem rising_lift {u : Bool → Bool} (hu : Rising u) {a b : Bool}
    (ab : a = true → b = true) : u a = true → u b = true := by
  cases a <;> cases b
  · exact id
  · exact hu
  · exact False.elim (Bool.false_ne_true (ab rfl))
  · exact id

/-- 式の深さに上限はない。 -/
theorem monotone {u : Bool → Bool} (hu : Rising u) {x y : Sample n}
    (h : Below x y) (e : Expr n) : eval u x e = true → eval u y e = true := by
  induction e with
  | bit i => exact h i
  | constB _ => exact id
  | meet l r il ir =>
    simp only [eval, Bool.and_eq_true]
    exact fun hxy => ⟨il hxy.1, ir hxy.2⟩
  | join l r il ir =>
    simp only [eval, Bool.or_eq_true]
    exact Or.imp il ir
  | unary e ih => exact rising_lift hu ih

/-- 比較可能な正例・負例に適合した式があれば、単項表の両欄が決まる。 -/
theorem forced_not {x y : Sample n} (xy : Below x y)
    {u : Bool → Bool} {e : Expr n} (hx : eval u x e = true) (hy : eval u y e = false) :
    u false = true ∧ u true = false := by
  have h : ¬ Rising u := by
    intro hu
    have hh := monotone hu xy e hx
    rw [hy] at hh
    contradiction
  unfold Rising at h
  cases h₀ : u false <;> cases h₁ : u true <;> simp_all

theorem no_fit {x y : Sample n} (xy : Below x y) :
    ¬ ∃ e : Expr n, eval id x e = true ∧ eval id y e = false := by
  rintro ⟨e, t, f⟩
  have contra : false = true := (forced_not xy t f).1
  contradiction

/-- 二つの異なる入力線。OR と NOT(AND) の積により4ゲートで実現する。 -/
def xorExpr (a b : Fin n) : Expr n :=
  .meet (.join (.bit a) (.bit b)) (.unary (.meet (.bit a) (.bit b)))

def parityOf (a b : Fin n) (x : Sample n) : Bool := x a != x b

theorem xor_iff_not (a b : Fin n) (ne : a ≠ b) (u : Bool → Bool) :
    (∃ e : Expr n, ∀ x, eval u x e = parityOf a b x) ↔
    (u false = true ∧ u true = false) := by
  constructor
  · rintro ⟨e, h⟩
    let x : Sample n := fun i => decide (a = i)
    let y : Sample n := fun _ => true
    have xy : Below x y := fun _ _ => rfl
    apply forced_not (e := e) xy
    · simp [h, parityOf, x, ne]
    · simp [h, parityOf, y]
  · rintro ⟨hf, ht⟩
    refine ⟨xorExpr a b, ?_⟩
    intro x
    unfold xorExpr parityOf
    simp only [eval]
    cases x a <;> cases x b <;> simp [hf, ht]

theorem xor_impossible (a b : Fin n) (ne : a ≠ b) :
    ¬ ∃ e : Expr n, ∀ x, eval id x e = parityOf a b x := by
  intro he
  have contra : false = true := ((xor_iff_not a b ne id).mp he).1
  contradiction

/-- x0 が入力番号の最下位ビット。実験の seed 4 で得られた反例。 -/
def row (k : Nat) : Sample 8 := fun j => k.testBit j.val

theorem seed4 :
    Below (row 39) (row 63) ∧ parityOf 3 2 (row 39) = true ∧
    parityOf 3 2 (row 63) = false := by
  unfold Below
  decide

/-- seed 192 の初期32入力。data.py の split(192) を再計算して固定した。
    乱数生成過程は証明に含めない。最初の2変数は x5 と x6。 -/
def seed192 : List Nat :=
  [44,119,78,241,108,85,231,109,70,174,59,95,47,197,32,101,
   243,184,43,68,116,51,201,165,228,66,87,171,73,127,179,100]

inductive Rival where
  | parity
  | nandRule
  deriving DecidableEq, Repr

def rivalExpr : Rival → Expr 8
  | .parity => xorExpr 5 6
  | .nandRule => .unary (.meet (.bit 5) (.bit 6))

def label (r : Rival) (k : Nat) : Bool := eval Bool.not (row k) (rivalExpr r)
def record (r : Rival) : List Bool := seed192.map (label r)

/-- 131 は seed 192 の質問候補中、対象の2ビットが両方0である最初の入力。
    実際の学習器がその質問を選んだという主張はしない。 -/
def target (r : Rival) : Bool := label r 131

theorem same_record : record .parity = record .nandRule := by decide
theorem different_target : target .parity ≠ target .nandRule := by decide

/-- 否定が必要なことは、既に最初の32件のうち2件だけから判明する。 -/
theorem seed192_requires_not (r : Rival) (u : Bool → Bool) (e : Expr 8)
    (fit : ∀ k ∈ seed192, eval u (row k) e = label r k) :
    u false = true ∧ u true = false := by
  have xy : Below (row 44) (row 108) := by unfold Below; decide
  apply forced_not (e := e) xy
  · rw [fit 44 (by decide)]
    cases r <;> decide
  · rw [fit 108 (by decide)]
    cases r <;> decide

/-- 演算子が確定しても、32件だけから正解の関数は一意に決まらない。 -/
theorem cannot_predict :
    ¬ ∃ f : List Bool → Bool, ∀ r, f (record r) = target r := by
  rintro ⟨f, hf⟩
  apply different_target
  rw [← hf, ← hf, same_record]

/-- 二つの候補に限ると、追加の1問の返答で全入力への予測が決まる。
    既存実験で残った全9候補を1問で識別できるという意味ではない。 -/
def infer (answer : Bool) : Rival := if answer then .nandRule else .parity

theorem one_extra (r : Rival) : infer (target r) = r := by cases r <;> decide

/-- どこを尋ねれば両者を区別できるか。 -/
theorem distinguishes_iff (k : Nat) :
    label .parity k ≠ label .nandRule k ↔ row k 5 = false ∧ row k 6 = false := by
  simp only [label, rivalExpr, xorExpr, eval]
  cases row k 5 <;> cases row k 6 <;> decide

#print axioms monotone
#print axioms forced_not
#print axioms xor_iff_not
#print axioms seed4
#print axioms seed192_requires_not
#print axioms cannot_predict
#print axioms one_extra
#print axioms distinguishes_iff

end Epistemic
