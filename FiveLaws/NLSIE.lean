import Std

/-!
# NL-SIE　何を保存すれば操作を選べるか
出典 https://github.com/boijaaa/nonlinear-structural-intervention-engine
experiments/functional_compression/ 配下の Git blob
* codec.py                 149f65be87c9ecc9bc32e2840a71946b371ca426
* check.py                 c1cab0a98912db12ab8ccde0b6571bc3429095b2
* minimum.py               c91f0594abb3ddf0d0a3b9a8b78c379cc4208593
* internal_interventions.md 272883c529fd0698b9bff223971c68bd1e9aecaa

4入力、内部2ゲート、最終1ゲートの単一モジュール。入力の変化と、
固定した入力での内部反転を分ける。実数モデル、学習、未知の文法は対象外。
-/
set_option autoImplicit false
namespace NLSIE

abbrev Circuit := Fin 480
abbrev Input := Fin 16
abbrev Table := Input → Bool
abbrev Move := Fin 5
abbrev Plan := Input → Bool → Move

def first : Array (Nat × Nat) := #[(0,1),(0,2),(0,3),(1,2),(1,3),(2,3)]
def second : Array (Nat × Nat) :=
  #[(0,1),(0,2),(0,3),(0,4),(1,2),(1,3),(1,4),(2,3),(2,4),(3,4)]

def join (op a b : Bool) := if op then a || b else a && b

/-- 0 は通常、1/2 は指定した内部ゲートでの反転。下流にも変更が及ぶ。 -/
def run (c : Circuit) (x : Input) (k : Fin 3) : Bool :=
  let a := first[c.val / 80]!
  let b := second[c.val / 8 % 10]!
  let bit := fun i => x.val.testBit (3-i)
  let left := join (c.val.testBit 2) (bit a.1) (bit a.2) != (k.val == 1)
  let read := fun i => if i == 4 then left else bit i
  let right := join (c.val.testBit 1) (read b.1) (read b.2) != (k.val == 2)
  join (c.val.testBit 0) left right

def table (c : Circuit) : Table := fun x => run c x 0

def effect (c : Circuit) (x : Input) (g : Bool) : Bool :=
  table c x != run c x (if g then 2 else 1)

def feasible (c : Circuit) (x : Input) : Bool :=
  effect c x false || effect c x true

/-- 入力の下位から j 桁目だけ反転。 -/
def toggled (x : Input) (j : Fin 4) : Input :=
  Fin.ofNat (x.val ^^^ (1 <<< j.val))

/-- 0〜3 は入力ビット、4 は有効な操作なし。
    minimum.py では目標 t は現出力の反対。到達しない問い合わせには制約を課さない。 -/
def permits (f : Table) (x : Input) (t : Bool) (a : Move) : Bool :=
  let wins := fun j => f (toggled x j) == t
  if f x == t then true
  else if h : a.val < 4 then wins ⟨a.val,h⟩
  else !(wins 0 || wins 1 || wins 2 || wins 3)

def correct (c : Circuit) (p : Plan) : Prop :=
  ∀ x t, permits (table c) x t (p x t) = true

def choose (f : Table) : Plan := fun x t =>
  let wins := fun j => f (toggled x j) == t
  if wins 0 then 0 else if wins 1 then 1 else if wins 2 then 2 else if wins 3 then 3 else 4

/-- 入出力表があれば外部入力の反転を選べる。回路文法を仮定しない。 -/
theorem external_sufficient (f : Table) (x : Input) (t : Bool) :
    permits f x t (choose f x t) = true := by
  unfold choose
  dsimp
  split
  · next h => simp [permits, h]
  · split
    · next h => simp [permits, h]
    · split
      · next h => simp [permits, h]
      · split
        · next h => simp [permits, h, show (3 : Move).val < 4 by decide]; exact Or.inr (beq_iff_eq.mp h)
        · next h0 h1 h2 h3 => simp [permits, h0,h1,h2,h3, show ¬ (4 : Move).val < 4 by decide]

/-- 異なる規則であっても全入力で同じ答えなら、外部操作の正解集合も等しい。 -/
theorem same_moves (a b : Circuit) (e : table a = table b) (p : Plan) :
    correct a p ↔ correct b p := by simp only [correct,e]

set_option maxHeartbeats 2500000
set_option maxRecDepth 4096

theorem zero_one : table 0 = table 1 ∧ feasible 0 0 ≠ feasible 1 0 := by
  constructor
  · exact funext (by decide : ∀ x, table 0 x = table 1 x)
  · decide

theorem internal_impossible :
    ¬ ∃ d : Table → Input → Bool, ∀ c, d (table c) = feasible c := by
  rintro ⟨d, h⟩
  exact zero_one.2 (congrFun ((h 0).symm.trans ((congrArg d zero_one.1).trans (h 1))) 0)

/-- さらに介入可否を知っていても、二ゲートのどちらを選ぶかには失われる情報がある。 -/
theorem opposite :
    table 2 = table 4 ∧ feasible 2 = feasible 4 ∧
    effect 2 4 false = true ∧ effect 2 4 true = false ∧
    effect 4 4 false = false ∧ effect 4 4 true = true := by
  refine ⟨funext ?_,funext ?_,?_⟩ <;> decide

/-- 可否まで分かれば、指定入力で第1ゲートが効くかの一ビットを追加するだけでよい。
    全入力に通用する一つの追加質問を求める問題とは異なる。 -/
theorem local_probe (c : Circuit) (x : Input) (h : feasible c x = true) :
    effect c x (!(effect c x false)) = true := by
  unfold feasible at h
  cases e : effect c x false <;> simp [e] at h ⊢
  exact h

end NLSIE
