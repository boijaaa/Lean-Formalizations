/-! 監査される側の定義。Epistemic-Exoskeleton の v0.12、v0.13、v0.14 から、計算できるものだけを抜き出した。 -/
namespace T

/-! ## 筆算(v0.13 one_example.lean、v0.14 any_base.lean) -/

/-- 1桁ずつ読む筆算。`S` は記憶、`Q` は1桁の問題、`D` は答えの1桁 -/
structure Machine (S Q D : Type) where
  next : S → Q → S
  out  : S → Q → D

/-- 答え。読んだ順に並べる(右端の桁から) -/
def answer {S Q D : Type} (M : Machine S Q D) : S → List Q → List D
  | _, [] => []
  | s, p :: w => M.out s p :: answer M (M.next s p) w

/-- 途中式。各桁が次の桁へ渡す記憶。最後の桁の外へ出る分も含む -/
def working {S Q D : Type} (M : Machine S Q D) : S → List Q → List S
  | _, [] => []
  | s, p :: w => M.next s p :: working M (M.next s p) w

/-- 並べた数字が表す数。右端の桁から並べる -/
def value (b : Nat) : List Nat → Nat
  | [] => 0
  | d :: w => d + b * value b w

/-- b進の足し算。1桁の問題は上下の数字の組、記憶は繰り上がり -/
def addition (b : Nat) : Machine Bool (Nat × Nat) Nat where
  next c p := decide (b ≤ p.1 + p.2 + c.toNat)
  out c p := (p.1 + p.2 + c.toNat) % b

/-- b進の引き算。記憶は、上の位から借りたかどうか -/
def subtraction (b : Nat) : Machine Bool (Nat × Nat) Nat where
  next c p := decide (p.1 < p.2 + c.toNat)
  out c p := (p.1 + b - (p.2 + c.toNat)) % b

/-- b進の長い数に、1桁の数 j をかける。記憶は繰り上がり(0 から j−1) -/
def times (b j : Nat) : Machine Nat Nat Nat where
  next c d := (j * d + c) / b
  out c d := (j * d + c) % b

/-! ## 模様(v0.12 wall73.lean) -/

/-- 左・中・右の3マスを2進数と見て、規則番号のその桁を次の状態にする -/
def rule (R : Nat) (l c r : Bool) : Bool :=
  match l, c, r with
  | true, true, true => R.testBit 7
  | true, true, false => R.testBit 6
  | true, false, true => R.testBit 5
  | true, false, false => R.testBit 4
  | false, true, true => R.testBit 3
  | false, true, false => R.testBit 2
  | false, false, true => R.testBit 1
  | false, false, false => R.testBit 0

/-- 時刻 t のマス x。時刻 0 では x = 0 だけが黒 -/
def cell (R : Nat) : Nat → Int → Bool
  | 0, x => decide (x = 0)
  | t + 1, x => rule R (cell R t (x - 1)) (cell R t x) (cell R t (x + 1))

end T
