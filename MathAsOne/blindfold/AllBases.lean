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
def rule (R : Nat) (l c r : Bool) : Bool := R.testBit (4 * l.toNat + 2 * c.toNat + r.toNat)

/-- 時刻 t のマス x。時刻 0 では x = 0 だけが黒 -/
def cell (R : Nat) : Nat → Int → Bool
  | 0, x => decide (x = 0)
  | t + 1, x => rule R (cell R t (x - 1)) (cell R t x) (cell R t (x + 1))

end T

/-- 数を、右端からn桁ならべる。監査の対象ではない -/
def Ask.digits (b : Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, x => x % b :: Ask.digits b n (x / b)
/-- 足し算の答えと、各桁の繰り上がり。桁は右から -/
def Ask.add (b n x y : Nat) : Nat × List Bool :=
  let w := (Ask.digits b n x).zip (Ask.digits b n y)
  (T.value b (T.answer (T.addition b) false w), T.working (T.addition b) false w)
/-- 引き算の答えと、各桁で借りたか -/
def Ask.sub (b n x y : Nat) : Nat × List Bool :=
  let w := (Ask.digits b n x).zip (Ask.digits b n y)
  (T.value b (T.answer (T.subtraction b) false w), T.working (T.subtraction b) false w)
/-- x かける j の答えと、各桁の繰り上がり -/
def Ask.mul (b j n x : Nat) : Nat × List Nat :=
  let w := Ask.digits b n x
  (T.value b (T.answer (T.times b j) 0 w), T.working (T.times b j) 0 w)
/-- 規則Rの、t段目の −w から w まで。黒は# -/
def Ask.row (R t w : Nat) : String :=
  String.mk ((List.range (2 * w + 1)).map fun i => if T.cell R t (Int.ofNat i - Int.ofNat w) then '#' else '.')

/-! ## 何進でも、何桁でも、答えはふつうの計算と同じ -/
theorem split_mod (b k s : Nat) : s % (b * k) = s % b + b * (s / b % k) := Nat.mod_mul

theorem add_core (b : Nat) (hb : 2 ≤ b) : ∀ (n x y : Nat) (c : Bool),
    T.value b (T.answer (T.addition b) c ((Ask.digits b n x).zip (Ask.digits b n y))) = (x + y + c.toNat) % b ^ n
  | 0, x, y, c => by simp [Ask.digits, T.answer, T.value, Nat.mod_one]
  | n + 1, x, y, c => by
    have hx := Nat.mod_lt x (show 0 < b by omega)
    have hy := Nat.mod_lt y (show 0 < b by omega)
    have hc : c.toNat ≤ 1 := by cases c <;> simp
    have ih := add_core b hb n (x / b) (y / b) (decide (b ≤ x % b + y % b + c.toNat))
    have e : x + y + c.toNat = (x % b + y % b + c.toNat) + b * (x / b + y / b) := by
      have := Nat.div_add_mod x b; have := Nat.div_add_mod y b; rw [Nat.mul_add]; omega
    have hq : (x % b + y % b + c.toNat) / b = (decide (b ≤ x % b + y % b + c.toNat)).toNat := by
      by_cases h : b ≤ x % b + y % b + c.toNat
      · simp only [h, decide_True, Bool.toNat_true]
        exact Nat.div_eq_of_lt_le (by omega) (by omega)
      · simp only [h, decide_False, Bool.toNat_false]
        exact Nat.div_eq_of_lt (by omega)
    simp only [List.zip, Ask.digits, List.zipWith_cons_cons, T.answer, T.value, T.addition] at ih ⊢
    rw [ih, Nat.pow_succ, Nat.mul_comm (b ^ n) b, split_mod, e, Nat.add_mul_mod_self_left,
      Nat.add_mul_div_left _ _ (show 0 < b by omega), hq]
    congr 3; omega

theorem sub_core (b : Nat) (hb : 2 ≤ b) : ∀ (n x y : Nat) (c : Bool), y + c.toNat ≤ x →
    T.value b (T.answer (T.subtraction b) c ((Ask.digits b n x).zip (Ask.digits b n y))) = (x - (y + c.toNat)) % b ^ n
  | 0, x, y, c, _ => by simp [Ask.digits, T.answer, T.value, Nat.mod_one]
  | n + 1, x, y, c, h => by
    have hb0 : 0 < b := by omega
    have hx := Nat.mod_lt x hb0
    have hy := Nat.mod_lt y hb0
    have hc : c.toNat ≤ 1 := by cases c <;> simp
    have dx := Nat.div_add_mod x b
    have dy := Nat.div_add_mod y b
    have key : ∃ d, x % b + b * d = y % b + c.toNat + (x % b + b - (y % b + c.toNat)) % b ∧
        d = (decide (x % b < y % b + c.toNat)).toNat := by
      by_cases h1 : x % b < y % b + c.toNat
      · refine ⟨1, ?_, by simp [h1]⟩
        rw [Nat.mod_eq_of_lt (show x % b + b - (y % b + c.toNat) < b by omega)]; omega
      · refine ⟨0, ?_, by simp [h1]⟩
        have e1 : x % b + b - (y % b + c.toNat) = (x % b - (y % b + c.toNat)) + b := by omega
        rw [e1, Nat.add_mod_right, Nat.mod_eq_of_lt (show x % b - (y % b + c.toNat) < b by omega)]; omega
    obtain ⟨d, k1, k2⟩ := key
    have hle : y / b + d ≤ x / b := by
      have h3 : b * (y / b + d) < b * (x / b + 1) := by
        have := Nat.mod_lt (x % b + b - (y % b + c.toNat)) hb0
        rw [Nat.mul_add, Nat.mul_add]; omega
      have := Nat.lt_of_mul_lt_mul_left h3
      omega
    have ih := sub_core b hb n (x / b) (y / b) (decide (x % b < y % b + c.toNat)) (by rw [← k2]; exact hle)
    rw [← k2] at ih
    simp only [List.zip, Ask.digits, List.zipWith_cons_cons, T.answer, T.value, T.subtraction] at ih ⊢
    rw [ih, Nat.pow_succ, Nat.mul_comm (b ^ n) b, split_mod]
    have e : x - (y + c.toNat) = (x % b + b - (y % b + c.toNat)) % b + b * (x / b - (y / b + d)) := by
      rw [Nat.mul_sub_left_distrib, Nat.mul_add]
      have : b * (y / b + d) ≤ b * (x / b) := Nat.mul_le_mul_left b hle
      rw [Nat.mul_add] at this
      omega
    rw [e, Nat.add_mul_mod_self_left, Nat.add_mul_div_left _ _ hb0, Nat.mod_mod, Nat.div_eq_of_lt (Nat.mod_lt _ hb0), Nat.zero_add]

theorem mul_core (b j : Nat) (hb : 0 < b) : ∀ (n x c : Nat),
    T.value b (T.answer (T.times b j) c (Ask.digits b n x)) = (j * x + c) % b ^ n
  | 0, x, c => by simp [Ask.digits, T.answer, T.value, Nat.mod_one]
  | n + 1, x, c => by
    have ih := mul_core b j hb n (x / b) ((j * (x % b) + c) / b)
    have e : j * x + c = (j * (x % b) + c) + b * (j * (x / b)) := by
      have h : j * x = j * (b * (x / b) + x % b) := by rw [Nat.div_add_mod]
      rw [h, Nat.mul_add, Nat.mul_left_comm j b]; omega
    simp only [Ask.digits, T.answer, T.value, T.times] at ih ⊢
    rw [ih, Nat.pow_succ, Nat.mul_comm (b ^ n) b, split_mod, e, Nat.add_mul_mod_self_left,
      Nat.add_mul_div_left _ _ hb, Nat.add_comm ((j * (x % b) + c) / b)]

/-- 足し算: 何進でも、何桁でも -/
theorem add_ok (b n x y : Nat) (hb : 2 ≤ b) : (Ask.add b n x y).1 = (x + y) % b ^ n := add_core b hb n x y false
/-- 引き算: 上の数のほうが小さくなければ -/
theorem sub_ok (b n x y : Nat) (hb : 2 ≤ b) (h : y ≤ x) : (Ask.sub b n x y).1 = (x - y) % b ^ n := sub_core b hb n x y false h
/-- かけ算: どんな j でも -/
theorem mul_ok (b j n x : Nat) (hb : 2 ≤ b) : (Ask.mul b j n x).1 = (j * x) % b ^ n := mul_core b j (by omega) n x 0
#print axioms add_ok
#print axioms sub_ok
#print axioms mul_ok
