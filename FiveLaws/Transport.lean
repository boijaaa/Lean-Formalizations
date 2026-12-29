import AionKairos
import NLSIE
import Epistemic

/-!
# 同じ定義に戻せる箇所と、そこで実際に移せる定理
Aion-Kairos と NL-SIE の回路を別々の定義のまま比較。
さらに NL-SIE の通常回路を Epistemic の式に翻訳する。
-/
set_option autoImplicit false
namespace Transport
open NLSIE Epistemic

/-- 回路番号の対応は恒等写像。入力16通りと無介入＋内部反転2通りについて一致する。 -/
theorem same_circuit (c : Circuit) (x : Input) (k : Fin 3) :
    AionKairos.MixedReference.output c.val x.val k.val = run c x k := by
  have lt : c.val / 80 < 6 := by omega
  unfold AionKairos.MixedReference.output
  rw [Nat.mod_eq_of_lt lt]
  rfl

theorem first_sixteen (c : Circuit) (x : Input) :
    AionKairos.Audit.tell c ⟨x.val, by omega⟩ = table c x := by
  change AionKairos.MixedReference.answer c.val x.val = _
  unfold AionKairos.MixedReference.answer
  simp only [Nat.mod_eq_of_lt x.isLt, if_pos x.isLt]
  exact same_circuit c x 0

theorem last_sixteen (c : Circuit) (x : Input) :
    AionKairos.Audit.tell c ⟨16 + x.val, by omega⟩ = feasible c x := by
  change AionKairos.MixedReference.answer c.val (16+x.val) = _
  have h1 : ¬16 + x.val < 16 := by omega
  have h2 : (16 + x.val) % 16 = x.val := by omega
  simp only [AionKairos.MixedReference.answer, if_neg h1, h2]
  unfold feasible effect table
  rw [← same_circuit c x 0]
  change (_ || _) = ((_ != run c x 1) || (_ != run c x 2))
  rw [← same_circuit c x 1, ← same_circuit c x 2]
  rfl

/-- 入力ビットには右端から番号を付ける。 -/
def sample (x : Input) : Sample 4 := fun j => x.val.testBit j.val
def pin (i : Nat) : Expr 4 := .bit ⟨3 - i, by omega⟩
def op (b : Bool) (l r : Expr 4) : Expr 4 := if b then .join l r else .meet l r

def translate (c : Circuit) : Expr 4 :=
  let a := first[c.val / 80]!
  let b := second[c.val / 8 % 10]!
  let z := op (c.val.testBit 2) (pin a.1) (pin a.2)
  let wire := fun i => if i == 4 then z else pin i
  let y := op (c.val.testBit 1) (wire b.1) (wire b.2)
  op (c.val.testBit 0) z y

theorem eval_op (x : Sample 4) (b : Bool) (l r : Expr 4) :
    eval id x (op b l r) = NLSIE.join b (eval id x l) (eval id x r) := by
  cases b <;> rfl

theorem eval_wire (x : Sample 4) (i : Nat) (z : Expr 4) :
    eval id x (if i == 4 then z else pin i) =
      (if i == 4 then eval id x z else eval id x (pin i)) := by split <;> rfl

/-- 翻訳した式は通常出力をすべての入力で保存する。 -/
theorem faithful (c : Circuit) (x : Input) :
    eval id (sample x) (translate c) = table c x := by
  have eq : ∀ b : Bool, (b != false) = b := by decide
  simp only [translate,eval_op,eval_wire,table,run,show ((0 : Fin 3).val == 1) = false by decide,
    show ((0 : Fin 3).val == 2) = false by decide,eq]
  rfl

/-- 既存の Epistemic の構文帰納法をそのまま使い、全480回路の単調性を導く。 -/
theorem monotone_table (c : Circuit) (x y : Input) (h : Below (sample x) (sample y)) :
    table c x = true → table c y = true := by
  rw [← faithful, ← faithful]
  exact monotone (u := id) (fun h => (Bool.false_ne_true h).elim) h (translate c)

/-- 01→11のように、異なる二線の XOR が1から0に落ちる実入力を選ぶ。 -/
theorem two_lines : ∀ i j : Fin 4, i ≠ j →
    sample (Fin.ofNat (1 <<< i.val)) i = true ∧
    sample (Fin.ofNat (1 <<< i.val)) j = false := by decide

theorem no_xor (c : Circuit) (i j : Fin 4) (ne : i ≠ j) :
    ¬ ∀ x, table c x = parityOf i j (sample x) := by
  intro fit
  let x : Input := Fin.ofNat (1 <<< i.val)
  have top : ∀ k : Fin 4, sample 15 k = true := by decide
  have h := monotone_table c x 15 (fun k _ => top k)
  have e : table c x = true := by
    rw [fit]
    simp [x,parityOf,(two_lines i j ne).1,(two_lines i j ne).2]
  have t := h e
  simp [fit,parityOf,top] at t

/-- 一方、内部ゲートを反転した後は単調性が崩れる例がある。
    回路1では OR によって常に真となるため、別の配線の証人を選ぶ。 -/
theorem intervention_boundary :
    Below (sample 4) (sample 12) ∧ run 2 4 1 = true ∧ run 2 12 1 = false := by
  unfold Below
  decide

end Transport
