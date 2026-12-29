import SIE
import NLSIE
import AionKairos
import Epistemic
import RelayBound
import Common

/-!
# 独立に定義した5モデルを同じ条件で検査する

各研究モジュールは Std のみを読み込む。この比較ファイルからのみ横断的に参照する。
単に研究ごとの結論をそのまま並べず、共通定理の仮定に各モデルの計算・補題を供給する。
-/
set_option autoImplicit false
namespace Compare
open Common

namespace Exploration
open SIE

def bits (rs : List Record) := rs.map Record.below

theorem stop_from_bits (p k : Nat) : Recovers bits (replay p k) := by
  apply (factor _ _).mpr
  exact same_below_same_stop p k

theorem decision_needs_more {p : Nat} (hp : 2 ≤ p) :
    ¬ Recovers Record.below (step p 0) := by
  apply collision (x := ⟨true,false⟩) (y := ⟨true,true⟩) rfl
  have h : ¬ p ≤ 1 := by omega
  simp [step,advance,h]

/-- 一つの低迷フラグが行動分岐まで決めるのは、猶予がないときだけ。 -/
theorem threshold (p : Nat) (hp : 0 < p) :
    Recovers Record.below (step p 0) ↔ p = 1 := by
  constructor
  · intro h
    by_cases h' : 2 ≤ p
    · exact (decision_needs_more h' h).elim
    · omega
  · rintro rfl
    exact ⟨fun low => if low then .stop else .execute, fun r => (immediate r).symm⟩

def future (p : Nat) (k : Fin p) : List Bool → Bool := saturates p k.val

/-- 未停止の連続低迷回数について、将来どの判定列が来ても答えるための最小記号数。 -/
theorem minimum (p : Nat) :
    (∃ enc : Fin p → Fin p, Recovers enc (future p)) ∧
    (∀ n (enc : Fin p → Fin n), Recovers enc (future p) → p ≤ n) := by
  refine ⟨⟨id, future p, fun _ => rfl⟩, ?_⟩
  intro n enc sol
  apply distinct_bound (fun k : Fin p => k) _ sol
  intro i j e
  exact Fin.ext ((low_is_minimal i.isLt j.isLt).mp (congrFun e))
end Exploration

namespace Circuit
open NLSIE

/-- 一つの表で、事前には未知の全入力・全目標に対する外部操作を選べる。 -/
theorem external : Solves table correct := by
  apply (criterion _ _).mpr
  intro t
  refine ⟨choose t, ?_⟩
  intro c same x b
  rw [← same]
  exact external_sufficient _ _ _

theorem internal : ¬ Recovers table feasible :=
  collision zero_one.1 (fun h => zero_one.2 (congrFun h 0))

def full (c : NLSIE.Circuit) := (table c, feasible c)
def hit4 (c : NLSIE.Circuit) (g : Bool) := feasible c 4 = true → effect c 4 g = true

/-- 対応する二値の手が一致しない。 -/
theorem picking : ¬ Solves full hit4 := by
  obtain ⟨same,feas,a,b,c,d⟩ := opposite
  apply clash (x := 2) (y := 4) (Prod.ext same feas)
  intro g hg hk
  cases g
  · exact Bool.false_ne_true (c.symm.trans (hk (by simp [feasible,d])))
  · exact Bool.false_ne_true (b.symm.trans (hg (by simp [feasible,a])))

end Circuit

namespace Questions
open AionKairos.Audit

/-- ログに登場する正解1と代表25。外部から正解番号は与えない。 -/
def rival (b : Bool) : Circuit := if b then 1 else 25
def past (b : Bool) := old (rival b)
def askOne (q : Question) (b : Bool) := tell (rival b) q

theorem old_loses : ¬ Recovers past id :=
  collision (x := true) (y := false) blind (by decide)

/-- 既知の16回答に質問を一つ足す。2候補に限ると成功する問いは28〜31だけ。 -/
theorem exact_repair (q : Question) :
    Recovers (fun b => (past b, askOne q b)) id ↔ 28 ≤ q.val := by
  rw [extra_iff]
  constructor
  · intro h
    exact (four_questions q).mp (h true false blind (by decide))
  · intro h x y _ ne
    have split := (four_questions q).mpr h
    cases x <;> cases y
    · exact (ne rfl).elim
    · exact Ne.symm split
    · exact split
    · exact (ne rfl).elim

/-- 2と4の識別に必要な第1ゲートの効果は、どれだけ再質問しても通常32問からは得られない。 -/
theorem adaptive_limit (ask : List (Question × Bool) → Question) (n : Nat) :
    ¬ Recovers (fun c => transcript tell ask c n) (fun c => changed c false) := by
  apply no_adaptive_rescue always_same
  rw [reverse_choice.1, reverse_choice.2.2.1]
  decide

end Questions

namespace Transfer
open Shanti RelayBound

/-- ある特定の一例の完成形だけでは、別の記号をどう変換するかは決まらない。
    未観測入力をもらって再生する方針に限定せず、あらゆる復元方法を退ける。 -/
def black : Word := fun _ => false
def white : Word := fun _ => true
def single (m : Machine) := respond m (black, seed)
def nextBit (m : Machine) := predict m white 0

theorem one_output_loses : ¬ Recovers single nextBit := by
  apply collision (x := family 0) (y := family 2) (one_bit (black,seed) 0 2 rfl)
  exact Bool.false_ne_true

/-- 5実演で、先代が正しかったかの判定も復元可能。 -/
theorem five_decide_complete (r : Bit) (mask : Word) (sh : Nat → Fin 13) :
    Recovers (logbook (compact r mask sh) 5) Complete := by
  apply (factor _ _).mpr
  intro a b h
  letI : Nonempty Machine := ⟨family 0⟩
  have eq := (Common.factor _ _ (A := Machine) (S := Machine)).mp (compact5_recovers r mask sh) a b h
  exact congrArg Complete eq
end Transfer

namespace Learning
open Epistemic

theorem missing : ¬ Recovers record target := collision same_record different_target

/-- 初期32点から区別できない候補二つについて、追加して十分な入力を全て特定する。 -/
theorem exact_repair (k : Nat) :
    Recovers (fun r => (record r, label r k)) label ↔
      row k 5 = false ∧ row k 6 = false := by
  rw [extra_iff, ← distinguishes_iff]
  constructor
  · intro h
    exact h .parity .nandRule same_record (fun eq => different_target (congrFun eq 131))
  · intro diff x y _ ne
    cases x <;> cases y
    · exact (ne rfl).elim
    · exact diff
    · exact Ne.symm diff
    · exact (ne rfl).elim

/-- 観測に情報欠落がなくても、読み出しを AND・OR と定数に限定すると XOR は書けない。 -/
theorem restricted_failure :
    Recovers (id : Sample 8 → Sample 8) (parityOf 5 6) ∧
    ¬ ∃ e : Expr 8, ∀ x, eval id x e = parityOf 5 6 x := by
  exact ⟨⟨parityOf 5 6, fun _ => rfl⟩, xor_impossible _ _ (by decide)⟩

end Learning
end Compare
