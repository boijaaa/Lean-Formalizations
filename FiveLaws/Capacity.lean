import NLSIE
import Common
import Cert

/-!
# NL-SIE　最小記号数の証明
Cert の整数列を信用せず、回路を評価し直して復号と下限の証人を検査する。
有限の証明書検査だけは native_decide を使用。コンパイラと実行系も信頼範囲に含む。
共通定理と各研究の独立ファイルはこの補足に依存しない。
-/
set_option autoImplicit false
namespace Capacity
open NLSIE Common

def Exact (n : Nat) (ok : Circuit → Plan → Prop) : Prop :=
  (∃ enc : Circuit → Fin n, Solves enc ok) ∧
  ∀ k (enc : Circuit → Fin k), Solves enc ok → n ≤ k

def code (c : Circuit) : Fin 65 := Fin.ofNat Cert.encode65[c.val]!
def decode (s : Fin 65) : Plan := fun x t =>
  Fin.ofNat ((Cert.plans[s.val]! >>> (3*(2*x.val+t.toNat))) % 8)
def rep (i : Fin 65) : Circuit := Fin.ofNat Cert.incompatible[i.val]!

/-- 一対に対して一つの質問を指定する。最下位が目標、上位4桁が入力。 -/
def test (i j : Fin 65) : Input × Bool :=
  let u := Cert.questions[i.val]! >>> (5*j.val)
  (Fin.ofNat (u/2), u.testBit 0)

theorem decode_valid : ∀ c : Circuit, ∀ x : Input, ∀ t : Bool,
    permits (table c) x t (decode (code c) x t) = true := by native_decide

theorem exclude_valid : ∀ i j : Fin 65, ∀ a : Move,
    permits (table (rep i)) (test i j).1 (test i j).2 a = true →
    permits (table (rep j)) (test i j).1 (test i j).2 a = true → i = j := by native_decide

/-- 65種の相互に両立しない課題と、実際に65種で間に合う方針。 -/
theorem minimum_action : Exact 65 correct := by
  refine ⟨⟨code,decode,decode_valid⟩,?_⟩
  intro k enc h
  apply symbol_bound rep _ h
  intro i j p hi hj
  exact exclude_valid i j (p (test i j).1 (test i j).2) (hi _ _) (hj _ _)

abbrev Profile := Input → Bool × Bool × Bool
def normal (c : Circuit) : Profile := fun x => (table c x,false,false)
def possible (c : Circuit) : Profile := fun x => (feasible c x,false,false)
def paired (c : Circuit) : Profile := fun x => (table c x,feasible c x,false)
def both (c : Circuit) : Profile := fun x => (table c x,effect c x false,effect c x true)

def pack (f : Profile) : Nat :=
  (List.range 16).foldl (fun z i =>
    let p := f (Fin.ofNat i)
    z + (p.1.toNat <<< i) + (p.2.1.toNat <<< (16+i)) + (p.2.2.toNat <<< (32+i))) 0

structure Book (n : Nat) where
  index : Profile → Fin n
  representative : Fin n → Circuit

def book (n : Nat) (codes examples : Array Nat) : Book (n+1) :=
  ⟨fun p => Fin.ofNat (codes.toList.indexOf (pack p)),fun i => Fin.ofNat examples[i.val]!⟩

def Size (n : Nat) (f : Circuit → Profile) : Prop :=
  (∃ enc : Circuit → Fin n, Recovers enc f) ∧
  ∀ k (enc : Circuit → Fin k), Recovers enc f → n ≤ k

/-- 上限では全入力の応答の一致、下限では識別用の記号に戻せることを確認する。 -/
theorem checked {n : Nat} (b : Book n) (f : Circuit → Profile)
    (upper : ∀ c x, f (b.representative (b.index (f c))) x = f c x)
    (lower : ∀ i, b.index (f (b.representative i)) = i) :
    Size n f := by
  refine ⟨⟨fun c => b.index (f c), fun i => f (b.representative i),fun c => funext (upper c)⟩, ?_⟩
  intro k enc h
  apply distinct_bound b.representative _ h
  intro i j e
  exact (lower i).symm.trans ((congrArg b.index e).trans (lower j))

def normalBook := book 67 Cert.plainCodes Cert.plainExamples
def possibleBook := book 108 Cert.possibleCodes Cert.possibleExamples
def pairedBook := book 263 Cert.pairedCodes Cert.pairedExamples
def bothBook := book 407 Cert.bothCodes Cert.bothExamples

theorem minimum_normal : Size 68 normal :=
  checked normalBook normal (by native_decide) (by native_decide)
theorem minimum_possible : Size 109 possible :=
  checked possibleBook possible (by native_decide) (by native_decide)
theorem minimum_paired : Size 264 paired :=
  checked pairedBook paired (by native_decide) (by native_decide)
theorem minimum_both : Size 408 both :=
  checked bothBook both (by native_decide) (by native_decide)

#print axioms minimum_action
#print axioms minimum_normal
#print axioms minimum_possible
#print axioms minimum_paired
#print axioms minimum_both
end Capacity
