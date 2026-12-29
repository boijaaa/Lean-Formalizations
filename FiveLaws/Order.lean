import Common
import Epistemic

/-!
# 情報の欠落と演算子の制限
二値の正解について、記録に前順序を入れ、読み出しの単調性まで要求する場合の拡張。
ある順序で a が b 以下なら、読み出しは a で真、b で偽とは言えない。
-/
set_option autoImplicit false
namespace Ordered
variable {S R : Type}

def Up (le : R → R → Prop) (f : R → Bool) : Prop :=
  ∀ a b, le a b → f a = true → f b = true

def Realizes (le : R → R → Prop) (read : S → R) (goal : S → Bool) : Prop :=
  ∃ f : R → Bool, Up le f ∧ ∀ x, f (read x) = goal x

/-- 真の例の上方閉包を読み出しとすればよい。単調な関数の存在であり、
    任意の式文法でその関数が書けることまでは主張しない。 -/
theorem separator (le : R → R → Prop) (refl : ∀ r, le r r)
    (trans : ∀ a b c, le a b → le b c → le a c)
    (read : S → R) (goal : S → Bool) :
    Realizes le read goal ↔
    ∀ x y, le (read x) (read y) → goal x = true → goal y = true := by
  constructor
  · rintro ⟨f,up,ok⟩ x y h
    rw [← ok x, ← ok y]
    exact up _ _ h
  · intro pairs
    letI := Classical.propDecidable
    let pos := fun r => ∃ x, goal x = true ∧ le (read x) r
    refine ⟨fun r => decide (pos r), ?_, ?_⟩
    · intro a b ab ha
      obtain ⟨x,hx,xa⟩ := of_decide_eq_true ha
      exact decide_eq_true ⟨x,hx,trans _ _ _ xa ab⟩
    · intro x
      apply Bool.eq_iff_iff.mpr
      simp only [decide_eq_true_eq]
      constructor
      · rintro ⟨y,gy,rel⟩
        exact pairs y x rel gy
      · exact fun h => ⟨x,h,refl _⟩

theorem equality_case (read : S → R) (goal : S → Bool) :
    Realizes Eq read goal ↔ Common.Recovers read goal := by
  rw [separator Eq (fun _ => rfl) (fun _ _ _ => Eq.trans), Common.factor]
  constructor
  · intro h x y e
    exact Bool.eq_iff_iff.mpr ⟨h _ _ e,h _ _ e.symm⟩
  · intro h x y e
    rw [h x y e]
    exact id

open Epistemic

/-- 同じ完全な入力、同じ XOR。違うのは許容する読み出しだけ。 -/
theorem information_vs_order :
    Realizes Eq (id : Sample 8 → Sample 8) (parityOf 3 2) ∧
    ¬ Realizes Below (id : Sample 8 → Sample 8) (parityOf 3 2) := by
  constructor
  · exact (equality_case _ _).mpr ⟨parityOf 3 2, fun _ => rfl⟩
  · intro h
    have up := (separator (@Below 8) (fun _ _ a => a)
      (fun _ _ _ h₁ h₂ i hi => h₂ i (h₁ i hi)) _ _).mp h
    have z := up (row 39) (row 63) seed4.1 seed4.2.1
    exact Bool.false_ne_true (seed4.2.2.symm.trans z)

/-- 同じ失敗を、式の単調性と分離の条件の二つから再導出する。 -/
theorem cannot_compute :
    ¬ ∃ e : Expr 8, ∀ x, eval id x e = parityOf 3 2 x := by
  rintro ⟨e,he⟩
  apply information_vs_order.2
  exact ⟨fun x => eval id x e, fun _ _ h => monotone (u := id)
    (fun q => (Bool.false_ne_true q).elim) h e,he⟩

end Ordered
