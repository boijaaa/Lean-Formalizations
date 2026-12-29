import Std

/-!
# 記録から何を決められるか

NL-SIE の functional_compression/README.md にある十分性条件を、有限性を外して形式化。
前回 AionIntervention.lean の Choice.solves_iff_common を出発点とし、
目標の復元、区別が必要な組、記号数の下限、任意長の再質問へ展開する。
各研究の型や法則はここでは使わない。
-/
set_option autoImplicit false
namespace Common
universe u v w z
variable {S : Type u} {R : Type v} {A : Type w} {Q : Type z}

/-- 決定的な読み出し。A には選ぶ手、復元する規則、全問への応答関数のいずれも入る。 -/
def Solves (read : S → R) (ok : S → A → Prop) : Prop :=
  ∃ d : R → A, ∀ x, ok x (d (read x))

def Shared (read : S → R) (ok : S → A → Prop) : Prop :=
  ∀ r, ∃ a, ∀ x, read x = r → ok x a

/-- 未使用の記録にも値を定める全域関数を考える。存在の向きで選択公理を使う。 -/
theorem criterion (read : S → R) (ok : S → A → Prop) :
    Solves read ok ↔ Shared read ok := by
  constructor
  · rintro ⟨d, h⟩ r
    refine ⟨d r, ?_⟩
    rintro x rfl
    exact h x
  · intro h
    obtain ⟨d, hd⟩ := Classical.axiomOfChoice h
    exact ⟨d, fun x => hd (read x) x rfl⟩

def Recovers (read : S → R) (target : S → A) : Prop :=
  Solves read (fun x a => a = target x)

def Separates (read : S → R) (target : S → A) : Prop :=
  ∀ x y, read x = read y → target x = target y

/-- 一意に決まる目標に対する系。未使用の記録には既定値を一つ使えるようにする。 -/
theorem factor [Nonempty A] (read : S → R) (target : S → A) :
    Recovers read target ↔ Separates read target := by
  unfold Recovers
  rw [criterion]
  constructor
  · intro h x y same
    obtain ⟨a, ha⟩ := h (read y)
    exact (ha x same).symm.trans (ha y rfl)
  · intro h r
    by_cases hr : ∃ x, read x = r
    · obtain ⟨x, hx⟩ := hr
      exact ⟨target x, fun y hy => h x y (hx.trans hy.symm)⟩
    · obtain ⟨a⟩ := ‹Nonempty A›
      exact ⟨a, fun y hy => (hr ⟨y, hy⟩).elim⟩

/-- 一組の矛盾であらゆる読み出し方を排除する。 -/
theorem clash {read : S → R} {ok : S → A → Prop} {x y : S}
    (same : read x = read y) (bad : ∀ a, ok x a → ok y a → False) :
    ¬ Solves read ok := by
  intro sol
  obtain ⟨a,h⟩ := (criterion read ok).mp sol (read y)
  exact bad a (h x same) (h y rfl)

theorem collision {read : S → R} {target : S → A} {x y : S}
    (same : read x = read y) (diff : target x ≠ target y) : ¬ Recovers read target :=
  clash same (fun _ ha hb => diff (ha.symm.trans hb))

/-- 追加記録は、もともと区別できなかった異答の組をすべて分けるときに限り十分。 -/
theorem extra_iff [Nonempty A] (read : S → R) (extra : S → Q) (target : S → A) :
    Recovers (fun x => (read x, extra x)) target ↔
    ∀ x y, read x = read y → target x ≠ target y → extra x ≠ extra y := by
  rw [factor]
  constructor
  · intro h x y hr diff eq
    exact diff (h x y (Prod.ext hr eq))
  · intro h x y e
    exact Classical.byContradiction (fun diff => h x y (congrArg Prod.fst e)
      diff (congrArg Prod.snd e))

/-- 読み出しに自由があれば、追加情報を使わず同じ手を選べる。 -/
theorem refine {read : S → R} {ok : S → A → Prop} (h : Solves read ok) (extra : S → Q) :
    Solves (fun x => (read x, extra x)) ok := by
  obtain ⟨d,hd⟩ := h
  exact ⟨fun p => d p.1,hd⟩

/-- どの質問に対しても答えが同じ二状態では、回答に応じて次の質問を
    変えても、任意の有限長で履歴が一致する。履歴の先頭が最新。 -/
def transcript (ans : S → Q → R) (ask : List (Q × R) → Q) (x : S) :
    Nat → List (Q × R)
  | 0 => []
  | n+1 =>
    let h := transcript ans ask x n
    let q := ask h
    (q, ans x q) :: h

theorem repeated {ans : S → Q → R} {x y : S} (same : ∀ q, ans x q = ans y q)
    (ask : List (Q × R) → Q) (n : Nat) :
    transcript ans ask x n = transcript ans ask y n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [transcript, ih, same]

theorem no_adaptive_rescue {ans : S → Q → R} {x y : S} {target : S → A}
    (same : ∀ q, ans x q = ans y q) (diff : target x ≠ target y)
    (ask : List (Q × R) → Q) (n : Nat) :
    ¬ Recovers (fun x => transcript ans ask x n) target :=
  collision (repeated same ask n) diff

/-- 有限の鳩の巣原理。先頭の像を値域から抜き、それより上を一段下げる。 -/
theorem fin_bound {m n : Nat} (f : Fin m → Fin n)
    (inj : ∀ i j, f i = f j → i = j) : m ≤ n := by
  induction m generalizing n with
  | zero => omega
  | succ m ih =>
    cases n with
    | zero => exact Fin.elim0 (f 0)
    | succ n =>
      let k := (f 0).val
      have dif (i : Fin m) : (f i.succ).val ≠ k := by
        intro he
        have e := inj i.succ 0 (Fin.ext he)
        have z := congrArg Fin.val e
        simp at z
      let g : Fin m → Fin n := fun i =>
        ⟨if (f i.succ).val < k then (f i.succ).val else (f i.succ).val - 1,
          by have d := dif i; have z : k < n+1 := (f 0).isLt; split <;> omega⟩
      apply Nat.succ_le_succ
      apply ih g
      intro i j he
      have e := congrArg Fin.val he
      have di := dif i
      have dj := dif j
      have ee : f i.succ = f j.succ := by
        apply Fin.ext
        simp only [g] at e
        split at e <;> split at e <;> omega
      exact Fin.succ_inj.mp (inj _ _ ee)

/-- 相互に両立しない m 個の課題には、符号の種類が少なくとも m 個要る。 -/
theorem symbol_bound {m n : Nat} {ok : S → A → Prop} {read : S → Fin n}
    (examples : Fin m → S)
    (excl : ∀ i j a, ok (examples i) a → ok (examples j) a → i = j)
    (h : Solves read ok) : m ≤ n := by
  apply fin_bound (fun i => read (examples i))
  intro i j same
  obtain ⟨a, ha⟩ := (criterion read ok).mp h (read (examples j))
  exact excl i j a (ha _ same) (ha _ rfl)

theorem distinct_bound {m n : Nat} {goal : S → A} {read : S → Fin n}
    (examples : Fin m → S) (sep : ∀ i j, goal (examples i) = goal (examples j) → i = j)
    (h : Recovers read goal) : m ≤ n :=
  symbol_bound (ok := fun x a => a = goal x) examples
    (fun i j _ hi hj => sep i j (hi.symm.trans hj)) h

/-- 三つの状態で、各状態が禁止する手だけが異なる。二つずつなら必ず共通の手が
    あっても、三者に共通の手はない。多答問題を一意解の定理で置き換えることはできない。 -/
theorem pairwise_is_not_global :
    (∀ i j : Fin 3, ∃ a : Fin 3, a ≠ i ∧ a ≠ j) ∧
    ¬ Solves (fun _ : Fin 3 => ()) (fun i a => a ≠ i) := by
  constructor
  · intro i j
    by_cases a : (0 : Fin 3) ≠ i ∧ (0 : Fin 3) ≠ j
    · exact ⟨0, a⟩
    by_cases b : (1 : Fin 3) ≠ i ∧ (1 : Fin 3) ≠ j
    · exact ⟨1, b⟩
    exact ⟨2, by omega, by omega⟩
  · rintro ⟨f,h⟩
    exact h (f ()) rfl

end Common
