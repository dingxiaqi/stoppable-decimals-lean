import Hyper.Whole
namespace DNT.Live
open DNT.StopTail DNT.Whole

def trace (w : Word) (n : ℕ) := visible (run (start w) n)

theorem grows (w : Word) (n : ℕ) : (trace w (n+1)).length = (trace w n).length + 1 := by
  simp [trace, StopTail.hidden]

theorem indistinguishable (u v : Word) : trace u = trace v := by
  funext n
  simp [trace, StopTail.hidden]

theorem no_decoder (f : (ℕ → Word) → ℚ) :
    ¬ ∀ w, f (trace w) = initial [] w := by
  intro h
  have e := h [1]
  rw [indistinguishable [1] [], h []] at e
  norm_num [initial, value] at e

theorem state_exact (u v : Word) (m n : ℕ) :
    run (start u) m = run (start v) n ↔ m = n ∧ u = v := by
  simp [running]

def reserve (w : Word) (n : ℕ) := initial [] w / 10^n

theorem step (w : Word) (n : ℕ) : reserve w (n+1) = reserve w n / 10 := by
  simp [reserve, pow_succ, div_div]

theorem conserved (w : Word) (n : ℕ) : reserve w n * 10^n = initial [] w := by
  exact div_mul_cancel₀ _ (by positivity)

theorem order_live (u v : Word) (n : ℕ) :
    reserve u n < reserve v n ↔ initial [] u < initial [] v := by
  exact div_lt_div_right (by positivity)

theorem ratio_live (u v : Word) (n : ℕ) (hv : initial [] v ≠ 0) :
    reserve u n / reserve v n = initial [] u / initial [] v := by
  have h : reserve v n ≠ 0 := div_ne_zero hv (by positivity)
  rw [div_eq_div_iff h hv, ← conserved v n, ← conserved u n]
  ring

theorem stable (P : ℚ → ℚ → ℚ → Prop)
    (h : ∀ a b c, P (a/10) (b/10) (c/10) ↔ P a b c)
    (u v w : Word) (n : ℕ) :
    P (reserve u n) (reserve v n) (reserve w n) ↔
    P (initial [] u) (initial [] v) (initial [] w) := by
  induction n with
  | zero => simp [reserve]
  | succ n ih => rw [step, step, step, h, ih]

theorem squares (u v w : Word) (n : ℕ) :
    reserve u n ^ 2 + reserve v n ^ 2 = reserve w n ^ 2 ↔
    initial [] u ^ 2 + initial [] v ^ 2 = initial [] w ^ 2 := by
  apply stable (fun a b c => a^2 + b^2 = c^2)
  intro a b c
  constructor <;> intro e <;> linarith

def level (i u : Word) (n : ℕ) := (value i : ℚ) + reserve u n

theorem addition (i j k u v w : Word) :
    (∀ n, level i u n + level j v n = level k w n) ↔
    (value i : ℚ) + value j = value k ∧ initial [] u + initial [] v = initial [] w := by
  constructor
  · intro h
    have a := h 0
    have b := h 1
    simp [level, reserve] at a b
    constructor <;> linarith
  · rintro ⟨a,b⟩ n
    unfold level reserve
    rw [← a, ← b, add_div]
    ring

def readLive : State → Option ℚ
  | .live n w => some (reserve w n)
  | .closed _ => none

theorem read_running (w : Word) (n : ℕ) :
    readLive (run (start w) n) = some (reserve w n) := by
  rw [running]
  rfl

theorem carry_breaks :
    level [] [1] 0 + level [] [9] 0 = level [1] [] 0 ∧
    level [] [1] 1 + level [] [9] 1 ≠ level [1] [] 1 := by
  have h : (9 : Fin 10).val = 9 := rfl
  norm_num [level, reserve, initial, value, h]

#print axioms read_running
#print axioms carry_breaks
theorem bridge (i u : Word) (n : ℕ) : level i u n = atStop i u n :=
  (split_at i u n).symm

#print axioms grows
#print axioms indistinguishable
#print axioms no_decoder
#print axioms state_exact
#print axioms step
#print axioms conserved
#print axioms order_live
#print axioms ratio_live
#print axioms stable
#print axioms squares
#print axioms addition
#print axioms bridge
end DNT.Live
