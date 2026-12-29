import Hyper.StopTail
import Mathlib.Data.Real.Hyperreal

/- 左侧固定，右侧每拍写零。空左串按 0 解释，输入的前导零不参与约分。 -/
namespace DNT.Whole
open DNT.StopTail

def initial (left tail : Word) : ℚ :=
  (value left : ℚ) + (value tail : ℚ) / 10^tail.length

def atStop (left tail : Word) (n : ℕ) : ℚ :=
  initial left (result tail n)

def write (left : Word) (s : State) : String :=
  (if left.isEmpty then "0" else String.join (left.map fun d => toString d.val)) ++
  "." ++ String.join ((visible s).map fun d => toString d.val)

theorem before_stop (left tail : Word) (n : ℕ) :
    (left, visible (run (start tail) n)) = (left, List.replicate n 0) := by
  rw [StopTail.hidden]

theorem after_stop (left tail : Word) (n : ℕ) :
    (left, result tail n) = (left, List.replicate n 0 ++ tail) := by
  rw [flush]

theorem split_at (left tail : Word) (n : ℕ) :
    atStop left tail n = (value left : ℚ) + initial [] tail / 10^n := by
  simp only [atStop, initial, width, digits, value, Nat.cast_zero, zero_add,
    pow_add, div_div, mul_comm]

theorem at_zero (left tail : Word) : atStop left tail 0 = initial left tail := by
  simp [atStop, flush]

theorem tail_range (tail : Word) : 0 ≤ initial [] tail ∧ initial [] tail < 1 := by
  have bound : value tail < 10 ^ tail.length := by
    induction tail with
    | nil => decide
    | cons d t ih =>
      simp only [value, List.length_cons, Nat.pow_succ]
      have := Nat.mul_le_mul_right (10 ^ t.length) (show d.val ≤ 9 by omega)
      omega
  simp only [initial, value, Nat.cast_zero, zero_add]
  constructor
  · positivity
  · apply (div_lt_one (by positivity : (0 : ℚ) < 10^tail.length)).mpr
    exact_mod_cast bound

theorem integer_part (left tail : Word) (n : ℕ) :
    (value left : ℚ) ≤ atStop left tail n ∧ atStop left tail n < (value left : ℚ) + 1 := by
  have h := tail_range (result tail n)
  simp only [initial, value, Nat.cast_zero, zero_add] at h
  exact ⟨le_add_of_nonneg_right h.1, add_lt_add_left h.2 _⟩

-- 两个小数部分的和是否向左进位。
theorem carry_iff (l u r v : Word) (n : ℕ) :
    (value l : ℚ) + value r + 1 ≤ atStop l u n + atStop r v n ↔
      (10 : ℚ)^n ≤ initial [] u + initial [] v := by
  rw [split_at, split_at]
  have h : (10 : ℚ)^n ≤ initial [] u + initial [] v ↔
      1 ≤ (initial [] u + initial [] v) / 10^n := by
    rw [le_div_iff₀ (by positivity), one_mul]
  rw [h, add_div]
  constructor <;> intro h' <;> linarith

theorem no_later_carry (l u r v : Word) (n : ℕ) :
    atStop l u (n+1) + atStop r v (n+1) < (value l : ℚ) + value r + 1 := by
  rw [← not_le, carry_iff]
  have h : (1 : ℚ) ≤ 10^n := by exact one_le_pow_of_one_le (by norm_num) _
  rw [pow_succ]
  linarith [(tail_range u).2, (tail_range v).2]

-- 向左借位指差值严格低于左侧整数之差；差可以为负。
theorem borrow_iff (l u r v : Word) (n : ℕ) :
    atStop l u n - atStop r v n < (value l : ℚ) - value r ↔
      initial [] u < initial [] v := by
  rw [split_at, split_at]
  have h : initial [] u < initial [] v ↔
      initial [] u / 10^n < initial [] v / 10^n :=
    (div_lt_div_right (by positivity : (0 : ℚ) < 10^n)).symm
  rw [h]
  constructor <;> intro h' <;> linarith

theorem carry_example :
    atStop [9] [8] 0 + atStop [] [7] 0 = 21/2 ∧
    atStop [9] [8] 1 + atStop [] [7] 1 = 183/20 := by
  norm_num [split_at, initial, value, show (9 : Fin 10).val = 9 from rfl, show (8 : Fin 10).val = 8 from rfl, show (7 : Fin 10).val = 7 from rfl]

theorem borrow_example :
    atStop [1,0] [1] 0 - atStop [] [8] 0 = 93/10 ∧
    atStop [1,0] [1] 1 - atStop [] [8] 1 = 993/100 := by
  norm_num [split_at, initial, value, show (9 : Fin 10).val = 9 from rfl, show (8 : Fin 10).val = 8 from rfl, show (7 : Fin 10).val = 7 from rfl]

#eval [0,1,2].map fun n =>
  let s := run (start [0,1,2,0]) n
  (write [1,2] s, write [1,2] (stop s))
#eval [0,1,2].map fun n =>
  (atStop [9] [8] n + atStop [] [7] n, atStop [1,0] [1] n - atStop [] [8] n)

#print axioms before_stop
#print axioms after_stop
#print axioms split_at
#print axioms at_zero
#print axioms tail_range
#print axioms integer_part
#print axioms carry_iff
#print axioms no_later_carry
#print axioms borrow_iff
#print axioms carry_example
#print axioms borrow_example
end DNT.Whole
