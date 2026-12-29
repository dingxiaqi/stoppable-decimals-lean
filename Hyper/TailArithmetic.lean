import Hyper.StopTail
import Mathlib.Data.Real.Hyperreal

/- Exact, synchronous arithmetic. Only finish consumes the pending digit words.
   A node can itself be a child of another node. A failed division propagates. -/
namespace DNT.TailArithmetic
open DNT.StopTail

def valAt (w : List (Fin 10)) (n : ℕ) : ℚ := (value w : ℚ) / 10^(n+w.length)

inductive Op where
  | add | sub | mul | div
  deriving Repr

def applyOp (op : Op) (x y : ℚ) : Option ℚ :=
  match op with
  | .add => some (x+y)
  | .sub => some (x-y)
  | .mul => some (x*y)
  | .div => if y = 0 then none else some (x/y)

inductive Expr where
  | leaf (w : List (Fin 10)) (n : ℕ)
  | node (op : Op) (x y : Expr)
  deriving Repr

def advance (e : Expr) (n : ℕ) : Expr :=
  match e with
  | .leaf w i => .leaf w (i+n)
  | .node op x y => .node op (advance x n) (advance y n)

def finish : Expr → Option ℚ
  | .leaf w i => some (valAt w i)
  | .node op x y => do
    let a ← finish x
    let b ← finish y
    applyOp op a b

theorem advance_add (e : Expr) (i j : ℕ) :
    advance (advance e i) j = advance e (i+j) := by
  induction e with
  | leaf => simp [advance, Nat.add_assoc]
  | node _ _ _ hx hy => simp [advance, hx, hy]

theorem composite (op : Op) (x y : Expr) (n : ℕ) :
    finish (advance (.node op x y) n) =
      ((finish (advance x n)).bind fun a =>
        (finish (advance y n)).bind fun b => applyOp op a b) := rfl

theorem pair (op : Op) (u v : Word) (i j n : ℕ) :
    finish (advance (.node op (.leaf u i) (.leaf v j)) n) =
      applyOp op (valAt u (i+n)) (valAt v (j+n)) := rfl

theorem zeroDivisor (x : ℚ) : applyOp .div x 0 = none := by simp [applyOp]

theorem decays (w : Word) (n : ℕ) :
    valAt w n = valAt w 0 / 10^n := by
  simp [valAt, pow_add, div_div_eq_mul_div, div_div, mul_comm]

theorem val_nonzero (w : Word) (i : ℕ) :
    valAt w i ≠ 0 ↔ value w ≠ 0 := by simp [valAt]

theorem value_bound (w : Word) : value w < 10^w.length := by
  induction w with
  | nil => decide
  | cons d w ih =>
    simp only [value, List.length_cons, Nat.pow_succ]
    have := Nat.mul_le_mul_right (10 ^ w.length) (show d.val ≤ 9 by omega)
    omega

theorem in_unit (w : Word) : 0 ≤ valAt w 0 ∧ valAt w 0 < 1 := by
  simp only [valAt, Nat.zero_add]
  constructor
  · positivity
  · apply (div_lt_one (by positivity : (0 : ℚ) < 10^w.length)).mpr
    exact_mod_cast value_bound w

-- Decimal encoding of a numerator over 10^width, retaining left padding.
def encode : ℕ → ℕ → Word
  | 0, _ => []
  | k+1, a => encode k (a / 10) ++ [⟨a % 10, Nat.mod_lt a (by decide)⟩]

theorem encode_width (k a : ℕ) : (encode k a).length = k := by
  induction k generalizing a with
  | zero => rfl
  | succ k ih => simp [encode, ih]

theorem encode_value (k a : ℕ) (ha : a < 10^k) : value (encode k a) = a := by
  induction k generalizing a with
  | zero => simp at ha; simp [encode, value, ha]
  | succ k ih =>
    rw [encode, value_append, ih _ ((Nat.div_lt_iff_lt_mul (by decide)).2
      (by rw [Nat.pow_succ] at ha; exact ha))]
    simp only [List.length_cons, List.length_nil, value, Nat.pow_zero, Nat.pow_one]
    have := Nat.mod_add_div a 10
    omega

theorem encode_initial (k a : ℕ) (ha : a < 10^k) :
    valAt (encode k a) 0 = (a : ℚ)/10^k := by
  simp [valAt, encode_value k a ha, encode_width]

def aligned (u v : Word) := value u * 10^v.length

theorem same_grid (u v : Word) :
    valAt u 0 = (aligned u v : ℚ) / 10^(u.length+v.length) := by
  simp only [valAt, aligned, Nat.zero_add, Nat.cast_mul, Nat.cast_pow, pow_add]
  norm_num
  field_simp
  ring

theorem same_grid_right (u v : Word) :
    valAt v 0 = (aligned v u : ℚ) / 10^(u.length+v.length) := by
  rw [Nat.add_comm, same_grid v u]



-- Single-word realization means exact rational equality at every future stop.
def Fits (f : ℕ → ℚ) := ∃ w : Word, ∀ n, valAt w n = f n

theorem sum_fits (u v : Word) :
    Fits (fun n => valAt u n + valAt v n) ↔ valAt u 0 + valAt v 0 < 1 := by
  dsimp only [Fits]
  constructor
  · rintro ⟨w, h⟩
    rw [← h 0]
    exact (in_unit w).2
  · intro h
    have hs : valAt u 0 + valAt v 0 =
        ((aligned u v + aligned v u : ℕ) : ℚ) / 10^(u.length+v.length) := by
      rw [same_grid u v, same_grid_right u v, ← add_div, Nat.cast_add]
    rw [hs, div_lt_one (by positivity)] at h
    have hb : aligned u v + aligned v u < 10^(u.length+v.length) := by exact_mod_cast h
    refine ⟨encode (u.length+v.length) (aligned u v + aligned v u), ?_⟩
    intro n
    rw [decays, encode_initial _ _ hb, ← hs, decays u n, decays v n, add_div]

theorem difference_fits (u v : Word) :
    Fits (fun n => valAt u n - valAt v n) ↔ valAt v 0 ≤ valAt u 0 := by
  dsimp only [Fits]
  constructor
  · rintro ⟨w,h⟩
    apply sub_nonneg.mp
    rw [← h 0]
    exact (in_unit w).1
  · intro h
    have b := (in_unit u).2
    rw [same_grid u v, div_lt_one (by positivity)] at b
    have hb : aligned u v - aligned v u < 10^(u.length+v.length) :=
      lt_of_le_of_lt (Nat.sub_le _ _) (by exact_mod_cast b)
    rw [same_grid u v, same_grid_right u v, div_le_div_iff (by positivity) (by positivity), mul_le_mul_right (by positivity)] at h
    have ho : aligned v u ≤ aligned u v := by exact_mod_cast h
    have hs : valAt u 0 - valAt v 0 =
        ((aligned u v - aligned v u : ℕ) : ℚ) / 10^(u.length+v.length) := by
      rw [same_grid u v, same_grid_right u v, ← sub_div, Nat.cast_sub ho]
    refine ⟨encode (u.length+v.length) (aligned u v - aligned v u), ?_⟩
    intro n
    rw [decays, encode_initial _ _ hb, ← hs, decays u n, decays v n, sub_div]

theorem product_rate (u v : Word) (n : ℕ) :
    valAt u n * valAt v n = (valAt u 0 * valAt v 0) / 10^(n+n) := by
  rw [decays u n, decays v n, pow_add, div_mul_div_comm]

theorem product_fits (u v : Word) :
    Fits (fun n => valAt u n * valAt v n) ↔ valAt u 0 * valAt v 0 = 0 := by
  dsimp only [Fits]
  constructor
  · rintro ⟨w,h⟩
    have ht := h 1
    rw [decays w, h 0, product_rate u v 1] at ht
    norm_num at ht
    linarith
  · intro h
    refine ⟨[], fun n => ?_⟩
    rw [product_rate u v n, h]
    simp [valAt, value]

theorem product_two_ticks (u v : Word) :
    ∃ w : Word, ∀ n, valAt w (n+n) = valAt u n * valAt v n := by
  have h : value u * value v < 10^(u.length+v.length) := by
    rw [pow_add]
    exact Nat.mul_lt_mul_of_lt_of_lt (value_bound u) (value_bound v)
  refine ⟨encode (u.length+v.length) (value u * value v), fun n => ?_⟩
  rw [product_rate, decays, encode_initial _ _ h]
  simp only [valAt, Nat.zero_add, Nat.cast_mul, pow_add, div_mul_div_comm]

theorem quotient_constant (u v : Word) (n : ℕ) (h : value v ≠ 0) :
    applyOp .div (valAt u n) (valAt v n) = some (valAt u 0 / valAt v 0) := by
  rw [applyOp, if_neg ((val_nonzero v n).mpr h), decays u n, decays v n,
    div_div_div_cancel_right₀ (by positivity)]

theorem constant_fits (c : ℚ) : Fits (fun _ => c) ↔ c = 0 := by
  dsimp only [Fits]
  constructor
  · rintro ⟨w,h⟩
    have ht := h 1
    rw [decays, h 0] at ht
    norm_num at ht
    linarith
  · intro h
    exact ⟨[], fun n => by simp [valAt, value, h]⟩

theorem third_not_finite (a k : ℕ) : (a : ℚ) / 10^k ≠ 1/3 := by
  intro h
  have he : a * 3 = 10^k := by
    have hh := (div_eq_div_iff (by positivity) (by norm_num)).mp h
    rw [one_mul] at hh
    exact_mod_cast hh
  have hmod : 10^k % 3 = 1 := by rw [Nat.pow_mod]; norm_num
  rw [← he, Nat.mul_mod_left] at hmod
  contradiction

#eval [Op.add, Op.sub, Op.mul, Op.div].map fun op =>
  let r := Expr.node op (.leaf [1,2] 0) (.leaf [0,3] 0)
  [0,1,2].map fun n => finish (advance r n)
#eval finish (.node .div (.leaf [1] 0) (.leaf [0,0] 0))
#eval finish (.node .div (.leaf [1] 0) (.leaf [3] 0))

-- A nested divisor may vanish only on some stops. Undefined stays distinct from zero.
def crossing : Expr :=
  let a := Expr.leaf [1] 0
  let b := Expr.leaf [1] 1
  .node .div a (.node .sub a (.node .div b a))

theorem crossing_zero : finish (advance crossing 0) = none := by
  norm_num [crossing, finish, advance, applyOp, valAt, value, Option.bind]

theorem crossing_next : finish (advance crossing 1) = some (-1/9) := by
  norm_num [crossing, finish, advance, applyOp, valAt, value, Option.bind]

#eval [0,1,2].map fun n => finish (advance crossing n)
#print axioms advance_add
#print axioms composite
#print axioms pair
#print axioms zeroDivisor
#print axioms decays
#print axioms val_nonzero
#print axioms value_bound
#print axioms in_unit
#print axioms encode_width
#print axioms encode_value
#print axioms encode_initial
#print axioms same_grid
#print axioms same_grid_right
#print axioms sum_fits
#print axioms difference_fits
#print axioms product_rate
#print axioms product_fits
#print axioms product_two_ticks
#print axioms quotient_constant
#print axioms constant_fits
#print axioms third_not_finite
#print axioms crossing_zero
#print axioms crossing_next
end DNT.TailArithmetic
