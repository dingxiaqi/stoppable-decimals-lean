import Hyper.TailArithmetic
import Mathlib.Data.Real.Hyperreal
import Hyper.StopTail
open Filter Hyperreal Topology
namespace DNT.StopBridge
open DNT.TailArithmetic
open StopTail

-- 真正执行 stop 后解析小数点右侧的整串，包括尾巴前后的零。
def parsed (w : Word) (n : ℕ) : ℚ :=
  let out := result w n
  (value out : ℚ) / 10 ^ out.length

noncomputable def liftQ (f : ℕ → ℚ) : ℝ* := ofSeq (fun n => (f n : ℝ))

theorem lift_add (f g : ℕ → ℚ) :
    liftQ (fun n => f n + g n) = liftQ f + liftQ g := by
  unfold liftQ
  simp only [Rat.cast_add]
  rfl

theorem lift_sub (f g : ℕ → ℚ) :
    liftQ (fun n => f n - g n) = liftQ f - liftQ g := by
  unfold liftQ
  simp only [Rat.cast_sub]
  rfl

theorem lift_mul (f g : ℕ → ℚ) :
    liftQ (fun n => f n * g n) = liftQ f * liftQ g := by
  unfold liftQ
  simp only [Rat.cast_mul]
  rfl

theorem lift_div (f g : ℕ → ℚ) (ok : ∀ n, g n ≠ 0) :
    liftQ g ≠ 0 ∧ liftQ (fun n => f n / g n) = liftQ f / liftQ g := by
  constructor
  · intro h
    have he : (fun n => (g n : ℝ)) =ᶠ[hyperfilter ℕ] (fun _ => (0 : ℝ)) :=
      Germ.coe_eq.mp h
    obtain ⟨n, hn⟩ := he.exists
    change (g n : ℝ) = 0 at hn
    exact ok n (by exact_mod_cast hn)
  · unfold liftQ
    simp only [Rat.cast_div]
    rfl

theorem infinitesimal (w : Word) : Infinitesimal (liftQ (parsed w)) := by
  have h : Tendsto (fun n : ℕ => (10 : ℝ)^n) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  have h' := (h.comp (tendsto_add_atTop_nat w.length)).inv_tendsto_atTop
  apply infinitesimal_of_tendsto_zero
  simpa [parsed, digits, width, Function.comp_def, Pi.inv_def, div_eq_mul_inv] using
    h'.const_mul (value w : ℝ)

theorem positive (w : Word) (h : 0 < value w) : 0 < liftQ (parsed w) := by
  apply Germ.coe_pos.2
  apply Eventually.of_forall
  intro n
  simp only [parsed, digits, width, Rat.cast_div, Rat.cast_natCast, Rat.cast_pow, Rat.cast_ofNat]
  exact div_pos (by exact_mod_cast h) (pow_pos (by norm_num) _)


theorem parse_eq (w : Word) (n : ℕ) : parsed w n = valAt w n := by
  simp only [parsed, width, digits, valAt]

-- 从实际字符串重新算一次。除数为零沿整棵树传播。
def stopDigits : Expr → Option ℚ
  | .leaf w n => some (parsed w n)
  | .node op x y => do
    let a ← stopDigits x
    let b ← stopDigits y
    applyOp op a b

theorem agreement (e : Expr) : stopDigits e = finish e := by
  induction e with
  | leaf w n => simp only [stopDigits, parse_eq, finish]
  | node op x y ihx ihy => simp only [stopDigits, ihx, ihy, finish]

theorem agreement_after (e : Expr) (n : ℕ) :
    stopDigits (advance e n) = finish (advance e n) := agreement _

def demo (w v : Word) (n : ℕ) : List (Option ℚ) :=
  [Op.add, Op.sub, Op.mul, Op.div].map fun op =>
    stopDigits (advance (.node op (.leaf w 0) (.leaf v 0)) n)

#eval [0,1,2].map (demo [1,2] [0,3])
#eval demo [1] [3] 2
#eval demo [0,1] [0,0] 2



-- 任意深度的算式。除法必须在每个停时有定义。
inductive Denotes : Expr → ℝ* → Prop
  | leaf (w : Word) (i : ℕ) : Denotes (.leaf w i) (liftQ fun n => parsed w (i+n))
  | add {x y a b} : Denotes x a → Denotes y b → Denotes (.node .add x y) (a+b)
  | sub {x y a b} : Denotes x a → Denotes y b → Denotes (.node .sub x y) (a-b)
  | mul {x y a b} : Denotes x a → Denotes y b → Denotes (.node .mul x y) (a*b)
  | div {x y a b} : Denotes x a → Denotes y b → b ≠ 0 → Denotes (.node .div x y) (a/b)

theorem sound (e : Expr) (f : ℕ → ℚ)
    (ok : ∀ n, stopDigits (advance e n) = some (f n)) : Denotes e (liftQ f) := by
  induction e generalizing f with
  | leaf w i =>
    have he : f = fun n => parsed w (i+n) := by
      funext n
      exact (Option.some.inj (ok n)).symm
    rw [he]
    exact .leaf w i
  | node op x y hx hy =>
    let g := fun n => (stopDigits (advance x n)).getD 0
    let h := fun n => (stopDigits (advance y n)).getD 0
    have spec (n : ℕ) : stopDigits (advance x n) = some (g n) ∧
        stopDigits (advance y n) = some (h n) ∧ applyOp op (g n) (h n) = some (f n) := by
      have hh := ok n
      simp only [advance, stopDigits] at hh
      cases ex : stopDigits (advance x n) <;> cases ey : stopDigits (advance y n) <;>
        simp [g, h, ex, ey] at hh ⊢
      exact hh
    have X := hx g (fun n => (spec n).1)
    have Y := hy h (fun n => (spec n).2.1)
    have H := fun n => (spec n).2.2
    cases op with
    | add =>
      have eq : f = fun n => g n + h n := funext fun n => (Option.some.inj (H n)).symm
      rw [eq, lift_add]
      exact .add X Y
    | sub =>
      have eq : f = fun n => g n - h n := funext fun n => (Option.some.inj (H n)).symm
      rw [eq, lift_sub]
      exact .sub X Y
    | mul =>
      have eq : f = fun n => g n * h n := funext fun n => (Option.some.inj (H n)).symm
      rw [eq, lift_mul]
      exact .mul X Y
    | div =>
      have nz (n : ℕ) : h n ≠ 0 := by
        intro he
        have hh := H n
        simp [applyOp, he] at hh
      have eq : f = fun n => g n / h n := by
        funext n
        have hh := H n
        simp [applyOp, nz n] at hh
        exact hh.symm
      rw [eq, (lift_div g h nz).2]
      exact .div X Y (lift_div g h nz).1

-- 复合生成器的外部接口。停止之前不计算结果；停止之后保存成功值或除零失败。
inductive Machine where
  | active (e : Expr)
  | halted (answer : Option ℚ)

def stepBy : Machine → ℕ → Machine
  | .active e, n => .active (advance e n)
  | .halted r, _ => .halted r

def halt : Machine → Machine
  | .active e => .halted (stopDigits e)
  | .halted r => .halted r

theorem final_once (s : Machine) : halt (halt s) = halt s := by cases s <;> rfl

theorem final_stays (s : Machine) (n : ℕ) : stepBy (halt s) n = halt s := by
  cases s <;> rfl

theorem resume (e : Expr) (i j : ℕ) :
    halt (stepBy (stepBy (.active e) i) j) = .halted (finish (advance e (i+j))) := by
  simp only [stepBy, halt, advance_add, agreement]

-- 运算后继续推进，再与第三个生成器复合。
def nested : Expr :=
  let x := Expr.leaf [1,2] 0
  let y := Expr.leaf [0,3] 0
  .node .add (advance (.node .mul x y) 1) (.leaf [5] 0)

#eval [0,1,2].map fun n => stopDigits (advance nested n)
#print axioms lift_add
#print axioms lift_sub
#print axioms lift_mul
#print axioms lift_div
#print axioms infinitesimal
#print axioms positive
#print axioms parse_eq
#print axioms agreement
#print axioms agreement_after
#print axioms sound
#print axioms final_once
#print axioms final_stays
#print axioms resume
end DNT.StopBridge
