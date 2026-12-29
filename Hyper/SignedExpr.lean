import Hyper.Signed
import Hyper.Grid
import Hyper.StopBridge

namespace DNT.SignedExpr
open Hyperreal
open TailArithmetic (Op applyOp)
open StopBridge (liftQ lift_add lift_sub lift_mul lift_div)

inductive Expr where
  | leaf (x : Signed.Gen)
  | node (op : Op) (x y : Expr)

def evalWith (read : Signed.Gen → ℕ → ℚ) : Expr → ℕ → Option ℚ
  | .leaf x, n => some (read x n)
  | .node op x y, n => do
    let a ← evalWith read x n
    let b ← evalWith read y n
    applyOp op a b

def eval : Expr → ℕ → Option ℚ
  | .leaf x, n => some (Signed.readAt x n)
  | .node op x y, n => do
    let a ← eval x n
    let b ← eval y n
    applyOp op a b

def ValidExpr : Expr → Prop
  | .leaf g => Grid.Valid g
  | .node _ x y => ValidExpr x ∧ ValidExpr y

theorem checked (read : Signed.Gen → ℕ → ℚ)
    (h : ∀ g, Grid.Valid g → ∀ n, read g n = Signed.readAt g n)
    (e : Expr) (he : ValidExpr e) (n : ℕ) : evalWith read e n = eval e n := by
  induction e with
  | leaf g => simp only [evalWith, eval, h g he n]
  | node op x y hx hy =>
    change ValidExpr x ∧ ValidExpr y at he
    simp only [evalWith, eval, hx he.1, hy he.2]

theorem evalWith_eq (read : Signed.Gen → ℕ → ℚ)
    (h : ∀ g n, read g n = Signed.readAt g n) (e : Expr) (n : ℕ) :
    evalWith read e n = eval e n := by
  induction e with
  | leaf => simp only [evalWith, eval, h]
  | node op x y hx hy => simp only [evalWith, eval, hx, hy]

theorem divZero (x y : Expr) (n : ℕ) (h : eval y n = some 0) :
    eval (.node .div x y) n = none := by
  cases hx : eval x n <;> simp [eval, hx, h, applyOp]

theorem propagate (op : Op) (x y : Expr) (n : ℕ)
    (h : eval x n = none ∨ eval y n = none) :
    eval (.node op x y) n = none := by
  rcases h with a|b
  · simp [eval,a]
  · cases hx : eval x n <;> simp [eval,hx,b]

theorem addMerge (x y : Signed.Gen) (n : ℕ) :
    eval (.node .add (.leaf x) (.leaf y)) n =
      eval (.leaf (Signed.combine x y 1)) n := by
  simp [eval, applyOp, Signed.linear]

theorem subMerge (x y : Signed.Gen) (n : ℕ) :
    eval (.node .sub (.leaf x) (.leaf y)) n =
      eval (.leaf (Signed.combine x y (-1))) n := by
  simp [eval, applyOp, Signed.subtract]

inductive Denotes : Expr → ℝ* → Prop
  | leaf (x : Signed.Gen) : Denotes (.leaf x) (liftQ (Signed.readAt x))
  | add {x y a b} : Denotes x a → Denotes y b → Denotes (.node .add x y) (a+b)
  | sub {x y a b} : Denotes x a → Denotes y b → Denotes (.node .sub x y) (a-b)
  | mul {x y a b} : Denotes x a → Denotes y b → Denotes (.node .mul x y) (a*b)
  | div {x y a b} : Denotes x a → Denotes y b → b ≠ 0 → Denotes (.node .div x y) (a/b)

-- Proof pattern from StopBridge.sound, with the common clock on signed leaves.
theorem sound (e : Expr) (f : ℕ → ℚ)
    (ok : ∀ n, eval e n = some (f n)) : Denotes e (liftQ f) := by
  induction e generalizing f with
  | leaf x =>
    have he : f = Signed.readAt x := funext fun n => (Option.some.inj (ok n)).symm
    rw [he]
    exact .leaf x
  | node op x y hx hy =>
    let g := fun n => (eval x n).getD 0
    let h := fun n => (eval y n).getD 0
    have spec (n : ℕ) : eval x n = some (g n) ∧
        eval y n = some (h n) ∧ applyOp op (g n) (h n) = some (f n) := by
      have hh := ok n
      simp only [eval] at hh
      cases ex : eval x n <;> cases ey : eval y n <;>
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

#print axioms checked
#print axioms evalWith_eq
#print axioms divZero
#print axioms propagate
#print axioms addMerge
#print axioms subMerge
#print axioms sound
end DNT.SignedExpr
