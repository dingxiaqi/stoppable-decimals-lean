import Hyper.Unified
namespace DNT.System
open Unified

structure Program where
  expr : SignedExpr.Expr
  valid : SignedExpr.ValidExpr expr

def atom (x : Unified.Number) : Program := ⟨.leaf x.gen,x.ok⟩
def binary (op : TailArithmetic.Op) (x y : Program) : Program :=
  ⟨.node op x.expr y.expr, x.valid,y.valid⟩

def run (x : Program) (n : ℕ) : Option ℚ := Unified.settle x.expr n

theorem atom_stop (x : Unified.Number) (n : ℕ) :
    run (atom x) n = some (Unified.atTick x n) := rfl

theorem continuation (op : TailArithmetic.Op) (x y : Program) (n t : ℕ) :
    run (binary op x y) (n+t) = (do
      let a ← run x (n+t)
      let b ← run y (n+t)
      TailArithmetic.applyOp op a b) := rfl

theorem zero_divisor (x y : Program) (n : ℕ) (h : run y n = some 0) :
    run (binary .div x y) n = none := by
  rw [run, Unified.tree _ (binary .div x y).valid]
  rw [run, Unified.tree _ y.valid] at h
  exact SignedExpr.divZero _ _ _ h

theorem all_stops (p : Program) (f : ℕ → ℚ) (h : ∀ n, run p n = some (f n)) :
    SignedExpr.Denotes p.expr (StopBridge.liftQ f) :=
  Unified.tree_hyper _ p.valid f h

theorem third_obstruction (x : Unified.Number) :
    ¬ ∀ n, Unified.atTick x n = 1/3 := by
  intro h
  have a := h 0
  have b := h 1
  simp [Unified.exact_value,Signed.readAt] at a b
  norm_num at a b
  have e : (3:ℚ) * x.gen.fixed = 1 := by linarith
  have u : (3:ℤ) * x.gen.fixed = 1 := by exact_mod_cast e
  omega

def unitTail := atom (Unified.input [] [1])
def triple := atom (Unified.input [] [3])
def third := binary .div unitTail triple

theorem third_exact (n : ℕ) : run third n = some (1/3) := by
  change (do
    let a ← run unitTail n
    let b ← run triple n
    TailArithmetic.applyOp .div a b) = _
  have e : (3:Fin 10).val = 3 := rfl
  have p : (0:ℚ) < 10^n := by positivity
  simp [unitTail,triple,atom_stop,Unified.original,Whole.split_at,Whole.initial,
    StopTail.value,e,TailArithmetic.applyOp,div_ne_zero,p.ne']
  field_simp


theorem third_hyper :
    SignedExpr.Denotes third.expr (StopBridge.liftQ (fun _ => 1/3)) :=
  all_stops third _ third_exact


#print axioms atom_stop
#print axioms continuation
#print axioms zero_divisor
#print axioms all_stops
#print axioms third_obstruction
#print axioms third_exact
#print axioms third_hyper
end DNT.System
