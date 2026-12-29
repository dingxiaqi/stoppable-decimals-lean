import Hyper.Online
import Hyper.SignedHyper
import Hyper.SignedExpr
namespace DNT.Unified
open Hyperreal Signed Online StopTail SignedHyper

structure Number where
  gen : Gen
  ok : Grid.Valid gen

def input (i w : Word) : Number := ⟨_,Grid.source i w⟩
def merge (x y : Number) (s : ℤ) : Number := ⟨_,Grid.combine _ _ s x.ok y.ok⟩
def finish (x : Number) := stopAt x.gen
def read (x : Gen) (n : ℕ) := parse (stopAt x n)
def atTick (x : Number) (n : ℕ) := parse (finish x n)
noncomputable def hyper (x : Number) := StopBridge.liftQ (atTick x)

theorem exact_value (x : Number) (n : ℕ) :
    atTick x n = readAt x.gen n := stop_exact _ x.ok n

theorem original (i w : Word) (n : ℕ) :
    atTick (input i w) n = Whole.atStop i w n := by
  rw [exact_value]
  exact (Signed.compatible (Carry.source i w) n).trans (Live.bridge i w n)

theorem online_sum (x y : Number) (s : ℤ) (n : ℕ) :
    atTick (merge x y s) n = atTick x n + s * atTick y n := by
  simp only [exact_value,merge,linear]

theorem agrees (x : Number) : hyper x = star x.gen :=
  congrArg StopBridge.liftQ (funext (exact_value x))

theorem hyper_add (x y : Number) :
    hyper (merge x y 1) = hyper x + hyper y := by
  simp only [agrees,merge,star_add]

theorem hyper_sub (x y : Number) :
    hyper (merge x y (-1)) = hyper x - hyper y := by
  simp only [agrees,merge,star_sub]

theorem fidelity (x y : Number) :
    hyper x = hyper y ↔ ∀ n, atTick x n = atTick y n := by
  simp only [agrees,star_eq,exact_value]

theorem tiny (x : Number) (h : x.gen.moving ≠ 0) :
    Infinitesimal (hyper x - ((x.gen.fixed : ℝ) : ℝ*)) ∧
    hyper x - ((x.gen.fixed : ℝ) : ℝ*) ≠ 0 := by
  rw [agrees]
  exact ⟨residual_small _,(residual_ne _).mpr h⟩

def settle (e : SignedExpr.Expr) := SignedExpr.evalWith read e

theorem tree (e : SignedExpr.Expr) (he : SignedExpr.ValidExpr e) (n : ℕ) :
    settle e n = SignedExpr.eval e n :=
  SignedExpr.checked read stop_exact e he n

theorem tree_hyper (e : SignedExpr.Expr) (he : SignedExpr.ValidExpr e)
    (f : ℕ → ℚ) (ok : ∀ n, settle e n = some (f n)) :
    SignedExpr.Denotes e (StopBridge.liftQ f) := by
  apply SignedExpr.sound
  intro n
  rw [← tree e he n,ok]

inductive Machine where
  | live (x : Number) (n : ℕ)
  | done (f : Frame)

def advance : Machine → ℕ → Machine
  | .live x n,t => .live x (n+t)
  | .done f,_ => .done f

def halt : Machine → Machine
  | .live x n => .done (finish x n)
  | .done f => .done f

theorem freeze (m : Machine) (t : ℕ) : advance (halt m) t = halt m := by cases m <;> rfl

theorem combine_live (x y : Number) (n t : ℕ) (s : ℤ) :
    ∃ f, halt (advance (.live (merge x y s) n) t) = .done f ∧
    parse f = atTick x (n+t) + s * atTick y (n+t) ∧
    f.digits.length = max x.gen.width y.gen.width + (n+t) :=
  ⟨_,rfl,online_sum x y s _,stop_width _ _⟩

theorem stable_output (x : Number) (n t : ℕ) (f : Frame)
    (h : emitted x.gen n = some f) :
    ∃ w, halt (advance (.live x n) t) = .done (more f w) := by
  obtain ⟨w,hw⟩ := extend x.gen n t f h
  exact ⟨w,congrArg Machine.done hw⟩

theorem product_obstruction (x y z : Number)
    (h : ∀ n, atTick z n = atTick x n * atTick y n) :
    x.gen.moving = 0 ∨ y.gen.moving = 0 := by
  simp only [exact_value,readAt] at h
  have a := h 0
  have b := h 1
  have c := h 2
  apply mul_eq_zero.mp
  norm_num at a b c
  linarith

def showFrame (f : Frame) : String :=
  (if f.minus then "-" else "") ++ toString f.whole ++ "." ++
    String.join (f.digits.map fun b => toString b.val)

def demo (x : Number) := (List.range 5).map fun n =>
  ((emitted x.gen n).map showFrame,showFrame (finish x n))

#eval demo (merge (input [1] []) (input [] [1,2,3]) (-1))
#eval demo (merge (input [] [8]) (input [] [7]) 1)
#eval demo (merge (input [1] []) (input [] [9]) (-12))
#eval demo (merge (input [] [1]) (input [] [1,0]) (-1))
#eval (List.range 4).map (settle (.node .mul (.leaf (input [] [1]).gen) (.leaf (input [] [1]).gen)))
#eval (List.range 4).map (settle (.node .div (.leaf (input [] [1]).gen) (.leaf (input [] [3]).gen)))

#print axioms exact_value
#print axioms original
#print axioms online_sum
#print axioms agrees
#print axioms hyper_add
#print axioms hyper_sub
#print axioms fidelity
#print axioms tiny
#print axioms tree
#print axioms tree_hyper
#print axioms freeze
#print axioms combine_live
#print axioms stable_output
#print axioms product_obstruction
end DNT.Unified
