import Hyper.System
import Hyper.SignProof

namespace DNT.Equivalence
open Unified

-- The numerical class and the stored width coincide exactly when
-- the underlying records coincide, including their proof-irrelevant fields.
theorem same (x y : Number) :
    (hyper x = hyper y ∧ x.gen.width = y.gen.width) ↔ x = y := by
  rw [agrees, agrees, SignedHyper.star_coeff]
  rcases x with ⟨⟨i,s,w⟩,hx⟩
  rcases y with ⟨⟨j,t,v⟩,hy⟩
  simp [and_assoc]

theorem width_of_frame (x y : Number) (n : ℕ) (h : finish x n = finish y n) :
    x.gen.width = y.gen.width := by
  have e := congrArg (fun f : Online.Frame => f.digits.length) h
  simp only [finish,Online.stop_width] at e
  exact Nat.add_right_cancel e

theorem all_iff (x y : Number) :
    (∀ n, finish x n = finish y n) ↔ (hyper x = hyper y ∧ x.gen.width = y.gen.width) := by
  constructor
  · intro h
    exact ⟨(fidelity x y).mpr (fun n => congrArg Online.parse (h n)),
      width_of_frame x y 0 (h 0)⟩
  · intro h
    rw [(same x y).mp h]
    exact fun _ => rfl

theorem states (x y : Number) : (∀ n, finish x n = finish y n) ↔ x = y :=
  (all_iff x y).trans (same x y)

theorem two_iff (x y : Number) :
    (finish x 0 = finish y 0 ∧ finish x 1 = finish y 1) ↔ ∀ n, finish x n = finish y n := by
  constructor
  · rintro ⟨a,b⟩
    have h0 : atTick x 0 = atTick y 0 := congrArg Online.parse a
    have h1 : atTick x 1 = atTick y 1 := congrArg Online.parse b
    simp [exact_value,Signed.readAt] at h0 h1
    apply (all_iff x y).mpr
    refine ⟨?_,width_of_frame x y 0 a⟩
    rw [agrees, agrees, SignedHyper.star_coeff]
    have hi : (x.gen.fixed : ℚ) = y.gen.fixed := by linarith
    exact ⟨by exact_mod_cast hi, by linarith⟩
  · intro h
    exact ⟨h 0,h 1⟩

def equalFrame (a b : Online.Frame) : Bool :=
  decide (a.minus = b.minus ∧ a.whole = b.whole ∧ a.digits = b.digits)

theorem equalFrame_iff (a b : Online.Frame) : equalFrame a b = true ↔ a = b := by
  cases a
  cases b
  simp [equalFrame]

-- Only the two independent stop observations are queried.
def check (x y : Number) : Bool :=
  equalFrame (finish x 0) (finish y 0) && equalFrame (finish x 1) (finish y 1)

theorem check_iff (x y : Number) :
    check x y = true ↔ ∀ n, finish x n = finish y n := by
  simp only [check,Bool.and_eq_true,equalFrame_iff,two_iff]

theorem width_needed :
    hyper (input [] [1]) = hyper (input [] [1,0]) ∧
    ∀ n, finish (input [] [1]) n ≠ finish (input [] [1,0]) n := by
  constructor
  · rw [agrees,agrees,SignedHyper.star_coeff]
    norm_num [input,Signed.lift,Carry.source,Whole.initial,StopTail.value]
  · intro n h
    have e := width_of_frame _ _ n h
    exact absurd e (by decide)

#print axioms same
#print axioms width_of_frame
#print axioms all_iff
#print axioms states
#print axioms two_iff
#print axioms equalFrame_iff
#print axioms check_iff
#print axioms width_needed
end DNT.Equivalence
