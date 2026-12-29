import Hyper.Unified
namespace DNT.SignProof
open Signed Online WaitTime

theorem never_cross (x : Gen) (k : ℕ) :
    readAt x (waitFor x + k) < 0 ↔ readAt x (waitFor x) < 0 := by
  have p : (0:ℚ) < 10^waitFor x := by positivity
  have lo : -1 < x.moving / 10^waitFor x := by
    rw [lt_div_iff p,neg_one_mul]
    exact (ready x).1
  have hi : x.moving / 10^waitFor x < 1 := (div_lt_one p).mpr (ready x).2
  have one : (1:ℚ) ≤ 10^k := by
    have a : (0:ℤ) < 10^k := by positivity
    have b : (1:ℤ) ≤ 10^k := by omega
    exact_mod_cast b
  unfold readAt
  rw [pow_add, ← div_div]
  have q : (0:ℚ) < 10^k := by positivity
  rcases lt_trichotomy x.fixed 0 with a|a|a
  · have b : (x.fixed:ℚ) ≤ -1 := by exact_mod_cast (show x.fixed ≤ -1 by omega)
    have u : x.moving / 10^waitFor x / 10^k < 1 := (div_lt_one q).mpr (hi.trans_le one)
    constructor <;> intro <;> linarith
  · rw [a,Int.cast_zero,zero_add,zero_add]
    rw [div_lt_iff q,zero_mul]
  · have b : (1:ℚ) ≤ x.fixed := by exact_mod_cast (show 1 ≤ x.fixed by omega)
    have u : -1 < x.moving / 10^waitFor x / 10^k := by
      rw [lt_div_iff q]
      linarith
    constructor <;> intro <;> linarith

theorem sign (x : Gen) (n : ℕ) :
    (stopAt x n).minus = true ↔ readAt x n < 0 := by
  unfold stopAt
  split
  · simp [frame,pack]
  · rename_i h
    simp only [frame,pack,decide_eq_true_eq]
    have e := never_cross x (n-waitFor x)
    rw [Nat.add_sub_of_le (not_lt.mp h)] at e
    exact e.symm

#print axioms never_cross
#print axioms sign
end DNT.SignProof
