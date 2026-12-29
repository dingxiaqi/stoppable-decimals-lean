import Hyper.Signed

namespace DNT.WaitTime

-- Strict bounds are symmetric. They avoid producing a transient zero at
-- the boundary when the eventual sign is negative.
theorem exists_delay (x : Signed.Gen) : ∃ n : ℕ, |x.moving| < (10:ℚ)^n :=
  pow_unbounded_of_one_lt _ (by norm_num)

def waitFor (x : Signed.Gen) : ℕ := Nat.find (exists_delay x)

theorem ready (x : Signed.Gen) :
    -(10:ℚ)^(waitFor x) < x.moving ∧ x.moving < (10:ℚ)^(waitFor x) :=
  abs_lt.mp (Nat.find_spec (exists_delay x))

theorem minimal (x : Signed.Gen) (d : ℕ)
    (h : -(10:ℚ)^d < x.moving ∧ x.moving < (10:ℚ)^d) : waitFor x ≤ d :=
  Nat.find_min' (exists_delay x) (abs_lt.mpr h)

theorem stable (x : Signed.Gen) (k t : ℕ) :
    Signed.prefixAt x k (waitFor x + t) = Signed.prefixAt x k (waitFor x) :=
  Signed.unchanged x k (waitFor x) t ⟨(ready x).1.le, (ready x).2⟩

#print axioms exists_delay
#print axioms ready
#print axioms minimal
#print axioms stable

#eval ([-108/10, -1, 0, 9/10, 1, 10, 123456789] : List ℚ).map
  (fun m => waitFor ⟨0,m,0⟩)

end DNT.WaitTime
