import Hyper.Signed

namespace DNT.Grid
open DNT.StopTail

def Valid (x : Signed.Gen) : Prop :=
  ∃ m : ℤ, x.moving * 10^x.width = (m : ℚ)

theorem source (i u : Word) : Valid (Signed.lift (Carry.source i u)) := by
  refine ⟨value u, ?_⟩
  simp [Signed.lift, Carry.source, Whole.initial, value,
    div_mul_cancel₀ _ (show (10:ℚ)^u.length ≠ 0 by positivity)]

theorem widen (x : Signed.Gen) (h : Valid x) (w : ℕ) (hw : x.width ≤ w) :
    ∃ m : ℤ, x.moving * 10^w = (m : ℚ) := by
  obtain ⟨m,hm⟩ := h
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hw
  refine ⟨m*10^k, ?_⟩
  rw [pow_add, ← mul_assoc, hm]
  simp

theorem combine (x y : Signed.Gen) (s : ℤ) (hx : Valid x) (hy : Valid y) :
    Valid (Signed.combine x y s) := by
  obtain ⟨m,hm⟩ := widen x hx _ (le_max_left x.width y.width)
  obtain ⟨n,hn⟩ := widen y hy _ (le_max_right x.width y.width)
  refine ⟨m + s*n, ?_⟩
  simp only [Signed.combine, add_mul, hm, mul_assoc, hn, Int.cast_add, Int.cast_mul]

theorem negate (x : Signed.Gen) (h : Valid x) :
    Valid ⟨-x.fixed,-x.moving,x.width⟩ := by
  obtain ⟨m,hm⟩ := h
  refine ⟨-m, ?_⟩
  simp [neg_mul,hm]

theorem grid (x : Signed.Gen) (h : Valid x) (n : ℕ) :
    ∃ m : ℤ, Signed.readAt x n * 10^(x.width+n) = (m : ℚ) := by
  obtain ⟨m,hm⟩ := h
  refine ⟨x.fixed * 10^(x.width+n) + m, ?_⟩
  unfold Signed.readAt
  rw [add_mul, pow_add, mul_comm ((10:ℚ)^x.width), ← mul_assoc (x.moving / 10^n),
    div_mul_cancel₀ _ (by positivity), hm]
  simp [pow_add, mul_comm]

theorem delay (x : Signed.Gen) :
    ∃ d : ℕ, -(10:ℚ)^d < x.moving ∧ x.moving < (10:ℚ)^d := by
  obtain ⟨d,hd⟩ := pow_unbounded_of_one_lt |x.moving| (by norm_num : (1:ℚ) < 10)
  exact ⟨d,abs_lt.mp hd⟩

#print axioms source
#print axioms widen
#print axioms combine
#print axioms negate
#print axioms grid
#print axioms delay
end DNT.Grid
