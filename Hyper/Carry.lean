import Hyper.Live
namespace DNT.Carry
open DNT.StopTail DNT.Whole DNT.Live

structure Gen where
  fixed : ℕ
  moving : ℚ
  width : ℕ

def source (i u : Word) : Gen := ⟨value i, initial [] u, u.length⟩
def merge (x y : Gen) : Gen :=
  ⟨x.fixed + y.fixed, x.moving + y.moving, max x.width y.width⟩
def readAt (x : Gen) (n : ℕ) : ℚ := x.fixed + x.moving / 10^n

theorem original (i u : Word) (n : ℕ) :
    readAt (source i u) n = level i u n := rfl

theorem exact_sum (x y : Gen) (n : ℕ) :
    readAt (merge x y) n = readAt x n + readAt y n := by
  simp [readAt, merge, add_div]
  ring

theorem regroup (x y z : Gen) :
    merge (merge x y) z = merge x (merge y z) := by
  simp [merge, add_assoc, max_assoc]

theorem premature (x : Gen) (c n : ℕ) :
    readAt ⟨x.fixed+c, x.moving-c, x.width⟩ n - readAt x n =
    (c : ℚ) * (1 - 1/10^n) := by
  simp [readAt, sub_div]
  ring

theorem impossible (i j u v : Word) (h : 1 ≤ initial [] u + initial [] v) :
    ¬ ∃ k w, ∀ n, level i u n + level j v n = level k w n := by
  rintro ⟨k,w,e⟩
  rw [((addition i j k u v w).mp e).2] at h
  exact (not_lt_of_ge h) (tail_range w).2

def safe (x : Gen) (d : ℕ) :=
  ∀ k : ℕ, readAt x (k+d) < (x.fixed : ℚ) + 1/10^k

theorem delay (x : Gen) (d : ℕ) : safe x d ↔ x.moving < 10^d := by
  constructor
  · intro h
    have e := h 0
    simp [readAt] at e
    exact (div_lt_one (by positivity : (0:ℚ) < 10^d)).mp e
  · intro h k
    unfold readAt
    apply add_lt_add_left
    rw [Nat.add_comm, pow_add, ← div_div]
    exact (div_lt_div_right (by positivity)).mpr ((div_lt_one (by positivity)).mpr h)

theorem one_digit (i j u v : Word) :
    safe (merge (source i u) (source j v)) 1 := by
  rw [delay]
  simp [merge, source]
  linarith [(tail_range u).2, (tail_range v).2]

theorem zero_delay (i j u v : Word) :
    safe (merge (source i u) (source j v)) 0 ↔ initial [] u + initial [] v < 1 := by
  simp [delay, merge, source]

theorem lower (x : Gen) (h : 0 ≤ x.moving) (n : ℕ) :
    (x.fixed : ℚ) ≤ readAt x n := by
  unfold readAt
  exact le_add_of_nonneg_right (div_nonneg h (by positivity))

#print axioms lower
#print axioms original
#print axioms exact_sum
#print axioms regroup
#print axioms premature
#print axioms impossible
#print axioms delay
#print axioms one_digit
#print axioms zero_delay
end DNT.Carry
