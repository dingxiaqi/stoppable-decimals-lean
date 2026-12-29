import Hyper.Carry
namespace DNT.Signed

structure Gen where
  fixed : ℤ
  moving : ℚ
  width : ℕ

def lift (x : Carry.Gen) : Gen := ⟨x.fixed,x.moving,x.width⟩
def combine (x y : Gen) (s : ℤ) : Gen :=
  ⟨x.fixed+s*y.fixed,x.moving+s*y.moving,max x.width y.width⟩
def readAt (x : Gen) (n : ℕ) : ℚ := x.fixed + x.moving / 10^n

theorem compatible (x : Carry.Gen) (n : ℕ) :
    readAt (lift x) n = Carry.readAt x n := by simp [readAt,lift,Carry.readAt]

theorem old_merge (x y : Carry.Gen) :
    combine (lift x) (lift y) 1 = lift (Carry.merge x y) := by
  simp [combine,lift,Carry.merge]

theorem linear (x y : Gen) (s : ℤ) (n : ℕ) :
    readAt (combine x y s) n = readAt x n + s * readAt y n := by
  simp [readAt,combine]
  ring

theorem subtract (x y : Gen) (n : ℕ) :
    readAt (combine x y (-1)) n = readAt x n - readAt y n := by
  rw [linear]
  simp [sub_eq_add_neg]

theorem undo (x y : Gen) (n : ℕ) :
    readAt (combine (combine x y (-1)) y 1) n = readAt x n := by
  rw [linear, subtract]
  simp

theorem scaled (x : Gen) (k d : ℕ) :
    readAt x (k+d) * 10^k = (x.fixed : ℚ)*10^k + x.moving/10^d := by
  unfold readAt
  rw [Nat.add_comm, pow_add, ← div_div, add_mul, div_mul_cancel₀ _ (by positivity)]

def prefixAt (x : Gen) (k d : ℕ) : ℤ := ⌊readAt x (k+d) * 10^k⌋

theorem unified (x : Gen) (k d : ℕ) :
    prefixAt x k d = x.fixed * 10^k + ⌊x.moving/10^d⌋ := by
  unfold prefixAt
  have b : (x.fixed : ℚ)*10^k = ((x.fixed * 10^k : ℤ) : ℚ) := by simp
  rw [scaled, b, add_comm, Int.floor_add_int, add_comm]

theorem borrow (x : Gen) (d : ℕ) :
    (∀ k, prefixAt x k d = x.fixed * 10^k - 1) ↔
    -(10:ℚ)^d ≤ x.moving ∧ x.moving < 0 := by
  have h : (0:ℚ) < 10^d := by positivity
  have e : ⌊x.moving / 10^d⌋ = -1 ↔ -(10:ℚ)^d ≤ x.moving ∧ x.moving < 0 := by
    rw [Int.floor_eq_iff, le_div_iff₀ h, div_lt_iff h]
    norm_num
  constructor
  · intro a
    apply e.mp
    have b := a 0
    rw [unified] at b
    omega
  · intro a k
    rw [unified,e.mpr a,sub_eq_add_neg]

theorem carry (x : Gen) (d : ℕ) :
    (∀ k, prefixAt x k d = x.fixed * 10^k) ↔
    0 ≤ x.moving ∧ x.moving < (10:ℚ)^d := by
  have h : (0:ℚ) < 10^d := by positivity
  have e : ⌊x.moving / 10^d⌋ = 0 ↔ 0 ≤ x.moving ∧ x.moving < (10:ℚ)^d := by
    rw [Int.floor_eq_iff, le_div_iff₀ h, div_lt_iff h]
    norm_num
  simp [unified,e]

theorem nines (x : Gen) (d k : ℕ) (h : -(10:ℚ)^d ≤ x.moving ∧ x.moving < 0) :
    prefixAt x (k+1) d = 10 * prefixAt x k d + 9 := by
  rw [(borrow x d).mpr h, (borrow x d).mpr h k, pow_succ]
  ring

theorem zeros (x : Gen) (d k : ℕ) (h : 0 ≤ x.moving ∧ x.moving < (10:ℚ)^d) :
    prefixAt x (k+1) d = 10 * prefixAt x k d := by
  rw [(carry x d).mpr h, (carry x d).mpr h k, pow_succ]
  ring

theorem negate_read (x : Gen) (n : ℕ) :
    readAt ⟨-x.fixed,-x.moving,x.width⟩ n = -readAt x n := by
  simp [readAt,neg_div]
  ring

theorem stable_sign (x : Gen) (d k : ℕ) (i : 1 ≤ x.fixed)
    (h : -(10:ℚ)^d ≤ x.moving ∧ x.moving < 0) : 0 ≤ readAt x (k+d) := by
  have b := (borrow x d).mpr h k
  have a : (0:ℤ) ≤ prefixAt x k d := by
    rw [b]
    have e : (1:ℤ) ≤ 10^k := by
      have t : (0:ℤ) < 10^k := by positivity
      omega
    nlinarith
  unfold prefixAt at a
  have t := Int.floor_le (readAt x (k+d) * 10^k)
  have u : (0:ℚ) ≤ readAt x (k+d) * 10^k := le_trans (by exact_mod_cast a) t
  exact nonneg_of_mul_nonneg_left u (by positivity)

theorem future (x : Gen) (k d t : ℕ) :
    prefixAt x k (d+t) = prefixAt x k d
    ↔ ⌊x.moving/10^(d+t)⌋ = ⌊x.moving/10^d⌋ := by
  simp [unified]

theorem unchanged (x : Gen) (k d t : ℕ)
    (h : -(10:ℚ)^d ≤ x.moving ∧ x.moving < (10:ℚ)^d) :
    prefixAt x k (d+t) = prefixAt x k d := by
  have p : (10:ℚ)^d ≤ 10^(d+t) := by
    rw [pow_add]
    have a : (1:ℚ) ≤ 10^t := by
      have b : (0:ℤ) < 10^t := by positivity
      have c : (1:ℤ) ≤ 10^t := by omega
      exact_mod_cast c
    exact le_mul_of_one_le_right (by positivity) a
  rcases lt_or_ge x.moving 0 with a | a
  · rw [(borrow x (d+t)).mpr ⟨by linarith [h.1],a⟩, (borrow x d).mpr ⟨h.1,a⟩]
  · rw [(carry x (d+t)).mpr ⟨a,lt_of_lt_of_le h.2 p⟩, (carry x d).mpr ⟨a,h.2⟩]

#print axioms compatible
#print axioms old_merge
#print axioms linear
#print axioms subtract
#print axioms undo
#print axioms scaled
#print axioms unified
#print axioms borrow
#print axioms carry
#print axioms nines
#print axioms zeros
#print axioms negate_read
#print axioms stable_sign
#print axioms future
#print axioms unchanged
end DNT.Signed
