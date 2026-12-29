import Hyper.DecimalWord
import Hyper.Signed
namespace DNT.Layout
open StopTail DecimalWord Signed

def frac (u : Word) : ℚ := (value u : ℚ) / 10^u.length

def tail (r : ℚ) (w : ℕ) := encode w ⌊(r - ⌊r⌋) * 10^w⌋.toNat

theorem exact_tail (r : ℚ) (w : ℕ) (h : ∃ m : ℤ, r * 10^w = (m : ℚ)) :
    (⌊r⌋ : ℚ) + frac (tail r w) = r := by
  obtain ⟨m,hm⟩ := h
  let z : ℤ := m - ⌊r⌋ * 10^w
  have hz : (r - ⌊r⌋) * 10^w = (z : ℚ) := by
    rw [sub_mul, hm]
    simp [z]
  have p : (0:ℚ) < 10^w := by positivity
  have a : 0 ≤ z := by
    have u : (0:ℚ) ≤ z := hz ▸ mul_nonneg (sub_nonneg.mpr (Int.floor_le r)) p.le
    exact_mod_cast u
  have b : z.toNat < 10^w := by
    have u : (z:ℚ) < 10^w := by
      rw [← hz]
      exact mul_lt_of_lt_one_left p (by linarith [Int.lt_floor_add_one r])
    have v : z < (10:ℤ)^w := by exact_mod_cast u
    exact_mod_cast (show (z.toNat : ℤ) < (10:ℤ)^w by rw [Int.toNat_of_nonneg a]; exact v)
  unfold tail frac
  rw [hz, Int.floor_intCast, len, decode _ _ b]
  have c : (z.toNat : ℚ) = z := by exact_mod_cast (Int.toNat_of_nonneg a)
  rw [c, ← hz, mul_div_cancel_right₀ _ p.ne']
  ring

theorem cons (b : Fin 10) (u : Word) :
    frac (b :: u) = ((b.val : ℚ) + frac u) / 10 := by
  simp only [frac,value,List.length_cons,pow_succ,Nat.cast_add,Nat.cast_mul,
    Nat.cast_pow,Nat.cast_ofNat]
  rw [← div_div, add_div, mul_div_cancel_right₀ _ (by positivity)]

def bit (x : Gen) : Fin 10 := if x.moving < 0 then 9 else 0

def Ready (x : Gen) (d : ℕ) := -(10:ℚ)^d < x.moving ∧ x.moving < (10:ℚ)^d

theorem head_digit (x : Gen) (d : ℕ) (h : Ready x d) :
    9 * (⌊readAt x d⌋ : ℚ) + (bit x).val = 9 * (x.fixed : ℚ) := by
  rcases lt_or_ge x.moving 0 with a|a
  · have t := (borrow x d).mpr ⟨h.1.le,a⟩ 0
    simp [prefixAt] at t
    have u : (⌊readAt x d⌋ : ℚ) = x.fixed - 1 := by exact_mod_cast t
    rw [u,bit,if_pos a]
    have e : (9 : Fin 10).val = 9 := rfl
    rw [e]
    push_cast
    ring
  · have t := (carry x d).mpr ⟨a,h.2⟩ 0
    simp [prefixAt] at t
    simp [t,bit,not_lt.mpr a]

def block (x : Gen) (d k : ℕ) :=
  List.replicate k (bit x) ++ tail (readAt x d) (x.width+d)

theorem block_exact (x : Gen) (d k : ℕ) (h : Ready x d)
    (hgrid : ∃ m : ℤ, readAt x d * 10^(x.width+d) = (m : ℚ)) :
    (⌊readAt x d⌋ : ℚ) + frac (block x d k) = readAt x (d+k) := by
  induction k with
  | zero => simpa [block] using exact_tail (readAt x d) (x.width+d) hgrid
  | succ k ih =>
    have t : block x d (k+1) = bit x :: block x d k := by simp [block,List.replicate_succ]
    rw [t, cons, ← Nat.add_assoc]
    have step : readAt x (d+k+1) = (9 * x.fixed + readAt x (d+k))/10 := by
      unfold readAt
      rw [pow_succ, ← div_div]
      ring
    rw [step]
    linarith [head_digit x d h]

theorem block_width (x : Gen) (d k : ℕ) :
    (block x d k).length = x.width+(d+k) := by
  simp [block,tail,len]
  omega


#print axioms exact_tail
#print axioms cons
#print axioms head_digit
#print axioms block_exact
#print axioms block_width
end DNT.Layout
