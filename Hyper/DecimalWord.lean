import Hyper.Whole
namespace DNT.DecimalWord
open DNT.StopTail

/-- Low w decimal digits, including all padding zeros. -/
def encode (w m : ℕ) : Word :=
  match w with
  | 0 => []
  | k + 1 => ⟨m / 10^k % 10, Nat.mod_lt _ (by decide)⟩ :: encode k (m % 10^k)

theorem len (w m : ℕ) : (encode w m).length = w := by
  induction w generalizing m with
  | zero => rfl
  | succ k ih => simp [encode, ih]

theorem decode (w m : ℕ) (h : m < 10^w) : value (encode w m) = m := by
  induction w generalizing m with
  | zero =>
    simp only [pow_zero] at h
    change 0 = m
    omega
  | succ k ih =>
    have pos : 0 < 10^k := by positivity
    have small : m / 10^k < 10 :=
      (Nat.div_lt_iff_lt_mul pos).mpr (by simpa [Nat.pow_succ, Nat.mul_comm] using h)
    simp only [encode, value, len, ih _ (Nat.mod_lt _ pos), Nat.mod_eq_of_lt small]
    rw [Nat.mul_comm, Nat.div_add_mod]

theorem bound (u : Word) : value u < 10^u.length := by
  induction u with
  | nil => decide
  | cons d t ih =>
    simp only [value, List.length_cons, Nat.pow_succ]
    have := Nat.mul_le_mul_right (10 ^ t.length) (show d.val ≤ 9 by omega)
    omega

theorem unique (u v : Word) (hl : u.length = v.length) (hv : value u = value v) :
    u = v := by
  induction u generalizing v with
  | nil => simpa using hl.symm
  | cons d t ih =>
    cases v with
    | nil => simp at hl
    | cons e s =>
      simp only [List.length_cons, Nat.succ.injEq] at hl
      simp only [value, hl] at hv
      have ht := bound t
      rw [hl] at ht
      have hs := bound s
      have de : d = e := by
        apply Fin.ext
        rcases lt_trichotomy d.val e.val with h | h | h
        · have h' := Nat.mul_le_mul_right (10^s.length) h
          rw [Nat.succ_mul] at h'
          omega
        · exact h
        · have h' := Nat.mul_le_mul_right (10^s.length) h
          rw [Nat.succ_mul] at h'
          omega
      subst e
      rw [ih s hl (Nat.add_left_cancel hv)]

theorem roundtrip (u : Word) : encode u.length (value u) = u :=
  unique _ _ (len _ _) (decode _ _ (bound u))

#print axioms len
#print axioms decode
#print axioms bound
#print axioms unique
#print axioms roundtrip
end DNT.DecimalWord
