import Hyper.Decision
namespace DNT.Review
open Unified Context Decision Signed

def a (k : ℕ) := merge (input [] []) (input [] [1]) ((10:ℤ)^(k+1))
def b := input [1] [0]

theorem hit (k : ℕ) : finish (a k) k = finish b k := by
  rw [Decision.observe]
  norm_num [a,b,merge,combine,input,lift,Carry.source,Whole.initial,StopTail.value,readAt,pow_succ]
  field_simp

theorem reachable (c : Ctx) (k : ℕ) (h : gain c ≠ 0) :
    finish (plug c (a k)) k = finish (plug c b) k ∧ ¬ SameIn c (a k) b := by
  constructor
  · apply (Decision.observe _ _ _).mpr
    have p := plug_diff c (a k) b k
    have v : atTick (a k) k = atTick b k := congrArg Online.parse (hit k)
    rw [v, sub_self, mul_zero, exact_value, exact_value] at p
    exact ⟨sub_eq_zero.mp p, by rw [plug_width,plug_width,Equivalence.width_of_frame _ _ k (hit k)]⟩
  · intro e
    have u := ((masking c _ _).mp e).1.resolve_left h
    rw [agrees,agrees,SignedHyper.star_coeff] at u
    have f := u.1
    norm_num [a,b,merge,combine,input,lift,Carry.source,StopTail.value] at f

theorem impossible (c : Ctx) (k : ℕ) (h : gain c ≠ 0)
    (judge : Online.Frame → Online.Frame → Bool) :
    ¬ ∀ x y : Number, judge (finish (plug c x) k) (finish (plug c y) k) = true ↔ SameIn c x y := by
  intro ok
  obtain ⟨eq,ne⟩ := reachable c k h
  apply ne
  apply (ok (a k) b).mp
  rw [eq]
  exact (ok b b).mpr ((same_iff c b b).mpr rfl)

theorem raw (x y : Number) (k : ℕ)
    (hx : 0 ≤ x.gen.moving ∧ x.gen.moving < 1)
    (hy : 0 ≤ y.gen.moving ∧ y.gen.moving < 1)
    (e : finish x k = finish y k) : x = y := by
  obtain ⟨v,w⟩ := (Decision.observe x y k).mp e
  unfold readAt at v
  have p : (1:ℚ) ≤ 10^k := by simpa using (pow_right_strictMono (by norm_num : (1:ℚ) < 10)).monotone (Nat.zero_le k)
  have bounds (u : ℚ) (h : 0 ≤ u ∧ u < 1) :
      0 ≤ u/10^k ∧ u/10^k < 1 :=
    ⟨div_nonneg h.1 (by positivity), (div_lt_one (by positivity)).mpr (h.2.trans_le p)⟩
  have l := bounds _ hx
  have r := bounds _ hy
  have a : (x.gen.fixed:ℚ) < y.gen.fixed + 1 := by linarith
  have b' : (y.gen.fixed:ℚ) < x.gen.fixed + 1 := by linarith
  have i : x.gen.fixed < y.gen.fixed + 1 := by exact_mod_cast a
  have j : y.gen.fixed < x.gen.fixed + 1 := by exact_mod_cast b'
  have f : x.gen.fixed = y.gen.fixed := by omega
  rw [f] at v
  apply (Equivalence.same x y).mp
  rw [agrees,agrees,SignedHyper.star_coeff]
  exact ⟨⟨f,(div_left_inj' (by positivity : (10:ℚ)^k ≠ 0)).mp (add_left_cancel v)⟩,w⟩

#print axioms raw
#print axioms hit
#print axioms reachable
#print axioms impossible
end DNT.Review

