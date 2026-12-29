import Hyper.System
import Hyper.SignProof

namespace DNT.Context
open Unified

theorem key_eq (x y : Number) :
    x = y ↔ hyper x = hyper y ∧ x.gen.width = y.gen.width := by
  constructor
  · rintro rfl
    exact ⟨rfl,rfl⟩
  · rintro ⟨e,w⟩
    rw [agrees, agrees, SignedHyper.star_coeff] at e
    obtain ⟨⟨i, m, r⟩, hx⟩ := x
    obtain ⟨⟨j, s, t⟩, hy⟩ := y
    change i = j ∧ m = s at e
    change r = t at w
    obtain ⟨rfl,rfl⟩ := e
    subst t
    rfl

/-- Equality of every stopped frame separates the data of a legal generator.
The arithmetic coefficients come from the hyperreal interpretation, and the
width is recovered from the fractional digit count at time zero. -/
theorem separate (x y : Number) : (∀ n, finish x n = finish y n) ↔ x = y := by
  constructor
  · intro h
    apply (key_eq x y).mpr
    refine ⟨(fidelity x y).mpr (fun n => congrArg Online.parse (h n)), ?_⟩
    have w := congrArg (fun f : Online.Frame => f.digits.length) (h 0)
    simpa only [finish, Online.stop_width, Nat.add_zero] using w
  · rintro rfl _
    rfl

/-- A context contains one hole. Every other operand is a closed Number.
Each merge reads the full parameters of both operands on their shared clock. -/
inductive Ctx where
  | hole
  | left (c : Ctx) (z : Number) (s : ℤ)
  | right (z : Number) (c : Ctx) (s : ℤ)

def plug : Ctx → Number → Number
  | .hole, x => x
  | .left c z s, x => merge (plug c x) z s
  | .right z c s, x => merge z (plug c x) s

/-- An observation either reads the current prefix or stops a fresh run. -/
inductive Probe : Type → Type where
  | peek : Probe (Option Online.Frame)
  | stop : Probe Online.Frame

def observe {α : Type} (c : Ctx) (x : Number) (n t : ℕ) : Probe α → α
  | .peek => Online.emitted (plug c x).gen (n+t)
  | .stop => finish (plug c x) (n+t)

def SameIn (c : Ctx) (x y : Number) : Prop :=
  ∀ (n t : ℕ) {α : Type} (q : Probe α), observe c x n t q = observe c y n t q

def Equivalent (x y : Number) : Prop := ∀ c : Ctx, SameIn c x y

theorem same_iff (c : Ctx) (x y : Number) :
    SameIn c x y ↔ plug c x = plug c y := by
  constructor
  · intro h
    exact (separate _ _).mp (fun n => h n 0 .stop)
  · intro e n t α q
    cases q <;> simp only [observe, e]

theorem contextual (x y : Number) :
    Equivalent x y ↔ ∀ n, finish x n = finish y n := by
  rw [separate]
  constructor
  · intro h
    exact (same_iff .hole x y).mp (h .hole)
  · rintro rfl c
    exact (same_iff c x x).mpr rfl

/-- The net multiplier of the hole. -/
def gain : Ctx → ℤ
  | .hole => 1
  | .left c _ _ => gain c
  | .right _ c s => s * gain c

/-- Width is propagated even along a zero-weight edge. -/
def padding : Ctx → ℕ
  | .hole => 0
  | .left c z _ => max (padding c) z.gen.width
  | .right z c _ => max z.gen.width (padding c)

theorem plug_width (c : Ctx) (x : Number) :
    (plug c x).gen.width = max x.gen.width (padding c) := by
  induction c with
  | hole => simp [plug, padding]
  | left c z s ih =>
    change max (plug c x).gen.width z.gen.width = _
    rw [ih,padding,max_assoc]
  | right z c s ih =>
    change max z.gen.width (plug c x).gen.width = _
    rw [ih,padding,max_left_comm]

theorem plug_diff (c : Ctx) (x y : Number) (n : ℕ) :
    atTick (plug c x) n - atTick (plug c y) n =
      gain c * (atTick x n - atTick y n) := by
  induction c with
  | hole => simp [plug,gain]
  | left c z s ih =>
    simp only [plug, online_sum, gain]
    rw [← ih]
    ring
  | right z c s ih =>
    simp only [plug, online_sum, gain, Int.cast_mul, mul_assoc, ← ih]
    ring

theorem plug_hyper (c : Ctx) (x y : Number) :
    hyper (plug c x) = hyper (plug c y) ↔ gain c = 0 ∨ hyper x = hyper y := by
  rw [fidelity, fidelity]
  constructor
  · intro h
    by_cases a : gain c = 0
    · exact .inl a
    · right
      intro n
      have u := plug_diff c x y n
      rw [h n,sub_self] at u
      exact sub_eq_zero.mp ((mul_eq_zero.mp u.symm).resolve_left (by exact_mod_cast a))
  · intro h n
    apply sub_eq_zero.mp
    rw [plug_diff]
    rcases h with h|h
    · simp [h]
    · simp [h n]


/-- Exact masking law for a fixed context. Numeric and width observations
have different criteria for losing information. -/
theorem masking (c : Ctx) (x y : Number) :
    SameIn c x y ↔ (gain c = 0 ∨ hyper x = hyper y) ∧
      max x.gen.width (padding c) = max y.gen.width (padding c) := by
  rw [same_iff, key_eq, plug_hyper, plug_width, plug_width]

/-- A computable test for a fixed context. Only two summaries of the
context are used. No output or hyperreal arithmetic needs to be evaluated. -/
def test (c : Ctx) (x y : Number) : Bool :=
  decide ((gain c = 0 ∨ x.gen.fixed = y.gen.fixed ∧ x.gen.moving = y.gen.moving) ∧
    max x.gen.width (padding c) = max y.gen.width (padding c))

theorem test_iff (c : Ctx) (x y : Number) :
    test c x y = true ↔ SameIn c x y := by
  rw [masking, agrees, agrees, SignedHyper.star_coeff, test, decide_eq_true_eq]

/-- If the context neither erases numeric differences nor pads past the
narrower input, its observations already suffice for all contexts. -/
theorem reflects (c : Ctx) (x y : Number) (g : gain c ≠ 0)
    (w : padding c ≤ min x.gen.width y.gen.width) :
    SameIn c x y ↔ Equivalent x y := by
  obtain ⟨a,b⟩ := le_min_iff.mp w
  rw [masking, contextual, separate, key_eq, max_eq_left a, max_eq_left b, or_iff_right g]

#print axioms key_eq
#print axioms separate
#print axioms same_iff
#print axioms contextual
#print axioms plug_width
#print axioms plug_diff
#print axioms plug_hyper
#print axioms masking
#print axioms test_iff
#print axioms reflects
end DNT.Context
