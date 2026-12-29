import Hyper.Signed
import Hyper.StopBridge

namespace DNT.SignedHyper
open Filter Hyperreal Topology Signed StopBridge

noncomputable def star (x : Signed.Gen) := StopBridge.liftQ (Signed.readAt x)

theorem star_add (x y : Gen) :
    star (combine x y 1) = star x + star y := by
  unfold star
  rw [← lift_add]
  congr 1
  funext n
  simp [linear]

theorem star_sub (x y : Gen) :
    star (combine x y (-1)) = star x - star y := by
  unfold star
  rw [← lift_sub]
  congr 1
  funext n
  exact subtract x y n

theorem standard (x : Gen) : IsSt (star x) (x.fixed : ℝ) := by
  have h : Tendsto (fun n : ℕ => (10 : ℝ)^n) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  have e := h.inv_tendsto_atTop.const_mul (x.moving : ℝ)
  have t : Tendsto (fun _ : ℕ => (x.fixed : ℝ)) atTop (𝓝 (x.fixed : ℝ)) :=
    tendsto_const_nhds
  unfold star liftQ
  apply isSt_of_tendsto
  simpa [readAt, Pi.inv_def, div_eq_mul_inv] using t.add e

theorem residual_small (x : Gen) :
    Infinitesimal (star x - ((x.fixed : ℝ) : ℝ*)) :=
  (standard x).infinitesimal_sub

-- The standard part recovers I. Any matching clock with that I recovers S.
-- This recovers the entire numerical trajectory, not the original width.
theorem star_coeff (x y : Gen) :
    star x = star y ↔ x.fixed = y.fixed ∧ x.moving = y.moving := by
  constructor
  · intro h
    have eq : (x.fixed : ℝ) = (y.fixed : ℝ) := by
      rw [← (standard x).st_eq, ← (standard y).st_eq, h]
    have hi : x.fixed = y.fixed := by exact_mod_cast eq
    have he : (fun n => (readAt x n : ℝ)) =ᶠ[hyperfilter ℕ]
        (fun n => (readAt y n : ℝ)) := Germ.coe_eq.mp h
    obtain ⟨n,hn⟩ := he.exists
    change (readAt x n : ℝ) = (readAt y n : ℝ) at hn
    have hh : readAt x n = readAt y n := by exact_mod_cast hn
    simp only [readAt,hi,add_right_inj] at hh
    exact ⟨hi, (div_left_inj' (by positivity : (10 : ℚ)^n ≠ 0)).mp hh⟩
  · rintro ⟨hi,hs⟩
    apply congrArg liftQ
    funext n
    simp [readAt,hi,hs]

theorem star_eq (x y : Gen) :
    star x = star y ↔ ∀ n, readAt x n = readAt y n := by
  constructor
  · intro h n
    obtain ⟨hi,hs⟩ := (star_coeff x y).mp h
    simp [readAt,hi,hs]
  · intro h
    exact congrArg liftQ (funext h)

theorem residual_ne (x : Gen) :
    star x - ((x.fixed : ℝ) : ℝ*) ≠ 0 ↔ x.moving ≠ 0 := by
  let c : Gen := ⟨x.fixed,0,x.width⟩
  have hc : star c = ((x.fixed : ℝ) : ℝ*) := by
    simp [star,liftQ,c,readAt]
    rfl
  rw [sub_ne_zero, ← hc, Ne, star_coeff]
  simp [c]

#print axioms star_add
#print axioms star_sub
#print axioms standard
#print axioms residual_small
#print axioms star_coeff
#print axioms star_eq
#print axioms residual_ne
end DNT.SignedHyper
