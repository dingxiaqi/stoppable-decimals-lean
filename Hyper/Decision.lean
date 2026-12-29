import Hyper.Equivalence
import Hyper.Context
namespace DNT.Decision
open Unified Equivalence Online Signed

theorem frac_bounds (u : StopTail.Word) : 0 ≤ Layout.frac u ∧ Layout.frac u < 1 := by
  simpa [Whole.initial,StopTail.value,Layout.frac] using Whole.tail_range u

theorem canonical (f g : Frame) (hs : f.minus = g.minus)
    (hw : f.digits.length = g.digits.length) (hv : parse f = parse g) : f = g := by
  obtain ⟨a,i,u⟩ := f
  obtain ⟨b,j,v⟩ := g
  change a = b at hs
  subst b
  change u.length = v.length at hw
  have e : (i:ℚ) + Layout.frac u = j + Layout.frac v := by
    cases a
    · exact hv
    · exact neg_injective hv
  obtain ⟨u0,u1⟩ := frac_bounds u
  obtain ⟨v0,v1⟩ := frac_bounds v
  have h : i = j := by
    have r : (i:ℚ) < j+1 := by linarith
    have s : (j:ℚ) < i+1 := by linarith
    have r' : i < j+1 := by exact_mod_cast r
    have s' : j < i+1 := by exact_mod_cast s
    omega
  subst j
  have t := add_left_cancel e
  unfold Layout.frac at t
  rw [hw] at t
  have hv' := (div_left_inj' (by positivity : (10:ℚ)^v.length ≠ 0)).mp t
  rw [DecimalWord.unique u v hw (by exact_mod_cast hv')]

theorem observe (x y : Number) (n : ℕ) :
    finish x n = finish y n ↔ readAt x.gen n = readAt y.gen n ∧ x.gen.width = y.gen.width := by
  constructor
  · intro h
    have e : atTick x n = atTick y n := congrArg parse h
    rw [exact_value,exact_value] at e
    exact ⟨e,width_of_frame x y n h⟩
  · rintro ⟨e,w⟩
    apply canonical
    · apply Bool.eq_iff_iff.mpr
      simp only [finish,SignProof.sign,e]
    · simp [finish,stop_width,w]
    · exact (exact_value x n).trans (e.trans (exact_value y n).symm)

theorem any_two (x y : Number) (i j : ℕ) (ne : i ≠ j) :
    (finish x i = finish y i ∧ finish x j = finish y j) ↔ x = y := by
  constructor
  · have eq (n : ℕ) (hn : finish x n = finish y n) :
        ((x.gen.fixed:ℚ) - y.gen.fixed)*10^n = y.gen.moving - x.gen.moving := by
      have t := (observe x y n).mp hn |>.1
      have a := congrArg (fun q : ℚ => q * 10^n) t
      simp only [readAt,add_mul,div_mul_cancel₀ _ (by positivity : (10:ℚ)^n ≠ 0)] at a
      linarith
    rintro ⟨hi,hj⟩
    have a := eq i hi
    have b := eq j hj
    have p : (10:ℚ)^i ≠ 10^j :=
      (pow_right_strictMono (by norm_num : (1:ℚ)<10)).injective.ne ne
    have h : ((x.gen.fixed:ℚ) - y.gen.fixed)*(10^i-10^j) = 0 := by
      rw [mul_sub,a,b,sub_self]
    have f := (mul_eq_zero.mp h).resolve_right (sub_ne_zero.mpr p)
    rw [f,zero_mul] at a
    apply (same x y).mp
    rw [agrees,agrees,SignedHyper.star_coeff]
    exact ⟨⟨by exact_mod_cast sub_eq_zero.mp f, by linarith⟩,width_of_frame x y i hi⟩
  · rintro rfl
    exact ⟨rfl,rfl⟩

def spike (k : ℕ) : Number :=
  ⟨⟨0,10^k,0⟩, ⟨(10:ℤ)^k, by simp⟩⟩

def constantOne : Number := ⟨⟨1,0,0⟩,⟨0,by simp⟩⟩

theorem one_fails (k : ℕ) :
    finish (spike k) k = finish constantOne k ∧
    ∀ j, j ≠ k → finish (spike k) j ≠ finish constantOne j := by
  have h : finish (spike k) k = finish constantOne k := by
    rw [observe]
    simp [spike, constantOne,readAt,div_self (by positivity : (10:ℚ)^k ≠ 0)]
  refine ⟨h,fun j ne hj => ?_⟩
  have e := (any_two _ _ j k ne).mp ⟨hj,h⟩
  have a := congrArg (fun z : Number => z.gen.fixed) e
  simp [spike,constantOne] at a



/-- Two external observations after substitution decide all future probes. -/
theorem two_probes (c : Context.Ctx) (x y : Number) (i j : ℕ) (ne : i ≠ j) :
    (finish (Context.plug c x) i = finish (Context.plug c y) i ∧
     finish (Context.plug c x) j = finish (Context.plug c y) j) ↔
    Context.SameIn c x y :=
  (any_two _ _ i j ne).trans (Context.same_iff c x y).symm

theorem global_check (x y : Number) :
    check x y = true ↔ Context.Equivalent x y :=
  (check_iff x y).trans (Context.contextual x y).symm

/-- An observation-only implementation and a parameter-based one agree. -/
theorem tests_agree (c : Context.Ctx) (x y : Number) :
    check (Context.plug c x) (Context.plug c y) = Context.test c x y := by
  apply Bool.eq_iff_iff.mpr
  rw [check_iff, states, Context.test_iff, Context.same_iff]

def maskDemo : List Bool :=
  let a := input [] [1]
  let b := input [] [1,0]
  let z := input [] []
  let p := input [] [0,0]
  [Context.test .hole a b, Context.test (.left .hole p 1) a b,
    Context.test (.right z .hole 0) a b, Context.test (.right p .hole 0) a b]

theorem mask_example : maskDemo = [false,true,false,true] := by
  norm_num [maskDemo, Context.test, Context.gain, Context.padding, input, Signed.lift, Carry.source, Whole.initial, StopTail.value]



open Context

/-- Zero gain reduces a comparison to one width observation. -/
theorem zero_one (c : Ctx) (x y : Number) (k : ℕ) (h : gain c = 0) :
    finish (plug c x) k = finish (plug c y) k ↔ SameIn c x y := by
  constructor
  · intro e
    have w := width_of_frame _ _ _ e
    rw [plug_width,plug_width] at w
    exact (masking c x y).mpr ⟨.inl h,w⟩
  · intro e
    rw [(same_iff c x y).mp e]

/-- At nonzero gain no fixed single common stop is universally conclusive. -/
theorem nonzero_one (c : Ctx) (k : ℕ) (h : gain c ≠ 0) :
    finish (plug c (spike k)) k = finish (plug c constantOne) k ∧
    ¬ SameIn c (spike k) constantOne := by
  have a := (one_fails k).1
  have v : atTick (spike k) k = atTick constantOne k := congrArg Online.parse a
  constructor
  · apply (observe _ _ _).mpr
    have p := plug_diff c (spike k) constantOne k
    rw [v,sub_self,mul_zero,exact_value,exact_value] at p
    exact ⟨sub_eq_zero.mp p,by rw [plug_width,plug_width,width_of_frame _ _ k a]⟩
  · intro e
    have u := ((masking c _ _).mp e).1.resolve_left h
    rw [agrees,agrees,SignedHyper.star_coeff] at u
    have f := u.1
    simp [spike,constantOne] at f

def zeroWidth (w : ℕ) : Number := ⟨⟨0,0,w⟩,⟨0,by simp⟩⟩

theorem no_blind_test (c : Ctx) :
    ¬ SameIn c (zeroWidth 0) (zeroWidth (padding c + 1)) := by
  intro e
  have w := ((masking c _ _).mp e).2
  simp only [zeroWidth] at w
  omega

theorem faithful (c : Ctx) :
    (∀ x y, SameIn c x y → Equivalent x y) ↔ gain c ≠ 0 ∧ padding c = 0 := by
  constructor
  · intro h
    constructor
    · intro g
      have e : SameIn c constantOne (zeroWidth 0) :=
        (masking _ _ _).mpr ⟨.inl g,rfl⟩
      have a := (separate _ _).mp ((contextual _ _).mp (h _ _ e))
      have b := congrArg (fun x : Number => x.gen.fixed) a
      simp [constantOne,zeroWidth] at b
    · by_contra hp
      have e : SameIn c (zeroWidth 0) (zeroWidth 1) := by
        apply (masking _ _ _).mpr
        refine ⟨.inr ?_,?_⟩
        · rw [agrees,agrees,SignedHyper.star_coeff]
          exact ⟨rfl,rfl⟩
        · simp only [zeroWidth]
          omega
      have b := width_of_frame _ _ _ ((contextual _ _).mp (h _ _ e) 0)
      simp [zeroWidth] at b
  · rintro ⟨g,p⟩ x y
    exact (reflects c x y g (by rw [p]; exact Nat.zero_le _)).mp


#print axioms frac_bounds
#print axioms canonical
#print axioms observe
#print axioms any_two
#print axioms one_fails
#print axioms two_probes
#print axioms global_check
#print axioms tests_agree
#print axioms mask_example
#print axioms zero_one
#print axioms nonzero_one
#print axioms no_blind_test
#print axioms faithful
end DNT.Decision
