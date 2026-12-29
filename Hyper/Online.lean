import Hyper.Layout
import Hyper.Grid
import Hyper.WaitTime
namespace DNT.Online
open Signed Layout StopTail WaitTime

structure Frame where
  minus : Bool
  whole : ℕ
  digits : Word

def parse (f : Frame) : ℚ :=
  let a := (f.whole : ℚ) + frac f.digits
  if f.minus then -a else a

def orient (x : Gen) (d : ℕ) : Gen :=
  if readAt x d < 0 then ⟨-x.fixed,-x.moving,x.width⟩ else x

theorem orient_width (x : Gen) (d : ℕ) : (orient x d).width = x.width := by
  unfold orient
  split <;> rfl

theorem oriented (x : Gen) (d : ℕ) :
    readAt (orient x d) d = |readAt x d| := by
  unfold orient
  split
  · rename_i h
    rw [negate_read,abs_of_neg h]
  · rename_i h
    rw [abs_of_nonneg (not_lt.mp h)]

theorem valid (x : Gen) (h : Grid.Valid x) (d : ℕ) :
    Grid.Valid (orient x d) := by
  unfold orient
  split
  · exact Grid.negate x h
  · exact h

theorem prepared (x : Gen) (d : ℕ) (h : Ready x d) : Ready (orient x d) d := by
  unfold orient
  split
  · unfold Ready at *
    simp only
    constructor <;> linarith [h.1,h.2]
  · exact h

def pack (x : Gen) (d : ℕ) (u : Word) : Frame :=
  ⟨decide (readAt x d < 0), ⌊readAt (orient x d) d⌋.toNat, u⟩

theorem unpack (x : Gen) (d n : ℕ) (u : Word)
    (h : (⌊readAt (orient x d) d⌋ : ℚ) + frac u = readAt (orient x d) n) :
    parse (pack x d u) = readAt x n := by
  have b : 0 ≤ ⌊readAt (orient x d) d⌋ := by
    rw [oriented]
    exact Int.floor_nonneg.mpr (abs_nonneg _)
  have c : ((⌊readAt (orient x d) d⌋.toNat : ℕ) : ℚ) = (⌊readAt (orient x d) d⌋ : ℚ) := by
    exact_mod_cast Int.toNat_of_nonneg b
  simp only [parse,pack,c,h,decide_eq_true_eq]
  unfold orient
  split <;> simp [*,negate_read]

def frame (x : Gen) (d k : ℕ) : Frame :=
  pack x d (block (orient x d) d k)

theorem frame_exact (x : Gen) (hx : Grid.Valid x) (d k : ℕ)
    (h : k = 0 ∨ Ready x d) : parse (frame x d k) = readAt x (d+k) := by
  apply unpack
  have g := Grid.grid _ (valid x hx d) d
  rcases h with rfl | a
  · simpa [block] using exact_tail _ _ g
  · exact block_exact _ _ _ (prepared x d a) g

def stopAt (x : Gen) (n : ℕ) : Frame :=
  if n < waitFor x then frame x n 0 else frame x (waitFor x) (n-waitFor x)

theorem stop_exact (x : Gen) (hx : Grid.Valid x) (n : ℕ) :
    parse (stopAt x n) = readAt x n := by
  unfold stopAt
  split
  · exact frame_exact x hx n 0 (.inl rfl)
  · rename_i h
    rw [frame_exact x hx _ _ (.inr (ready x)), Nat.add_sub_of_le (not_lt.mp h)]

theorem stop_width (x : Gen) (n : ℕ) : (stopAt x n).digits.length = x.width+n := by
  unfold stopAt
  split <;> simp only [frame,pack,block_width,orient_width] <;> omega

def emitted (x : Gen) (n : ℕ) : Option Frame :=
  if n < waitFor x then none else
    some (pack x (waitFor x)
      (List.replicate (n-waitFor x) (bit (orient x (waitFor x)))))

def more (f : Frame) (w : Word) : Frame := {f with digits := f.digits ++ w}

def suffix (x : Gen) : Word :=
  let d := waitFor x
  tail (readAt (orient x d) d) (x.width+d)

theorem flush (x : Gen) (n : ℕ) (f : Frame) (h : emitted x n = some f) :
    stopAt x n = more f (suffix x) := by
  unfold emitted at h
  split at h
  · contradiction
  · rename_i hn
    cases h
    simp [stopAt,hn,frame,more,pack,block,suffix,orient_width]

theorem tick (x : Gen) (n : ℕ) (f : Frame) (h : emitted x n = some f) :
    emitted x (n+1) = some (more f [bit (orient x (waitFor x))]) := by
  unfold emitted at *
  split at h
  · contradiction
  · rename_i hn
    cases h
    rw [if_neg (by omega), show n+1-waitFor x = n-waitFor x+1 by omega]
    simp [more,pack,List.replicate_add]

theorem extend (x : Gen) (n t : ℕ) (f : Frame) (h : emitted x n = some f) :
    ∃ w, stopAt x (n+t) = more f w := by
  induction t generalizing n f with
  | zero => exact ⟨_,flush x n f h⟩
  | succ t ih =>
    obtain ⟨w,hw⟩ := ih (n+1) _ (tick x n f h)
    rw [show n+t.succ = n+1+t by omega,hw]
    exact ⟨bit (orient x (waitFor x)) :: w, by simp [more]⟩


#print axioms orient_width
#print axioms oriented
#print axioms valid
#print axioms prepared
#print axioms unpack
#print axioms frame_exact
#print axioms stop_exact
#print axioms stop_width
#print axioms flush
#print axioms tick
#print axioms extend
end DNT.Online
