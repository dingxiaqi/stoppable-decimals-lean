namespace DNT.StopTail
abbrev Word := List (Fin 10)

def value : Word → Nat
  | [] => 0
  | d :: w => d.val * 10 ^ w.length + value w

theorem value_append (u v : List (Fin 10)) :
    value (u ++ v) = value u * 10 ^ v.length + value v := by
  induction u with
  | nil => simp [value]
  | cons d u ih =>
    change value (d :: (u ++ v)) = _
    simp only [value, List.length_append, Nat.pow_add, ih,
      Nat.add_mul, Nat.mul_assoc, Nat.add_assoc]

inductive State where
  | live (zeros : Nat) (pending : Word)
  | closed (written : Word)

def visible : State → Word
  | .live n _ => List.replicate n 0
  | .closed w => w

def tick : State → State
  | .live n w => .live (n+1) w
  | .closed w => .closed w

def stop : State → State
  | .live n w => .closed (List.replicate n 0 ++ w)
  | .closed w => .closed w

def run (s : State) : Nat → State
  | 0 => s
  | n+1 => tick (run s n)

def start (w : Word) := State.live 0 w
def result (w : Word) (n : Nat) := visible (stop (run (start w) n))

theorem running (w : Word) (n : Nat) : run (start w) n = .live n w := by
  induction n with
  | zero => rfl
  | succ n ih => rw [run, ih]; rfl

theorem hidden (w : Word) (n : Nat) :
    visible (run (start w) n) = List.replicate n 0 := by rw [running]; rfl

theorem once (s : State) : stop (stop s) = stop s := by cases s <;> rfl

theorem frozen (s : State) (n : Nat) : run (stop s) n = stop s := by
  induction n with
  | zero => rfl
  | succ n ih => rw [run, ih]; cases s <;> rfl

theorem flush (w : Word) (n : Nat) :
    result w n = List.replicate n 0 ++ w := by unfold result; rw [running]; rfl

theorem width (w : Word) (n : Nat) : (result w n).length = n + w.length := by
  simp [flush]

theorem digits (w : Word) (n : Nat) : value (result w n) = value w := by
  rw [flush]
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, value, ih]

def render (s : State) : String :=
  "0." ++ String.join ((visible s).map fun d => toString d.val)

#eval [[],[1,2],[0,1,2,0],[0,0]].map fun w =>
  let s := run (start w) 2
  (render s, render (stop s), render (stop (stop s)))

#print axioms value_append
#print axioms running
#print axioms hidden
#print axioms once
#print axioms frozen
#print axioms flush
#print axioms width
#print axioms digits
end DNT.StopTail
