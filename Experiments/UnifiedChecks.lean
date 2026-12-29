import Hyper.System
open DNT DNT.Signed DNT.Online DNT.Unified DNT.System

def sample (i m : ℤ) (w n : ℕ) : Bool :=
  let x : Gen := ⟨i,(m:ℚ)/10^w,w⟩
  let f := stopAt x n
  let target : ℚ := (i:ℚ) + (m:ℚ)/10^(w+n)
  decide (parse f = target) && (f.minus == decide (target < 0)) &&
    (f.digits.length == w+n) &&
    match emitted x n with
    | none => true
    | some a => (showFrame f).startsWith (showFrame a) &&
        (showFrame (stopAt x (n+4))).startsWith (showFrame a)

def tests : IO Unit := do
  let mut total := 0
  for i in [:7] do
    for m in [:221] do
      for w in [:3] do
        for n in [:6] do
          unless sample (i-3 : ℤ) (m-110 : ℤ) w n do
            throw <| IO.userError s!"failed {i} {m} {w} {n}"
          total := total + 1
  IO.println s!"{total} signed decimal cases passed"
  let b := binary .mul third triple
  let z := binary .div unitTail (binary .sub (atom (input [1] [])) (atom (merge (input [] [5]) (input [] [5]) 1)))
  for n in [:7] do
    unless run b n == run unitTail n do throw <| IO.userError "nested product"
  unless run z 0 == none && run z 1 == some (1/90) do throw <| IO.userError "zero handling"
  IO.println "nested re-use and division across zero passed"

#eval tests
