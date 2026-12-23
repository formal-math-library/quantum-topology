import Canon.Topology.Knot.Grid.Grading

namespace GridDiagram

section

variable {n : ℕ}

/-- With a chosen placing. This passage of pdf p. 50, not
display (2), places the `X`'s.
See more: Manolescu–Ozsváth–Szabó–Thurston, On combinatorial link Floer homology,
  §1, formula (2) (pdf p. 3).
Catalogue: qt-def-alexander-grading-of-a-grid-state. -/
def xPoint (G : GridDiagram n) (i : Fin n) : ℚ × ℚ :=
  (((i : ℕ) : ℚ) + 1 / 2, ((G.X i : ℕ) : ℚ) + 1 / 2)

/-- The `O` of column `i` as a point of the plane at the centre `(i + 1/2, O i + 1/2)` of its
square: the placing of `Grid.oPoints`, one column at a time (`Grid.oPoints G` is
`Finset.univ.image G.oPoint` by definition). The placing of the `O`'s is described in the
source on pdf p. 2 (not in display (2)); writing it as a function by columns, taking the centre
of the square, numbering from 0 and the standard cut are our choices.
See more: Manolescu–Ozsváth–Szabó–Thurston, On combinatorial link Floer homology,
  §1, formula (2) (pdf p. 3).
Catalogue: qt-def-alexander-grading-of-a-grid-state. -/
def oPoint (G : GridDiagram n) (i : Fin n) : ℚ × ℚ :=
  (((i : ℕ) : ℚ) + 1 / 2, ((G.O i : ℕ) : ℚ) + 1 / 2)

/-- The Alexander grading `A_k(x)` of the generator `x` of the grid complex of `G` at the component
`k` of its link, by formula (2) of the print:
`A_k(x) = J(x − ½(X + O), X_k − O_k) − (n_k − 1)/2`,
with the bilinear extension of `J` written out as
`J(x, X_k) − J(x, O_k) − (J(X, X_k) − J(X, O_k) + J(O, X_k) − J(O, O_k))/2 − (n_k − 1)/2`.
Here `C` is the set of columns of component `k`, so that `n_k` is its number of vertical segments
(Proposition 6.2, pdf p. 50); `X_k` and `O_k` are the `X`'s and the `O`'s of those columns as points
at the centres of their squares (`xPoint`, `oPoint`); `X` is the set of all the `X`'s; `x` is placed
at the crossings `(i, x i)` (`Grid.statePoints`). The tuple `A(x)` is the function `k ↦ A_k(x)`. Not claimed
here: the difference formula
`A(x) − A(y) = ∑_i (X_i(r) − O_i(r)) · g(i)` for `r ∈ Rect(x, y)` (pdf p. 7).
See more: Manolescu–Ozsváth–Szabó–Thurston, On combinatorial link Floer homology,
  §1, formula (2) (pdf p. 3).
Catalogue: qt-def-alexander-grading-of-a-grid-state. -/
def alexanderGrading (G : GridDiagram n) (x : Equiv.Perm (Fin n))
    (k : {k : G.Component // ∃ c : Fin n, G.componentOf c = k}) : ℚ :=
  let C : Finset (Fin n) := Finset.univ.filter (fun c => G.componentOf c = k.1)
  let Xk : Finset (ℚ × ℚ) := C.image G.xPoint
  let Ok : Finset (ℚ × ℚ) := C.image G.oPoint
  let Xs : Finset (ℚ × ℚ) := Finset.univ.image G.xPoint
  (Grid.countJ (Grid.statePoints x) Xk - Grid.countJ (Grid.statePoints x) Ok) -
    ((Grid.countJ Xs Xk - Grid.countJ Xs Ok) +
      (Grid.countJ (Grid.oPoints G) Xk - Grid.countJ (Grid.oPoints G) Ok)) / 2 -
    ((C.card : ℚ) - 1) / 2

end

end GridDiagram
