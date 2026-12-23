import Canon.Topology.Knot.Grid.Grading

namespace Grid

/-- The Maslov grading as declared (the integer form `I(x, x) − I(x, O) − I(O, x) + I(O, O) + 1`),
cast to `ℚ`, is the printed formula `J(x, x) − 2 J(x, O) + J(O, O) + 1`, for every grid diagram
`G` and every generator `x`, with `x` read as its points `statePoints x` and `O` as `oPoints G`.
The source gives the Maslov grading by the `J` formula.
See more: Manolescu–Ozsváth–Szabó–Thurston, On combinatorial link Floer homology,
  §1, unnumbered (pdf p. 2). -/
theorem maslov_cast_eq_countJ {n : ℕ} (G : GridDiagram n) (x : Equiv.Perm (Fin n)) :
    (maslov G x : ℚ) = countJ (statePoints x) (statePoints x) -
      2 * countJ (statePoints x) (oPoints G) + countJ (oPoints G) (oPoints G) + 1 := by
  simp only [maslov, countJ]
  push_cast
  ring

end Grid
