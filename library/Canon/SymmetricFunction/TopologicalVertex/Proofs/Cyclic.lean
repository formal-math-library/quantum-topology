/-
Proof of the cyclic symmetry of the combinatorial topological vertex.
-/
import Canon.SymmetricFunction.TopologicalVertex.Statements
import Canon.Lemmas.TopologicalVertex.GeneratingFunction

/-!
# Cyclic symmetry of the combinatorial topological vertex
-/

namespace TopologicalVertex

/-- The combinatorial topological vertex is invariant under cyclic permutations of its three
partitions, in `ℚ((t))`.

Route: the cited page argues physically, from an element of `SL(2, ℤ)` that permutes the three
legs.  Departure: Okounkov–Reshetikhin–Vafa's crystal argument.  The series of plane partitions with
three legs is invariant under a rotation of the axes (`configSeries_rotate`), and diagonal slicing
with the exchange of interlacing steps by toggles (`series_word`, `sliceSeries_eq`) gives it as the
vertex times a symmetric factor (`configSeries_eq_vertexSeries`).  The commutation of half vertex
operators is replaced by a bijection, and the product over hooks by the rotation of the legs
`(∅, ∅, ν)` (`sliceSeries_bot`). -/
theorem vertexSeries_cyclic_proved (lam μ ν : YoungDiagram) :
    vertexSeries lam μ ν = vertexSeries μ ν lam ∧
      vertexSeries μ ν lam = vertexSeries ν lam μ :=
  ⟨vertexSeries_shift lam μ ν, vertexSeries_shift μ ν lam⟩

end TopologicalVertex
