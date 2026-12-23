import Canon.KnotResurgence.OneLoopInvariant

/-!
# The Jacobian matrix of the gluing equations

The shapes of an ideal triangulation solve the gluing equations of its edges and the completeness equations
of its cusps. If as many equations of edges as there are cusps are replaced by completeness equations, there
are as many equations as shapes. The determinant of their Jacobian matrix is the main factor of the one-loop
invariant.

## Main definition

* `Published2.OneLoopFactors.gluingJacobian`: the Jacobian matrix of the logarithmic equations.
-/

namespace Published2.OneLoopFactors

open TuraevViro

/-- The **Jacobian matrix of the gluing equations** at the shapes `z`. The equation of the edge `e i` is
`∑ t, (G i t * log z + G' i t * log z' + G'' i t * log z'') = 2 * π * I`, where `z' = 1 / (1 - z)` and
`z'' = 1 - 1 / z` for the shape `z` of `t`, and the equation number `r k` is replaced by the completeness
equation of the loop `L k`. The entry at `i` and `t` is the derivative of the left side of the equation `i`
with respect to the shape of `t`.

See more: garoufalidis-yoon-1-loop-equals p.4
Convention: any number of equations may be replaced; the source has one cusp and replaces one. -/
noncomputable def gluingJacobian {M ι : Type*} [TopologicalSpace M] (T : GluedTetrahedra M)
    (e : T.Tet ≃ T.Edge) (r : ι ↪ T.Tet) (L : ι → T.CuspLoop) (z : T.Tet → ℂ) : Matrix T.Tet T.Tet ℂ :=
  Matrix.of fun i t ↦ T.gluingMatrix e r L 0 i t * (1 / z t) + T.gluingMatrix e r L 1 i t * (1 / (1 - z t)) +
    T.gluingMatrix e r L 2 i t * (1 / (z t * (z t - 1)))

end Published2.OneLoopFactors
