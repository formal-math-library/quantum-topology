/-
The boundary tori of the exterior of a link are tori.
-/
import Canon.Lemmas.Links3.Knot.BoundaryTorusMap

/-!
# Boundary tori of link exteriors

What is left of a 3-manifold after removing an open tubular neighbourhood of a knot has a torus as
its boundary.  The tubular neighbourhood gives the homeomorphism.

## Main definitions

* `Published3.boundaryTorusHomeomorph T i`: the homeomorphism of `S¹ × S¹` with the `i`-th boundary
  torus of the exterior of a link, for the tube `T`.
-/

open scoped Manifold

namespace Published3

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {n : ℕ}
  {L : Knot.Link (𝓡 3) M n}

/-- The homeomorphism of the torus `S¹ × S¹` with the `i`-th boundary torus of the exterior of the
link `L`, for the tube `T`: the point `(e^{it}, w)` goes to `T i (t, w)`.  So the boundary of the
exterior of a knot is a torus.  The circle `{1} × S¹` goes to the meridian of the tube, the circle
`S¹ × {1}` to its parallel.

See more: gukov-a-polynomial p.13
See more: purcell-hyperbolic-knot-theory p.14
Convention: the first circle runs along the component and the second one around it; any link in any 3-manifold, the sources' case being a knot in the 3-sphere. -/
noncomputable def boundaryTorusHomeomorph (T : Knot.Tube L) (i : Fin n) :
    Circle × Circle ≃ₜ T.boundaryTorus i :=
  haveI := L.t2Space
  Continuous.homeoOfEquivCompactToT2
    (f := .ofBijective (fun p : Circle × Circle =>
        ⟨T i (Complex.arg (p.1 : ℂ), (p.2 : ℂ)), mem_boundaryTorus T i p⟩)
      (bijective_boundaryTorusMap T i))
    (continuous_boundaryTorusMap T i)

end Published3
