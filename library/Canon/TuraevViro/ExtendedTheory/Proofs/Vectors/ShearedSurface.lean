/-
A triangulated surface read through narrow shears along its circles.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.BordismTriangulation.AgreeOnCircles
import Canon.TuraevViro.ExtendedTheory.Proofs.Surfaces.Sheared
import Canon.TuraevViro.ExtendedTheory.Proofs.Vectors.NarrowShear

/-!
# Sheared surfaces

A triangulated surface is read through a narrow shear along the edges on its circles, by families
that depend on the parametrisations of these edges alone.  The complex, the positive orderings and
the closure by discs stay the same.

## Main definitions

* `ShortProofs.TuraevViroExtended.Vectors.circleEdges T`: the edges on the circles.
* `ShortProofs.TuraevViroExtended.Vectors.edgeGraph T q`: the parametrisation of an edge.
* `ShortProofs.TuraevViroExtended.Vectors.sheared Φ T`: the sheared surface.
-/

open Function Set AbstractSimplicialComplex BordismB TuraevViro TuraevViro.Surfaces
open scoped Manifold ContDiff

noncomputable section

namespace ShortProofs.TuraevViroExtended.Vectors

variable {N : ClosedOrientedManifold 1} {reversed : Bool} {ι : Type} {p : ι → N.carrier}
  {S : BordismB (ClosedOrientedManifold.empty 1) N}

open Classical in
/-- The edges on the circles, each listed upwards. -/
def circleEdges (T : SurfaceTriangulation reversed S p) :
    Finset (Fin T.triangulation.numVertices × Fin T.triangulation.numVertices) :=
  Finset.univ.filter fun q => q.1 < q.2 ∧ T.OnCircles {q.1, q.2}

theorem mem_circleEdges {T : SurfaceTriangulation reversed S p}
    {q : Fin T.triangulation.numVertices × Fin T.triangulation.numVertices} :
    q ∈ circleEdges T ↔ q.1 < q.2 ∧ T.OnCircles {q.1, q.2} := by
  simp [circleEdges]

/-- The graph of the parametrisation of an edge by its barycentric coordinate, where the edge lies
on the circles. -/
def edgeGraph (T : SurfaceTriangulation reversed S p)
    (q : Fin T.triangulation.numVertices × Fin T.triangulation.numVertices) :
    Set (ℝ × N.carrier) :=
  {x | ∃ y : stdSimplex ℝ (Fin T.triangulation.numVertices),
    (y : Fin T.triangulation.numVertices → ℝ) = Pi.single q.1 (1 - x.1) + Pi.single q.2 x.1 ∧
      T.IsCirclePoint y x.2}

variable (Φ : Set (ℝ × N.carrier) → {F : ℝ → ℝ → ℝ // IsNarrow F})

theorem isNarrowShear_circleEdges (T : SurfaceTriangulation reversed S p) :
    IsNarrowShear (circleEdges T) fun q => (Φ (edgeGraph T q)).1 :=
  ⟨fun _ hq => (mem_circleEdges.1 hq).1.ne, fun _ hq hq' =>
    lt_asymm (mem_circleEdges.1 hq).1 (mem_circleEdges.1 hq').1, fun _ _ => (Φ _).2⟩

/-- The narrow shear along the edges on the circles. -/
def circleShear (T : SurfaceTriangulation reversed S p) :
    T.triangulation.complex.stdRealization ≃ₜ T.triangulation.complex.stdRealization :=
  ((isNarrowShear_circleEdges Φ T).exists_homeomorph _).choose

theorem coe_circleShear (T : SurfaceTriangulation reversed S p)
    (y : T.triangulation.complex.stdRealization) :
    (circleShear Φ T y : Fin T.triangulation.numVertices → ℝ) =
      shearMap (circleEdges T) (fun q => (Φ (edgeGraph T q)).1) y :=
  ((isNarrowShear_circleEdges Φ T).exists_homeomorph _).choose_spec y

/-- The shear keeps the positive orderings. -/
theorem setOf_isPositiveOrdering_circleShear (T : SurfaceTriangulation reversed S p) :
    {s : Fin 3 → Fin T.triangulation.numVertices |
        T.triangulation.IsPositiveOrdering (orientBy reversed S.orientation) s} =
      {s | (reparametrise T.triangulation (circleShear Φ T)).IsPositiveOrdering
        (orientBy reversed S.orientation) s} :=
  Set.ext fun s => ((isNarrowShear_circleEdges Φ T).isPositiveOrderingOver_iff
    (coe_circleShear Φ T) le_rfl s).symm

/-- **The sheared surface.** -/
abbrev sheared (T : SurfaceTriangulation reversed S p) : SurfaceTriangulation reversed S p :=
  reparametriseSurface T (circleShear Φ T) (fun v => simplex_singleton_reparametrise fun y hy =>
    Subtype.ext ((coe_circleShear Φ T y).trans ((isNarrowShear_circleEdges Φ T).map_eq_self
      fun q hq => by
        by_contra! h
        exact (isNarrowShear_circleEdges Φ T).ne q hq ((Finset.mem_singleton.1
          (by_contra fun h' => h.1 (hy.2 _ h'))).trans (Finset.mem_singleton.1
            (by_contra fun h' => h.2 (hy.2 _ h'))).symm))))
    (setOf_isPositiveOrdering_circleShear Φ T)

end ShortProofs.TuraevViroExtended.Vectors
