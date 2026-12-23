/-
The suspension of a spatial refinement.
-/
import Canon.Lemmas.Burnside.RefinementSuspend
import Canon.Published3.HomotopyCoherent.DiagramMap
import Canon.Published3.HomotopyCoherent.SuspensionDiagram

/-!
# The suspension of a spatial refinement

The product with the unit interval turns little boxes of dimension `k` into little boxes of
dimension `k + 1`. Applied to all the boxes of a `k`-dimensional spatial refinement of a functor to
the Burnside category, it gives a `(k + 1)`-dimensional spatial refinement of the same functor,
whose maps are the suspensions of the maps of the first. For a functor on a cube, this suspends the
realisation.

## Main definitions

* `Published3.BurnsideFunctor.stabilize e`: the boxes of `e` times the unit interval.
* `Published3.BurnsideFunctor.refinementSuspension R`: the suspension of the spatial refinement `R`.
* `Published3.BurnsideFunctor.realizationSuspension R`: the homeomorphism from the suspension of the
  realisation of `R` to the realisation of the suspension of `R`.
-/

universe v₁ u₁ u

open CategoryTheory Burnside BoxMap

namespace Published3.BurnsideFunctor

/-- **The stabilisation of little boxes**: every box `[a₁, b₁] × ⋯ × [aₖ, bₖ]` of a collection of
little boxes of dimension `k` is replaced by its product `[a₁, b₁] × ⋯ × [aₖ, bₖ] × [0, 1]` with the
unit interval.

See more: may-geometry-iterated-loop-spaces p.21 -/
def stabilize {A X : Type*} {k : ℕ} {s : A → X} (e : Config k s) : Config (k + 1) s :=
  e.suspend

/-- **The suspension of a spatial refinement** `R` of dimension `k` of a functor to the Burnside
category: the spatial refinement of dimension `k + 1` whose little boxes are the products of those
of `R` with the unit interval. Its maps of wedges of spheres are the suspensions of the maps of `R`.

See more: lawson-lipshitz-sarkar-burnside p.45
See more: lawson-lipshitz-sarkar-burnside p.53
Convention: the unit interval is the last factor of the boxes. -/
noncomputable def refinementSuspension {C : Type u₁} [Category.{v₁} C]
    {F : StrictlyUnitaryLaxFunctor (LocallyDiscrete C) FiniteSet.{u}} {k : ℕ}
    (R : SpatialRefinement F k) : SpatialRefinement F (k + 1) :=
  R.suspend

variable {n : ℕ} {F : StrictlyUnitaryLaxFunctor (LocallyDiscrete (Cube n)) FiniteSet.{u}} {k : ℕ}

/-- The identification of the suspension of the diagram of a spatial refinement `R` on the enlarged
cube with the diagram of the suspension of `R`: at every vertex, the homeomorphism of the suspension
of a wedge of spheres `S^k` with the wedge of spheres `S^(k + 1)`. -/
noncomputable def suspensionDiagramEquiv (R : SpatialRefinement F k) :
    CoherentDiagramMap (suspensionDiagram (CubePlus.extend R.diagram))
      (CubePlus.extend (refinementSuspension R).diagram) :=
  HomotopyCoherentDiagram.StrictMap.ofHomeomorph _ _
    (SpatialRefinement.extendSuspensionHomeomorph F k)
    SpatialRefinement.extendSuspensionHomeomorph_pt
    fun p t => Quot.ind fun a => R.extend_suspend_map p t a.1 a.2

/-- **The realisation of the suspension of a spatial refinement** is the suspension of the
realisation: the homeomorphism from the reduced suspension of the space of the realisation of `R` to
the space of the realisation of the suspension of `R`, for a functor on a cube.

See more: lawson-lipshitz-sarkar-burnside p.51 -/
noncomputable def realizationSuspension (R : SpatialRefinement F k) :
    (PointedTopCat.suspension.obj R.realization.space).right ≃ₜ
      (refinementSuspension R).realization.space.right :=
  (hocolimSuspensionHomeomorph (CubePlus.extend R.diagram)).trans
    (hocolimHomeomorph (suspensionDiagramEquiv R) fun x =>
      (SpatialRefinement.extendSuspensionHomeomorph F k x).isHomeomorph)

end Published3.BurnsideFunctor
