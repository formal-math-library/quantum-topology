/-
The realisations of a subfunctor and of its quotient.
-/
import Canon.Lemmas.Links3.Burnside.SubfunctorMaps
import Canon.Published3.Burnside.Subfunctor
import Canon.Published3.HomotopyCoherent.DiagramMap

/-!
# The realisations of a subfunctor and of its quotient

A spatial refinement of a functor `F` to the Burnside category has a collection of little boxes for
every sequence of composable morphisms. The boxes whose labels lie in a restriction of `F` form a
spatial refinement of the restriction. For a subfunctor of `F` and the quotient of `F` by it, the
wedges of spheres of the refinements are a subdiagram and a quotient diagram. If `F` is a functor on
the cube, their realisations are therefore a subcomplex of the realisation of `F` and the quotient
by this subcomplex.

## Main definitions

* `Published3.BurnsideFunctor.refinementRestriction R hP`: the refinement of the restriction to `P`.
* `Published3.BurnsideFunctor.diagramInclusion R hP`,
  `Published3.BurnsideFunctor.diagramProjection R hP`: the maps of the diagrams of spheres, for
  downward closed `P`.
* `Published3.BurnsideFunctor.realizationInclusion R hP`,
  `Published3.BurnsideFunctor.realizationProjection R hP`: the maps of the realisations.
-/

universe v₁ u₁ u

open CategoryTheory Burnside BoxMap

namespace Published3.BurnsideFunctor

section Refinement

variable {C : Type u₁} [Category.{v₁} C]
  {F : StrictlyUnitaryLaxFunctor (LocallyDiscrete C) FiniteSet.{u}} {k : ℕ}
  {P : ∀ c : C, Set (F.obj ⟨c⟩).carrier} (R : SpatialRefinement F k)

/-- **The spatial refinement of a restriction** that a spatial refinement `R` of a functor `F` to
the Burnside category induces: its little boxes are the boxes of `R` whose labels lie in the
correspondences of the restriction.

See more: lawson-lipshitz-sarkar-burnside p.68
Convention: for any functor and any interval closed subsets; the source restricts the Khovanov functor to the generators with one label at the marked point. -/
noncomputable def refinementRestriction (hP : IsIntervalClosed F P) :
    SpatialRefinement (restriction F P hP) k :=
  R.restrict hP

/-- **The inclusion of the diagram of a subfunctor.** For downward closed subsets `P` it embeds the
wedge of the spheres of the elements of `P c` into the wedge of the spheres of all the elements of
`F c`.

See more: lawson-lipshitz-sarkar-burnside p.69 -/
noncomputable def diagramInclusion (hP : IsDownwardClosed (elementsIn F P)) :
    CoherentDiagramMap (refinementRestriction R hP.isIntervalClosed).diagram R.diagram where
  toFun _ := ⟨Wedge.map Subtype.val, Wedge.continuous_map _⟩
  map_pt _ := rfl
  map_map p t a := (R.map_eq p t _).trans (induced_map_val (R.boxes p t)
      (isDownwardClosed_elementsIn_iff.1 hP (composePath p)) a)

/-- **The projection onto the diagram of the quotient by a subfunctor.** For downward closed subsets
`P` it collapses the spheres of the elements of `P c` in the wedge of the spheres of all the
elements of `F c` to the base point, and is the identity on the other spheres.

See more: lawson-lipshitz-sarkar-burnside p.69 -/
noncomputable def diagramProjection (hP : IsDownwardClosed (elementsIn F P)) :
    CoherentDiagramMap R.diagram (refinementRestriction R hP.isIntervalClosed_compl).diagram where
  toFun c := wedgeCollapse (P c)ᶜ
  map_pt _ := rfl
  map_map {x y} p t a := ((congrArg (wedgeCollapse (P y)ᶜ) (R.map_eq p t a)).trans
    (wedgeCollapse_induced (P := (P x)ᶜ) (Q := (P y)ᶜ) (R.boxes p t)
      (fun b hb hb' => hb (isDownwardClosed_elementsIn_iff.1 hP (composePath p) b hb')) a)).symm

end Refinement

variable {n k : ℕ} {F : StrictlyUnitaryLaxFunctor (LocallyDiscrete (Cube n)) FiniteSet.{u}}
  {P : ∀ v : Cube n, Set (F.obj ⟨v⟩).carrier} (R : SpatialRefinement F k)

/-- **The inclusion of the realisation of a subfunctor** of a functor `F` on the cube into the
realisation of `F`. Its image is the subcomplex of the cells of the elements of the subfunctor.

See more: lawson-lipshitz-sarkar-burnside p.69 -/
noncomputable def realizationInclusion (hP : IsDownwardClosed (elementsIn F P)) :
    C((refinementRestriction R hP.isIntervalClosed).realization.space.right,
      R.realization.space.right) :=
  hocolimMap (CubePlus.extendStrictMap (diagramInclusion R hP))

/-- **The projection of the realisation** of a functor `F` on the cube onto the realisation of the
quotient of `F` by a subfunctor. It collapses the subcomplex of the subfunctor.

See more: lawson-lipshitz-sarkar-burnside p.69 -/
noncomputable def realizationProjection (hP : IsDownwardClosed (elementsIn F P)) :
    C(R.realization.space.right,
      (refinementRestriction R hP.isIntervalClosed_compl).realization.space.right) :=
  hocolimMap (CubePlus.extendStrictMap (diagramProjection R hP))

end Published3.BurnsideFunctor
