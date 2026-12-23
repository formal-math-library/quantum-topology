/-
Diffeomorphisms of decorated surfaces.
-/
import Canon.Lemmas.CGP.SurfaceDiffeomorphism

/-!
# Diffeomorphisms of decorated surfaces

The decoration of a decorated surface of Blanchet, Costantino, Geer and Patureau-Mirand consists
of base points, framed coloured points, a cohomology class and a Lagrangian subspace.  A
diffeomorphism of decorated surfaces carries the decoration of the first surface to that of the
second.

## Main definitions

* `Published2.DecoratedSurface.CarriesDecorations S T f`: the diffeomorphism `f` carries the
  decoration of `S` to that of `T`.
* `Published2.DecoratedSurface.Diffeo S T`: diffeomorphisms of decorated surfaces from `S` to `T`.
-/

open scoped Manifold ContDiff
open AlgebraicTopology BordismB CGP

namespace Published2.DecoratedSurface

variable {r : ℕ}

/-- The diffeomorphism `f` from the surface of `S` onto the surface of `T` **carries the
decoration** of `S` to that of `T`: it preserves orientation, it carries the marked points of `S`
onto those of `T` with their signs, tangent vectors and colours, it pulls the cohomology class of
`T` back to that of `S`, and it carries the Lagrangian subspace of `S` onto that of `T`,
`f_*(L_S) = L_T`.  The classes are relative to the base points, so `f` carries base points to base
points.

See more: bcgp-non-semisimple-tqft p.13
Convention: the order of the components is not compared, so that the exchange of the two sides of a disjoint union carries the decorations; the Lagrangian subspaces lie in the first real cohomology, Poincaré dual to the homology of the source. -/
structure CarriesDecorations (S T : CGP.DecoratedSurface r)
    (f : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ T.surface.carrier) : Prop where
  /-- The diffeomorphism preserves orientation. -/
  preserves : S.surface.orientation.Preserves T.surface.orientation f
  /-- The images of the marked points of `S` are the marked points of `T`. -/
  image_marks : MarkedPoint.map f '' S.marks = T.marks
  /-- The class of `S`, relative to the base points, is the pull-back of the class of `T`. -/
  isPullbackOn : relativeCohomology.IsPullbackOn ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1 f
    S.cohomologyClass T.cohomologyClass
  /-- The Lagrangian subspace of `T` consists of the classes whose pull-back along `f` lies in the
  Lagrangian subspace of `S`. -/
  comap_lagrangian :
    S.lagrangian.comap (singularCohomologyB.map ℝ ℝ 1 ⟨f, f.continuous⟩) = T.lagrangian

/-- A **diffeomorphism of decorated surfaces** from `S` to `T`: a diffeomorphism of the surfaces
which carries the decoration of `S` to that of `T`.

See more: bcgp-non-semisimple-tqft p.13
Convention: the order of the components is not compared. -/
structure Diffeo (S T : CGP.DecoratedSurface r) extends
    S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ T.surface.carrier where
  /-- The decorations correspond. -/
  carriesDecorations : CarriesDecorations S T toDiffeomorph

end Published2.DecoratedSurface
