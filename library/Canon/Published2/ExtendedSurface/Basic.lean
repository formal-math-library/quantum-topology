/-
Morphisms of extended surfaces: classes of bordisms with a weight, and their composition.
-/
import Canon.Bordism.ExtendedMorphism
import Canon.Bordism.Monoidal
import Canon.Lemmas.Links2.ExtendedSurface.Carried
import Canon.Manifold.OrientedHomeomorphic

/-!
# Morphisms of extended surfaces

An extended surface is a closed oriented surface with a Lagrangian subspace of its first real
cohomology.  This file contains the morphisms between extended surfaces in Walker's form of the
bordism category of dimension three: classes of bordisms with an integer, their weight.  When two
of them are composed, the weights add up to a correction, the Maslov index of three Lagrangian
subspaces of the middle surface.

## Main definitions

* `Published2.ExtendedSurface.IsIsomorphism S T f`: the homeomorphism `f` is an isomorphism of
  extended surfaces from `S` to `T`.
* `Published2.ExtendedSurface.Hom S T`: the weighted classes of bordisms from `S` to `T`;
  `Published2.ExtendedSurface.Hom.of W` is the one of an extended bordism `W`.
* `Published2.ExtendedSurface.gluingDefect f g`: the correction in the weight of a composite.
* `Published2.ExtendedSurface.Hom.comp f g`, `Published2.ExtendedSurface.Hom.tensor f g`: the
  composite and the disjoint union.
-/

open scoped Manifold ContDiff
open AlgebraicTopology BordismB

noncomputable section

namespace Published2.ExtendedSurface

/-- The homeomorphism `f` from the surface of `S` onto the surface of `T` is an **isomorphism of
extended surfaces**: it preserves orientation and carries the Lagrangian subspace of `S` onto that
of `T`, `f_*(L_S) = L_T`.

See more: ffrs-tft-construction-rcft p.10
See more: bcgp-non-semisimple-tqft p.13
Convention: the subspaces lie in the first real cohomology, Poincaré dual to the homology of the sources, where `f_*` is the inverse of the pull-back; the surfaces have no marked points. -/
structure IsIsomorphism (S T : ExtendedSurface) (f : S.surface.carrier ≃ₜ T.surface.carrier) :
    Prop where
  /-- The homeomorphism preserves orientation. -/
  preserves : S.surface.orientation.HomeomorphPreserves T.surface.orientation f
  /-- The Lagrangian subspace of `T` consists of the classes whose pull-back along `f` lies in the
  Lagrangian subspace of `S`. -/
  comap_lagrangian :
    S.lagrangian.comap (singularCohomologyB.map ℝ ℝ 1 ⟨f, f.continuous⟩) = T.lagrangian

/-- A **morphism of extended surfaces** from `S` to `T`: a morphism of the oriented bordism
category from the surface of `S` to the surface of `T`, that is a class of three-dimensional
bordisms, together with an integer, the weight.

See more: schommer-pries-invertible-tft p.61
Convention: bordisms are taken up to diffeomorphism relative to the ends. -/
@[ext]
structure Hom (S T : ExtendedSurface) where
  /-- The class of bordisms. -/
  bordism : BordismB.Hom S.surface T.surface
  /-- The weight. -/
  weight : ℤ

variable {S T U : ExtendedSurface}

/-- The morphism of extended surfaces which an extended bordism `W` represents: the class of the
bordism of `W` with the weight of `W`.

See more: schommer-pries-invertible-tft p.61 -/
def Hom.of (W : ExtendedBordismB S T) : Hom S T where
  bordism := BordismB.Hom.mk W.toBordismB
  weight := W.weight

/-- The **gluing defect** of two composable morphisms `f : S → T` and `g : T → U` of extended
surfaces: the Maslov index `μ(f_*(L_S), L_T, g^*(L_U))`, for the intersection form of the middle
surface, of the Lagrangian subspace of `S` carried forwards through `f`, the Lagrangian subspace
of `T` and the Lagrangian subspace of `U` carried back through `g`.

See more: bcgp-non-semisimple-tqft p.12 -/
def gluingDefect (f : Hom S T) (g : Hom T U) : ℤ :=
  Quotient.liftOn₂ f.bordism g.bordism
    (fun W₁ W₂ => T.intersectionForm.maslovIndexB (W₁.pushLagrangian S.lagrangian) T.lagrangian
      (W₂.pullLagrangian U.lagrangian))
    fun _ _ _ _ h₁ h₂ => by
      simp only [pushLagrangian_eq_of_equiv h₁, pullLagrangian_eq_of_equiv h₂]

/-- The **composite** of two morphisms `f : S → T` and `g : T → U` of extended surfaces: the
bordisms are glued along the middle surface, and the weight is the sum of the two weights minus
the gluing defect.

See more: bcgp-non-semisimple-tqft p.12
See more: schommer-pries-invertible-tft p.61 -/
def Hom.comp (f : Hom S T) (g : Hom T U) : Hom S U where
  bordism := f.bordism.comp g.bordism
  weight := f.weight + g.weight - gluingDefect f g

/-- The **disjoint union** of two morphisms `f : S → T` and `g : S' → T'` of extended surfaces:
the disjoint union of the bordisms, with the sum of the weights.

See more: bcgp-non-semisimple-tqft p.13 -/
def Hom.tensor {S' T' : ExtendedSurface} (f : Hom S T) (g : Hom S' T') :
    Hom (S.sum S') (T.sum T') where
  bordism := f.bordism.tensor g.bordism
  weight := f.weight + g.weight

end Published2.ExtendedSurface

end
