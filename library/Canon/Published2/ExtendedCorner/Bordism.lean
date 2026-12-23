/-
Extended three-dimensional bordisms with corners.
-/
import Canon.Bordism.TwoGluing
import Canon.Bordism.TwoMappingCylinder
import Canon.Export.TQFT.BoundaryRelation
import Canon.LinearAlgebra.MaslovIndex
import Canon.Published2.Bordism.Iso
import Canon.Published2.ExtendedCorner.Surface
import Canon.Published2.TwoBordism.InteriorRelation

/-!
# Extended bordisms with corners

Between two extended surfaces with the same boundary there are three-dimensional bordisms with
corners.  An extended bordism with corners carries an integer weight for each of its connected
components, the signature of a 4-manifold bounded by this component.  When two of them are glued
along a surface the weights add up to a correction, given by Wall's non-additivity of the signature:
a Maslov index of three Lagrangian subspaces.

## Main definitions

* `Published2.ExtendedTwoBordism S T`: the extended bordisms with corners from `S` to `T`.
* `Published2.ExtendedTwoBordism.gluingDefect W₁ W₂ A`: the Maslov index that corrects the weight
  of the glued components over a part `A` of the middle surface.
* `Published2.ExtendedTwoBordism.IsVerticalGluing W₁ W₂ X j₁ j₂`: the maps `j₁` and `j₂` make `X`
  the vertical composite of `W₁` and `W₂`.
* `Published2.ExtendedTwoBordism.mappingCylinder φ`, `Published2.ExtendedTwoBordism.cylinder S`: the
  mapping cylinder of an isomorphism of surfaces and the cylinder over an extended surface.
-/

noncomputable section

namespace Published2

open AlgebraicTopology BordismB

variable {M N : ClosedOrientedManifold 1}

/-- An **extended bordism with corners** from the extended surface `S` to the extended surface `T`,
both from `M` to `N`: a compact oriented 3-manifold with corners, a bordism from the surface of `S`
to the surface of `T`, with an integer for each of its connected components, the **weight** of this
component.

See more: schommer-pries-invertible-tft p.61
See more: bdsv-modular-categories-bordism p.2
See more: schommer-pries-thesis-2d-extended-tqft p.17
See more: schommer-pries-thesis-2d-extended-tqft p.18
Convention: the weights are given componentwise, as in the second source; the first source has one integer for the bordism, the sum of the weights. -/
structure ExtendedTwoBordism (S T : ExtendedSurfaceBordism M N) where
  /-- The bordism with corners. -/
  toTwoBordism : BordismB.TwoBordism S.surface T.surface
  /-- The weights of the components. -/
  weight : ConnectedComponents toTwoBordism.carrier → ℤ

namespace ExtendedTwoBordism

variable {S T U : ExtendedSurfaceBordism M N}

/-- The **defect of the weights** when `W₁`, from `S` to `T`, is glued to `W₂`, from `T` to `U`,
over the part `A` of the middle surface `T`: the Maslov index of three subspaces of the interior
cohomology of `T`, for the cup product form.  They are the Lagrangian subspace of `S` carried
forward through `W₁`, that of `T`, and that of `U` carried back through `W₂`, and of each only the
classes supported in `A` are taken.

See more: schommer-pries-invertible-tft p.61
See more: bcgp-non-semisimple-tqft p.12
Convention: homology classes are replaced by their Poincaré dual cohomology classes; the set `A` is meant to be the part of the middle surface in one component of the glued manifold, a union of components of the surface. -/
def gluingDefect (W₁ : ExtendedTwoBordism S T) (W₂ : ExtendedTwoBordism T U)
    (A : Set T.surface.carrier) : ℤ :=
  let part (L : Submodule ℝ (singularCohomologyB ℝ T.surface.carrier ℝ 1)) :=
    (L ⊓ Bordism.supportedClasses T.surface 1 A).submoduleOf
      (Bordism.interiorCohomology T.surface 1)
  (Bordism.interiorCupForm T.surface).maslovIndexB
    (part (Export.relationImage (TwoBordism.interiorRelation W₁.toTwoBordism) S.lagrangian))
    (part T.lagrangian)
    (part (Export.relationPreimage (TwoBordism.interiorRelation W₂.toTwoBordism) U.lagrangian))

/-- The maps `j₁` and `j₂` make `X` the **vertical composite** of the extended bordisms with corners
`W₁`, from `S` to `T`, and `W₂`, from `T` to `U`: they make the bordism of `X` a vertical gluing of
those of `W₁` and `W₂`, and the weights add up to the defect.  So the sum of the weights of `X` is
the sum of all weights of `W₁` and `W₂` minus the defect over the middle surface.  If the three
extended surfaces are componentwise, this also holds for every component `c` of `X`: its weight is
the sum of the weights of the components of `W₁` and `W₂` in `c`, minus the defect over the part of
the middle surface in `c`.

See more: schommer-pries-invertible-tft p.61
See more: standard textbooks
Convention: composition as a relation between representatives; the correction has the sign of `BordismB.ExtendedBordismB.IsGluing`, and is taken componentwise between componentwise extended surfaces; between others only the sum of the weights is determined. -/
def IsVerticalGluing (W₁ : ExtendedTwoBordism S T) (W₂ : ExtendedTwoBordism T U)
    (X : ExtendedTwoBordism S U) (j₁ : W₁.toTwoBordism.carrier → X.toTwoBordism.carrier)
    (j₂ : W₂.toTwoBordism.carrier → X.toTwoBordism.carrier) : Prop :=
  let AddUp (C : Set X.toTwoBordism.carrier) : Prop :=
    ∑ᶠ c ∈ ConnectedComponents.mk '' C, X.weight c =
      ∑ᶠ a ∈ ConnectedComponents.mk '' (j₁ ⁻¹' C), W₁.weight a +
        ∑ᶠ b ∈ ConnectedComponents.mk '' (j₂ ⁻¹' C), W₂.weight b -
          gluingDefect W₁ W₂
            {p | j₁ (TwoBordism.horizontalInclusion W₁.toTwoBordism (Sum.inr p)) ∈ C}
  W₁.toTwoBordism.IsVerticalGluing W₂.toTwoBordism X.toTwoBordism j₁ j₂ ∧ AddUp Set.univ ∧
    (S.IsComponentwise → T.IsComponentwise → U.IsComponentwise →
      ∀ c, AddUp (ConnectedComponents.mk ⁻¹' {c}))

/-- The **mapping cylinder** of an extended morphism `(φ, n)`, where `φ` is a diffeomorphism from
the surface of `S` to the surface of `T` that is the identity on the boundary: the cylinder
`[0, 1] × S` whose target is identified with the surface of `T` by `φ`, with the weight `n`.

See more: standard textbooks
See more: bdsv-extended-3d-bordism-modular-objects p.6
Convention: the weights are given componentwise, so `n` has an integer for each component of the surface, and is `0` if it is left out; the diffeomorphism need not respect the Lagrangian subspaces; near the boundary it respects the collars. -/
def mappingCylinder (φ : Bordism.Iso S.surface T.surface)
    (n : ConnectedComponents S.surface.carrier → ℤ := 0) : ExtendedTwoBordism S T where
  toTwoBordism := BordismB.TwoBordism.mappingCylinder (CollarDiffeo.toDiffeomorph φ)
    (CollarDiffeo.preserves φ) (CollarDiffeo.inCollar φ) (CollarDiffeo.outCollar φ)
  weight := n ∘ (continuous_snd (X := Set.Icc (0 : ℝ) 1)).connectedComponentsMap

/-- The **cylinder** `[0, 1] × S` over an extended surface `S`, with the weight `0` on every
component: the identity of `S` for the vertical composition.

See more: schommer-pries-thesis-2d-extended-tqft p.209
See more: bcgp-non-semisimple-tqft p.13
Convention: the first source has the bordism, the second the weight. -/
def cylinder (S : ExtendedSurfaceBordism M N) : ExtendedTwoBordism S S where
  toTwoBordism := BordismB.TwoBordism.cylinder S.surface
  weight := 0

end ExtendedTwoBordism

end Published2
