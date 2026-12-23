import Canon.Topology.Sheaves.LocalSystem
import Mathlib.Algebra.Category.ModuleCat.Algebra
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
import Mathlib.CategoryTheory.Core
import Mathlib.CategoryTheory.Limits.Preserves.Finite
import Mathlib.CategoryTheory.Linear.FunctorCategory
import Mathlib.CategoryTheory.Linear.LinearFunctor
import Mathlib.CategoryTheory.Sites.Monoidal

universe u₁ v₁ u

open CategoryTheory Limits MonoidalCategory TopologicalSpace

noncomputable section

attribute [local instance] Sheaf.monoidalCategory Sheaf.symmetricCategory

namespace AlgebraicGeometry

variable (𝒜 : Type u₁) [Category.{v₁} 𝒜] [MonoidalCategory 𝒜] [SymmetricCategory 𝒜]
  (X : TopCat.{u}) (R : Type u) [CommRing R]

/-- `QCoh(Spec R) ⊗ Shv^all_{loc.const.}(X)` in the heart: the full subcategory of sheaves of
`R`-modules on `X` that are locally constant (every point has an open neighbourhood on which the
sheaf is constant).
See more: agkrrv-restricted-variation, §4.5.8, unnumbered.
Catalogue: rt-def-betti-local-systems. -/
def locallyConstantSheaves :
    ObjectProperty (Sheaf (Opens.grothendieckTopology X) (ModuleCat.{u} R)) :=
  fun F => TopCat.Sheaf.IsLocallyConstant (X := X) F

variable (e : Type*) [Field e] [Algebra e R] [Preadditive 𝒜] [Linear e 𝒜]

/-- A functor `F : Rep(G) → QCoh(Spec R) ⊗ Shv^all_{loc.const.}(X)` is a point of
`Maps(Rep(G), H)`: it is symmetric monoidal (a lax braided functor whose unit `ε` and tensorator
`μ` are isomorphisms), takes values in locally constant sheaves, is right exact (the
1-truncation of right t-exactness: it preserves finite colimits), and is `e`-linear (`𝒜` and the
sheaf category being `e`-linear).
See more: agkrrv-restricted-variation, §4.5.8, unnumbered.
Catalogue: rt-def-betti-local-systems. -/
def IsBettiLocalSystemFunctor :
    ObjectProperty
      (LaxBraidedFunctor 𝒜 (Sheaf (Opens.grothendieckTopology X) (ModuleCat.{u} R))) :=
  fun F => IsIso (Functor.LaxMonoidal.ε F.toFunctor) ∧
    (∀ V W : 𝒜, IsIso (Functor.LaxMonoidal.μ F.toFunctor V W)) ∧
    (∀ V : 𝒜, locallyConstantSheaves X R (F.obj V)) ∧
    PreservesFiniteColimits F.toFunctor ∧ F.toFunctor.Linear e

/-- The `R`-points of the Betti local-system stack of `X` defined through locally constant
sheaves, `Maps(Rep(G), QCoh(Spec R) ⊗ Shv^all_{loc.const.}(X))`, as a groupoid, with `𝒜` in the
role of `Rep(G)`: objects the right exact `e`-linear symmetric monoidal functors
`𝒜 → Shv_{loc.const.}(X; R)`, morphisms the monoidal natural isomorphisms (the core of the
category of such functors).
See more: agkrrv-restricted-variation, §4.5.8, unnumbered.
Catalogue: rt-def-betti-local-systems. -/
abbrev bettiLocalSystemsOfSheaves : Type _ :=
  Core (IsBettiLocalSystemFunctor 𝒜 X R e).FullSubcategory

end AlgebraicGeometry
