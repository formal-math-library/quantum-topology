import Canon.RepresentationTheory.GeometricLanglands.Oper
import Mathlib.CategoryTheory.Triangulated.HomologicalFunctor

universe v u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory

namespace CategoryTheory

namespace Functor

variable {C₁ C₂ A₁ A₂ : Type*} [Category C₁] [Category C₂] [Category A₁] [Category A₂]
  [HasShift C₁ ℤ] [HasShift C₂ ℤ]

/-- A DG functor `G : C₁ → C₂` is *exact* (for the cohomological functors `H₁`, `H₂`) if it sends
acyclic objects to acyclic objects: whenever `H₁(X[n]) = 0` for every `n`, also
`H₂(G(X)[n]) = 0` for every `n`. Here `G` is the functor `Ho(C₁) ⥤ Ho(C₂)` induced by the DG
functor, on which acyclicity is read off.
See more: frenkel-gaitsgory-local-geometric-langlands, §19.9, prose (p. 120).
Catalogue: rt-def-exact-dg-functor. -/
def IsExactDG (H₁ : C₁ ⥤ A₁) (H₂ : C₂ ⥤ A₂) (G : C₁ ⥤ C₂) : Prop :=
  ∀ ⦃X : C₁⦄, H₁.homologicalKernel X → H₂.homologicalKernel (G.obj X)

end Functor

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C]

/-- `Isom_{χ,χ'}`: the isomorphisms `F₀ ≅ F'₀` of objects with a right action of a monoid object
`Λ` that are `Λ`-equivariant, `(x g) e = (x e) g` on `T`-points for every `T`. For `χ, χ'`
`^LG`-opers on the disc `D` and `F₀`, `F'₀` the `^LG`-torsors that are the fibres at `0 ∈ D` of
their underlying bundles, these are the isomorphisms between the local systems underlying `χ` and
`χ'`; for `χ = χ'` they form the group of automorphisms of `F₀`, the twist of `^LG` by `F₀`.
See more: frenkel-langlands-loop-groups, §10.3.7, prose (p. 334).
Catalogue: rt-def-set-isomorphisms-between-local-systems-underlying-two-opers. -/
@[ext]
structure EquivariantIso (Λ : C) [MonObj Λ] (F₀ F₀' : C) [RightActObj Λ F₀] [RightActObj Λ F₀']
    where
  /-- The underlying isomorphism `F₀ ≅ F'₀`. -/
  iso : F₀ ≅ F₀'
  /-- Equivariance on `T`-points: `(x g) e = (x e) g`. -/
  act_comp {T : C} (x : T ⟶ F₀) (g : T ⟶ Λ) :
    (lift x g ≫ RightActObj.act) ≫ iso.hom = lift (x ≫ iso.hom) g ≫ RightActObj.act

end CategoryTheory
