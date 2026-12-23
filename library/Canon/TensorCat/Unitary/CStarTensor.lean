import Canon.TensorCat.CStarPositive
import Canon.TensorCat.Scalar
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Seminorm
import Mathlib.CategoryTheory.Limits.Shapes.FiniteProducts
import Mathlib.CategoryTheory.Monoidal.Functor
import Mathlib.CategoryTheory.Monoidal.NaturalTransformation
import Mathlib.CategoryTheory.Preadditive.Biproducts

/-!
# C*-tensor categories and positive monoidal auto-equivalences

A C*-category is a dagger category over `ℂ` whose endomorphisms `f† ∘ f` are positive and whose
spaces of morphisms are Banach spaces for a submultiplicative norm with the C*-identity; both are
properties of the dagger. A C*-tensor category has in addition a bilinear tensor product that
commutes with the dagger and unitary coherence isomorphisms. Neither finiteness nor duals are
asked for.

## Main definitions

* `TensorCat.IsCStarCategory C`: the dagger category `C` is a C*-category.
* `TensorCat.IsSemisimpleCStarCategory C`: it is moreover semisimple.
* `TensorCat.IsCStarTensorCategory C`: `C` is a C*-tensor category.
* `TensorCat.IsPositiveMonoidalAutoequivalence P`: the monoidal functor `P` is monoidally
  isomorphic to the identity functor with a positive structure isomorphism.
-/

universe v u

namespace TensorCat

open CategoryTheory CategoryTheory.Limits MonoidalCategory DaggerCategory Filter Topology

section Category

variable (C : Type u) [Category.{v} C] [Preadditive C] [Linear ℂ C] [DaggerCategory C]

/-- A dagger category over `ℂ` is a **C*-category** when every `f† ∘ f` is of the form `g† ∘ g`
for an endomorphism `g` of the source of `f`, and the spaces of morphisms carry norms for which
they are complete, with `‖g ∘ f‖ ≤ ‖g‖ ‖f‖` and `‖f† ∘ f‖ = ‖f‖²`. Such norms are unique, so
that this is a property of the dagger and no further data.

See more: reutter-uniqueness-unitary-structure p.6
Convention: the norm is not written as a formula but asked to exist, as Banach norms with the C*-identity; it is then the square root of the spectral radius of `f† ∘ f`, which is the source's formula with the square root that is missing there. -/
class IsCStarCategory : Prop where
  cstarPositive : IsCStarPositive C
  exists_cstarNorm : ∃ N : ∀ X Y : C, Seminorm ℂ (X ⟶ Y),
    (∀ (X Y : C) (f : X ⟶ Y), N X Y f = 0 → f = 0) ∧
      (∀ (X Y : C) (u : ℕ → (X ⟶ Y)),
        (∀ ε > 0, ∃ n, ∀ p ≥ n, ∀ q ≥ n, N X Y (u p - u q) < ε) →
          ∃ f, Tendsto (fun n => N X Y (u n - f)) atTop (𝓝 0)) ∧
      (∀ (X Y Z : C) (f : X ⟶ Y) (g : Y ⟶ Z), N X Z (f ≫ g) ≤ N X Y f * N Y Z g) ∧
      ∀ (X Y : C) (f : X ⟶ Y), N X X (f ≫ dagger f) = N X Y f ^ 2

/-- **Semisimplicity** of a C*-category: finite biproducts exist, and each object splits into
finitely many summands `S` that satisfy `End S = ℂ`, the simple objects. Infinitely many classes
of simple objects are allowed.

See more: reutter-uniqueness-unitary-structure p.6
Convention: a simple object is one whose endomorphisms are exactly the scalar multiples of its identity and form a line, as in the source; a direct sum is a biproduct, which in a C*-category can then be chosen orthogonal. -/
class IsSemisimpleCStarCategory : Prop extends IsCStarCategory C where
  hasFiniteBiproducts : HasFiniteBiproducts C
  exists_simples_biproduct (X : C) : ∃ (n : ℕ) (S : Fin n → C) (b : Bicone S),
    (∀ i, Function.Bijective (algebraMap ℂ (End (S i)))) ∧ Nonempty b.IsBilimit ∧
      Nonempty (X ≅ b.pt)

/-- A monoidal dagger category over `ℂ` is a **C*-tensor category** when it is a C*-category, its
tensor product is bilinear on morphisms, `(f ⊗ g)† = f† ⊗ g†`, and the associator and the two
unitors are unitary. Neither duals nor a simple unit object are part of the notion.

See more: reutter-uniqueness-unitary-structure p.6
Convention: as on the cited page, rigidity and simplicity of the unit are separate properties, which some sources include in the notion. -/
class IsCStarTensorCategory [MonoidalCategory C] : Prop extends IsCStarCategory C where
  monoidalPreadditive : MonoidalPreadditive C
  monoidalLinear : @MonoidalLinear ℂ _ C _ _ _ _ monoidalPreadditive
  dagger_tensorHom {W X Y Z : C} (f : W ⟶ X) (g : Y ⟶ Z) :
    dagger (f ⊗ₘ g) = dagger f ⊗ₘ dagger g
  dagger_associator (X Y Z : C) : dagger (α_ X Y Z).hom = (α_ X Y Z).inv
  dagger_leftUnitor (X : C) : dagger (λ_ X).hom = (λ_ X).inv
  dagger_rightUnitor (X : C) : dagger (ρ_ X).hom = (ρ_ X).inv

end Category

variable {D : Type u} [Category.{v} D] [Preadditive D] [Linear ℂ D] [MonoidalCategory D]
  [DaggerCategory D]

/-- A monoidal functor `P` from a C*-tensor category `D` to itself is a **positive monoidal
auto-equivalence** when it is monoidally naturally isomorphic to a monoidal functor `(id, p)`:
the identity functor with some monoidal structure whose isomorphisms
`p X Y : X ⊗ Y ⟶ X ⊗ Y` are all positive, of the form `g† ∘ g`. Such a `P` is in particular an
equivalence of categories.

See more: reutter-uniqueness-unitary-structure p.8
Convention: `p X Y` is the structure map from `F X ⊗ F Y` to `F (X ⊗ Y)`; the source's goes the other way, and an invertible morphism is positive exactly when its inverse is. -/
def IsPositiveMonoidalAutoequivalence (P : D ⥤ D) [P.Monoidal] : Prop :=
  ∃ M : (𝟭 D).Monoidal,
    (∀ X Y : D, ∃ g : X ⊗ Y ⟶ X ⊗ Y,
      @Functor.LaxMonoidal.μ _ _ _ _ _ _ (𝟭 D) M.toLaxMonoidal X Y = g ≫ dagger g) ∧
    ∃ η : P ≅ 𝟭 D, @NatTrans.IsMonoidal _ _ _ _ _ _ P (𝟭 D) η.hom _ M.toLaxMonoidal

end TensorCat
