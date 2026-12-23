/-
Relative spherical categories with finitely many orbits of simple objects in a generic degree.
-/
import Canon.RelativeModular.CentralRealization
import Canon.RelativeModular.Grading
import Canon.RelativeModular.SmallSet
import Canon.RelativeModular.Spherical.BasicData
import Canon.RelativeModular.Spherical.TrivalentAmbidextrous
import Canon.TensorCat.Pivotal
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.CategoryTheory.Limits.Shapes.Biproducts
import Mathlib.CategoryTheory.Monoidal.Center
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Periodic relative spherical categories

The modified 6j-symbols of Geer, Patureau-Mirand and Turaev are summed over the simple objects of a
generic degree, which have to be finitely many. In every degree the weight modules of an unrolled
quantum group at a root of unity have infinitely many simple objects, but these form finitely many
orbits under the tensor product with one-dimensional modules of degree `0`, the translations.

In a ribbon category translations commute with all objects by the braiding. A pivotal category has
no braiding, so there they are objects of the centre, which carry half-braidings. Up to isomorphism
they form an abelian group, which Costantino, Geer and Patureau-Mirand call the periodicity group.

## Main definitions

* `RelativeModular.IsPeriodicRelativeSpherical D 𝒞 X T d b`: the category is relative spherical with
  the basic data `D`, up to the class `T` of translations.
-/

namespace RelativeModular

open CategoryTheory CategoryTheory.Limits MonoidalCategory

universe w₂ w₁ w v u

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C] {G : Type w₁} [AddCommGroup G]
  {I : Type w₂} {V : I → C}

/-- A `k`-linear pivotal category `C` with basic data `D` on the objects `V i`, classes `𝒞 g` of
objects, for `g` in the abelian group `G`, a modified dimension `d` and a weight `b` is a *periodic
`X`-relative `G`-spherical category* with the class `T` of objects of the centre, the translations,
when the fields below hold. With the unit object as the only translation they are the conditions of
the state sum, as the theorem `isPeriodicRelativeSpherical_unit_iff` spells out.

The orbit of `V j` consists of the `V i` that are isomorphic to `E ⊗ V j` for a translation `E`. For
`g`, `g'` and `g + g'` outside `X` and `V i` of degree `g + g'` the number `b i` is the sum of the
`b j * b j' * dim Hom(V i, V j ⊗ V j')` over representatives `V j` of the finitely many orbits of
degree `g` and all `V j'` of degree `g'`, of which finitely many contribute; the dimension is that
of the multiplicity space `H(i*, j, j')` of the three simple objects.

See more: gpt-modified-6j-symbols p.25
See more: gpt-modified-6j-symbols p.26
See more: costantino-geer-patureau-surgery-non-semisimple p.23
Convention: the first source's notion, with its map `b`, up to translations: finitely many orbits replace the finite `I^g`. With the unit object as only translation it is that notion, with `I = I₀`. From the second source come the translations alone, in the centre: no ribbon structure or pairing. -/
structure IsPeriodicRelativeSpherical [MonoidalPreadditive C] [MonoidalLinear k C]
    (D : FurtherTheory.BasicData k V) (𝒞 : G → ObjectProperty C) (X : Set G)
    (T : ObjectProperty (Center C)) (d : C → k) (b : I → k) : Prop where
  /-- The endomorphisms of the unit object are the scalars. -/
  unit_simple : ModifiedTrace.IsSimple k (𝟙_ C)
  /-- The family `𝒞` is a grading. -/
  grading : IsGrading 𝒞
  /-- The unit object has degree `0`. -/
  unit_mem : 𝒞 0 (𝟙_ C)
  /-- The set `X` is small and symmetric. -/
  small : IsSmallSymmetric X
  /-- The objects isomorphic to some `V i` form a trivalent-ambidextrous pair with `d`. -/
  isTrivalentAmbidextrous :
    FurtherTheory.IsTrivalentAmbidextrous k (fun W => ∃ i, Nonempty (W ≅ V i)) d
  /-- An object of a degree outside `X` is a direct sum of finitely many `V i` of that degree. -/
  exists_bicone : ∀ g : G, g ∉ X → ∀ W : C, 𝒞 g W →
    ∃ (n : ℕ) (s : Fin n → {i | 𝒞 g (V i)}) (b : Bicone fun q => V (s q)),
      b.pt = W ∧ Nonempty b.IsBilimit
  /-- The modified dimension of the `V i` of a degree outside `X` is not zero. -/
  dim_ne_zero : ∀ g : G, g ∉ X → ∀ i, 𝒞 g (V i) → d (V i) ≠ 0
  /-- The translations are the objects of a free realisation of an abelian group, of degree `0`. -/
  exists_realization : ∃ (Z : Type) (_ : AddCommGroup Z) (ε : Z → Center C),
    IsCentralRealization ε ∧ T = .ofObj ε ∧ ∀ t, 𝒞 0 (ε t).1
  /-- The objects of an orbit have the same modified dimension. -/
  dim_translate : ∀ i j E, T E → Nonempty (V i ≅ E.1 ⊗ V j) → d (V i) = d (V j)
  /-- The objects of an orbit have the same weight. -/
  weight_translate : ∀ i j E, T E → Nonempty (V i ≅ E.1 ⊗ V j) → b i = b j
  /-- Dual objects have the same weight. -/
  weight_star : ∀ i, b (D.star i) = b i
  /-- Finitely many `V j` represent the orbits of a degree outside `X`, and the weight is
  multiplicative. -/
  exists_representatives : ∃ s : G → Finset I, ∀ g, g ∉ X →
    (∀ j ∈ s g, 𝒞 g (V j)) ∧
    (∀ i, 𝒞 g (V i) → ∃! j, j ∈ s g ∧ ∃ E, T E ∧ Nonempty (V i ≅ E.1 ⊗ V j)) ∧
    ∀ g', g' ∉ X → g + g' ∉ X → ∀ i, 𝒞 (g + g') (V i) →
      b i = ∑ j ∈ s g, ∑ᶠ j' : {j' | 𝒞 g' (V j')},
        b j * b j' * (Module.finrank k (V i ⟶ V j ⊗ V j') : k)

end RelativeModular
