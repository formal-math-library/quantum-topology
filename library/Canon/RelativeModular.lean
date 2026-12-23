/-
Relative modular categories: ribbon categories graded by an abelian group that are modular
away from a small set of degrees.
-/
import Canon.RelativeModular.SmallSet
import Canon.RelativeModular.Grading
import Canon.ModifiedTrace
import Mathlib.CategoryTheory.Monoidal.Discrete
import Mathlib.CategoryTheory.Preadditive.Projective.Basic
import Mathlib.CategoryTheory.Limits.Shapes.Biproducts

/-!
# Relative modular categories

A ribbon category `C`, linear over a field `k`, is *modular relative to* a grading `𝒞` by an
abelian group `G`, a small symmetric set `X` of degrees and a realisation `σ` of a second abelian
group `Z` (the periodicity group) by invertible objects of degree `0`, when it is semisimple in
every degree outside `X`, with simple objects that form finitely many orbits under `σ`, it carries
a non-zero trace on the ideal of projective objects, and the circles coloured by the resulting
Kirby colours `Ω_h = ∑ d(V_l) V_l` cut the objects `V_i ⊗ V_j^*` down to the unit object.

The dual of `V` is Mathlib's right dual `Vᘁ`, with coevaluation `η_ V Vᘁ : 𝟙_ C ⟶ V ⊗ Vᘁ`; the
twist is an explicit argument `θ : 𝟭 C ≅ 𝟭 C`, as in `TensorCat.IsRibbon`.

## Main definitions

* `RelativeModular.encircle θ U W`: the endomorphism of `W` given by a circle coloured `U`
  around a strand coloured `W`.
* `RelativeModular.IsDeRenziRelativeModular k θ 𝒞 X σ`: the category is modular relative to `𝒞`,
  `X` and `σ`, in the sense of De Renzi.
-/

namespace RelativeModular

open CategoryTheory CategoryTheory.Limits MonoidalCategory

universe w₂ w₁ w v u

section Encircle

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C]

/-- The endomorphism of `W` drawn as a strand coloured `W` surrounded by a circle coloured `U`:
the right partial trace with respect to `U` of the double braiding
`c_{U,W} ∘ c_{W,U} : W ⊗ U ⟶ W ⊗ U`. -/
def encircle (θ : 𝟭 C ≅ 𝟭 C) (U W : C) : W ⟶ W :=
  ModifiedTrace.rightPartialTrace θ U ((β_ W U).hom ≫ (β_ U W).hom)

end Encircle

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C] {G : Type w₁} [AddCommGroup G]
  {Z : Type w₂} [AddCommGroup Z]

/-- The `k`-linear braided category with duals `C`, with twist `θ`, is *modular relative to* the
classes `𝒞 g` of objects indexed by the abelian group `G`, the set `X` of degrees and the objects
`σ t` indexed by the abelian group `Z`, in De Renzi's sense: `θ` is a ribbon structure, the unit
object is simple, `𝒞` a grading, `σ` a free realisation of `Z` in degree `0` with trivial twist,
braided with degree `g` by scalars `ψ (g, t)`; `X` is small and symmetric; the degrees `g ∉ X` are
semisimple, not all without simple objects, with finitely many projective representatives `S g i`,
of epic evaluation, of the `σ`-orbits of simple objects; the projective objects carry a non-zero
trace, `d(P)` is that of `id_P`, and `d(S g i) ≠ 0`; for some `ζ ≠ 0` and all `g, h ∉ X` the sum
over `l` of `d(S h l)` times the circle coloured `S h l` around `S g i ⊗ (S g j)^*` is `0` for
`i ≠ j` and `ζ / d(S g i)` times evaluation followed by coevaluation for `i = j`. Then `Δ₊` and `Δ₋`
of the older definition are not zero:
`RelativeModular.IsDeRenziRelativeModular.exists_stabilisation_ne_zero`.

Convention: De Renzi's form, with regular (epic evaluation) simple projective `V_i`; the older one of Costantino, Geer and Patureau-Mirand asks `qdim (σ t) = 1`, an ambidextrous pair and `Δ₊Δ₋ ≠ 0` for trivial twists, trace and `ζ`; `Δ₊Δ₋ ≠ 0` needs a simple object off `X`, required here; `G` is additive.

See more: De Renzi, Non-semisimple extended topological quantum field theories, relative modular categories -/
structure IsDeRenziRelativeModular [MonoidalPreadditive C] [MonoidalLinear k C] (θ : 𝟭 C ≅ 𝟭 C)
    (𝒞 : G → ObjectProperty C) (X : Set G) (σ : Z → C) : Prop where
  /-- The set `X` is symmetric and small. -/
  small : IsSmallSymmetric X
  /-- The family `𝒞` is a grading. -/
  grading : IsGrading 𝒞
  /-- The automorphism `θ` is a ribbon structure. -/
  ribbon : TensorCat.IsRibbon θ
  /-- The endomorphisms of the unit object are the scalars. -/
  unit_simple : ModifiedTrace.IsSimple k (𝟙_ C)
  /-- Every object is a direct sum of finitely many homogeneous objects. -/
  exists_decomposition : ∀ V : C, ∃ (n : ℕ) (g : Fin n → G) (W : Fin n → C) (b : Bicone W),
    b.pt = V ∧ Nonempty b.IsBilimit ∧ ∀ i, 𝒞 (g i) (W i)
  /-- The objects `σ t` are the values of a monoidal functor on the discrete monoidal category
  of the group `Z`. -/
  monoidal : Nonempty (Discrete.functor σ).Monoidal
  /-- The objects `σ t` have degree `0`. -/
  sigma_mem : ∀ t : Z, 𝒞 0 (σ t)
  /-- The twist of `σ t` is the identity. -/
  sigma_twist : ∀ t : Z, θ.hom.app (σ t) = 𝟙 (σ t)
  /-- The realisation is free: tensoring a simple object with `σ t`, `t ≠ 0`, gives a simple
  object that is not isomorphic to it. -/
  sigma_free : ∀ t : Z, t ≠ 0 → ∀ V : C, ModifiedTrace.IsSimple k V →
    ModifiedTrace.IsSimple k (σ t ⊗ V) ∧ IsEmpty (σ t ⊗ V ≅ V)
  /-- The double braiding with `σ t` is a scalar on homogeneous objects, given by a pairing of
  `G` and `Z`. -/
  exists_pairing : ∃ ψ : G → Z → kˣ,
    (∀ g h t, ψ (g + h) t = ψ g t * ψ h t) ∧ (∀ g s t, ψ g (s + t) = ψ g s * ψ g t) ∧
      ∀ (g : G) (V : C), 𝒞 g V → ∀ t : Z,
        (β_ V (σ t)).hom ≫ (β_ (σ t) V).hom = (ψ g t : k) • 𝟙 (V ⊗ σ t)
  /-- Outside `X` the homogeneous objects are direct sums of finitely many simple objects of
  the same degree, and non-isomorphic simple objects have no non-zero morphisms between them. -/
  generic_semisimple : ∀ g : G, g ∉ X →
    (∀ V : C, 𝒞 g V → ∃ (n : ℕ) (W : Fin n → C) (b : Bicone W),
      b.pt = V ∧ Nonempty b.IsBilimit ∧ ∀ i, 𝒞 g (W i) ∧ ModifiedTrace.IsSimple k (W i)) ∧
      ∀ V W : C, 𝒞 g V → 𝒞 g W → ModifiedTrace.IsSimple k V → ModifiedTrace.IsSimple k W →
        IsEmpty (V ≅ W) → ∀ f : V ⟶ W, f = 0
  /-- Some degree outside `X` has a simple object: the Kirby colours are not all empty. -/
  exists_generic_isSimple : ∃ g : G, g ∉ X ∧ ∃ V : C, 𝒞 g V ∧ ModifiedTrace.IsSimple k V
  /-- The trace on the projective objects, the representatives `S g i` of the orbits of simple
  objects, which are projective with an epimorphism as evaluation `(S g i)^* ⊗ S g i ⟶ 𝟙`, and
  the modularity parameter `ζ`. -/
  exists_trace : ∃ (t : ∀ P : (isProjective C).FullSubcategory, (P.obj ⟶ P.obj) →ₗ[k] k)
      (n : G → ℕ) (S : ∀ g : G, Fin (n g) → C) (hS : ∀ g i, isProjective C (S g i)) (ζ : k),
    ModifiedTrace.IsRightTrace θ (isProjective C) t ∧ t ≠ 0 ∧ ζ ≠ 0 ∧
      (∀ g : G, g ∉ X →
        (∀ i, 𝒞 g (S g i) ∧ ModifiedTrace.IsSimple k (S g i) ∧ Epi (ε_ (S g i) (S g i)ᘁ) ∧
          t ⟨S g i, hS g i⟩ (𝟙 (S g i)) ≠ 0) ∧
        ∀ V : C, 𝒞 g V → ModifiedTrace.IsSimple k V →
          ∃! i, ∃ z : Z, Nonempty (V ≅ σ z ⊗ S g i)) ∧
      (∀ g h : G, g ∉ X → h ∉ X → ∀ i : Fin (n g),
        ∑ l, t ⟨S h l, hS h l⟩ (𝟙 (S h l)) • encircle θ (S h l) (S g i ⊗ (S g i)ᘁ) =
          (ζ / t ⟨S g i, hS g i⟩ (𝟙 (S g i))) •
            (ModifiedTrace.twistedEvaluation θ (S g i) ≫ η_ (S g i) (S g i)ᘁ)) ∧
      ∀ g h : G, g ∉ X → h ∉ X → ∀ i j : Fin (n g), i ≠ j →
        ∑ l, t ⟨S h l, hS h l⟩ (𝟙 (S h l)) • encircle θ (S h l) (S g i ⊗ (S g j)ᘁ) = 0

end RelativeModular
