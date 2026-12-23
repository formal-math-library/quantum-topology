/-
Finite-dimensional complex Hilbert spaces as a symmetric fusion category with an adjoint.
-/
import Canon.Lemmas.TensorCat.Equivalence.Tensor
import Canon.Lemmas.TensorCat.VecFusion
import Canon.TensorCat.Centralizer
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.TensorProduct
import Mathlib.CategoryTheory.Monoidal.Transport

/-!
# Finite-dimensional Hilbert spaces

The category `TensorCat.FdHilb` has the finite-dimensional complex inner product spaces as
objects and all linear maps as morphisms.  Its tensor product is the tensor product of vector
spaces with Mathlib's inner product `⟪a ⊗ b, c ⊗ d⟫ = ⟪a, c⟫ * ⟪b, d⟫`, and its braiding
exchanges the two factors.  Forgetting the inner products is a braided equivalence with the
category of finite-dimensional vector spaces, so `FdHilb` is a fusion category over `ℂ`.

What the inner products add is the adjoint `TensorCat.FdHilb.adjoint` of a linear map.  It
is conjugate-linear, reverses composition, is an involution, is positive, commutes with
tensor products, and turns the associator, the unitors and the braiding into their inverses:
these are isometries.  Every object is a direct sum of copies of the unit object, so every
transparent object is one and the Müger centre is trivial.

## Main definitions

* `TensorCat.FdHilb`: the category of finite-dimensional complex Hilbert spaces.
* `TensorCat.FdHilb.forget`: the functor to finite-dimensional vector spaces.
* `TensorCat.FdHilb.adjoint`: the adjoint of a morphism, as a conjugate-linear map.

## Main results

* `TensorCat.FdHilb.isBraidedEquivalent_fgModuleCat` and the instance `IsFusion ℂ FdHilb`.
* `TensorCat.FdHilb.adjoint_inner_left`: the adjoint is the Hilbert space adjoint.
* `TensorCat.FdHilb.adjoint_comp`, `TensorCat.FdHilb.adjoint_adjoint`,
  `TensorCat.FdHilb.eq_zero_of_adjoint_comp_self`, `TensorCat.FdHilb.adjoint_tensorHom`,
  `TensorCat.FdHilb.adjoint_associator_hom`, `TensorCat.FdHilb.adjoint_leftUnitor_hom`,
  `TensorCat.FdHilb.adjoint_rightUnitor_hom`, `TensorCat.FdHilb.adjoint_braiding_hom`.
* `TensorCat.FdHilb.hasTrivialMugerCenter`.
-/

noncomputable section

namespace TensorCat

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open scoped TensorProduct

/-- A finite-dimensional complex Hilbert space: a type with the structure of a complex inner
product space of finite dimension.  These are the objects of a category whose morphisms are
all linear maps. -/
structure FdHilb where
  /-- The underlying type of vectors. -/
  carrier : Type
  [normedAddCommGroup : NormedAddCommGroup carrier]
  [innerProductSpace : InnerProductSpace ℂ carrier]
  [finiteDimensional : FiniteDimensional ℂ carrier]

namespace FdHilb

instance : CoeSort FdHilb Type :=
  ⟨carrier⟩

instance (X : FdHilb) : NormedAddCommGroup X :=
  X.normedAddCommGroup

instance (X : FdHilb) : InnerProductSpace ℂ X :=
  X.innerProductSpace

instance (X : FdHilb) : FiniteDimensional ℂ X :=
  X.finiteDimensional

/-- The morphisms of finite-dimensional Hilbert spaces are the linear maps; composition is
composition of maps. -/
instance : Category FdHilb where
  Hom X Y := X →ₗ[ℂ] Y
  id _ := LinearMap.id
  comp f g := g ∘ₗ f

/-- A morphism of finite-dimensional Hilbert spaces is a function on vectors. -/
instance (X Y : FdHilb) : FunLike (X ⟶ Y) X Y :=
  inferInstanceAs (FunLike (X →ₗ[ℂ] Y) X Y)

instance : Preadditive FdHilb where
  homGroup X Y := inferInstanceAs (AddCommGroup (X →ₗ[ℂ] Y))
  add_comp _ _ _ f f' g := LinearMap.comp_add f f' g
  comp_add _ _ _ f g g' := LinearMap.add_comp f g' g

instance : Linear ℂ FdHilb where
  homModule X Y := inferInstanceAs (Module ℂ (X →ₗ[ℂ] Y))
  smul_comp _ _ _ r f g := LinearMap.comp_smul g r f
  comp_smul _ _ _ f r g := LinearMap.smul_comp r g f

/-- A linear equivalence of finite-dimensional Hilbert spaces, isometric or not, is an
isomorphism in the category. -/
def isoOfLinearEquiv {X Y : FdHilb} (e : X ≃ₗ[ℂ] Y) : X ≅ Y where
  hom := e.toLinearMap
  inv := e.symm.toLinearMap
  hom_inv_id := e.symm_comp
  inv_hom_id := e.comp_symm

/-- The tensor product of finite-dimensional Hilbert spaces is the tensor product of vector
spaces with the inner product `⟪a ⊗ b, c ⊗ d⟫ = ⟪a, c⟫ * ⟪b, d⟫`; the unit object is `ℂ`,
and the associator and the unitors are those of the tensor product of vector spaces. -/
instance : MonoidalCategoryStruct FdHilb where
  tensorObj X Y := ⟨X ⊗[ℂ] Y⟩
  whiskerLeft X _ _ f := f.lTensor X
  whiskerRight f Y := f.rTensor Y
  tensorHom f g := TensorProduct.map f g
  tensorUnit := ⟨ℂ⟩
  associator X Y Z := isoOfLinearEquiv (TensorProduct.assoc ℂ X Y Z)
  leftUnitor X := isoOfLinearEquiv (TensorProduct.lid ℂ X)
  rightUnitor X := isoOfLinearEquiv (TensorProduct.rid ℂ X)

/-- The functor from finite-dimensional Hilbert spaces to finite-dimensional vector spaces
that forgets the inner product. -/
def forget : FdHilb ⥤ FGModuleCat.{0} ℂ where
  obj X := FGModuleCat.of ℂ X
  map f := FGModuleCat.ofHom f

instance : forget.Faithful where
  map_injective h := congrArg (fun f => f.hom.hom) h

instance : forget.Full where
  map_surjective f := ⟨f.hom.hom, rfl⟩

instance : forget.Additive where

instance : forget.Linear ℂ where

/-- Every finite-dimensional vector space carries an inner product: a basis identifies it
with a Euclidean space. -/
instance : forget.EssSurj where
  mem_essImage V := by
    let e : EuclideanSpace ℂ (Fin (Module.finrank ℂ V)) ≃ₗ[ℂ] V :=
      (WithLp.linearEquiv 2 ℂ (Fin (Module.finrank ℂ V) → ℂ)).trans
        (Module.finBasis ℂ V).equivFun.symm
    exact ⟨⟨EuclideanSpace ℂ (Fin (Module.finrank ℂ V))⟩, ⟨e.toFGModuleCatIso⟩⟩

instance : forget.IsEquivalence where

/-- The forgetful functor commutes with tensor products on the nose: the comparison
isomorphisms are identities. -/
def forgetInducingData : Monoidal.InducingFunctorData forget where
  μIso _ _ := Iso.refl _
  whiskerLeft_eq _ _ _ _ := rfl
  whiskerRight_eq _ _ := rfl
  tensorHom_eq _ _ := rfl
  εIso := Iso.refl _
  associator_eq _ _ _ := FGModuleCat.hom_ext (TensorProduct.ext_threefold fun _ _ _ => rfl)
  leftUnitor_eq _ := FGModuleCat.hom_ext (TensorProduct.ext' fun _ _ => rfl)
  rightUnitor_eq _ := FGModuleCat.hom_ext (TensorProduct.ext' fun _ _ => rfl)

/-- Finite-dimensional Hilbert spaces form a monoidal category: the axioms hold because
they hold for vector spaces. -/
instance : MonoidalCategory FdHilb :=
  Monoidal.induced forget forgetInducingData

instance : forget.Monoidal :=
  Monoidal.fromInducedMonoidal forget forgetInducingData

/-- The braiding of finite-dimensional Hilbert spaces exchanges the two tensor factors. -/
instance : BraidedCategory FdHilb :=
  .ofFaithful forget (fun X Y => isoOfLinearEquiv (TensorProduct.comm ℂ X Y))
    (fun _ _ => FGModuleCat.hom_ext (TensorProduct.ext' fun _ _ => rfl))

instance : forget.Braided where
  braided _ _ := FGModuleCat.hom_ext (TensorProduct.ext' fun _ _ => rfl)

instance : SymmetricCategory FdHilb :=
  .ofFaithful forget

/-- Forgetting the inner products is a braided equivalence of the category of
finite-dimensional Hilbert spaces with the category of finite-dimensional vector spaces. -/
theorem isBraidedEquivalent_fgModuleCat : IsBraidedEquivalent ℂ FdHilb (FGModuleCat.{0} ℂ) :=
  ⟨forget, inferInstance, IsTensorFunctor.of_isEquivalence forget, inferInstance⟩

/-- Finite-dimensional Hilbert spaces form a fusion category over `ℂ`, because
finite-dimensional vector spaces do. -/
instance : IsFusion ℂ FdHilb :=
  isBraidedEquivalent_fgModuleCat.isTensorEquivalent.isFusion_iff.2 fgModuleCat_isFusion

/-- The adjoint `f†` of a morphism of finite-dimensional Hilbert spaces, as a
conjugate-linear map of morphism spaces: Mathlib's `LinearMap.adjoint`. -/
def adjoint {X Y : FdHilb} : (X ⟶ Y) →ₛₗ[starRingEnd ℂ] (Y ⟶ X) :=
  (LinearMap.adjoint : (X →ₗ[ℂ] Y) ≃ₗ⋆[ℂ] (Y →ₗ[ℂ] X)).toLinearMap

/-- The adjoint is the Hilbert space adjoint: `⟪f† y, x⟫ = ⟪y, f x⟫`. -/
theorem adjoint_inner_left {X Y : FdHilb} (f : X ⟶ Y) (x : X) (y : Y) :
    inner ℂ (adjoint f y) x = inner ℂ y (f x) :=
  LinearMap.adjoint_inner_left f x y

/-- The adjoint is the Hilbert space adjoint: `⟪x, f† y⟫ = ⟪f x, y⟫`. -/
theorem adjoint_inner_right {X Y : FdHilb} (f : X ⟶ Y) (x : X) (y : Y) :
    inner ℂ x (adjoint f y) = inner ℂ (f x) y :=
  LinearMap.adjoint_inner_right f x y

/-- The adjoint reverses composition. -/
theorem adjoint_comp {X Y Z : FdHilb} (f : X ⟶ Y) (g : Y ⟶ Z) :
    adjoint (f ≫ g) = adjoint g ≫ adjoint f :=
  LinearMap.adjoint_comp g f

/-- The adjoint is an involution. -/
theorem adjoint_adjoint {X Y : FdHilb} (f : X ⟶ Y) : adjoint (adjoint f) = f :=
  LinearMap.adjoint_adjoint f

/-- The adjoint is positive: if `f ∘ f† = 0` then `f = 0`, because
`⟪f† y, f† y⟫ = ⟪f (f† y), y⟫`. -/
theorem eq_zero_of_adjoint_comp_self {X Y : FdHilb} (f : X ⟶ Y) (h : adjoint f ≫ f = 0) :
    f = 0 := by
  have key : ∀ g : X →ₗ[ℂ] Y, g ∘ₗ LinearMap.adjoint g = 0 → g = 0 := by
    intro g hg
    have h0 : LinearMap.adjoint g = 0 := by
      refine LinearMap.ext fun y => ?_
      have h1 : g (LinearMap.adjoint g y) = 0 := LinearMap.congr_fun hg y
      have h2 : inner ℂ (LinearMap.adjoint g y) (LinearMap.adjoint g y) = 0 := by
        rw [LinearMap.adjoint_inner_left, h1, inner_zero_right]
      exact inner_self_eq_zero.1 h2
    have h3 := LinearMap.adjoint_adjoint g
    rw [h0, map_zero] at h3
    exact h3.symm
  exact key f h

/-- The adjoint of a tensor product of morphisms is the tensor product of the adjoints. -/
theorem adjoint_tensorHom {W X Y Z : FdHilb} (f : W ⟶ X) (g : Y ⟶ Z) :
    adjoint (f ⊗ₘ g) = adjoint f ⊗ₘ adjoint g :=
  TensorProduct.adjoint_map f g

/-- The associator is unitary: it is an isometry, so its adjoint is its inverse. -/
theorem adjoint_associator_hom (X Y Z : FdHilb) : adjoint (α_ X Y Z).hom = (α_ X Y Z).inv :=
  (TensorProduct.assocIsometry ℂ X Y Z).adjoint_toLinearMap_eq_symm

/-- The left unitor is unitary: its adjoint is its inverse. -/
theorem adjoint_leftUnitor_hom (X : FdHilb) : adjoint (λ_ X).hom = (λ_ X).inv :=
  (TensorProduct.lidIsometry ℂ X).adjoint_toLinearMap_eq_symm

/-- The right unitor is unitary: its adjoint is its inverse. -/
theorem adjoint_rightUnitor_hom (X : FdHilb) : adjoint (ρ_ X).hom = (ρ_ X).inv :=
  (TensorProduct.ridIsometry ℂ X).adjoint_toLinearMap_eq_symm

/-- The braiding is unitary: its adjoint is its inverse. -/
theorem adjoint_braiding_hom (X Y : FdHilb) : adjoint (β_ X Y).hom = (β_ X Y).inv :=
  (TensorProduct.commIsometry ℂ X Y).adjoint_toLinearMap_eq_symm

/-- The bicone that exhibits a finite-dimensional Hilbert space `X` as the direct sum of
`finrank ℂ X` copies of the unit object: the inclusions send `1` to the vectors of a basis
and the projections are the coordinate functionals. -/
def basisBicone (X : FdHilb) : Bicone (fun _ : Fin (Module.finrank ℂ X) => 𝟙_ FdHilb) where
  pt := X
  π i := (Module.finBasis ℂ X).coord i
  ι i := LinearMap.toSpanSingleton ℂ X (Module.finBasis ℂ X i)
  ι_π i j := by
    by_cases h : i = j
    · subst h
      rw [dif_pos rfl]
      refine LinearMap.ext_ring ?_
      change (Module.finBasis ℂ X).coord i
        (LinearMap.toSpanSingleton ℂ X (Module.finBasis ℂ X i) 1) = 1
      simp
    · rw [dif_neg h]
      refine LinearMap.ext_ring ?_
      change (Module.finBasis ℂ X).coord j
        (LinearMap.toSpanSingleton ℂ X (Module.finBasis ℂ X i) 1) = 0
      simp [Finsupp.single_eq_of_ne (Ne.symm h)]

/-- The projections of the basis bicone followed by its inclusions sum to the identity: a
vector is the sum of its coordinates times the basis vectors. -/
theorem basisBicone_total (X : FdHilb) :
    ∑ j, (basisBicone X).π j ≫ (basisBicone X).ι j = 𝟙 X := by
  have h : (∑ j, LinearMap.toSpanSingleton ℂ X (Module.finBasis ℂ X j) ∘ₗ
      (Module.finBasis ℂ X).coord j) = LinearMap.id := by
    refine LinearMap.ext fun x => ?_
    simp only [LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.toSpanSingleton_apply,
      Module.Basis.coord_apply, LinearMap.id_apply]
    exact (Module.finBasis ℂ X).sum_repr x
  exact h

/-- Every finite-dimensional Hilbert space is a direct sum of finitely many copies of the
unit object. -/
theorem exists_bicone_unit (X : FdHilb) :
    ∃ (n : ℕ) (b : Bicone (fun _ : Fin n => 𝟙_ FdHilb)),
      Nonempty b.IsBilimit ∧ Nonempty (X ≅ b.pt) :=
  ⟨_, basisBicone X, ⟨isBilimitOfTotal _ (basisBicone_total X)⟩, ⟨Iso.refl _⟩⟩

/-- The Müger centre of the category of finite-dimensional Hilbert spaces is trivial: every
object, transparent or not, is a direct sum of copies of the unit object. -/
theorem hasTrivialMugerCenter : HasTrivialMugerCenter FdHilb :=
  fun X _ => exists_bicone_unit X

end FdHilb

end TensorCat
