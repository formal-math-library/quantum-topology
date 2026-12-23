/-
Tests for free local modules.
-/
import Canon.Lemmas.Links3.TensorCat.SquareAlgebra
import Canon.Lemmas.TensorCat.LocalModule.FreeFunctor
import Canon.Lemmas.TensorCat.ToricRep
import Canon.Published.LocalModule.Inclusion
import Canon.Published2.FreeModule.Functor
import Canon.Published3.TensorCat.FreeLocalModule
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Tests for `Published3.freeLocalModule`

* The functor is defined on an object exactly when its free module is local.  In the toric code
  this fails for the magnetic line and the charge algebra.
* Module maps from the free module on `X` are morphisms from `X`.  If every object centralizes the
  algebra, the free module functor is left adjoint to the forgetful functor.
* Over a field the dimension of a free module is the product of the dimensions.
* Over the algebra `k × k` the first factor is a module of odd dimension, so it is not free. It is a
  retract of the free module on `k`, by `c ↦ c ⊗ (1, 0)`.
-/

namespace Published3.FreeLocalModuleSanity

open CategoryTheory MonoidalCategory MonObj TensorCat TensorProduct

universe v u

section Braided

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C] (A : C)

/-- The functor is defined on the objects that centralize `A`. -/
theorem centralizer_singleton_iff (X : C) : centralizer (.singleton A) X ↔ Centralize X A :=
  ⟨fun h => h A ⟨()⟩, fun h _ ⟨_⟩ => h⟩

variable [MonObj A] [IsCommMonObj A]

/-- Defining property of the source. The free module on `X` is local exactly when the functor is
defined on `X`. -/
theorem isLocal_free_iff (X : C) :
    RightMod.isLocal A (RightMod.free A X) ↔ centralizer (.singleton A) X := by
  refine ⟨fun h => (centralizer_singleton_iff A X).2 ?_,
    fun h => LocalMod.free_act_local A X (h A ⟨()⟩)⟩
  have h' := congrArg (((ρ_ X).inv ≫ X ◁ η[A]) ▷ A ≫ ·) h
  change _ ≫ (β_ (X ⊗ A) A).hom ≫ (β_ A (X ⊗ A)).hom ≫ (α_ X A A).hom ≫ X ◁ μ[A] =
    _ ≫ (α_ X A A).hom ≫ X ◁ μ[A] at h'
  rwa [BraidedCategory.braiding_naturality_left_assoc,
    BraidedCategory.braiding_naturality_right_assoc, LocalMod.unit_whiskerRight_mul,
    Category.comp_id] at h'

/-- Among all right modules, local or not, it is the free module functor of `A`. -/
theorem freeLocalModule_comp_inclusion :
    freeLocalModule A ⋙ Published.LocalModule.inclusion A =
      (centralizer (.singleton A)).ι ⋙ Published2.FreeModule.free A :=
  rfl

/-- Defining property of the source. A module map from the free module on `X` is a morphism from
`X` to the underlying object, by composition with the unit of `A`. -/
theorem bijective_unit_comp (X : (centralizer (.singleton A)).FullSubcategory) (N : LocalMod A) :
    Function.Bijective fun f : (freeLocalModule A).obj X ⟶ N =>
      (ρ_ X.obj).inv ≫ X.obj ◁ η[A] ≫ f.1 := by
  have e (f : (freeLocalModule A).obj X ⟶ N) : (ρ_ X.obj).inv ≫ X.obj ◁ η[A] ≫ f.1 =
      LocalMod.freeGen X.obj (X.property A ⟨()⟩) ≫ f.1 :=
    (Category.assoc _ _ _).symm
  refine ⟨fun f g h => LocalMod.free_hom_ext (X.property A ⟨()⟩) ?_,
    fun g => ⟨LocalMod.freeDesc (X.property A ⟨()⟩) N g, ?_⟩⟩
  · exact (e f).symm.trans (h.trans (e g))
  · exact (e _).trans (LocalMod.freeGen_freeDesc _ N g)

variable {A} (hA : ∀ X : C, centralizer (.singleton A) X)

/-- If every object centralizes `A`, then the free module functor is defined on all of `C`. It is
left adjoint to the forgetful functor. -/
theorem nonempty_adjunction :
    Nonempty (ObjectProperty.lift _ (𝟭 C) hA ⋙ freeLocalModule A ⊣ LocalMod.forget A) :=
  ⟨Adjunction.mkOfHomEquiv
    { homEquiv X N :=
        { toFun f := LocalMod.freeGen X (hA X A ⟨()⟩) ≫ f.1
          invFun g := LocalMod.freeDesc (hA X A ⟨()⟩) N g
          left_inv f := (LocalMod.eq_freeDesc (hA X A ⟨()⟩) f).symm
          right_inv g := LocalMod.freeGen_freeDesc (hA X A ⟨()⟩) N g }
      homEquiv_naturality_left_symm f g := Subtype.ext (comp_whiskerRight_assoc f g A _)
      homEquiv_naturality_right _ _ := (Category.assoc _ _ _).symm }⟩

/-- The library's free module functor of a functor `G : D ⥤ C` with values that centralize `A` is
its composite with the free module functor. -/
theorem lift_comp_freeLocalModule {D : Type u} [Category.{v} D] (G : D ⥤ C)
    (hG : ∀ d, centralizer (.singleton A) (G.obj d)) :
    ObjectProperty.lift _ G hG ⋙ freeLocalModule A =
      LocalMod.freeFunctor G fun d => hG d A ⟨()⟩ :=
  rfl

end Braided

/-- Value on an example. For the charge algebra of the toric code the functor is defined on the
electric line and not on the magnetic line. -/
theorem centralizer_chargeAlg : centralizer (.singleton ToricRep.chargeAlg) ToricRep.e ∧
    ¬ centralizer (.singleton ToricRep.chargeAlg) ToricRep.m :=
  ⟨(centralizer_singleton_iff _ _).2 ToricRep.braiding_e_chargeAlg,
    fun h => ToricRep.braiding_m_chargeAlg_ne ((centralizer_singleton_iff _ _).1 h)⟩

/-- Value on an example. Over a field the dimension of a free module is the product of the
dimensions. -/
theorem finrank_freeLocalModule {k : Type} [Field k] (A : ModuleCat.{0} k) [MonObj A]
    [IsCommMonObj A] (V : (centralizer (.singleton A)).FullSubcategory) :
    Module.finrank k ((freeLocalModule A).obj V).X =
      Module.finrank k V.obj * Module.finrank k A :=
  Module.finrank_tensorProduct

/-- A local module over a separable algebra of modules is embedded in the free module by
`m ↦ ∑ m p_j ⊗ q_j`, where the sum of the `p_j ⊗ q_j` is the image of the unit. -/
theorem localModRetractFree_i_apply {R : Type u} [CommRing R] {A : ModuleCat.{u} R} [MonObj A]
    [IsCommMonObj A] (s : A ⟶ A ⊗ A) (hs : s ≫ μ[A] = 𝟙 A)
    (hl : A ◁ s ≫ (α_ A A A).inv ≫ μ[A] ▷ A = μ[A] ≫ s)
    (hr : s ▷ A ≫ (α_ A A A).hom ≫ A ◁ μ[A] = μ[A] ≫ s) (M : LocalMod A) (h : Centralize M.X A)
    {ι : Type*} (J : Finset ι) (p q : ι → A)
    (hpq : s.hom (η[A].hom (1 : R)) = ∑ j ∈ J, p j ⊗ₜ[R] q j) (m : M.X) :
    (localModRetractFree s hs hl hr M h).i.1.hom m =
      ∑ j ∈ J, M.act.hom (m ⊗ₜ[R] p j) ⊗ₜ[R] q j := by
  change (M.act ▷ A).hom ((α_ M.X A A).inv.hom (m ⊗ₜ[R] s.hom (η[A].hom (1 : R)))) = _
  rw [hpq, TensorProduct.tmul_sum, map_sum, map_sum]
  rfl

section Square

open SquareAlgebra

attribute [local instance] moduleMonObj isCommMonObj_square

variable (k : Type) [Field k]

/-- Every vector space centralizes every other. -/
theorem centralize_moduleCat (V W : ModuleCat.{0} k) : Centralize V W :=
  SymmetricCategory.symmetry V W

/-- The first factor of `k × k` is not a free module. -/
theorem isEmpty_firstFactor_iso_free
    (V : (centralizer (.singleton (square k))).FullSubcategory) :
    IsEmpty (firstFactor k ≅ (freeLocalModule (square k)).obj V) := by
  refine ⟨fun e => ?_⟩
  have h := ((LocalMod.forget _).mapIso e).toLinearEquiv.finrank_eq
  have h₁ : Module.finrank k k = Module.finrank k V.obj * Module.finrank k (k × k) :=
    h.trans (finrank_freeLocalModule (square k) V)
  rw [Module.finrank_prod, Module.finrank_self] at h₁
  lia

/-- The first factor of `k × k` is a retract of the free module on `k`. -/
theorem nonempty_retract_firstFactor : Nonempty (Retract (firstFactor k)
    ((freeLocalModule (square k)).obj
      ⟨ModuleCat.of k k, fun W _ => centralize_moduleCat k _ W⟩)) :=
  ⟨localModRetractFree (diagonal k) (diagonal_mul k) (diagonal_mul_left k) (diagonal_mul_right k)
    (firstFactor k) (centralize_moduleCat k _ _)⟩

/-- Value on an example. The first factor of `k × k` is embedded in the free module on `k` by
`c ↦ c ⊗ (1, 0)`. -/
theorem localModRetractFree_firstFactor (c : k) :
    (localModRetractFree (diagonal k) (diagonal_mul k) (diagonal_mul_left k) (diagonal_mul_right k)
      (firstFactor k) (centralize_moduleCat k _ _)).i.1.hom c = c ⊗ₜ[k] ((1, 0) : k × k) := by
  refine (localModRetractFree_i_apply (diagonal k) _ _ _ (firstFactor k) _ Finset.univ
    ![((1, 0) : k × k), (0, 1)] ![((1, 0) : k × k), (0, 1)] ?_ c).trans ?_
  · have h : (η[square k]).hom (1 : k) = ((1, 1) : k × k) := map_one (algebraMap k (k × k))
    rw [h, diagonal_apply, Fin.sum_univ_two]
    simp
  · rw [Fin.sum_univ_two]
    change (c * 1) ⊗ₜ[k] ((1, 0) : k × k) + (c * 0) ⊗ₜ[k] ((0, 1) : k × k) = _
    rw [_root_.mul_one, mul_zero, TensorProduct.zero_tmul, add_zero]

end Square

end Published3.FreeLocalModuleSanity
