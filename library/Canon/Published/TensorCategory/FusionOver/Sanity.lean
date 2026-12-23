/-
Tests for fusion categories and braided fusion categories over a symmetric category.
-/
import Canon.Lemmas.Links.TensorCategory.FusionCategory
import Canon.Lemmas.TensorCat.CenterOfBraided
import Canon.Lemmas.TensorCat.SignRep
import Canon.Lemmas.TensorCat.VecFusion
import Canon.Published.TensorCategory.FusionOver
import Canon.StandardForms.GaloisSignature

/-!
# Tests for fusion categories over a symmetric category

* A symmetric fusion category is over itself, as a braided fusion category by the identity and as a
  fusion category by its embedding in its Drinfeld centre, which gives an object the half-braiding
  that is the braiding.
* The category of all vector spaces, which is not a fusion category, is not a braided fusion
  category over itself.
* The category of finite-dimensional vector spaces is neither a fusion category nor a braided fusion
  category over the representations of the group of order two: the functor that forgets the action
  is braided and faithful, but not full.
* The library has a narrower notion, where the image of `E` is the whole Müger centre; a braided
  fusion category over `E` in that sense is one.
-/

namespace Published.TensorCategory

namespace FusionOverSanity

open CategoryTheory MonoidalCategory Limits TensorCat

universe w v v₁ u u₁

section Braided

/-- Example. A symmetric fusion category is a braided fusion category over itself. -/
noncomputable def braidedSelf (k : Type w) [Field k] (E : Type u) [Category.{v} E] [Preadditive E]
    [Linear k E] [MonoidalCategory E] [SymmetricCategory E] [h : IsFusion k E] :
    BraidedFusionCategoryOver k E E where
  toFunctor := 𝟭 E
  obj_mem_mugerCenter := SymmetricCategory.symmetry
  isFusion := h

/-- Non-example. The category of all vector spaces is symmetric and the identity is a braided
embedding of it in its Müger centre, but it is not a fusion category. -/
theorem isEmpty_moduleCat (k : Type u) [Field k] :
    IsEmpty (BraidedFusionCategoryOver k (ModuleCat.{u} k) (ModuleCat.{u} k)) := by
  refine ⟨fun B => ?_⟩
  have h : Module.Finite k (ModuleCat.of k k ⟶ ModuleCat.of k (ℕ →₀ k)) :=
    B.isFusion.finite_hom _ _
  let e : (ModuleCat.of k k ⟶ ModuleCat.of k (ℕ →₀ k)) ≃ₗ[k] (k →ₗ[k] ℕ →₀ k) :=
    ModuleCat.homLinearEquiv
  have : Module.Finite k (ℕ →₀ k) :=
    Module.Finite.equiv (e.trans (LinearMap.ringLmapEquivSelf k k (ℕ →₀ k)))
  exact not_finite_iff_infinite.2 inferInstance (Module.Finite.finite_basis
    (Finsupp.basisSingleOne (R := k) (ι := ℕ)))

/-- Link. A functor that makes `C` a braided fusion category over `E` in the narrower sense of
`StandardForms.GaloisSignature.IsBraidedFusionOver`, where the image of `E` is the whole Müger
centre, is the embedding of a braided fusion category over `E`. -/
theorem exists_toFunctor_eq {k : Type w} [Field k] {E : Type u₁} [Category.{v₁} E] [Preadditive E]
    [Linear k E] [MonoidalCategory E] [SymmetricCategory E] {C : Type u} [Category.{v} C]
    [Preadditive C] [Linear k C] [MonoidalCategory C] [BraidedCategory C] (e : E ⥤ C) [e.Braided]
    (h : StandardForms.GaloisSignature.IsBraidedFusionOver k e) :
    ∃ B : BraidedFusionCategoryOver k E C, B.toFunctor = e :=
  have := h.additive
  have := h.linear
  have := h.full
  have := h.faithful
  ⟨{ toFunctor := e
     obj_mem_mugerCenter := fun X =>
      (mugerCenter_iff _).1 (h.essImage_eq.le _ (e.obj_mem_essImage X))
     isFusion := h.isFusion }, rfl⟩

end Braided

section Vec

attribute [local instance] Abelian.hasFiniteBiproducts
  BraidedCategory.rigidCategoryOfRightRigidCategory

/-- Finite-dimensional vector spaces form a fusion category. -/
local instance : IsFusionCategory ℂ (FGModuleCat.{0} ℂ) :=
  have := fgModuleCat_isFusion (k := ℂ)
  isFusionCategory_of_isFusion ℂ _

/-- Between two vector spaces that are not zero there is a morphism that is not zero. -/
theorem id_eq_zero_or (V W : FGModuleCat.{0} ℂ) (h : ∀ f : V ⟶ W, f = 0) : 𝟙 V = 0 ∨ 𝟙 W = 0 := by
  by_contra! hn
  obtain ⟨v, hv⟩ : ∃ v : V, v ≠ 0 := by
    by_contra! h0
    exact hn.1 (by ext v; simp [h0 v])
  obtain ⟨w, hw⟩ : ∃ w : W, w ≠ 0 := by
    by_contra! h0
    exact hn.2 (by ext v; simp [h0 v])
  obtain ⟨φ, hφ⟩ : ∃ φ : Module.Dual ℂ V, φ v ≠ 0 := by
    by_contra! h0
    exact hv ((Module.forall_dual_apply_eq_zero_iff ℂ v).1 h0)
  have h1 : φ v • w = 0 :=
    congrArg (fun f => f.hom.hom v) (h (FGModuleCat.ofHom (φ.smulRight w)))
  exact (smul_eq_zero.1 h1).elim hφ hw

/-- There is no full and faithful linear functor from the representations of the group of order
two to the finite-dimensional vector spaces: there is no non-zero morphism from the trivial
representation to the sign representation. -/
theorem not_full_faithful (F : FDRep ℂ ℤˣ ⥤ FGModuleCat.{0} ℂ) [F.PreservesZeroMorphisms] [F.Full]
    [F.Faithful] : False := by
  let L := characterLine (1 : ℤˣ →* ℂ)
  let L' := characterLine (intUnitsSign ℂ)
  have h0 (f : L ⟶ L') : f = 0 :=
    characterLine_hom_eq_zero (intUnitsSign_ne_one ℂ two_ne_zero).symm f
  have hs (χ : ℤˣ →* ℂ) (h : 𝟙 (F.obj (characterLine χ)) = 0) : False := by
    have := characterLine_simple χ
    refine id_nonzero (characterLine χ) (F.map_injective ?_)
    rw [CategoryTheory.Functor.map_id, h, Functor.map_zero]
  rcases id_eq_zero_or (F.obj L) (F.obj L') fun f => by
    rw [← F.map_preimage f, h0 (F.preimage f), Functor.map_zero] with h | h
  · exact hs _ h
  · exact hs _ h

/-- Non-example. The category of finite-dimensional vector spaces is not a fusion category over
the representations of the group of order two: it is equivalent to its Drinfeld centre. -/
theorem isEmpty_fdRep : IsEmpty (FusionCategoryOver ℂ (FDRep ℂ ℤˣ) (FGModuleCat.{0} ℂ)) := by
  refine ⟨fun S => ?_⟩
  have := isEquivalence_ofBraided (unitDetects_fgModuleCat.{0} ℂ)
  have : (Center.ofBraided (FGModuleCat.{0} ℂ) ⋙ Center.forget _).IsEquivalence :=
    inferInstanceAs (𝟭 (FGModuleCat.{0} ℂ)).IsEquivalence
  have := Functor.isEquivalence_of_comp_left (Center.ofBraided (FGModuleCat.{0} ℂ))
    (Center.forget _)
  have := S.full
  have := S.faithful
  exact not_full_faithful (S.toFunctor ⋙ Center.forget _)

/-- Non-example. The category of finite-dimensional vector spaces is not a braided fusion category
over the representations of the group of order two. -/
theorem isEmpty_braided_fdRep :
    IsEmpty (BraidedFusionCategoryOver ℂ (FDRep ℂ ℤˣ) (FGModuleCat.{0} ℂ)) := by
  refine ⟨fun B => ?_⟩
  have := B.full
  have := B.faithful
  exact not_full_faithful B.toFunctor

/-- The functor that forgets the action of the group makes the finite-dimensional vector spaces a
braided category over the representations of the group in the wide sense, which asks for no
embedding. -/
noncomputable def forgetAction : BraidedCategoryOver ℂ (FDRep ℂ ℤˣ) (FGModuleCat.{0} ℂ) where
  toFunctor := Action.forget _ _
  obj_mem_mugerCenter _ := SymmetricCategory.symmetry _

end Vec

section Self

attribute [local instance] Abelian.hasFiniteBiproducts

variable (k : Type w) [Field k] (E : Type u) [Category.{v} E] [Abelian E] [Linear k E]
  [MonoidalCategory E] [MonoidalPreadditive E] [MonoidalLinear k E] [RigidCategory E]
  [IsFusionCategory k E] [SymmetricCategory E]

/-- Example. A symmetric fusion category is a fusion category over itself. -/
noncomputable def self : FusionCategoryOver k E E where
  toFusionCategoryOverSymmetric := BraidedCategoryOver.toFusionCategoryOverSymmetric (k := k)
    { toFunctor := 𝟭 E
      obj_mem_mugerCenter := SymmetricCategory.symmetry : BraidedCategoryOver k E E }
  full := @Functor.Full.comp _ _ _ _ _ _ (𝟭 E) (Center.ofReverseBraided E) _
    (@TensorCat.full_ofBraided E _ _ (reverseBraiding E))
  faithful := @Functor.Faithful.comp _ _ _ _ _ _ (𝟭 E) (Center.ofReverseBraided E) _
    (@TensorCat.faithful_ofBraided E _ _ (reverseBraiding E))

/-- Value. The embedding of a symmetric fusion category in its Drinfeld centre gives an object the
half-braiding that is the braiding. -/
theorem halfBraiding_self (X U : E) : ((self k E).toFunctor.obj X).2.β U = β_ X U := by
  ext
  exact (Category.comp_id _).symm.trans
    ((Iso.inv_comp_eq _).2 (SymmetricCategory.symmetry U X).symm)

end Self

end FusionOverSanity

end Published.TensorCategory
