/-
Tests for the restriction of central algebras.
-/
import Canon.Lemmas.PrTensor.RegularCentral
import Canon.PrTensor.Cells.Sanity
import Canon.PrTensor.RegularAlgebra
import Canon.Published2.CentralAlg.Restriction

/-!
# Tests for the restriction of central algebras

Restriction is functorial in the braided tensor functor, and on the first factor it is the
composition of the central functor with it. The vector spaces are an algebra over the
representations of a group: a representation acts by its underlying vector space.
-/

namespace Published2.CentralAlgSanity

open CategoryTheory MonoidalCategory PrTensor Published2.CentralAlg Functor.LaxMonoidal

universe u

attribute [local instance] sectLMonoidal sectRMonoidal

/-! ### General properties -/

/-- A functor respects equations of composites. -/
theorem comp_map_comp_map {C D : Type*} [Category* C] [Category* D] (F : C ⥤ D) {a b b' c : C}
    {x : D} (u : x ⟶ F.obj a) {f : a ⟶ b} {g : b ⟶ c} {f' : a ⟶ b'} {g' : b' ⟶ c}
    (h : f ≫ g = f' ≫ g') : (u ≫ F.map f) ≫ F.map g = (u ≫ F.map f') ≫ F.map g' := by
  rw [Category.assoc, Category.assoc, ← F.map_comp, ← F.map_comp, h]

section General

variable {k : Type u} [Field k] {A A' A'' B : BrTensCat k} (C : PrTensor.CentralAlg A B)

/-- A central algebra is determined by its tensor category, its central functor and the unit
comparison and the tensorators of this functor. -/
theorem eq_of_functor {m : C.functor.Monoidal} {h c} (hε : m.ε = C.monoidal.ε)
    (hμ : ∀ X Y, m.μ X Y = C.monoidal.μ X Y) :
    @PrTensor.CentralAlg.mk k _ A B C.toTensCat C.functor m h c = C := by
  obtain rfl : m = C.monoidal := Functor.Monoidal.toLaxMonoidal_injective _
    (Functor.LaxMonoidal.ext hε (funext fun X => funext (hμ X)))
  rfl

/-- Property. On the first factor, the central functor of the restriction is the composite of `F`
and the central functor of the algebra, as a monoidal functor. -/
theorem exists_left_iso (F : A'.carrier ⥤ A.carrier) [F.Braided] (hF : IsCocontinuousLinear k F) :
    ∃ e : (restrictLeft C F hF).left ≅ F ⋙ C.left, NatTrans.IsMonoidal e.hom := by
  refine ⟨Iso.refl _, (Category.comp_id _).trans ?_, fun X Y => (Category.comp_id _).trans ?_⟩
  · refine comp_map_comp_map C.functor (ε C.functor) (Prod.ext ?_ rfl)
    exact (congrArg (ε F ≫ ·) (F.map_id _)).trans
      ((Category.comp_id _).trans (Category.id_comp _).symm)
  · refine (comp_map_comp_map C.functor (μ C.functor _ _) (Prod.ext ?_ ?_)).trans
      ((Category.id_comp _).symm.trans (congrArg (· ≫ _) (id_tensorHom_id _ _).symm))
    · exact (congrArg (μ F X Y ≫ ·) (F.map_id _)).trans
        ((Category.comp_id _).trans (Category.id_comp _).symm)
    · exact (Category.id_comp _).trans (Category.comp_id _).symm

/-- Property. On the second factor, restriction changes nothing up to isomorphism. -/
theorem nonempty_right_iso (F : A'.carrier ⥤ A.carrier) [F.Braided]
    (hF : IsCocontinuousLinear k F) : Nonempty ((restrictLeft C F hF).right ≅ C.right) := by
  let e : Prod.sectR (𝟙_ A'.carrier) B.bop.carrier ⋙ F.prod (𝟭 B.bop.carrier) ≅
      Prod.sectR (𝟙_ A.carrier) B.bop.carrier :=
    NatIso.ofComponents (fun _ => Iso.prod (Functor.Monoidal.εIso F).symm (Iso.refl _)) fun _ =>
      Prod.ext ((congrArg (· ≫ _) (F.map_id _)).trans
        ((Category.id_comp _).trans (Category.comp_id _).symm))
        ((Category.comp_id _).trans (Category.id_comp _).symm)
  exact ⟨Functor.isoWhiskerRight e C.functor⟩

/-- Property. Restriction along the identity functor changes nothing. -/
theorem restrictLeft_id : restrictLeft C (𝟭 A.carrier) (isCocontinuousLinear_id k) = C :=
  eq_of_functor C ((congrArg (ε C.functor ≫ ·) (C.functor.map_id _)).trans (Category.comp_id _))
    fun X Y => (congrArg (μ C.functor X Y ≫ ·) (C.functor.map_id _)).trans (Category.comp_id _)

/-- Property. Restriction along a composite is the restriction of the restriction. -/
theorem restrictLeft_comp (F : A'.carrier ⥤ A.carrier) [F.Braided] (hF : IsCocontinuousLinear k F)
    (G : A''.carrier ⥤ A'.carrier) [G.Braided] (hG : IsCocontinuousLinear k G) :
    restrictLeft (restrictLeft C F hF) G hG = restrictLeft C (G ⋙ F) (hG.comp k hF) := by
  refine eq_of_functor (restrictLeft C (G ⋙ F) (hG.comp k hF)) ?_ fun X Y => ?_
  · refine (Category.assoc _ _ _).trans (congrArg (ε C.functor ≫ ·) ?_)
    refine (C.functor.map_comp _ _).symm.trans (congrArg C.functor.map (Prod.ext rfl ?_))
    exact Category.comp_id _
  · refine (Category.assoc _ _ _).trans (congrArg (μ C.functor _ _ ≫ ·) ?_)
    refine (C.functor.map_comp _ _).symm.trans (congrArg C.functor.map (Prod.ext rfl ?_))
    exact Category.comp_id _

end General

/-! ### Representations of a group -/

section Rep

variable (k : Type u) [Field k] (G : Type) [Monoid G]

/-- The forgetful functor from the representations to the vector spaces is cocontinuous and
linear. -/
theorem isCocontinuousLinear_forget :
    IsCocontinuousLinear k (Action.forget (ModuleCat.{u} k) G) :=
  ⟨inferInstance, inferInstance, inferInstance⟩

/-- The vector spaces as an algebra over the representations of `G`: the restriction of the regular
algebra of the vector spaces along the forgetful functor. -/
noncomputable def vectOverRep : PrTensor.CentralAlg (BrTensCat.rep k G) (BrTensCat.vect k) :=
  have h : (Action.forget (ModuleCat.{u} k) G).Braided := inferInstance
  @restrictLeft k _ _ (BrTensCat.rep k G) _ (PrTensor.CentralAlg.regular (BrTensCat.vect k))
    (Action.forget (ModuleCat.{u} k) G) h (isCocontinuousLinear_forget k G)

/-- Example. The central functor sends a representation `V` and a vector space `W` to `V ⊗ W`. -/
theorem vectOverRep_obj (V : Action (ModuleCat.{u} k) G) (W : ModuleCat.{u} k) :
    ((vectOverRep k G).functor.obj (V, W)).1 = V.V ⊗ W :=
  rfl

/-- Example. The half-braiding of `V ⊗ W` with a vector space is the exchange of factors. -/
theorem vectOverRep_β (V : Action (ModuleCat.{u} k) G) (W X : ModuleCat.{u} k) :
    (((vectOverRep k G).functor.obj (V, W)).2.β X).hom = (β_ (V.V ⊗ W) X).hom := by
  rw [BraidedCategory.braiding_tensor_left_hom, SymmetricCategory.braiding_swap_eq_inv_braiding X W]
  rfl

/-- Example. The vector spaces as an algebra over themselves are not zero. -/
theorem not_isZero_restrictLeft_vect :
    ¬ Limits.IsZero (𝟙_ (restrictLeft (PrTensor.CentralAlg.regular (BrTensCat.vect ℚ)) (𝟭 _)
      (isCocontinuousLinear_id ℚ)).carrier) :=
  PrTensorLemmas.not_isZero_tensorUnit_moduleCat ℚ

end Rep

end Published2.CentralAlgSanity
