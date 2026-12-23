/-
Tests of flips of bimodule categories over a Deligne product.
-/
import Canon.Lemmas.Links3.ModuleCategory.Flip
import Canon.Lemmas.TensorCat.Dual.DenseLeftLinear
import Canon.Lemmas.TensorCat.Dual.Evaluation
import Canon.Lemmas.TensorCat.KongZheng.EnvelopingModule
import Canon.Lemmas.TensorCat.ZeroBimodule
import Canon.Published3.ModuleCategory.ProductFlip

/-!
# Tests of flips of bimodule categories over a Deligne product

* A flip is an equivalence of linear categories that commutes with the actions.
* Every finite bimodule category has a flip to a left module category over the Deligne product
  `C ⊠ Dᴹᵒᵖ`, unique up to equivalence of module categories.
* The regular bimodule category of a finite tensor category `C` has the flips of Douglas,
  Schommer-Pries and Snyder: the left module category `C` over `C ⊠ Cᴹᵒᵖ`, which underlies the
  evaluation of the duality of `C` with `Cᴹᵒᵖ`, and the right one over `Cᴹᵒᵖ ⊠ C`, which underlies
  the coevaluation.
* The zero module category is no flip of a bimodule category that is not zero.
-/

namespace Published3

open CategoryTheory MonoidalCategory MonoidalOpposite TensorCat

open scoped MonoidalLeftAction MonoidalRightAction

universe w

variable {k : Type w} [Field k] {C D A : FinTensorCat.{w, w, w + 1} k}

/-- The functor `(c, d) ↦ c ⊠ d` of a Deligne product of `C` and the monoidal opposite of `D`. -/
abbrev leftBox (P : FinTensorCat.Product C D.mop A) : C.carrier × D.carrierᴹᵒᵖ ⥤ A.carrier :=
  P.functor

instance instMonoidalLeftBox (P : FinTensorCat.Product C D.mop A) : (leftBox P).Monoidal :=
  P.monoidal

section Left

attribute [local instance] flipToLeft

variable {P : FinTensorCat.Product C D.mop A} {M : FinBimodCat k C D}
  {N : FinBimodCat k A (FinTensorCat.vect k)}

/-- The functor of a flip to the left commutes with the actions. -/
def LeftFlip.linear (F : LeftFlip P M N) : LeftLinearOver (leftBox P) F.functor :=
  ⟨F.iso, F.naturality_left, F.naturality_right, F.associativity, F.unitality⟩

/-- An equivalence of linear categories is right exact and linear as soon as it commutes with the
multiplication of identities by scalars. -/
theorem isRightExactLinear_of_smul_id {M N : Type (w + 1)} [Category.{w} M] [Preadditive M]
    [Linear k M] [Category.{w} N] [Preadditive N] [Linear k N]
    (hM : ∃ a : Abelian M, a.toPreadditive = ‹Preadditive M›) (F : M ⥤ N) [F.IsEquivalence]
    (h : ∀ (r : k) (m : M), F.map (r • 𝟙 m) = r • 𝟙 (F.obj m)) : IsRightExactLinear k F := by
  obtain ⟨a, rfl⟩ := hM
  have : F.Additive := Functor.additive_of_preserves_binary_products F
  refine ⟨this, ⟨fun {m m'} f r => ?_⟩, inferInstance⟩
  have h1 : r • f = (r • 𝟙 m) ≫ f := by rw [Linear.smul_comp, Category.id_comp]
  rw [h1, F.map_comp, h, Linear.smul_comp, Category.id_comp]

/-- A functor that multiplies the identity of an object by a scalar does so for the isomorphic
objects. -/
theorem map_smul_id_of_iso {M N : Type (w + 1)} [Category.{w} M] [Preadditive M] [Linear k M]
    [Category.{w} N] [Preadditive N] [Linear k N] (F : M ⥤ N) {x m : M} (e : x ≅ m) {r : k}
    (h : F.map (r • 𝟙 x) = r • 𝟙 (F.obj x)) : F.map (r • 𝟙 m) = r • 𝟙 (F.obj m) := by
  have h1 : r • 𝟙 m = e.inv ≫ (r • 𝟙 x) ≫ e.hom := by simp
  rw [h1, F.map_comp, F.map_comp, h, Linear.smul_comp, Linear.comp_smul, Category.id_comp,
    ← F.map_comp, e.inv_hom_id, F.map_id]

/-- The equivalence of a flip is linear. -/
theorem LeftFlip.isRightExactLinear (F : LeftFlip P M N) : IsRightExactLinear k F.functor := by
  have := F.isEquivalence
  refine isRightExactLinear_of_smul_id M.isFiniteAbelian.abelian F.functor fun r m =>
    map_smul_id_of_iso F.functor
      (MonoidalLeftAction.actionUnitIso (C := C.carrier × D.carrierᴹᵒᵖ) m) ?_
  let f : 𝟙_ (C.carrier × D.carrierᴹᵒᵖ) ⟶ 𝟙_ (C.carrier × D.carrierᴹᵒᵖ) :=
    Prod.mkHom (r • 𝟙 (𝟙_ C.carrier)) (𝟙 (𝟙_ D.carrierᴹᵒᵖ))
  have hM : f ⊵ₗ m = r • 𝟙 (𝟙_ (C.carrier × D.carrierᴹᵒᵖ) ⊙ₗ m) := by
    have h1 := (M.leftAction_bilinear.2 m).1
    have h2 : (r • 𝟙 (𝟙_ C.carrier)) ⊵ₗ m = r • 𝟙 (𝟙_ C.carrier ⊙ₗ m) :=
      ((M.leftAction_bilinear.2 m).2.1.map_smul (𝟙 (𝟙_ C.carrier)) r).trans
        (congrArg (r • ·) (((MonoidalLeftAction.curriedAction C.carrier M.carrier).flip.obj
          m).map_id _))
    have h3 := (M.rightAction_bilinear.1 (𝟙_ D.carrier)).1
    have h4 : (r • 𝟙 (𝟙_ C.carrier ⊙ₗ m)) ⊵ᵣ 𝟙_ D.carrier = r • 𝟙 _ :=
      ((M.rightAction_bilinear.1 (𝟙_ D.carrier)).2.1.map_smul (𝟙 (𝟙_ C.carrier ⊙ₗ m)) r).trans
        (congrArg (r • ·) (((MonoidalRightAction.curriedAction D.carrier M.carrier).obj
          (𝟙_ D.carrier)).map_id _))
    refine Eq.trans ?_ h4
    change ((r • 𝟙 (𝟙_ C.carrier)) ⊵ₗ m) ⊙ᵣₘ 𝟙 (𝟙_ D.carrier) = _
    rw [h2, MonoidalRightAction.actionHom_id]
  have hP : (leftBox P).map f = r • 𝟙 _ := by
    have h1 := P.isDeligneTensorProduct.isRightExactBilinear.2 (𝟙_ D.mop.carrier)
    have h2 := h1.1
    exact (h1.2.1.map_smul (𝟙 (𝟙_ C.carrier)) r).trans
      (congrArg (r • ·) (((Functor.curry.obj P.functor).flip.obj (𝟙_ D.mop.carrier)).map_id _))
  have hN : (leftBox P).map f ⊵ₗ F.functor.obj m = r • 𝟙 _ := by
    rw [hP]
    have h1 := (N.leftAction_bilinear.2 (F.functor.obj m)).1
    exact ((N.leftAction_bilinear.2 (F.functor.obj m)).2.1.map_smul (𝟙 _) r).trans
      (congrArg (r • ·) (((MonoidalLeftAction.curriedAction A.carrier N.carrier).flip.obj
        (F.functor.obj m)).map_id _))
  have h := F.naturality_left f m
  rw [hM] at h
  rw [← cancel_mono (F.iso _ m).hom, Linear.smul_comp, Category.id_comp]
  refine h.trans ((congrArg ((F.iso _ m).hom ≫ ·) hN).trans ?_)
  rw [Linear.comp_smul, Category.comp_id]

/-- A finite bimodule category `M` as a left module category over the Deligne product `C ⊠ Dᴹᵒᵖ`,
the action of the product being the right exact extension of that of the pairs. -/
noncomputable def extendedModule (P : FinTensorCat.Product C D.mop A) (M : FinBimodCat k C D) :
    FinBimodCat k A (FinTensorCat.vect k) :=
  let h := IsFiniteAbelian.exists_vectTensoring k M.carrier
  letI : MonoidalRightAction (FGModuleCat.{w} k) M.carrier :=
    vectRightActionOfTensoring h.choose_spec.1 (fun m => h.choose_spec.2.some.app m)
      (fun f => h.choose_spec.2.some.hom.naturality f)
  letI : MonoidalLeftAction A.carrier M.carrier := P.envelopingModuleAction M
  { carrier := M.carrier
    leftAction := P.envelopingModuleAction M
    rightAction := vectRightActionOfTensoring h.choose_spec.1
      (fun m => h.choose_spec.2.some.app m) (fun f => h.choose_spec.2.some.hom.naturality f)
    bimodule := vectBimoduleCategoryRight
      (fun a => (P.isRightExactBilinear_envelopingAction M).1 a)
      (isRightExactBilinear_vectRightActionOfTensoring h.choose_spec.1
        (fun m => h.choose_spec.2.some.app m) (fun f => h.choose_spec.2.some.hom.naturality f))
    isFiniteAbelian := M.isFiniteAbelian
    leftAction_bilinear := P.isRightExactBilinear_envelopingAction M
    rightAction_bilinear := isRightExactBilinear_vectRightActionOfTensoring h.choose_spec.1
      (fun m => h.choose_spec.2.some.app m) (fun f => h.choose_spec.2.some.hom.naturality f) }

/-- The identity functor commutes with the action of pairs and with its extension. -/
noncomputable def extendedLinear (P : FinTensorCat.Product C D.mop A) (M : FinBimodCat k C D) :
    letI := P.envelopingModuleAction M
    LeftLinearOver (leftBox P) (𝟭 M.carrier) :=
  letI := P.envelopingModuleAction M
  leftLinearOverOfProdAction (P.envelopingLinearOver M)

/-- **Existence.** Every finite bimodule category has a flip over a given Deligne product. -/
noncomputable def extendedFlip (P : FinTensorCat.Product C D.mop A) (M : FinBimodCat k C D) :
    LeftFlip P M (extendedModule P M) :=
  letI := P.envelopingModuleAction M
  { functor := 𝟭 M.carrier
    isEquivalence := inferInstanceAs (𝟭 M.carrier).IsEquivalence
    iso := (extendedLinear P M).iso
    naturality_left := (extendedLinear P M).naturality_left
    naturality_right := (extendedLinear P M).naturality_right
    associativity := (extendedLinear P M).associativity
    unitality := (extendedLinear P M).unitality }

/-- **Uniqueness.** Every flip of `M` is equivalent to `M` with the extended action, as a module
category over the Deligne product. -/
theorem LeftFlip.nonempty_leftLinear (F : LeftFlip P M N) : ∃ E : (extendedModule P M).carrier ⥤
    N.carrier, E.IsEquivalence ∧ Nonempty (E.LeftLinear A.carrier) := by
  let _ := P.envelopingModuleAction M
  obtain ⟨l, -⟩ := IsRexDense.exists_leftLinear (U := leftBox P) (V := 𝟭 M.carrier)
    P.isRexDense_functor (isRexDense_id k) N.isFiniteAbelian.abelian
    (P.isRightExactBilinear_envelopingAction M) N.leftAction_bilinear F.isRightExactLinear
    (extendedLinear P M) F.linear
  exact ⟨F.functor, F.isEquivalence, ⟨l⟩⟩

/-- The zero module category is no flip to the left of a bimodule category that is not zero. -/
theorem isEmpty_leftFlip_zero {m : M.carrier} (hm : ¬ Limits.IsZero m) :
    IsEmpty (LeftFlip P M (FinBimodCat.zero A (FinTensorCat.vect k))) :=
  ⟨fun F => have := F.isEquivalence
    hm (.of_full_of_faithful_of_isZero F.functor m (FinBimodCat.zero_isZero _))⟩

end Left

section Regular

attribute [local instance] FinTensorCat.envelopingLeftAction FinTensorCat.envelopingRightAction

/-- **The evaluation.** The regular bimodule category of `C`, with the right action moved to the
left, is the left module category of the evaluation of `C` and its monoidal opposite. -/
noncomputable def evaluationFlip (P : FinTensorCat.Product C C.mop A) :
    LeftFlip P (FinBimodCat.regular C) P.evaluation where
  functor := 𝟭 C.carrier
  isEquivalence := inferInstanceAs (𝟭 C.carrier).IsEquivalence
  iso x m := (P.evaluationActionData.φ' x m).symm
  naturality_left {x x'} f m := comp_inv_eq_inv_comp (P.evaluationActionData.φ' x m)
    (P.evaluationActionData.φ' x' m) (P.evaluationActionData.φ'_natural_left f m)
  naturality_right x {m m'} g := comp_inv_eq_inv_comp (P.evaluationActionData.φ' x m)
    (P.evaluationActionData.φ' x m') (P.evaluationActionData.φ'_natural_right x g)
  associativity x x' m := leftComparison_inv_associativity (Functor.LaxMonoidal.μ P.functor x x')
    (Functor.OplaxMonoidal.δ P.functor x x') (Functor.Monoidal.δ_μ _ _ _) _ _ _ _
    (P.evaluationActionData.actionAssocIso_hom_app_comp x x' m)
  unitality m := leftComparison_inv_unitality (Functor.LaxMonoidal.ε P.functor)
    (Functor.OplaxMonoidal.η P.functor) (Functor.Monoidal.η_ε _) _ _
    (P.evaluationActionData.actionUnitIso_hom_app m)

/-- **The coevaluation.** The regular bimodule category of `C`, with the left action moved to the
right, is the right module category of the coevaluation of `C` and its monoidal opposite. -/
noncomputable def coevaluationFlip (P : FinTensorCat.Product C.mop C A) :
    RightFlip P (FinBimodCat.regular C) P.coevaluation where
  functor := 𝟭 C.carrier
  isEquivalence := inferInstanceAs (𝟭 C.carrier).IsEquivalence
  iso m x := (P.coevaluationActionData.φ' m x).symm
  naturality_left {m m'} g x := comp_inv_eq_inv_comp (P.coevaluationActionData.φ' m x)
    (P.coevaluationActionData.φ' m' x) (P.coevaluationActionData.φ'_natural_left g x)
  naturality_right m {x x'} f := comp_inv_eq_inv_comp (P.coevaluationActionData.φ' m x)
    (P.coevaluationActionData.φ' m x') (P.coevaluationActionData.φ'_natural_right m f)
  associativity m x x' := rightComparison_inv_associativity (Functor.LaxMonoidal.μ P.functor x x')
    (Functor.OplaxMonoidal.δ P.functor x x') (Functor.Monoidal.δ_μ _ _ _) _ _ _ _
    (P.coevaluationActionData.actionAssocIso_hom_app_comp m x x')
  unitality m := rightComparison_inv_unitality (Functor.LaxMonoidal.ε P.functor)
    (Functor.OplaxMonoidal.η P.functor) (Functor.Monoidal.η_ε _) _ _
    (P.coevaluationActionData.actionUnitIso_hom_app m)

end Regular

/-- The zero module category is no flip to the right of a bimodule category that is not zero. -/
theorem isEmpty_rightFlip_zero {P : FinTensorCat.Product C.mop D A} {M : FinBimodCat k C D}
    {m : M.carrier} (hm : ¬ Limits.IsZero m) :
    IsEmpty (RightFlip P M (FinBimodCat.zero (FinTensorCat.vect k) A)) :=
  ⟨fun F => have := F.isEquivalence
    hm (.of_full_of_faithful_of_isZero F.functor m (FinBimodCat.zero_isZero _))⟩

end Published3
