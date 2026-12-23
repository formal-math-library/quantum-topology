import Canon.Other.Proofs.Lemmas.Category.IndFiniteSemisimple.Transfer
import Canon.Other.Proofs.Lemmas.HigherCategory.BraidedMorita.FusionProduct
import Canon.Other.Proofs.Lemmas.HigherCategory.BraidedMorita.AlgebraMultifusion
import Canon.PrTensor.Presentation.Proofs.Model.UnitFree

/-!
# Semisimplicity of coded categories: transfer and products

Being the ind-completion of a finite semisimple category, of a multifusion category or of a
fusion category passes along equivalences and along the universal functors of the model: balanced
products over multifusion categories, Deligne–Kelly products and free categories on one object.

## Main definitions

* `BraidedDualizability.BrTensModel.Cut.IsFinSemisimple`, `Cut.IsMultifusion`, `Cut.IsFusion`.

## Main results

* `Cut.IsMultifusion.of_functor`, `Cut.IsFusion.of_functor`: transfer along monoidal equivalences.
* `Cut.isMultifusion_of_retracts`: a finite semisimple target of a monoidal functor out of pairs
  of multifusion categories whose pure tensors cover the simple objects is multifusion.
* `Cut.isFusion_of_isDeligneKellyProduct`, `Cut.isFinSemisimple_of_isFreeOn`.
-/

universe u

open CategoryTheory Limits MonoidalCategory

attribute [local instance] Cardinal.fact_isRegular_aleph0

namespace BraidedDualizability.BrTensModel.Cut

open Canon

variable (k : Type u) [Field k]

/-- An abelian category that is the ind-completion of a finite semisimple category. -/
def IsFinSemisimple (M : Type (u + 1)) [Category.{u} M] [Preadditive M] [Linear k M] : Prop :=
  ∃ h : IsAbelianCategory M, letI := h.abelian; IsIndFiniteSemisimple k M

/-- An abelian monoidal category that is the ind-completion of a multifusion category. -/
def IsMultifusion (C : Type (u + 1)) [Category.{u} C] [Preadditive C] [Linear k C]
    [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] : Prop :=
  ∃ h : IsAbelianCategory C, letI := h.abelian; IsIndMultifusionCategory k C

/-- An abelian monoidal category that is the ind-completion of a fusion category. -/
def IsFusion (C : Type (u + 1)) [Category.{u} C] [Preadditive C] [Linear k C]
    [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] : Prop :=
  ∃ h : IsAbelianCategory C, letI := h.abelian; IsIndFusionCategory k C

variable {k}
  {M : Type (u + 1)} [Category.{u} M] [Preadditive M] [Linear k M]
  {N : Type (u + 1)} [Category.{u} N] [Preadditive N] [Linear k N]
  {C : Type (u + 1)} [Category.{u} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear k C]
  {D : Type (u + 1)} [Category.{u} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
  [MonoidalPreadditive D] [MonoidalLinear k D]
  {E : Type (u + 1)} [Category.{u} E] [Preadditive E] [Linear k E] [MonoidalCategory E]
  [MonoidalPreadditive E] [MonoidalLinear k E]

/-- An ind-completion of a multifusion category is one of a finite semisimple category. -/
theorem IsMultifusion.isFinSemisimple (h : IsMultifusion k C) : IsFinSemisimple k C :=
  ⟨h.1, @IsIndMultifusionCategory.toIsIndFiniteSemisimple k _ C _ h.1.abelian _ _ _ _ h.2⟩

/-- An ind-completion of a fusion category is one of a multifusion category. -/
theorem IsFusion.isMultifusion (h : IsFusion k C) : IsMultifusion k C :=
  ⟨h.1, @IsIndFusionCategory.toIsIndMultifusionCategory k _ C _ h.1.abelian _ _ _ _ h.2⟩

/-- The ind-completions of finite semisimple categories pass along equivalences. -/
theorem IsFinSemisimple.of_functor (F : M ⥤ N) [F.IsEquivalence] [F.Additive] [F.Linear k]
    (h : IsFinSemisimple k M) : IsFinSemisimple k N := by
  obtain ⟨iM, hM⟩ := h
  let _ := iM.abelian
  let e := F.asEquivalence
  have : e.functor.Additive := ‹F.Additive›
  have : e.functor.Linear k := ‹F.Linear k›
  have iN := IsAbelianCategory.of_equivalence e
  let _ := iN.abelian
  exact ⟨iN, IsIndFiniteSemisimple.of_equivalence e⟩

omit [Preadditive M] [Preadditive N] in
/-- An equivalence preserves compact objects. -/
theorem isCompactPreserving_of_isEquivalence (F : M ⥤ N) [F.IsEquivalence] :
    IsCompactPreserving F := fun X hX ↦
  have := hX
  isCardinalPresentable_of_equivalence X Cardinal.aleph0.{u} F.asEquivalence

omit [Preadditive M] [Preadditive N] in
/-- Preserving compact objects passes along isomorphisms of functors. -/
theorem isCompactPreserving_of_iso {F G : M ⥤ N} (e : F ≅ G) (hF : IsCompactPreserving F) :
    IsCompactPreserving G := fun X hX ↦
  have := hF X hX
  isCardinalPresentable_of_iso (e.app X) Cardinal.aleph0.{u}

/-- A cocontinuous target in which every simple object is a retract of an object with duals is
the ind-completion of a multifusion category. -/
theorem isMultifusion_of_duals (hE : IsFinSemisimple k E)
    (hl : ∀ X : E, PreservesColimitsOfSize.{u, u} (tensorLeft X))
    (hr : ∀ X : E, PreservesColimitsOfSize.{u, u} (tensorRight X))
    (h : ∀ S : E, Simple S → ∃ A : E, Nonempty (Retract S A) ∧ Nonempty (HasLeftDual A) ∧
      Nonempty (HasRightDual A)) :
    IsMultifusion k E := by
  obtain ⟨iE, hE⟩ := hE
  refine ⟨iE, ?_⟩
  let _ := iE.abelian
  exact { hE with
    preservesColimits_tensorLeft := hl
    preservesColimits_tensorRight := hr
    hasDuals_of_compact := IsIndFiniteSemisimple.hasDuals_of_retracts k h }

/-- The ind-completions of multifusion categories pass along monoidal equivalences. -/
theorem IsMultifusion.of_functor (F : C ⥤ D) [F.Monoidal] [F.IsEquivalence] [F.Additive]
    [F.Linear k] (hl : ∀ X : D, PreservesColimitsOfSize.{u, u} (tensorLeft X))
    (hr : ∀ X : D, PreservesColimitsOfSize.{u, u} (tensorRight X))
    (h : IsMultifusion k C) : IsMultifusion k D := by
  refine isMultifusion_of_duals (h.isFinSemisimple.of_functor F) hl hr fun S hS ↦ ?_
  obtain ⟨iC, hC⟩ := h
  obtain ⟨iD, hD⟩ := IsFinSemisimple.of_functor F (IsMultifusion.isFinSemisimple ⟨iC, hC⟩)
  let _ := iC.abelian
  let _ := iD.abelian
  have := IsIndFiniteSemisimple.isFinitelyPresentable_simple (k := k) S hS
  have hc : IsFinitelyPresentable.{u} (F.inv.obj S) :=
    isCardinalPresentable_of_equivalence S Cardinal.aleph0.{u} F.asEquivalence.symm
  obtain ⟨⟨l⟩, ⟨r⟩⟩ := hC.hasDuals_of_compact _ hc
  refine ⟨F.obj (F.inv.obj S), ⟨Retract.ofIso (F.asEquivalence.counitIso.app S).symm⟩,
    ⟨{ leftDual := F.obj (ᘁ(F.inv.obj S)), exact := mapExactPairing F _ _ }⟩,
    ⟨{ rightDual := F.obj (F.inv.obj S)ᘁ, exact := mapExactPairing F _ _ }⟩⟩

/-- The ind-completions of fusion categories pass along monoidal equivalences. -/
theorem IsFusion.of_functor (F : C ⥤ D) [F.Monoidal] [F.IsEquivalence] [F.Additive] [F.Linear k]
    (hl : ∀ X : D, PreservesColimitsOfSize.{u, u} (tensorLeft X))
    (hr : ∀ X : D, PreservesColimitsOfSize.{u, u} (tensorRight X))
    (h : IsFusion k C) : IsFusion k D := by
  obtain ⟨iD, hD⟩ := IsMultifusion.of_functor F hl hr h.isMultifusion
  obtain ⟨iC, hC⟩ := h
  refine ⟨iD, ?_⟩
  let _ := iC.abelian
  let _ := iD.abelian
  let e : 𝟙_ D ≅ F.obj (𝟙_ C) := Functor.Monoidal.εIso F
  refine { hD with simple_unit := ?_, end_unit := fun f ↦ ?_ }
  · have := hC.simple_unit
    have : Simple (F.obj (𝟙_ C)) := simple_obj F _
    exact Simple.of_iso e
  · obtain ⟨g, hg⟩ := F.map_surjective (e.inv ≫ f ≫ e.hom)
    obtain ⟨c, rfl⟩ := hC.end_unit g
    refine ⟨c, ?_⟩
    rw [← cancel_epi e.inv, ← cancel_mono e.hom]
    simpa using hg

/-- A finite semisimple target of a monoidal functor out of pairs of multifusion categories in
which every simple object is a retract of a pure tensor of compact objects is the ind-completion
of a multifusion category. -/
theorem isMultifusion_of_retracts (T : C × D ⥤ E) [T.Monoidal] (hC : IsMultifusion k C)
    (hD : IsMultifusion k D) (hE : IsFinSemisimple k E)
    (hl : ∀ X : E, PreservesColimitsOfSize.{u, u} (tensorLeft X))
    (hr : ∀ X : E, PreservesColimitsOfSize.{u, u} (tensorRight X))
    (h : ∀ S : E, Simple S → ∃ (c : C) (d : D), IsFinitelyPresentable.{u} c ∧
      IsFinitelyPresentable.{u} d ∧ Nonempty (Retract S (T.obj (c, d)))) :
    IsMultifusion k E := by
  refine isMultifusion_of_duals hE hl hr fun S hS ↦ ?_
  obtain ⟨c, d, hc, hd, r⟩ := h S hS
  obtain ⟨iC, hC⟩ := hC
  obtain ⟨iD, hD⟩ := hD
  let _ := iC.abelian
  let _ := iD.abelian
  obtain ⟨⟨l₁⟩, ⟨r₁⟩⟩ := hC.hasDuals_of_compact c hc
  obtain ⟨⟨l₂⟩, ⟨r₂⟩⟩ := hD.hasDuals_of_compact d hd
  refine ⟨_, r, ⟨?_⟩, ⟨?_⟩⟩
  · let _ := prodExactPairing (ᘁc) c (ᘁd) d
    exact { leftDual := T.obj (ᘁc, ᘁd), exact := mapExactPairing T (ᘁc, ᘁd) (c, d) }
  · let _ := prodExactPairing c cᘁ d dᘁ
    exact { rightDual := T.obj (cᘁ, dᘁ), exact := mapExactPairing T (c, d) (cᘁ, dᘁ) }

section Product

variable [CharZero k]

/-- A Deligne–Kelly product of finite semisimple categories is finite semisimple. -/
theorem isFinSemisimple_of_isDeligneKellyProduct {P : Type (u + 1)} [Category.{u} P]
    [Preadditive P] [Linear k P] {T : M ⥤ N ⥤ P}
    (hT : IsDeligneKellyProduct k T) (hC : IsFinSemisimple k M) (hD : IsFinSemisimple k N) :
    IsFinSemisimple k P := by
  obtain ⟨iC, hC⟩ := hC
  obtain ⟨iD, hD⟩ := hD
  let _ := iC.abelian
  let _ := iD.abelian
  exact hT.exists_isIndFiniteSemisimple

/-- A monoidal Deligne–Kelly product of multifusion categories is multifusion. -/
theorem isMultifusion_of_isDeligneKellyProduct {T : C ⥤ D ⥤ E}
    [(Functor.uncurry.obj T).Monoidal] (hT : IsDeligneKellyProduct k T)
    (hl : ∀ X : E, PreservesColimitsOfSize.{u, u} (tensorLeft X))
    (hr : ∀ X : E, PreservesColimitsOfSize.{u, u} (tensorRight X))
    (hC : IsMultifusion k C) (hD : IsMultifusion k D) : IsMultifusion k E := by
  obtain ⟨iE, hE⟩ :=
    isFinSemisimple_of_isDeligneKellyProduct hT hC.isFinSemisimple hD.isFinSemisimple
  refine isMultifusion_of_retracts (Functor.uncurry.obj T) hC hD ⟨iE, hE⟩ hl hr fun S hS ↦ ?_
  obtain ⟨iC, hC⟩ := hC
  obtain ⟨iD, hD⟩ := hD
  let _ := iC.abelian
  let _ := iD.abelian
  let _ := iE.abelian
  exact hT.exists_retract_simple S

/-- A monoidal Deligne–Kelly product of fusion categories is fusion. -/
theorem isFusion_of_isDeligneKellyProduct {T : C ⥤ D ⥤ E} [(Functor.uncurry.obj T).Monoidal]
    [IsLocallyPresentable.{u} C] [IsLocallyPresentable.{u} D] [IsLocallyPresentable.{u} E]
    (hT : IsDeligneKellyProduct k T)
    (hCl : ∀ X : C, PreservesColimitsOfSize.{u, u} (tensorLeft X))
    (hCr : ∀ X : C, PreservesColimitsOfSize.{u, u} (tensorRight X))
    (hDl : ∀ X : D, PreservesColimitsOfSize.{u, u} (tensorLeft X))
    (hDr : ∀ X : D, PreservesColimitsOfSize.{u, u} (tensorRight X))
    (hl : ∀ X : E, PreservesColimitsOfSize.{u, u} (tensorLeft X))
    (hr : ∀ X : E, PreservesColimitsOfSize.{u, u} (tensorRight X))
    (hC : IsFusion k C) (hD : IsFusion k D) : IsFusion k E :=
  let C' : Canon.TensorCat.{u, u, u + 1} k :=
    { carrier := C, preservesColimits_tensorLeft := hCl, preservesColimits_tensorRight := hCr }
  let D' : Canon.TensorCat.{u, u, u + 1} k :=
    { carrier := D, preservesColimits_tensorLeft := hDl, preservesColimits_tensorRight := hDr }
  let E' : Canon.TensorCat.{u, u, u + 1} k :=
    { carrier := E, preservesColimits_tensorLeft := hl, preservesColimits_tensorRight := hr }
  let π : TensorCatProduct C' D' E' :=
    { box := Functor.uncurry.obj T
      monoidal := ‹(Functor.uncurry.obj T).Monoidal›
      isDeligneKellyProduct := (Functor.curry_obj_uncurry_obj T).symm ▸ hT }
  π.exists_isIndFusionCategory hC hD

end Product

section Free

variable [IsLocallyPresentable.{u} M] {c : M}

/-- A cocontinuous linear endofunctor fixing a free generator is isomorphic to the identity. -/
theorem nonempty_iso_id_of_isFreeOn {X : Type (u + 1)} [Category.{u} X] [Preadditive X]
    [Linear k X] [IsLocallyPresentable.{u} X] {x : X} (hx : TensModel.IsFreeOn k x) {F : X ⥤ X}
    (hF : IsCocontinuousLinear k F) (e : F.obj x ≅ x) : Nonempty (𝟭 X ≅ F) := by
  have hid : IsCocontinuousLinear k (𝟭 X) := ⟨inferInstance, inferInstance, inferInstance⟩
  obtain ⟨η, hη⟩ := (hx.app_bijective X (𝟭 X) F hid hF).2 e.inv
  obtain ⟨θ, hθ⟩ := (hx.app_bijective X F (𝟭 X) hF hid).2 e.hom
  refine ⟨⟨η, θ, (hx.app_bijective X _ _ hid hid).1 ?_, (hx.app_bijective X _ _ hF hF).1 ?_⟩⟩
  · change η.app x ≫ θ.app x = 𝟙 _
    rw [show η.app x = _ from hη, show θ.app x = _ from hθ, e.inv_hom_id]
    rfl
  · change θ.app x ≫ η.app x = 𝟙 _
    rw [show η.app x = _ from hη, show θ.app x = _ from hθ, e.hom_inv_id]

/-- A cocontinuous linear functor carrying a free generator to one is an equivalence. -/
theorem isEquivalence_of_isFreeOn {X Y : Type (u + 1)} [Category.{u} X] [Preadditive X]
    [Linear k X] [IsLocallyPresentable.{u} X] [Category.{u} Y] [Preadditive Y] [Linear k Y]
    [IsLocallyPresentable.{u} Y] {x : X} {y : Y} (hx : TensModel.IsFreeOn k x)
    (hy : TensModel.IsFreeOn k y) {F : X ⥤ Y} (hF : IsCocontinuousLinear k F)
    (e : F.obj x ≅ y) : F.IsEquivalence := by
  obtain ⟨G, hG, ⟨g⟩⟩ := hy.exists_obj_iso X x
  obtain ⟨η⟩ := nonempty_iso_id_of_isFreeOn hx (hF.comp hG) (G.mapIso e ≪≫ g)
  obtain ⟨θ⟩ := nonempty_iso_id_of_isFreeOn hy (hG.comp hF) (F.mapIso g ≪≫ e)
  exact (CategoryTheory.Equivalence.mk F G η θ.symm).isEquivalence_functor

/-- A category freely generated by one object is equivalent to that of vector spaces, the object
going to the ground field. -/
theorem exists_equivalence_of_isFreeOn (h : TensModel.IsFreeOn k c) :
    ∃ Φ : ModuleCat.{u} k ⥤ M, Φ.IsEquivalence ∧ Φ.Additive ∧ Φ.Linear k ∧
      Nonempty (Φ.obj (ModuleCat.of k k) ≅ c) := by
  obtain ⟨G, hG, ⟨g⟩⟩ := h.exists_obj_iso (TensModel.UnitVect.code k).Obj
    (𝟙_ (TensModel.UnitVect.code k).Obj)
  obtain ⟨G', hG', ⟨g'⟩⟩ := (TensModel.UnitVect.isFreeOn_unit (k := k)).exists_obj_iso M c
  obtain ⟨η⟩ := nonempty_iso_id_of_isFreeOn h (hG.comp hG') (G'.mapIso g ≪≫ g')
  obtain ⟨θ⟩ := nonempty_iso_id_of_isFreeOn (TensModel.UnitVect.isFreeOn_unit (k := k))
    (hG'.comp hG) (G.mapIso g' ≪≫ g)
  have : G'.IsEquivalence := (CategoryTheory.Equivalence.mk G' G θ η.symm).isEquivalence_functor
  let d := TensModel.UnitVect.decode k
  have := hG'.additive
  have := hG'.linear
  have : d.asEquivalence.functor.Additive := inferInstanceAs d.Additive
  have : d.asEquivalence.functor.Linear k := inferInstanceAs (d.Linear k)
  have : d.inv.Additive := d.asEquivalence.inverse_additive
  have : d.inv.Linear k := d.asEquivalence.inverseLinear (R := k)
  exact ⟨d.inv ⋙ G', inferInstance, inferInstance, inferInstance,
    ⟨G'.mapIso (d.inv.mapIso (Functor.Monoidal.εIso d) ≪≫ d.asEquivalence.unitIso.symm.app _) ≪≫
      g'⟩⟩

/-- A category freely generated by one object is finite semisimple. -/
theorem isFinSemisimple_of_isFreeOn (h : TensModel.IsFreeOn k c) : IsFinSemisimple k M := by
  obtain ⟨Φ, _, _, _, -⟩ := exists_equivalence_of_isFreeOn h
  exact IsFinSemisimple.of_functor Φ
    ⟨{ toIsNormalMonoCategory := inferInstance, toIsNormalEpiCategory := inferInstance
       hasFiniteProducts := inferInstance, hasKernels := inferInstance
       hasCokernels := inferInstance }, VectorSpaces.isIndFiniteSemisimple⟩

/-- A tensor category freely generated by its unit object is fusion. -/
theorem isFusion_of_isFreeOn [IsLocallyPresentable.{u} C] (h : TensModel.IsFreeOn k (𝟙_ C))
    (hl : ∀ X : C, PreservesColimitsOfSize.{u, u} (tensorLeft X))
    (hr : ∀ X : C, PreservesColimitsOfSize.{u, u} (tensorRight X)) : IsFusion k C := by
  obtain ⟨Φ, _, _, _, ⟨e⟩⟩ := exists_equivalence_of_isFreeOn h
  have hfs := isFinSemisimple_of_isFreeOn h
  have hunit : ∀ S : C, Simple S → Nonempty (Retract S (𝟙_ C)) := fun S hS ↦ by
    obtain ⟨iC, -⟩ := hfs
    let _ := iC.abelian
    have : Simple (Φ.inv.obj S) := simple_obj Φ.inv S
    obtain ⟨a⟩ := VectorSpaces.nonempty_iso_self (Φ.inv.obj S)
    exact ⟨Retract.ofIso ((Φ.asEquivalence.counitIso.app S).symm ≪≫ Φ.mapIso a.symm ≪≫ e)⟩
  obtain ⟨iC, hC⟩ := isMultifusion_of_duals hfs hl hr fun S hS ↦
    ⟨𝟙_ C, hunit S hS, ⟨hasLeftDualUnit⟩, ⟨hasRightDualUnit⟩⟩
  refine ⟨iC, ?_⟩
  let _ := iC.abelian
  have hend : ∀ f : 𝟙_ C ⟶ 𝟙_ C, ∃ a : k, a • 𝟙 (𝟙_ C) = f := h.smul_bijective.2
  refine { hC with simple_unit := ?_, end_unit := hend }
  refine IsIndFiniteSemisimple.simple_of_scalarEnd (fun hz ↦ ?_) hend
  exact one_ne_zero (α := k) (h.smul_bijective.1
    (((IsZero.iff_id_eq_zero _).1 hz) ▸ by simp))

end Free

end BraidedDualizability.BrTensModel.Cut
