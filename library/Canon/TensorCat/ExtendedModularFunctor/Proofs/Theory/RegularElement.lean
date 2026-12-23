/-
The regular element of the coend of a modular category.
-/
import Canon.DGGPR.Proofs.CuttingAlgebra
import Canon.Lemmas.BordismPresentation.ModularFunctor.LoopAround
import Canon.Lemmas.Pivotal.LeftLoop
import Canon.Lemmas.TensorCat.HomTrace
import Canon.Lemmas.TensorCat.SMatrixSymmetry
import Canon.Lemmas.TensorCat.SimpleClassDual

/-!
# The regular element of the coend

The element `∑ d(a) [a]` of the coend `F = ∫ X ⊗ ᘁX`, with `[a]` the class of the identity of
`a`, has for its loop round a simple object the dimension of the category at the unit and zero
elsewhere.

## Main definitions

* `BordismPresentation.ModularFunctor.dualUnit θ U`: the coevaluation `𝟙 ⟶ U ⊗ ᘁU` of the
  ribbon structure.
* `BordismPresentation.ModularFunctor.regularElement θ i`: the element `∑ d(a) [a]`.

## Main results

* `BordismPresentation.ModularFunctor.dualUnit_comp_evaluation`: its trace is the dimension.
* `BordismPresentation.ModularFunctor.form_dualUnit`: the loop of `[U]` is a loop closed on the
  left.
* `BordismPresentation.ModularFunctor.sum_dim_smul_encircleLeft_out`: the loop of the regular
  element round a simple object.
-/

open CategoryTheory MonoidalCategory
open TensorCat

noncomputable section

universe w v u

namespace BordismPresentation.ModularFunctor

attribute [local instance 1100] RightRigidCategory.rightDual LeftRigidCategory.leftDual

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C] [RigidCategory C]

/-- The coevaluation `𝟙 ⟶ U ⊗ ᘁU` of the ribbon structure: that of `Uᘁ` followed by the
comparison of the two left duals of `U`. -/
def dualUnit (θ : 𝟭 C ≅ 𝟭 C) (U : C) : 𝟙_ C ⟶ U ⊗ (ᘁU : C) :=
  η_ U Uᘁ ≫ U ◁ (leftDualIso (twistedPairing θ U) (inferInstance : ExactPairing (ᘁU : C) U)).hom

omit [BraidedCategory C] [RigidCategory C] in
/-- The comparison of two left duals carries one evaluation to the other. -/
theorem whiskerLeft_leftDualIso_comp_evaluation {X Y₁ Y₂ : C} (p : ExactPairing Y₁ X)
    (q : ExactPairing Y₂ X) :
    X ◁ (leftDualIso p q).hom ≫ q.evaluation = p.evaluation := by
  have h := @leftAdjointMate_comp_evaluation C _ _ X X ⟨Y₂⟩ ⟨Y₁⟩ (𝟙 X)
  refine h.trans ?_
  simp

/-- The trace of the coevaluation is the dimension. -/
theorem dualUnit_comp_evaluation (θ : 𝟭 C ≅ 𝟭 C) (U : C) :
    dualUnit θ U ≫ ε_ (ᘁU : C) U = ribbonDim θ U := by
  rw [dualUnit, Category.assoc, whiskerLeft_leftDualIso_comp_evaluation, ribbonDim,
    ribbonTrace_eq_rightTrace]
  simp [Pivotal.rightTrace]

/-- **The loop of the class of an identity.** The monodromy form of the coend at `[U]` is the
loop coloured `Uᘁ` closed on the left. -/
theorem form_dualUnit (θ : 𝟭 C ≅ 𝟭 C) (U A : C) :
    (λ_ A).inv ≫ dualUnit θ U ▷ A ≫ (𝟙 _ ⊗≫
        U ◁ ((β_ (ᘁU : C) A).hom ≫ (β_ A (ᘁU : C)).hom) ⊗≫ ε_ (ᘁU : C) U ▷ A ⊗≫ 𝟙 A) =
      @Pivotal.encircleLeft C _ _ _ Uᘁ U (twistedPairing θ U) _ A := by
  let p := twistedPairing θ U
  let e := (leftDualIso p (inferInstance : ExactPairing (ᘁU : C) U)).hom
  have he : U ◁ e ≫ ε_ (ᘁU : C) U = p.evaluation :=
    whiskerLeft_leftDualIso_comp_evaluation _ _
  have hmono : e ▷ A ≫ (β_ (ᘁU : C) A).hom ≫ (β_ A (ᘁU : C)).hom =
      (β_ (Uᘁ : C) A).hom ≫ (β_ A (Uᘁ : C)).hom ≫ e ▷ A := by
    rw [BraidedCategory.braiding_naturality_left_assoc,
      BraidedCategory.braiding_naturality_right]
  calc _ = 𝟙 _ ⊗≫ η_ U Uᘁ ▷ A ⊗≫
        U ◁ (e ▷ A ≫ (β_ (ᘁU : C) A).hom ≫ (β_ A (ᘁU : C)).hom) ⊗≫
          ε_ (ᘁU : C) U ▷ A ⊗≫ 𝟙 A := by
        dsimp only [dualUnit]
        monoidal
    _ = 𝟙 _ ⊗≫ η_ U Uᘁ ▷ A ⊗≫ U ◁ ((β_ (Uᘁ : C) A).hom ≫ (β_ A (Uᘁ : C)).hom) ⊗≫
          (U ◁ e ≫ ε_ (ᘁU : C) U) ▷ A ⊗≫ 𝟙 A := by
        rw [hmono]
        monoidal
    _ = _ := by
        rw [he]
        dsimp only [Pivotal.encircleLeft, Pivotal.leftPartialTrace, Pivotal.monodromy]
        monoidal

section Linear

variable {k : Type w} [Field k] [IsAlgClosed k] [Preadditive C] [Linear k C] [IsFusion k C]
  {θ : 𝟭 C ≅ 𝟭 C} [Fintype (TensorCat.SimpleClass C)]

/-- The regular element of the coend with legs `i`. -/
def regularElement (k : Type w) [Field k] [Linear k C] (θ : 𝟭 C ≅ 𝟭 C) {F : C}
    (i : ∀ X : C, X ⊗ (ᘁX : C) ⟶ F) : 𝟙_ C ⟶ F :=
  ∑ a : TensorCat.SimpleClass C, ribbonScalarDim k θ a.out • (dualUnit θ a.out ≫ i a.out)

omit [Fintype (TensorCat.SimpleClass C)] in
/-- The trace of a loop closed on the left round a simple object is the entry of the S-matrix. -/
theorem ribbonTrace_encircleLeft (hθ : IsRibbon θ) (a b : TensorCat.SimpleClass C) :
    ribbonTrace θ (@Pivotal.encircleLeft C _ _ _ a.outᘁ a.out (twistedPairing θ a.out) _ b.out) =
      sMatrix k θ (TensorCat.SimpleClass.dual k a) b • 𝟙 (𝟙_ C) := by
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
  have := IsMultitensor.monoidalLinear (k := k) (C := C)
  let _ := twistedPairing θ a.out
  let _ := twistedPairing θ b.out
  rw [ribbonTrace_eq_rightTrace]
  dsimp only [Pivotal.encircleLeft]
  rw [← Pivotal.leftTrace_rightPartialTrace]
  obtain ⟨e⟩ : Nonempty ((a.outᘁ : C) ≅ (TensorCat.SimpleClass.dual k a).out) := by
    have : Simple (a.outᘁ : C) := IsMultitensor.simple_of_exactPairing k a.out a.outᘁ
    rw [← TensorCat.SimpleClass.mk_eq_mk_iff, TensorCat.SimpleClass.mk_out,
      ← TensorCat.SimpleClass.dual_mk_rightDual k,
      TensorCat.SimpleClass.mk_out]
  set c := TensorCat.SimpleClass.dual k a
  have hloop : loopAround θ b.out (a.outᘁ : C) =
      (sMatrix k θ c b / ribbonScalarDim k θ c.out) • 𝟙 (a.outᘁ : C) := by
    rw [← cancel_mono e.hom, ← loopAround_naturality, loopAround_out_eq_smul k hθ.1,
      Linear.comp_smul, Linear.smul_comp, Category.comp_id, Category.id_comp]
  change Pivotal.leftTrace (a.outᘁ : C) a.out (loopAround θ b.out (a.outᘁ : C)) = _
  rw [hloop]
  have hd : ribbonDim θ a.out = ribbonScalarDim k θ c.out • 𝟙 (𝟙_ C) := by
    rw [show ribbonScalarDim k θ c.out = ribbonScalarDim k θ a.out from ?_]
    · exact (endScalar_smul_id_eq IsFusion.unit_end _).symm
    · exact hθ.ribbonScalarDim_dual_out k a
  rw [show Pivotal.leftTrace (a.outᘁ : C) a.out
      ((sMatrix k θ c b / ribbonScalarDim k θ c.out) • 𝟙 (a.outᘁ : C)) =
      (sMatrix k θ c b / ribbonScalarDim k θ c.out) • ribbonDim θ a.out by
    rw [ribbonDim, ribbonTrace_eq_rightTrace]
    simp [Pivotal.leftTrace, Pivotal.rightTrace, Linear.smul_comp, Linear.comp_smul],
    hd, smul_smul, div_mul_cancel₀ _ (ribbonScalarDim_ne_zero k θ c.out)]

variable (k) in
open Classical in
/-- **The loop of the regular element round a simple object** is the dimension of the category
at the unit and zero elsewhere. -/
theorem sum_dim_smul_encircleLeft_out (h : IsModular k θ) (b : TensorCat.SimpleClass C) :
    ∑ a : TensorCat.SimpleClass C, ribbonScalarDim k θ a.out •
        @Pivotal.encircleLeft C _ _ _ a.outᘁ a.out (twistedPairing θ a.out) _ b.out =
      (if b = TensorCat.SimpleClass.unit k C then premodularDim k θ else 0) • 𝟙 b.out := by
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
  have := IsMultitensor.monoidalLinear (k := k) (C := C)
  obtain ⟨x, hx⟩ := exists_smul_id_eq
    (IsLocallyFinite.bijective_algebraMap_end k b.out)
    (∑ a : TensorCat.SimpleClass C, ribbonScalarDim k θ a.out •
      @Pivotal.encircleLeft C _ _ _ a.outᘁ a.out (twistedPairing θ a.out) _ b.out)
  have ht := congrArg (ribbonTrace θ) hx
  rw [ribbonTrace_smul, ribbonTrace_sum] at ht
  simp only [ribbonTrace_smul, ribbonTrace_encircleLeft (k := k) h.1.2, smul_smul,
    ← Finset.sum_smul] at ht
  have hd : ribbonTrace θ (𝟙 b.out) = ribbonScalarDim k θ b.out • 𝟙 (𝟙_ C) :=
    (endScalar_smul_id_eq IsFusion.unit_end _).symm
  rw [hd, smul_smul] at ht
  have hs : ∑ a : TensorCat.SimpleClass C,
      ribbonScalarDim k θ a.out * sMatrix k θ (TensorCat.SimpleClass.dual k a) b =
      if b = TensorCat.SimpleClass.unit k C then premodularDim k θ else 0 := by
    rw [← h.1.2.sum_ribbonScalarDim_mul_sMatrix k (h.isUnit_det_sMatrix k) b]
    exact Fintype.sum_equiv (TensorCat.SimpleClass.dual_involutive k).toPerm _ _ fun a => by
      simp [Function.Involutive.coe_toPerm, h.1.2.ribbonScalarDim_dual_out k]
  rw [hs] at ht
  have hne : (𝟙 (𝟙_ C) : 𝟙_ C ⟶ 𝟙_ C) ≠ 0 :=
    have := IsFusion.simple_unit k C
    id_nonzero _
  have hxd := smul_left_injective k hne ht
  rw [← hx]
  split_ifs at hxd ⊢ with hb
  · subst hb
    rw [← hxd, ribbonScalarDim_unit_out k θ h.1.2.1, mul_one]
  · rw [(mul_eq_zero.1 hxd).resolve_right (ribbonScalarDim_ne_zero k θ b.out)]

end Linear

end BordismPresentation.ModularFunctor

end
