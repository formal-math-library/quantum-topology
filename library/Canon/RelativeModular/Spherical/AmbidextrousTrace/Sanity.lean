/-
Tests of ambidextrous traces.
-/
import Canon.Lemmas.FurtherTheory.RelativeModular.AmbidextrousTrace
import Canon.Lemmas.FurtherTheory.RelativeModular.IntegerLines
import Canon.Lemmas.FurtherTheory.RelativeModular.RibbonTraces
import Canon.Lemmas.FurtherTheory.RelativeModular.WeightRepWeight
import Canon.Lemmas.ModifiedTrace.Pairwise.RelativeSpherical
import Canon.Lemmas.Pivotal.CyclicTrace
import Canon.Lemmas.QuantumGroup.SemiRestricted.WeightRepTensorSplit
import Canon.Lemmas.TensorCat.NegligibleQuotient
import Canon.Lemmas.TensorCat.PivotalDim
import Canon.ModifiedTrace.Sanity
import Canon.RelativeModular.Spherical.AmbidextrousTrace
import Canon.TensorCat.Pivotal.Sanity

/-!
# Tests of `FurtherTheory.IsAmbidextrousTrace`

* Values: on the lines indexed by the integers with the pivotal character `n ↦ a ^ n` the
  ambidextrous traces are the functions for which both products with the character are constant.
* Example and non-example: the multiples of the signs for the character `(-1) ^ n`; for `2 ^ n` only
  zero is one on all lines, and every form is one on the unit line alone.
* Example of the source's kind: the simple weight modules of quantum `sl(2)` at a root of unity in
  the degrees that are not integral, where the trace of the category vanishes.
* The trace of endomorphisms of a spherical category is an ambidextrous trace on all objects.
* On an ideal of a ribbon category the ambidextrous traces are the modified traces.
* An ambidextrous trace is cyclic.
* On simple objects closed under duals its values at the identities are the functions that compare
  the two partial traces of every endomorphism of a tensor product.
-/

namespace FurtherTheory.AmbidextrousTraceSanity

open CategoryTheory MonoidalCategory TensorCat PivotalCategoryB IntegerLines

noncomputable section

/-- Values. On the lines with the pivotal character `n ↦ a ^ n` a family of linear forms with the
values `c V` at the identities is an ambidextrous trace when both `c V * a ^ n` and `c V * a ^ (-n)`
for `n` the degree of `V` are constant on the class. -/
theorem isAmbidextrousTrace_lineForm_iff (a : ℚˣ) (O : ObjectProperty Line) (c : Line → ℚ) :
    (letI := pivotal a; IsAmbidextrousTrace ℚ O (lineForm c)) ↔
      ∀ V W, O V → O W → c V * (a : ℚ) ^ V.deg = c W * (a : ℚ) ^ W.deg ∧
        c V * (a : ℚ) ^ (-V.deg) = c W * (a : ℚ) ^ (-W.deg) := by
  let _ := pivotal a
  have ha (n : ℤ) : (a : ℚ) ^ n ≠ 0 := zpow_ne_zero n a.ne_zero
  constructor
  · intro h V W hV hW
    have h₁ := (lineForm_left a c (𝟙 _)).1.symm.trans
      ((h.left V W hV hW (𝟙 _)).trans (lineForm_left a c (𝟙 _)).2)
    have h₂ := (lineForm_right a c (𝟙 _)).1.symm.trans
      ((h.right V W hV hW (𝟙 _)).trans (lineForm_right a c (𝟙 _)).2)
    rw [Pointed.scalar_id, one_mul, one_mul] at h₁
    rw [Pointed.scalar_id, one_mul, one_mul] at h₂
    have := ha V.deg
    have := ha W.deg
    field_simp at h₁
    rw [zpow_neg, zpow_neg]
    field_simp
    exact ⟨h₁.trans (mul_comm _ _), h₂.trans (mul_comm _ _)⟩
  · intro h
    refine ⟨fun V W hV hW f =>
        (lineForm_left a c f).1.trans (Eq.trans ?_ (lineForm_left a c f).2.symm),
      fun V W hV hW f =>
        (lineForm_right a c f).1.trans (Eq.trans ?_ (lineForm_right a c f).2.symm)⟩
    · have h₁ := (h V W hV hW).1
      have hx := mul_inv_cancel₀ (ha V.deg)
      have hy := mul_inv_cancel₀ (ha W.deg)
      linear_combination
        Pointed.scalar f * ((a : ℚ) ^ V.deg)⁻¹ * ((a : ℚ) ^ W.deg)⁻¹ * h₁ -
          c V * Pointed.scalar f * ((a : ℚ) ^ W.deg)⁻¹ * hx +
          c W * Pointed.scalar f * ((a : ℚ) ^ V.deg)⁻¹ * hy
    · have h₂ := (h V W hV hW).2
      have hx := mul_inv_cancel₀ (ha V.deg)
      have hy := mul_inv_cancel₀ (ha W.deg)
      rw [zpow_neg, zpow_neg] at h₂
      linear_combination
        Pointed.scalar f * (a : ℚ) ^ V.deg * (a : ℚ) ^ W.deg * h₂ -
          c V * Pointed.scalar f * (a : ℚ) ^ W.deg * hx +
          c W * Pointed.scalar f * (a : ℚ) ^ V.deg * hy

/-- Example. For the pivotal character `n ↦ (-1) ^ n` the multiples of the signs are the values of
an ambidextrous trace on all lines. -/
theorem isAmbidextrousTrace_sign (r : ℚ) :
    letI := pivotal (-1)
    IsAmbidextrousTrace ℚ ⊤ (lineForm fun V => r * (-1) ^ V.deg) := by
  refine (isAmbidextrousTrace_lineForm_iff (-1) ⊤ _).2 fun V W _ _ => ?_
  have h (n : ℤ) : (-1 : ℚ) ^ n * (-1) ^ n = 1 := by rw [← mul_zpow]; simp
  simp [mul_assoc, h, inv_neg_one_zpow]

/-- Non-example. For the pivotal character `n ↦ 2 ^ n` the dimensions `2 ^ (-n)` of the lines closed
on the left are not the values of an ambidextrous trace, and on all lines only zero is one. -/
theorem isAmbidextrousTrace_two_iff (c : Line → ℚ) :
    (letI := pivotal (Units.mk0 2 two_ne_zero); IsAmbidextrousTrace ℚ ⊤ (lineForm c)) ↔
      c = 0 := by
  rw [isAmbidextrousTrace_lineForm_iff]
  refine ⟨fun h => funext fun V => ?_, fun h V W _ _ => by simp [h]⟩
  have h₁ := h V (line 1) trivial trivial
  have h₂ := h (line 1) (line 0) trivial trivial
  norm_num at h₁ h₂
  have h0 : c (line 1) = 0 := by linarith [h₂.1, h₂.2]
  simpa [h0, zpow_ne_zero] using h₁.1

/-- Example. On the unit line alone every linear form is an ambidextrous trace, for every pivotal
character. -/
theorem isAmbidextrousTrace_unit (a : ℚˣ) (c : Line → ℚ) :
    letI := pivotal a
    IsAmbidextrousTrace ℚ (fun V => V = line 0) (lineForm c) :=
  (isAmbidextrousTrace_lineForm_iff a _ c).2 fun V W hV hW => by rw [hV, hW]; exact ⟨rfl, rfl⟩

open QuantumGroup QuantumGroup.SemiRestricted in
/-- Example. The simple weight modules of quantum `sl(2)` at `q = exp (π i / r)` whose degree is not
integral have an ambidextrous trace with the values `(-1) ^ (r - 1) r {α} / {r α}` at the
identities, while the trace of their pivotal element `K ^ (1 - r)` vanishes. -/
theorem exists_isAmbidextrousTrace_weightModules (r : ℕ) [NeZero r] (hr : 2 ≤ r) :
    ∃ t : ∀ V : WeightRep r, (V ⟶ V) →ₗ[ℂ] ℂ,
      IsAmbidextrousTrace ℂ (RelativeModular.IsGenericSimple ℂ (WeightRep.hasDegree r)
        (Set.range fun n : ℤ => ((n : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)))) t ∧
      ∀ α : ℂ, (∀ n : ℤ, α ≠ n) →
        t (WeightRep.typical r α) (𝟙 _) =
          (-1) ^ (r - 1) * r * CGP.qBrace r α / CGP.qBrace r (r * α) ∧
        t (WeightRep.typical r α) (𝟙 _) ≠ 0 ∧
        LinearMap.trace ℂ (WeightRep.typical r α).obj.V ((WeightRep.typical r α).obj.ρ
          (QuantumSlTwo.Kinv (UnrolledSl2.rootQ r) ^ (r - 1))) = 0 := by
  obtain ⟨d, hC, hd⟩ := WeightRep.exists_isRelativeSpherical (r := r)
  obtain ⟨t, ht, htd⟩ := hC.isPairwiseAmbidextrous.exists_isAmbidextrousTrace
  refine ⟨t, ht, fun α hα => ?_⟩
  have h : t (WeightRep.typical r α) (𝟙 _) =
      (-1) ^ (r - 1) * r * CGP.qBrace r α / CGP.qBrace r (r * α) := by
    rw [← hd α hα]
    exact htd _ (FurtherTheory.WeightModules.isGenericSimple_typical hα)
  refine ⟨h, ?_, WeightRep.trace_Kinv_pow_typical hr α⟩
  rw [h, ← CGP.ModifiedDim.eq_of_not_int (NeZero.ne r) hα]
  exact CGP.ModifiedDim.ne_zero (NeZero.ne r) (Or.inl hα)

section General

universe w v u

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [PivotalCategoryB C]

/-- Example. The trace of endomorphisms of a spherical category is an ambidextrous trace on all
objects. -/
theorem isAmbidextrousTrace_scalarTrace [IsSpherical C]
    (hu : Function.Bijective (algebraMap k (End (𝟙_ C)))) :
    IsAmbidextrousTrace k ⊤ fun _ : C =>
      { toFun := scalarTrace k
        map_add' := scalarTrace_add k hu
        map_smul' := scalarTrace_smul k hu } := by
  have hdual {V : C} (g : (Vᘁ : C) ⟶ (Vᘁ : C)) :
      scalarTrace k ((pivotalIso V).hom ≫ gᘁ ≫ (pivotalIso V).inv) = scalarTrace k g := by
    rw [← Category.assoc, scalarTrace_comp_comm, ← Category.assoc, Iso.inv_hom_id,
      Category.id_comp, scalarTrace, scalarTrace, leftTrace_eq_rightTrace_rightAdjointMate g,
      IsSpherical.leftTrace_eq_rightTrace]
  have hr {V W : C} (f : V ⊗ W ⟶ V ⊗ W) :
      scalarTrace k (partialTracePlus pivotalNatIso f) = scalarTrace k f := by
    rw [partialTracePlus_eq_ptrRight, scalarTrace, scalarTrace,
      IsSpherical.leftTrace_eq_rightTrace, IsSpherical.leftTrace_eq_rightTrace, rightTrace_tensor]
    rfl
  have hl {V W : C} (f : V ⊗ W ⟶ V ⊗ W) :
      scalarTrace k (partialTraceMinus pivotalNatIso f) = scalarTrace k f := by
    rw [partialTraceMinus_eq_ptrLeft, scalarTrace, scalarTrace, leftTrace_tensor]
    rfl
  exact ⟨fun V W _ _ f => (hdual _).trans ((hl f).trans (hr f).symm),
    fun V W _ _ f => (hdual _).trans ((hr f).trans (hl f).symm)⟩

/-- Property. An ambidextrous trace is cyclic. -/
theorem IsAmbidextrousTrace.comp_comm {O : ObjectProperty C} {t : ∀ V : C, (V ⟶ V) →ₗ[k] k}
    (h : IsAmbidextrousTrace k O t) {V W : C} (hV : O V) (hW : O W) (f : V ⟶ W) (g : W ⟶ V) :
    t V (f ≫ g) = t W (g ≫ f) := by
  have h₁ := h.left V W hV hW (g ▷ (Vᘁ : C) ≫ capCupRight V ≫ f ▷ (Vᘁ : C))
  rw [partialTracePlus_eq_ptrRight, ptrRight_natural, ptrRight_capCupRight, Category.id_comp,
    partialTraceMinus_eq_ptrLeft, ptrLeft_cyclic, Category.assoc, ← comp_whiskerRight,
    ptrLeft_capCupRight_whiskerRight] at h₁
  have h₂ := pivotalIso_naturality (f ≫ g)
  rw [← h₁, ← Category.assoc, ← h₂, Category.assoc, Iso.hom_inv_id, Category.comp_id]

/-- Property. On simple objects that are closed under duals a function that is invariant under
duality gives the values at the identities of an ambidextrous trace exactly when it compares the two
partial traces of every endomorphism of a tensor product: `d V * ⟨tr_W f⟩ = d W * ⟨tr_V f⟩`. -/
theorem exists_isAmbidextrousTrace_iff {A : ObjectProperty C} {d : C → k}
    (hs : ∀ V, A V → ModifiedTrace.IsSimple k V) (hA : ∀ V, A V → A (Vᘁ : C))
    (hd : ∀ V, A V → d (Vᘁ : C) = d V) :
    (∃ t : ∀ V : C, (V ⟶ V) →ₗ[k] k, IsAmbidextrousTrace k A t ∧ ∀ V, A V → t V (𝟙 V) = d V) ↔
      ∀ V W : C, A V → A W → ∀ (f : V ⊗ W ⟶ V ⊗ W) (a b : k),
        partialTracePlus pivotalNatIso f = a • 𝟙 V →
          partialTraceMinus pivotalNatIso f = b • 𝟙 W → d V * a = d W * b := by
  refine ⟨fun ⟨t, ht, htd⟩ V W hV hW f a b ha hb =>
    (ht.isPairwiseAmbidextrous hs hA fun V hV => ⟨(htd V hV).symm, hd V hV⟩).mul_eq_mul hV hW f ha
      hb, fun h => ModifiedTrace.IsPairwiseAmbidextrous.exists_isAmbidextrousTrace
      ⟨fun {V} hV => hs V hV, fun {V} hV => hA V hV, fun {V} hV => hd V hV,
        fun {V W} hV hW f => h V W hV hW f _ _ ?_ ?_⟩⟩
  · rw [partialTracePlus_eq_ptrRight]
    exact ((hs V hV).endScalar_smul_id_eq _).symm
  · rw [partialTraceMinus_eq_ptrLeft]
    exact ((hs W hW).endScalar_smul_id_eq _).symm

end General

section Ribbon

universe w v u

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C]

/-- Property. On an ideal of a ribbon category the ambidextrous traces for the pivotal structure of
the twist are the modified traces. -/
theorem isAmbidextrousTrace_iff_isRightTrace {θ : 𝟭 C ≅ 𝟭 C} (h : IsRibbon θ) {I : ObjectProperty C}
    (hI : ModifiedTrace.IsIdeal I) (t : ∀ V : C, (V ⟶ V) →ₗ[k] k) :
    (letI := twistPivotal θ h.1; IsAmbidextrousTrace k I t) ↔
      ModifiedTrace.IsRightTrace θ I fun V => t V.obj := by
  let _ := twistPivotal θ h.1
  constructor
  · refine fun ht => ModifiedTrace.isRightTrace_of_ambidextrous h hI fun V W g f hf => ?_
    have h₁ := ht.right V.obj W.obj V.property W.property g
    rwa [partialTracePlus_eq_ptrRight, partialTraceMinus_eq_ptrLeft,
      ModifiedTrace.ptrRight_twistPivotal h, ModifiedTrace.ptrLeft_twistPivotal h, ← hf,
      ← Category.assoc, ← pivotalIso_naturality, Category.assoc, Iso.hom_inv_id,
      Category.comp_id] at h₁
  · intro ht
    have hd {V : C} (hV : I V) (g : (Vᘁ : C) ⟶ (Vᘁ : C)) :
        t V ((pivotalIso V).hom ≫ gᘁ ≫ (pivotalIso V).inv) = t (Vᘁ : C) g := by
      have hV₁ := ModifiedTrace.IsIdeal.rightDual hI hV
      have hV₂ := ModifiedTrace.IsIdeal.rightDual hI hV₁
      have h₁ := ht.2.2.1 ⟨V, hV⟩ ⟨((Vᘁ : C)ᘁ : C), hV₂⟩ (pivotalIso V).hom
        (gᘁ ≫ (pivotalIso V).inv)
      rw [Category.assoc, Iso.inv_hom_id, Category.comp_id] at h₁
      exact h₁.trans (ModifiedTrace.isRightTrace_rightAdjointMate ht ⟨_, hV₁⟩ hV₂ g)
    refine ⟨fun V W hV hW f => ?_, fun V W hV hW f => ?_⟩
    · have hV₁ := ModifiedTrace.IsIdeal.rightDual hI hV
      have hW₁ := (hI.2 W (Vᘁ : C) hW).1
      rw [hd hV, partialTracePlus_eq_ptrRight, partialTraceMinus_eq_ptrLeft,
        ModifiedTrace.ptrRight_twistPivotal h, ModifiedTrace.ptrLeft_twistPivotal h]
      exact (ModifiedTrace.isRightTrace_leftPartialTrace ht ⟨_, hV₁⟩ W hW₁ f).symm.trans
        (ht.2.2.2 ⟨W, hW⟩ _ hW₁ f)
    · have hV₁ := ModifiedTrace.IsIdeal.rightDual hI hV
      have hW₁ := (hI.2 W (Vᘁ : C) hW).2
      rw [hd hV, partialTracePlus_eq_ptrRight, partialTraceMinus_eq_ptrLeft,
        ModifiedTrace.ptrRight_twistPivotal h, ModifiedTrace.ptrLeft_twistPivotal h]
      exact (ht.2.2.2 ⟨_, hV₁⟩ W hW₁ f).symm.trans
        (ModifiedTrace.isRightTrace_leftPartialTrace ht ⟨W, hW⟩ _ hW₁ f)

end Ribbon

end

end FurtherTheory.AmbidextrousTraceSanity

namespace Supplements.AmbidextrousTrace

open CategoryTheory MonoidalCategory TensorCat PivotalCategoryB FurtherTheory

universe w v u

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [PivotalCategoryB C]

/-- Property. The values of an ambidextrous trace at the identities are proportional to the left
dimensions and to the right ones. So an ambidextrous trace on a class that contains the unit object
and an object whose two dimensions differ vanishes at all identities. -/
theorem mul_apply_id {O : ObjectProperty C} {t : ∀ V : C, (V ⟶ V) →ₗ[k] k}
    (h : IsAmbidextrousTrace k O t) {V W : C} (hV : O V) (hW : O W) {a b a' b' : k}
    (ha : leftTrace (𝟙 V) = a • 𝟙 (𝟙_ C)) (hb : leftTrace (𝟙 W) = b • 𝟙 (𝟙_ C))
    (ha' : rightTrace (𝟙 V) = a' • 𝟙 (𝟙_ C)) (hb' : rightTrace (𝟙 W) = b' • 𝟙 (𝟙_ C)) :
    b * t V (𝟙 V) = a * t W (𝟙 W) ∧ b' * t V (𝟙 V) = a' * t W (𝟙 W) := by
  have hl : ∀ {X Y : C} {c : k}, leftTrace (𝟙 X) = c • 𝟙 (𝟙_ C) →
      partialTraceMinus pivotalNatIso (𝟙 (X ⊗ Y)) = c • 𝟙 Y := fun {X Y c} hc => by
    rw [partialTraceMinus_eq_ptrLeft, ptrLeft, Pivotal.leftPartialTrace_id, ← leftTrace_eq, hc]
    simp
  have hr : ∀ {X Y : C} {c : k}, rightTrace (𝟙 X) = c • 𝟙 (𝟙_ C) →
      partialTracePlus pivotalNatIso (𝟙 (Y ⊗ X)) = c • 𝟙 Y := fun {X Y c} hc => by
    rw [partialTracePlus_eq_ptrRight, ptrRight, Pivotal.rightPartialTrace_id, ← rightTrace_eq, hc]
    simp
  have hd : ∀ c : k, (pivotalIso V).hom ≫ (c • 𝟙 (Vᘁ : C))ᘁ ≫ (pivotalIso V).inv = c • 𝟙 V := by
    intro c
    rw [← rightAdjointMate_id]
    simp [rightAdjointMate]
  have e1 := h.left V W hV hW (𝟙 _)
  have e2 := h.right V W hV hW (𝟙 _)
  rw [hl hb, hr (c := a) (by rw [← ha, leftTrace_eq_rightTrace_rightAdjointMate,
    rightAdjointMate_id]), hd, map_smul, map_smul] at e1
  rw [hr hb', hl (c := a') (by rw [← ha', leftTrace_eq_rightTrace_rightAdjointMate,
    rightAdjointMate_id, PivotalSanity.rightTrace_id_doubleDual]), hd, map_smul, map_smul] at e2
  exact ⟨e1, e2⟩

end Supplements.AmbidextrousTrace
