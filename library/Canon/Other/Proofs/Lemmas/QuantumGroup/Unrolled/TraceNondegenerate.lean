import Canon.Other.Proofs.Lemmas.QuantumGroup.Unrolled.Grading
import Canon.Other.Proofs.Lemmas.QuantumGroup.Unrolled.ProjectiveTrace
import Canon.Other.Proofs.Lemmas.QuantumInvariant.RenormalizedInvariant

/-!
# Duality and non-degeneracy of the trace on projective modules

A modified trace takes the same value on the identity of an object and of its dual. A typical
module with non-integral parameter splits off every weight module it maps to or from, so the
trace on projective modules pairs morphisms into and out of a projective module without kernel on
either side.

## Main results

* `Canon.IsModifiedTrace.apply_id_rightDual`
* `Canon.UnrolledWeightModule.exists_projectiveTrace_comp_ne_zero`
* `Canon.UnrolledWeightModule.exists_projectiveTrace_comp_ne_zero'`
-/

noncomputable section

open CategoryTheory MonoidalCategory ExactPairing Limits

namespace Canon

universe w v u

section Dual

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategory C]

/-- Closing up the first factor of an evaluation followed by a coevaluation gives the identity. -/
lemma leftPartialTrace_evaluation_coevaluation (V : C) :
    leftPartialTrace V (pivotalEvaluation V ≫ η_ V Vᘁ) = 𝟙 (Vᘁ : C) := by
  calc
    leftPartialTrace V (pivotalEvaluation V ≫ η_ V Vᘁ)
      = 𝟙 _ ⊗≫ η_ Vᘁ (Vᘁ)ᘁ ▷ (Vᘁ : C) ⊗≫ (Vᘁ : C) ◁ (((PivotalCategory.pivotalIso V).inv ≫
          (PivotalCategory.pivotalIso V).hom) ▷ (Vᘁ : C)) ⊗≫
            (Vᘁ : C) ◁ ε_ Vᘁ (Vᘁ)ᘁ ⊗≫ ((Vᘁ : C) ◁ η_ V Vᘁ ⊗≫ ε_ V Vᘁ ▷ (Vᘁ : C)) ⊗≫ 𝟙 _ := by
        rw [leftPartialTrace, pivotalEvaluation, pivotalCoevaluation]; monoidal
    _ = 𝟙 _ ⊗≫ (η_ Vᘁ (Vᘁ)ᘁ ▷ (Vᘁ : C) ⊗≫ (Vᘁ : C) ◁ ε_ Vᘁ (Vᘁ)ᘁ) ⊗≫
          ((Vᘁ : C) ◁ η_ V Vᘁ ⊗≫ ε_ V Vᘁ ▷ (Vᘁ : C)) ⊗≫ 𝟙 _ := by
        rw [Iso.inv_hom_id]; monoidal
    _ = 𝟙 (Vᘁ : C) := by
        rw [evaluation_coevaluation'', coevaluation_evaluation'']; monoidal

/-- Closing up a composite through `J ⊗ X` is the composite of the two bent morphisms. -/
lemma rightPartialTrace_comp_eq_bend {J X V : C} (q : J ⊗ X ⟶ V) (g : V ⟶ J ⊗ X) :
    rightPartialTrace X (q ≫ g) = tensorRightHomEquiv J X (Xᘁ : C) V q ≫
      (tensorRightHomEquiv V (Xᘁ : C) (Xᘁ)ᘁ J).symm
        (g ≫ J ◁ (PivotalCategory.pivotalIso X).hom) := by
  simp [rightPartialTrace, tensorRightHomEquiv, pivotalEvaluation]

variable {k : Type w} [CommRing k] [Preadditive C] [Linear k C] {I : ObjectProperty C}
  {t : ∀ P : C, I P → ((P ⟶ P) →ₗ[k] k)}

/-- A modified trace on an ideal has the same value on the identity of an object and of its
dual. -/
theorem IsModifiedTrace.apply_id_rightDual (ht : IsModifiedTrace k I t) (hI : IsObjectIdeal I)
    {V : C} (hV : I V) : t (Vᘁ : C) (hI.rightDual hV) (𝟙 _) = t V hV (𝟙 V) := by
  rw [← leftPartialTrace_evaluation_coevaluation V,
    ← ht.left_partial (hI.rightDual hV) (hI.tensor_right _ hV),
    ht.right_partial hV, rightPartialTrace_evaluation_coevaluation]

end Dual

namespace UnrolledWeightModule

open UnrolledQuantumGroup ModifiedTraceConstruction

variable {r : ℕ} [r.AtLeastTwo]

/-- A non-zero morphism between typical modules with non-integral parameters is an
isomorphism. -/
lemma isIso_of_ne_zero {α β : ℂ} (hα : ∀ n : ℤ, α ≠ n)
    {f : highestWeightModule r α ⟶ highestWeightModule r β} (hf : f ≠ 0) : IsIso f :=
  have hinj := injective_of_ne_zero (.inl hα) hf
  isIso_of_bijective ⟨hinj, (LinearMap.injective_iff_surjective
    (f := (linearMap f : (Fin r → ℂ) →ₗ[ℂ] (Fin r → ℂ)))).1 hinj⟩

/-- The degree of `V_α`. -/
lemma weightDegree_self (α : ℂ) : weightDegree (r := r)
    (QuotientAddGroup.mk (hwWeight r α (0 : ℕ))) (highestWeightModule r α) :=
  weightDegree_highestWeightModule rfl

/-- The degree of `V_α` is not integral when `α` is not an integer. -/
lemma noIntegralWeight_of_degree_self {α : ℂ} (hα : ∀ n : ℤ, α ≠ n) {X : UnrolledWeightModule r}
    (hX : weightDegree (QuotientAddGroup.mk (hwWeight r α (0 : ℕ))) X) :
    NoIntegralWeight X.obj :=
  noIntegralWeight_of_weightDegree (fun ⟨n, hn⟩ => by
    obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.1 (QuotientAddGroup.eq.1 hn)
    simp only [zsmul_eq_mul, hwWeight] at hk
    exact hα (n + 2 * k - r + 1) (by push_cast at hk ⊢; linear_combination -hk)) hX

/-- A non-zero morphism out of `V_α`, `α` not an integer, splits. -/
theorem exists_retraction {α : ℂ} (hα : ∀ n : ℤ, α ≠ n) {W : UnrolledWeightModule r}
    {f : highestWeightModule r α ⟶ W} (hf : f ≠ 0) : ∃ p, f ≫ p = 𝟙 _ := by
  obtain ⟨n, F, c, hc, b, ⟨hb⟩, ⟨e⟩⟩ := isSumOfHomogeneous W
  obtain ⟨i, hi⟩ : ∃ i, (f ≫ e.hom) ≫ b.π i ≠ 0 := by
    by_contra! h
    refine hf ((cancel_mono e.hom).1 (hb.isLimit.hom_ext fun j => ?_))
    exact (h j.as).trans (by simp)
  have hci : QuotientAddGroup.mk (hwWeight r α (0 : ℕ)) = c i := by_contra fun h =>
    hi ((isObjectGrading_weightDegree (r := r)).hom_eq_zero h (weightDegree_self α) (hc i) _)
  obtain ⟨m, a, ha, B, ⟨hB⟩, ⟨e'⟩⟩ :=
    exists_decomposition_highestWeightModule (noIntegralWeight_of_degree_self hα (hci ▸ hc i))
  obtain ⟨j, hj⟩ : ∃ j, (((f ≫ e.hom) ≫ b.π i) ≫ e'.hom) ≫ B.π j ≠ 0 := by
    by_contra! h
    refine hi ((cancel_mono e'.hom).1 (hB.isLimit.hom_ext fun l => ?_))
    exact (h l.as).trans (by simp)
  have := isIso_of_ne_zero hα hj
  exact ⟨e.hom ≫ b.π i ≫ e'.hom ≫ B.π j ≫ inv ((((f ≫ e.hom) ≫ b.π i) ≫ e'.hom) ≫ B.π j),
    by simpa only [Category.assoc] using
      IsIso.hom_inv_id ((((f ≫ e.hom) ≫ b.π i) ≫ e'.hom) ≫ B.π j)⟩

/-- A non-zero morphism into `V_α`, `α` not an integer, splits. -/
theorem exists_section {α : ℂ} (hα : ∀ n : ℤ, α ≠ n) {W : UnrolledWeightModule r}
    {f : W ⟶ highestWeightModule r α} (hf : f ≠ 0) : ∃ s, s ≫ f = 𝟙 _ := by
  obtain ⟨n, F, c, hc, b, ⟨hb⟩, ⟨e⟩⟩ := isSumOfHomogeneous W
  obtain ⟨i, hi⟩ : ∃ i, b.ι i ≫ e.inv ≫ f ≠ 0 := by
    by_contra! h
    refine hf ((cancel_epi e.inv).1 (hb.isColimit.hom_ext fun j => ?_))
    exact (h j.as).trans (by simp)
  have hci : c i = QuotientAddGroup.mk (hwWeight r α (0 : ℕ)) := by_contra fun h =>
    hi ((isObjectGrading_weightDegree (r := r)).hom_eq_zero h (hc i) (weightDegree_self α) _)
  obtain ⟨m, a, ha, B, ⟨hB⟩, ⟨e'⟩⟩ :=
    exists_decomposition_highestWeightModule (noIntegralWeight_of_degree_self hα (hci ▸ hc i))
  obtain ⟨j, hj⟩ : ∃ j, B.ι j ≫ e'.inv ≫ b.ι i ≫ e.inv ≫ f ≠ 0 := by
    by_contra! h
    refine hi ((cancel_epi e'.inv).1 (hB.isColimit.hom_ext fun l => ?_))
    exact (h l.as).trans (by simp)
  have := isIso_of_ne_zero (ha j).1 hj
  exact ⟨inv (B.ι j ≫ e'.inv ≫ b.ι i ≫ e.inv ≫ f) ≫ B.ι j ≫ e'.inv ≫ b.ι i ≫ e.inv,
    by simpa only [Category.assoc] using
      IsIso.inv_hom_id (B.ι j ≫ e'.inv ≫ b.ι i ≫ e.inv ≫ f)⟩

/-- The trace of a composite through a retract of `J ⊗ X` is that of the bent composite. -/
lemma projectiveTrace_comp {P X V : UnrolledWeightModule r} [Projective P]
    (R : Retract P (idealGenerator r ⊗ X)) (q : idealGenerator r ⊗ X ⟶ V) (h : V ⟶ P)
    [Projective (idealGenerator r)] :
    projectiveTrace r P ‹_› ((R.i ≫ q) ≫ h) =
      projectiveTrace r (idealGenerator r) ‹_› (rightPartialTrace X (q ≫ h ≫ R.i)) := by
  have hJX : Projective (idealGenerator r ⊗ X) := projective_tensor _ _
  have ht := isModifiedTrace_projectiveTrace (r := r)
  rw [← ht.right_partial ‹_› hJX, Category.assoc,
    ht.cyclic ‹Projective P› hJX R.i (q ≫ h), Category.assoc]

/-- Into a projective module: no morphism but zero pairs to zero with all morphisms back. -/
theorem exists_projectiveTrace_comp_ne_zero {P V : UnrolledWeightModule r} [Projective P]
    {h : V ⟶ P} (hh : h ≠ 0) :
    ∃ k : P ⟶ V, projectiveTrace r P ‹_› (k ≫ h) ≠ 0 := by
  obtain ⟨X, ⟨R⟩⟩ := generated_of_projective P
  have hI : ∀ n : ℤ, Complex.I ≠ n := fun n h => by simpa using congrArg Complex.im h
  have := projective_highestWeightModule (r := r) hI
  set J := idealGenerator r
  have hb : (tensorRightHomEquiv V (Xᘁ : UnrolledWeightModule r) (Xᘁ)ᘁ J).symm
      ((h ≫ R.i) ≫ J ◁ (PivotalCategory.pivotalIso X).hom) ≠ 0 := fun e => hh <| by
    have e' := congrArg (tensorRightHomEquiv V (Xᘁ : UnrolledWeightModule r) (Xᘁ)ᘁ J) e
    rw [Equiv.apply_symm_apply] at e'
    have e0 : (h ≫ R.i) ≫ J ◁ (PivotalCategory.pivotalIso X).hom = 0 := by
      rw [e']; simp [tensorRightHomEquiv]
    have : h ≫ R.i = 0 := (cancel_mono (J ◁ (PivotalCategory.pivotalIso X).hom)).1
      (e0.trans zero_comp.symm)
    simpa using congrArg (· ≫ R.r) this
  obtain ⟨s, hs⟩ := exists_section hI hb
  refine ⟨R.i ≫ (tensorRightHomEquiv J X (Xᘁ : UnrolledWeightModule r) V).symm s, ?_⟩
  rw [projectiveTrace_comp R, rightPartialTrace_comp_eq_bend, Equiv.apply_symm_apply, hs,
    projectiveTrace_highestWeightModule I_mem_typicalParameters]
  exact modifiedDim_ne_zero I_mem_typicalParameters

/-- Out of a projective module: no morphism but zero pairs to zero with all morphisms back. -/
theorem exists_projectiveTrace_comp_ne_zero' {P V : UnrolledWeightModule r} [Projective P]
    {k : P ⟶ V} (hk : k ≠ 0) :
    ∃ h : V ⟶ P, projectiveTrace r P ‹_› (k ≫ h) ≠ 0 := by
  obtain ⟨X, ⟨R⟩⟩ := generated_of_projective P
  have hI : ∀ n : ℤ, Complex.I ≠ n := fun n h => by simpa using congrArg Complex.im h
  have := projective_highestWeightModule (r := r) hI
  set J := idealGenerator r
  have ha : tensorRightHomEquiv J X (Xᘁ : UnrolledWeightModule r) V (R.r ≫ k) ≠ 0 :=
    fun e => hk <| by
    have e' := congrArg (tensorRightHomEquiv J X (Xᘁ : UnrolledWeightModule r) V).symm e
    rw [Equiv.symm_apply_apply] at e'
    have e0 : R.r ≫ k = 0 := by rw [e']; simp [tensorRightHomEquiv]
    simpa using congrArg (R.i ≫ ·) e0
  obtain ⟨p, hp⟩ := exists_retraction hI ha
  obtain ⟨g, hg⟩ : ∃ g : V ⟶ J ⊗ X, g ≫ J ◁ (PivotalCategory.pivotalIso X).hom =
      tensorRightHomEquiv V (Xᘁ : UnrolledWeightModule r) (Xᘁ)ᘁ J p :=
    ⟨_ ≫ J ◁ (PivotalCategory.pivotalIso X).inv, by
      rw [Category.assoc, ← whiskerLeft_comp, Iso.inv_hom_id, whiskerLeft_id, Category.comp_id]⟩
  refine ⟨g ≫ R.r, ?_⟩
  have hJX : Projective (J ⊗ X) := projective_tensor _ _
  have ht := isModifiedTrace_projectiveTrace (r := r)
  rw [← Category.assoc, ht.cyclic ‹Projective P› hJX (k ≫ g) R.r,
    show R.r ≫ k ≫ g = (R.r ≫ k) ≫ g from (Category.assoc _ _ _).symm,
    ht.right_partial ‹Projective J› hJX, rightPartialTrace_comp_eq_bend, hg,
      Equiv.symm_apply_apply, hp,
    projectiveTrace_highestWeightModule I_mem_typicalParameters]
  exact modifiedDim_ne_zero I_mem_typicalParameters

end UnrolledWeightModule

end Canon

end
