import Canon.Other.Proofs.Lemmas.Manifold.DiffeomorphOrientation
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.HeightMap
import Canon.Other.Proofs.Lemmas.Manifold.ThickenedOrientation
import Canon.Other.Proofs.Skein.CurveLift
import Canon.Other.Proofs.Skein.SkeinAlgebra
import Mathlib.Analysis.SpecialFunctions.Sigmoid

/-!
# Changes of height of a thickening

The heights `(0, 1)` are the line by the logit, whose inverse is the sigmoid, so a smooth
increasing function of the line with values in `(0, 1)` changes the heights of a thickening.

## Main definitions

* `Skein.lineHeight`: the diffeomorphism of the heights with the line;
* `Skein.reparam`: the change of height of a thickening.
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff Topology

namespace Canon.Skein

/-- The heights are the line, increasingly. -/
def lineHeight : openUnitInterval ≃ₘ⟮𝓘(ℝ), 𝓘(ℝ)⟯ ℝ where
  toFun t := Real.log ((t : ℝ) / (1 - t))
  invFun y := ⟨Real.sigmoid y, Real.sigmoid_pos y, Real.sigmoid_lt_one y⟩
  left_inv t := by
    obtain ⟨t, h₀, h₁⟩ := t
    refine Subtype.ext ?_
    show Real.sigmoid (Real.log (t / (1 - t))) = t
    have h₁' : 0 < 1 - t := sub_pos.2 h₁
    rw [Real.sigmoid_def, Real.exp_neg, Real.exp_log (div_pos h₀ h₁')]
    field_simp
    ring
  right_inv y := by
    show Real.log (Real.sigmoid y / (1 - Real.sigmoid y)) = y
    rw [← Real.sigmoid_neg, ← Real.sigmoid_mul_rexp_neg, div_mul_cancel_left₀
      (Real.sigmoid_pos y).ne', Real.exp_neg, inv_inv, Real.log_exp]
  contMDiff_toFun := by
    intro t
    have ht : ((1 : ℝ) - t) ≠ 0 := (sub_pos.2 t.2.2).ne'
    have : ContDiffAt ℝ ∞ (fun s : ℝ => Real.log (s / (1 - s))) (t : ℝ) :=
      (contDiffAt_id.div (contDiffAt_const.sub contDiffAt_id) ht).log
        (div_ne_zero t.2.1.ne' ht)
    exact this.contMDiffAt.comp t contMDiff_subtype_val.contMDiffAt
  contMDiff_invFun :=
    contMDiff_iff_val.2 (contDiff_sigmoid.of_le le_top).contMDiff

/-- The height of sigmoid `y` is sigmoid `y`. -/
lemma coe_lineHeight_symm (y : ℝ) : (lineHeight.symm y : ℝ) = Real.sigmoid y :=
  rfl

/-- The heights above the middle are the positive ones. -/
lemma lineHeight_pos_iff (t : openUnitInterval) : 0 < lineHeight t ↔ 1 / 2 < (t : ℝ) := by
  conv_rhs => rw [← lineHeight.symm_apply_apply t, coe_lineHeight_symm]
  rw [one_div, ← Real.sigmoid_zero, Real.sigmoid_lt_iff]

/-- The heights below the middle are the negative ones. -/
lemma lineHeight_neg_iff (t : openUnitInterval) : lineHeight t < 0 ↔ (t : ℝ) < 1 / 2 := by
  conv_rhs => rw [← lineHeight.symm_apply_apply t, coe_lineHeight_symm]
  rw [one_div, ← Real.sigmoid_zero, Real.sigmoid_lt_iff]

/-- The heights and the line are oriented alike. -/
lemma isOrientationPreserving_lineHeight :
    IsOrientationPreserving heightOrientation ManifoldOrientation.real lineHeight := by
  refine IsOrientationPreserving.symm_diffeomorph (φ := lineHeight.symm) fun y => ?_
  have hv : PreservesOrientationAt heightOrientation ManifoldOrientation.real
      Subtype.val (lineHeight.symm y) :=
    ManifoldOrientation.isOrientationPreserving_restrict _ _ _
  refine hv.of_comp_left ?_
    ((contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp))
    ((lineHeight.symm.contMDiff y).mdifferentiableAt (by simp))
  refine isOrientationPreserving_real_of_deriv_pos (σ := Real.sigmoid) (fun s => ?_) y
  rw [Real.deriv_sigmoid]
  exact mul_pos (Real.sigmoid_pos s) (sub_pos.2 (Real.sigmoid_lt_one s))

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F]

/-- The change of the heights of a thickening by a function of the line. -/
def reparam (G : ℝ → ℝ) (hG : ∀ y, G y ∈ Ioo (0 : ℝ) 1) (p : F × openUnitInterval) :
    F × openUnitInterval :=
  (p.1, ⟨G (lineHeight p.2), hG _⟩)

/-- A smooth family of functions gives a smooth family of changes of height. -/
lemma contMDiff_reparam {G : ℝ → ℝ → ℝ} (hG : ContDiff ℝ ∞ fun q : ℝ × ℝ => G q.1 q.2)
    (h : ∀ u y, G u y ∈ Ioo (0 : ℝ) 1) :
    ContMDiff (𝓘(ℝ).prod (I.prod 𝓘(ℝ))) (I.prod 𝓘(ℝ)) ∞
      fun q : ℝ × (F × openUnitInterval) => reparam (G q.1) (h q.1) q.2 :=
  contMDiff_snd.fst.prodMk (contMDiff_iff_val.2 (hG.contMDiff.comp
    (contMDiff_fst.prodMk_space (lineHeight.contMDiff.comp contMDiff_snd.snd))))

omit [TopologicalSpace F] in
/-- An injective function gives an injective change of height. -/
lemma injective_reparam {G : ℝ → ℝ} (hG : ∀ y, G y ∈ Ioo (0 : ℝ) 1) (hi : Injective G) :
    Injective (reparam G hG : F × openUnitInterval → _) :=
  fun p q h => by
    obtain ⟨h₁, h₂⟩ := Prod.mk.inj h
    exact Prod.ext h₁ (lineHeight.injective (hi (congrArg Subtype.val h₂)))

variable [FiniteDimensional ℝ E] [IsManifold I ∞ F] (o : ManifoldOrientation I F)

/-- An increasing function gives a change of height that preserves the orientation. -/
lemma isOrientationPreserving_reparam {G : ℝ → ℝ} (hs : ContDiff ℝ ∞ G)
    (hG : ∀ y, G y ∈ Ioo (0 : ℝ) 1) (hpos : ∀ y, 0 < deriv G y) :
    IsOrientationPreserving (thickeningOrientation o) (thickeningOrientation o)
      (reparam G hG) := by
  have hm : ContMDiff 𝓘(ℝ) 𝓘(ℝ) ∞ fun t => (⟨G (lineHeight t), hG _⟩ : openUnitInterval) :=
    contMDiff_iff_val.2 (hs.contMDiff.comp lineHeight.contMDiff)
  have hf : IsOrientationPreserving heightOrientation heightOrientation
      fun t => (⟨G (lineHeight t), hG _⟩ : openUnitInterval) := fun t => ?_
  · have hd : MDifferentiable 𝓘(ℝ) 𝓘(ℝ) fun t => (⟨G (lineHeight t), hG _⟩ : openUnitInterval) :=
      hm.mdifferentiable (by simp)
    rw [show reparam G hG = Prod.map (id : F → F)
      fun t => (⟨G (lineHeight t), hG _⟩ : openUnitInterval) from rfl]
    exact (isOrientationPreserving_id o).prodMap hf mdifferentiable_id hd
  have hv : ∀ s : openUnitInterval, PreservesOrientationAt heightOrientation
      ManifoldOrientation.real Subtype.val s := fun s =>
    ManifoldOrientation.isOrientationPreserving_restrict _ _ s
  exact (hv _).of_comp_left
    (IsOrientationPreserving.comp (isOrientationPreserving_real_of_deriv_pos hpos)
      isOrientationPreserving_lineHeight (hs.contMDiff.mdifferentiable (by simp))
      (lineHeight.contMDiff.mdifferentiable (by simp)) t)
    ((contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp))
    ((hm t).mdifferentiableAt (by simp))

end Canon.Skein
