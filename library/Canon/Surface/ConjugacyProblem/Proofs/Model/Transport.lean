/-
Marked surfaces of one genus have the same curves and crossing numbers.
-/
import Canon.Bridge.Proofs.Surface.DehnNielsenBaer.Inner
import Canon.Lemmas.FundamentalGroup.BasePoint
import Canon.Other.Proofs.Lemmas.Manifold.Surface.IsotopicDiffeomorph
import Canon.Surface.ConjugacyProblem.Proofs.Model.Curves

/-!
# Change of the model

Two marked surfaces of one genus are diffeomorphic by a map which respects the markings up to
conjugation, since they are homeomorphic and every automorphism of the group is induced.  So they
have the same classes of curves, with the same crossing numbers, and a family of curves with its
bounds need be found on one of them only.

## Main results

* `NormalSurfaces.Conjugacy.MarkedSurface.exists_diffeomorph_carries_same`: the diffeomorphism.
* `MarkedSurface.exists_carries_of_curve`: the classes of curves are the same.
* `MarkedSurface.inter_congr`: the crossing numbers are the same.

This file contains lemmas and auxiliary definitions only.
-/

noncomputable section

open Set Function Topology Canon Surface
open scoped Manifold ContDiff unitInterval
open Canon.CharacterVariety.CharacterRigidity (SurfaceGroup)

namespace NormalSurfaces.Conjugacy

/-- A loop which represents a class at one base point represents its image at another one. -/
theorem loopRepresents_changeBase {X : Type*} [TopologicalSpace X] {x₀ x₁ : X} (q : Path x₀ x₁)
    {g : FundamentalGroup X x₁} {γ : ℝ → X} (h : LoopRepresents γ g) :
    LoopRepresents γ (FundamentalGroup.fundamentalGroupMulEquivOfPath q.symm g) := by
  obtain ⟨ℓ, p, hℓ, rfl⟩ := h
  refine ⟨ℓ, q.trans p, hℓ, congrArg FundamentalGroup.fromPath ?_⟩
  show (Path.Homotopic.Quotient.mk q.symm.symm).trans
    ((Path.Homotopic.Quotient.mk ((p.trans ℓ).trans p.symm)).trans
      (Path.Homotopic.Quotient.mk q.symm)) = _
  simp only [Path.symm_symm, Path.trans_symm, Path.Homotopic.Quotient.mk_trans,
    Path.Homotopic.Quotient.mk_symm, Path.Homotopic.Quotient.trans_assoc]

namespace MarkedSurface

variable {G : ℕ} (M M' : MarkedSurface G)

/-- **A diffeomorphism which respects the markings.** -/
theorem exists_diffeomorph_carries_same :
    ∃ Φ : M.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ M'.carrier, ∀ γ q, M.Carries γ q →
      M'.Carries (γ.image Φ.contMDiff Φ.injective fun z =>
        (Φ.mfderivToContinuousLinearEquiv (by simp) z).injective) q := by
  obtain ⟨e₁⟩ := M.isOfType.nonempty_homeomorph_closedModel
  obtain ⟨e₂⟩ := M'.isOfType.nonempty_homeomorph_closedModel
  set h : M.carrier ≃ₜ M'.carrier := e₁.trans e₂.symm
  set q₀ := PathConnectedSpace.somePath M'.base (h M.base)
  set A : FundamentalGroup M.carrier M.base ≃* FundamentalGroup M'.carrier M'.base :=
    (MulEquiv.ofBijective _ (FundamentalGroup.map_homeomorph_bijective h M.base)).trans
      (FundamentalGroup.fundamentalGroupMulEquivOfPath q₀.symm)
  set μ : SurfaceGroup G ≃* FundamentalGroup.Concat M'.carrier M'.base :=
    M.marking.trans (MulEquiv.op A)
  obtain ⟨f, hf, c, hc⟩ := (toOuterMulAut_surjective_proved (by have := M.two_le; omega)
    M'.isOfType M'.base).1 (μ.symm.trans M'.marking)
  obtain ⟨Φ, F, hF, hF0, hF1⟩ := Canon.exists_diffeomorph_areIsotopic (h.trans f)
  refine ⟨Φ, fun γ q ⟨x, hx, hq, hrep⟩ => ?_⟩
  subst hq
  refine ⟨x, hx, rfl, ?_⟩
  have h1 : LoopRepresents (fun t => h (γ t)) (A (M.elt x)) :=
    loopRepresents_changeBase q₀ (show LoopRepresents (fun t => h (γ t))
        (FundamentalGroup.map (h : C(M.carrier, M'.carrier)) M.base (M.elt x)) by
      refine cast (congrArg (LoopRepresents _) ?_)
        (hrep.mapOfEq (h : C(M.carrier, M'.carrier)) rfl)
      rw [FundamentalGroup.mapOfEq_apply]
      exact Path.Homotopic.Quotient.cast_rfl_rfl _)
  obtain ⟨a, ha⟩ := Path.Homotopic.Quotient.mk_surjective
    (FundamentalGroup.toPath (A (M.elt x)))
  have hmk : FundamentalGroup.Concat.mk a = μ x := by
    rw [FundamentalGroup.Concat.mk, ha]
    rfl
  have hmap := h1.mapOfEq (f : C(M'.carrier, M'.carrier)) hf
  have hconj : IsConj (FundamentalGroup.mapOfEq (f : C(M'.carrier, M'.carrier)) hf (A (M.elt x)))
      (M'.elt x) := by
    have h := congrArg MulOpposite.unop (hc a)
    rw [hmk] at h
    simp only [MulEquiv.trans_apply, MulEquiv.symm_apply_apply, MulOpposite.unop_mul,
      MulOpposite.unop_inv] at h
    have hm : (FundamentalGroup.Concat.mk ((a.map f.continuous).cast hf.symm hf.symm)).unop =
        FundamentalGroup.mapOfEq (f : C(M'.carrier, M'.carrier)) hf (A (M.elt x)) := by
      rw [show A (M.elt x) = FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk a) by rw [ha],
        FundamentalGroup.mapOfEq_apply]
      rfl
    rw [hm] at h
    exact isConj_iff.2 ⟨c.unop⁻¹, by rw [inv_inv, mul_assoc]; exact h.symm⟩
  have hc' : Continuous fun p : ℝ × ℝ => (F (projIcc 0 1 zero_le_one p.1, γ p.2)).2 :=
    continuous_snd.comp (F.continuous.comp ((continuous_projIcc.comp continuous_fst).prodMk
      (γ.contMDiff_toFun.continuous.comp continuous_snd)))
  have hk := LoopRepresents.of_homotopy (H := ⟨_, hc'⟩)
    (fun s t => congrArg (fun z => (F (projIcc 0 1 zero_le_one s, z)).2) (γ.periodic t))
    (show LoopRepresents (fun t => (F (projIcc 0 1 zero_le_one 0, γ t)).2) (M'.elt x) by
      simpa [hF0, comp_def] using hmap.of_isConj hconj)
  simp only [ContinuousMap.coe_mk, projIcc_right] at hk
  simpa [hF1, SimpleClosedCurve.image, comp_def] using hk

/-- The classes of curves are the same on all marked surfaces of the genus. -/
theorem exists_carries_of_curve (c : M.Curve) : ∃ γ, M'.Carries γ c.1 := by
  obtain ⟨γ, hγ⟩ := c.2
  obtain ⟨Φ, hΦ⟩ := M.exists_diffeomorph_carries_same M'
  exact ⟨_, hΦ γ c.1 hγ⟩

/-- **The crossing numbers are the same** on all marked surfaces of the genus. -/
theorem inter_congr {c d : M.Curve} {c' d' : M'.Curve} (hc : c'.1 = c.1) (hd : d'.1 = d.1) :
    M'.inter c' d' = M.inter c d := by
  suffices key : ∀ (M M' : MarkedSurface G) (c d : M.Curve) (c' d' : M'.Curve),
      c'.1 = c.1 → d'.1 = d.1 → M'.inter c' d' ≤ M.inter c d from
    le_antisymm (key M M' c d c' d' hc hd) (key M' M c' d' c d hc.symm hd.symm)
  intro M M' c d c' d' hc hd
  obtain ⟨o⟩ := M.nonempty_orientation
  obtain ⟨γ, δ, hγ, hδ, ht, hmin, -⟩ := M.exists_minimal_pair c d
  obtain ⟨Φ, hΦ⟩ := M.exists_diffeomorph_carries_same M'
  rw [inter_eq_ncard hγ hδ ht hmin]
  have hfin := finite_inter_range o ht
  refine (inter_le_ncard (hc ▸ hΦ γ c.1 hγ) (hd ▸ hΦ δ d.1 hδ) ?_).trans_eq ?_ <;>
    simp only [SimpleClosedCurve.range, SimpleClosedCurve.image] <;>
    rw [range_comp, range_comp, ← image_inter (f := ⇑Φ) Φ.injective]
  · exact hfin.image _
  · exact ncard_image_of_injective _ Φ.injective

end MarkedSurface

end NormalSurfaces.Conjugacy

end
