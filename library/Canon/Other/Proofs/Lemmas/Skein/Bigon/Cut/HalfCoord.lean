import Canon.Other.Proofs.Lemmas.Skein.Bigon.Cut.CoordBand
import Canon.Other.Proofs.Skein.Stated.Bigon.MiddleCut
import Canon.Other.Proofs.Skein.QuantumTrace.StateSum

/-!
# The middle cut in coordinates

In strip coordinates the two halves of the bigon are the two halves of the interval across the
strip; the position along the strip and the height are kept.
-/

noncomputable section

open Set
open scoped Manifold ContDiff Topology

namespace Canon.Skein.Bigon

open SmoothDisc

/-- The projection of a piece of the middle cut in coordinates. -/
def halfMap (k : Fin 2) (p : Spot) : Spot := ((p.1 + (k : ℕ)) / 2, p.2)

/-- The differential of the projection of a piece of the middle cut in coordinates. -/
def halfVec : Spot →L[ℝ] Spot :=
  ((1 / 2 : ℝ) • ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))

/-- The projection of a piece of the middle cut on coordinates of framed points. -/
def halfCoord (k : Fin 2) (c : Spot × Spot) : Spot × Spot := (halfMap k c.1, halfVec c.2)

lemma halfVec_apply (v : Spot) : halfVec v = (v.1 / 2, v.2) := by
  simp [halfVec, div_eq_inv_mul]

lemma hasFDerivAt_halfMap (k : Fin 2) (p : Spot) : HasFDerivAt (halfMap k) halfVec p := by
  have h : HasFDerivAt (fun q : Spot => ((2 : ℝ)⁻¹ * (q.1 + (k : ℕ)), q.2)) halfVec p := by
    refine HasFDerivAt.prodMk ?_ hasFDerivAt_snd
    simpa [one_div] using ((hasFDerivAt_fst (p := p)).add_const ((k : ℕ) : ℝ)).const_mul (2 : ℝ)⁻¹
  exact h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun q => by
    simp [halfMap, div_eq_inv_mul])

lemma halfMap_injective (k : Fin 2) : Function.Injective (halfMap k) := fun p q h => by
  simp only [halfMap, Prod.mk.injEq] at h
  exact Prod.ext (by linarith [h.1]) h.2

lemma halfCoord_injective (k : Fin 2) : Function.Injective (halfCoord k) := fun c d h => by
  simp only [halfCoord, halfVec_apply, Prod.mk.injEq] at h
  exact Prod.ext (halfMap_injective k h.1) (Prod.ext (by linarith [h.2.1]) h.2.2)

/-- The projection of a piece halves the chord at each height. -/
lemma halfProj_stripPoint (k : Fin 2) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (y : ℝ) :
    halfProj k (stripPoint x y) = stripPoint ((x + (k : ℕ)) / 2) y := by
  have hk : (x + (k : ℕ)) / 2 ∈ Icc (0 : ℝ) 1 := by
    fin_cases k <;> simp <;> constructor <;> linarith [hx.1, hx.2]
  have e : √(1 - (y * stripScale y) ^ 2) = stripScale y := by
    rw [show 1 - (y * stripScale y) ^ 2 = stripScale y ^ 2 by
      linear_combination (-1 : ℝ) * stripScale_sq y, Real.sqrt_sq (stripScale_pos y).le]
  refine Subtype.ext (val_injective ?_)
  show SmoothDisc.val (halfDisc k (stripPoint x y).1) = _
  refine ((val_halfDisc k _).trans (congrArg (halfPlane k) (val_stripPoint hx y))).trans ?_
  rw [val_stripPoint hk]
  refine plane_ext ?_ ?_ <;>
    simp only [halfPlane, stripPlane, Canon.planePoint_zero, Canon.planePoint_one, e]
  fin_cases k <;> simp [halfSide] <;> ring

lemma spotOf_thickProj (k : Fin 2) (q : bigon.punctured × ℝ) :
    spotOf (middleCut.thickProj k q) = halfMap k (spotOf q) := by
  obtain ⟨hk, hx⟩ : (stripInv q.1).1 ∈ Icc (0 : ℝ) 1 ∧ ((stripInv q.1).1 + (k : ℕ)) / 2 ∈ Icc (0 :
    ℝ) 1 := by
    have h := stripInv_mem q.1
    refine ⟨h, ?_⟩
    fin_cases k <;> simp <;> constructor <;> linarith [h.1, h.2]
  have e : halfProj k q.1 = stripPoint (((stripInv q.1).1 + (k : ℕ)) / 2) (stripInv q.1).2 := by
    conv_lhs => rw [← stripPoint_stripInv q.1]
    exact halfProj_stripPoint k hk _
  show spotOf (halfProj k q.1, q.2) = _
  rw [e]
  simp [spotOf, halfMap, stripInv_stripPoint hx]

/-- The projection of a piece on framed points, in coordinates. -/
lemma frameCoord_framedProj (k : Fin 2) (f : FramedPoint bigon.punctured) :
    frameCoord (middleCut.framedProj k f) = halfCoord k (frameCoord f) := by
  have hg : ContMDiff thickeningModel thickeningModel ∞ (middleCut.thickProj k) :=
    ((middleCut.proj_contMDiff k).comp contMDiff_fst).prodMk contMDiff_snd
  have h₁ := (hasMFDerivAt_spotOf (middleCut.thickProj k f.proj)).comp f.proj
    ((hg f.proj).mdifferentiableAt (by simp)).hasMFDerivAt
  have h₂ := (hasFDerivAt_halfMap k (spotOf f.proj)).hasMFDerivAt.comp f.proj
    (hasMFDerivAt_spotOf f.proj)
  exact Prod.ext (spotOf_thickProj k f.proj) (DFunLike.congr_fun (hasMFDerivAt_unique h₁
    (h₂.congr_of_eventuallyEq (Filter.Eventually.of_forall (spotOf_thickProj k)))) f.2)

/-- The inverse image under the middle cut, in coordinates. -/
lemma isPreimage_middleCut_iff {α : Tangle bigon.punctured}
    {β : Fin 2 → Tangle bigon.punctured} :
    middleCut.IsPreimage α β ↔ ∀ k, frameCoord '' (β k).support =
      {c | c.1 ∈ slab ∧ halfCoord k c ∈ frameCoord '' α.support} := by
  constructor
  · intro h k
    have hk : (β k).support = middleCut.framedProj k ⁻¹' α.support := h k
    refine Set.ext fun c => ⟨?_, ?_⟩
    · rintro ⟨f, hf, rfl⟩
      exact ⟨frameCoord_mem_slab f, _, hk.subset hf, frameCoord_framedProj k f⟩
    · rintro ⟨hc, g, hg, e⟩
      refine ⟨frameOf c, hk.superset ?_, frameCoord_frameOf hc⟩
      have hkey : middleCut.framedProj k (frameOf c) = g := frameCoord_injective
        ((frameCoord_framedProj k _).trans ((congrArg (halfCoord k) (frameCoord_frameOf hc)).trans
          e.symm))
      show middleCut.framedProj k (frameOf c) ∈ α.support
      exact hkey.substr hg
  · intro h k
    refine Set.ext fun f => ?_
    refine Iff.trans (frameCoord_injective.mem_set_image (s := (β k).support)).symm ?_
    refine Iff.trans (Set.ext_iff.1 (h k) (frameCoord f)) ?_
    refine Iff.trans (and_iff_right (frameCoord_mem_slab f)) ?_
    rw [← frameCoord_framedProj k f]
    exact frameCoord_injective.mem_set_image

end Canon.Skein.Bigon

end
