import Canon.Other.Proofs.Lemmas.Skein.StripModel.Band
import Canon.Other.Proofs.Skein.QuantumTrace.StateSum

/-!
# The diagonal cut of the square in coordinates

The projection of the upper triangle carries level `x` to `(1 + x) / 2` and keeps the place, that of
the lower one carries it to `(1 - x) / 2` and changes the sign of the place. Both keep the height.
-/

noncomputable section

open Set Filter
open scoped Manifold ContDiff Topology

namespace Canon.Skein.StripModel

open SmoothDisc Bigon

/-- The differential of the projection of a triangle in coordinates. -/
def halfVec (k : Fin 2) : Spot →L[ℝ] Spot :=
  ((halfSign k / 2) • ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod
    ((halfSign k • (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).prod
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))))

/-- The projection of a triangle in coordinates. -/
def halfSpot (k : Fin 2) (p : Spot) : Spot :=
  ((1 + halfSign k * p.1) / 2, halfSign k * p.2.1, p.2.2)

/-- The projection of a triangle on coordinates of framed points. -/
def halfCoord (k : Fin 2) (c : Spot × Spot) : Spot × Spot := (halfSpot k c.1, halfVec k c.2)

lemma halfVec_apply (k : Fin 2) (v : Spot) :
    halfVec k v = (halfSign k / 2 * v.1, halfSign k * v.2.1, v.2.2) := rfl

lemma halfSpot_eq (k : Fin 2) (p : Spot) : halfSpot k p = ((1 / 2 : ℝ), 0, 0) + halfVec k p := by
  ext <;> simp [halfSpot, halfVec_apply]
  ring

lemma hasFDerivAt_halfSpot (k : Fin 2) (p : Spot) : HasFDerivAt (halfSpot k) (halfVec k) p :=
  ((halfVec k).hasFDerivAt.const_add _).congr_of_eventuallyEq
    (Eventually.of_forall (halfSpot_eq k))

lemma halfSpot_injective (k : Fin 2) : Function.Injective (halfSpot k) := fun p q h => by
  have hs : halfSign k ≠ 0 := fun e => by simpa [e] using halfSign_sq k
  simp only [halfSpot, Prod.mk.injEq] at h
  refine Prod.ext ?_ (Prod.ext (mul_left_cancel₀ hs h.2.1) h.2.2)
  exact mul_left_cancel₀ hs (by linarith [h.1])

lemma halfSpot_mem {k : Fin 2} {p : Spot} (hp : p ∈ stripSet false) :
    halfSpot k p ∈ stripSet true := by
  obtain ⟨⟨h0, h1⟩, hy, -⟩ := hp
  refine ⟨?_, ?_, fun _ => ?_⟩
  · show (1 + halfSign k * p.1) / 2 ∈ Icc (0 : ℝ) 1
    fin_cases k <;> simp [halfSign] <;> constructor <;> linarith
  all_goals
    fin_cases k <;> simp [halfSpot, halfSign] <;> intro e
  exacts [hy (by linarith), absurd e (by linarith), absurd e (by linarith), hy (by linarith)]

lemma squareProj_pointAt (k : Fin 2) {p : Spot} (hp : p ∈ stripSet false) :
    squareProj k (pointAt false p).1 = (pointAt true (halfSpot k p)).1 := by
  have hq := halfSpot_mem (k := k) hp
  refine Subtype.ext (val_injective ?_)
  show SmoothDisc.val (halfMap k (pointAt false p).1.1) =
    SmoothDisc.val (pointAt true (halfSpot k p)).1.1
  rw [pointAt_fst_val hq]
  refine (val_halfMap k _).trans ?_
  rw [pointAt_fst_val hp]
  refine (congrArg (halfPath k) (val_discSwap_stripPoint hp.1)).trans ?_
  refine Eq.trans ?_ (val_discSwap_stripPoint hq.1).symm
  have hw : stripScale (halfSign k * p.2.1) = stripScale p.2.1 := by
    simp [stripScale, mul_pow, halfSign_sq]
  have hr : √(1 - (p.2.1 * stripScale p.2.1) ^ 2) = stripScale p.2.1 := by
    rw [show 1 - (p.2.1 * stripScale p.2.1) ^ 2 = stripScale p.2.1 ^ 2 by
      linear_combination (-1 : ℝ) * stripScale_sq p.2.1, Real.sqrt_sq (stripScale_pos _).le]
  refine plane_ext ?_ ?_ <;> simp [halfPath, halfSpot, hw, hr] <;> ring

lemma coordAt_squareProj (k : Fin 2) (q : (surface false).punctured × ℝ) :
    coordAt true (squareProj k q.1, q.2) = halfSpot k (coordAt false q) := by
  have hp := coordAt_mem (b := false) q
  have e := squareProj_pointAt k hp
  rw [pointAt_coordAt] at e
  rw [e]
  exact coordAt_pointAt (halfSpot_mem hp)

/-- The projection of a triangle on framed points, in coordinates. -/
lemma frameCoord_framedProj (k : Fin 2) (f : FramedPoint (surface false).punctured) :
    frameCoord true (squareGluing.framedProj k f) = halfCoord k (frameCoord false f) := by
  have hg : ContMDiff thickeningModel thickeningModel ∞ (squareGluing.thickProj k) :=
    ((squareGluing.proj_contMDiff k).comp contMDiff_fst).prodMk contMDiff_snd
  have h₁ := (hasMFDerivAt_coordAt (b := true) (squareGluing.thickProj k f.proj)).comp f.proj
    ((hg f.proj).mdifferentiableAt (by simp)).hasMFDerivAt
  have h₂ := (hasFDerivAt_halfSpot k (coordAt false f.proj)).hasMFDerivAt.comp f.proj
    (hasMFDerivAt_coordAt f.proj)
  exact Prod.ext (coordAt_squareProj k f.proj) (DFunLike.congr_fun (hasMFDerivAt_unique h₁
    (h₂.congr_of_eventuallyEq (Eventually.of_forall (coordAt_squareProj k)))) f.2)

/-- The inverse image under the diagonal cut, in coordinates. -/
lemma isPreimage_squareGluing_iff {γ : Tangle (surface true).punctured}
    {β : Fin 2 → Tangle (surface false).punctured} :
    squareGluing.IsPreimage γ β ↔ ∀ k, frameCoord false '' (β k).support =
      {c | c.1 ∈ stripSet false ∧ halfCoord k c ∈ frameCoord true '' γ.support} := by
  constructor
  · intro h k
    have hk : (β k).support = squareGluing.framedProj k ⁻¹' γ.support := h k
    refine Set.ext fun c => ⟨?_, ?_⟩
    · rintro ⟨f, hf, rfl⟩
      exact ⟨coordAt_mem _, _, hk.subset hf, frameCoord_framedProj k f⟩
    · rintro ⟨hc, g, hg, e⟩
      refine ⟨frameOf false c, hk.superset ?_, frameCoord_frameOf hc⟩
      have hkey : squareGluing.framedProj k (frameOf false c) = g := frameCoord_injective true
        ((frameCoord_framedProj k _).trans
          ((congrArg (halfCoord k) (frameCoord_frameOf hc)).trans e.symm))
      show squareGluing.framedProj k (frameOf false c) ∈ γ.support
      exact hkey.substr hg
  · intro h k
    refine Set.ext fun f => ?_
    refine Iff.trans ((frameCoord_injective false).mem_set_image (s := (β k).support)).symm ?_
    refine Iff.trans (Set.ext_iff.1 (h k) (frameCoord false f)) ?_
    refine Iff.trans (and_iff_right (coordAt_mem _)) ?_
    rw [← frameCoord_framedProj k f]
    exact (frameCoord_injective true).mem_set_image

end Canon.Skein.StripModel
