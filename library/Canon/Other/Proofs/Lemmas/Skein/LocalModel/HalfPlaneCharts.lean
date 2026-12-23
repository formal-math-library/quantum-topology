import Canon.Other.Proofs.Lemmas.Manifold.Open.Immersion
import Canon.Other.Proofs.Lemmas.Skein.HalfPlaneArch
import Canon.Other.Proofs.Lemmas.Skein.Stated.Insertion

/-!
# Charts of the half plane from maps of the plane

A smooth injective map of the plane with positive Jacobian gives a positive plane chart of the half
plane if its first coordinate is positive, and a positive half plane chart of the half plane if its
first coordinate is non-negative exactly where that of the argument is.
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff Topology

namespace Canon.Skein

variable {f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}

/-- A point with non-negative first coordinate is the point with its two coordinates. -/
lemma val_planeCoords {v : EuclideanSpace ℝ (Fin 2)} (h : 0 ≤ v 0) :
    (planeCoords (v 0) (v 1)).1 = v :=
  PiLp.ext fun i => by
    fin_cases i
    exacts [planeCoords_zero h, planeCoords_one h]

/-- A smooth injective map of the plane with positive Jacobian is an open embedding. -/
lemma isOpenEmbedding_of_cross_pos (hf : ContDiff ℝ ∞ f) (hinj : Injective f)
    (hpos : ∀ v, 0 < SmoothDisc.cross (fderiv ℝ f v (EuclideanSpace.single 0 1))
      (fderiv ℝ f v (EuclideanSpace.single 1 1))) : Topology.IsOpenEmbedding f :=
  .of_continuous_injective_isOpenMap hf.continuous hinj
    (isOpenMap_of_bijective_mfderiv (hf.contMDiff.of_le (by simp)) fun v => by
      rw [mfderiv_eq_fderiv]
      exact StatedCharacter.bijective_of_isPositiveFrame
        ((isPositiveFrame_pair (g := fun j => fderiv ℝ f v (EuclideanSpace.single j (1 : ℝ)))
          rfl rfl).2 (hpos v)))

/-- A map of the plane with positive first coordinate is a positive plane chart of the half
plane. -/
lemma isPositivePlaneChart_planeCoords (hf : ContDiff ℝ ∞ f) (hinj : Injective f)
    (h0 : ∀ v, 0 < f v 0)
    (hpos : ∀ v, 0 < SmoothDisc.cross (fderiv ℝ f v (EuclideanSpace.single 0 1))
      (fderiv ℝ f v (EuclideanSpace.single 1 1))) :
    IsPositivePlaneChart (ManifoldOrientation.halfSpace 2)
      fun v => planeCoords (f v 0) (f v 1) := by
  have hv : ∀ v, (planeCoords (f v 0) (f v 1)).1 = f v := fun v => val_planeCoords (h0 v).le
  have ho := isOpenEmbedding_of_cross_pos hf hinj hpos
  have hc : Continuous fun v => planeCoords (f v 0) (f v 1) :=
    Topology.IsInducing.subtypeVal.continuous_iff.2 (hf.continuous.congr fun v => (hv v).symm)
  refine ⟨⟨.of_comp hc continuous_subtype_val ?_, ?_⟩, ?_, fun v => ?_⟩
  · rw [show (Subtype.val ∘ fun v => planeCoords (f v 0) (f v 1)) = f from funext hv]
    exact ho.isEmbedding
  · rw [show range (fun v => planeCoords (f v 0) (f v 1)) = Subtype.val ⁻¹' range f by
      ext q
      refine ⟨fun ⟨v, e⟩ => ⟨v, (hv v).symm.trans (congrArg Subtype.val e)⟩, fun ⟨v, e⟩ =>
        ⟨v, Subtype.ext ((hv v).trans e)⟩⟩]
    exact ho.isOpen_range.preimage continuous_subtype_val
  · refine contMDiffOn_univ.1 (contMDiffOn_planeCoords ?_ ?_ fun v _ => (h0 v).le) <;>
      exact ((contDiff_piLp_apply 2).comp hf).contDiffOn
  · have hd : HasMFDerivAt (𝓡 2) (𝓡∂ 2) (fun v => planeCoords (f v 0) (f v 1)) v
        (fderiv ℝ f v) := by
      refine ⟨hc.continuousAt, ?_⟩
      simp only [writtenInExtChartAt, extChartAt, OpenPartialHomeomorph.extend, chartAt_self_eq,
        mfld_simps]
      exact (hf.differentiable (by simp) v).hasFDerivAt.hasFDerivWithinAt.congr'
        (fun w _ => hv w) (mem_univ v)
    simp only [show differential (𝓡 2) (𝓡∂ 2) (fun v => planeCoords (f v 0) (f v 1)) v =
      fderiv ℝ f v from hd.mfderiv]
    exact (isPositiveFrame_pair (g := fun j => fderiv ℝ f v (EuclideanSpace.single j (1 : ℝ)))
      rfl rfl).2 (hpos v)

/-- A map of the plane that preserves the side of the edge is a positive half plane chart of the
half plane. -/
lemma isPositiveHalfPlaneChart_planeCoords (hf : ContDiff ℝ ∞ f) (hinj : Injective f)
    (h0 : ∀ v, 0 ≤ f v 0 ↔ 0 ≤ v 0)
    (hpos : ∀ v, 0 < SmoothDisc.cross (fderiv ℝ f v (EuclideanSpace.single 0 1))
      (fderiv ℝ f v (EuclideanSpace.single 1 1))) :
    IsPositiveHalfPlaneChart (ManifoldOrientation.halfSpace 2)
      fun p => planeCoords (f p.1 0) (f p.1 1) := by
  have hv : ∀ p : EuclideanHalfSpace 2, (planeCoords (f p.1 0) (f p.1 1)).1 = f p.1 := fun p =>
    val_planeCoords ((h0 p.1).2 p.2)
  have ho := isOpenEmbedding_of_cross_pos hf hinj hpos
  have hc : Continuous fun p : EuclideanHalfSpace 2 => planeCoords (f p.1 0) (f p.1 1) :=
    Topology.IsInducing.subtypeVal.continuous_iff.2
      ((hf.continuous.comp continuous_subtype_val).congr fun p => (hv p).symm)
  refine ⟨⟨.of_comp hc continuous_subtype_val ?_, ?_⟩, ?_, fun p => ?_⟩
  · rw [show (Subtype.val ∘ fun p : EuclideanHalfSpace 2 => planeCoords (f p.1 0) (f p.1 1)) =
      f ∘ Subtype.val from funext hv]
    exact ho.isEmbedding.comp Topology.IsEmbedding.subtypeVal
  · rw [show range (fun p : EuclideanHalfSpace 2 => planeCoords (f p.1 0) (f p.1 1)) =
      Subtype.val ⁻¹' range f by
      ext q
      refine ⟨fun ⟨p, e⟩ => ⟨p.1, (hv p).symm.trans (congrArg Subtype.val e)⟩, fun ⟨v, e⟩ => ?_⟩
      have hm : 0 ≤ v 0 := (h0 v).1 (e ▸ q.2)
      exact ⟨⟨v, hm⟩, Subtype.ext ((hv ⟨v, hm⟩).trans e)⟩]
    exact ho.isOpen_range.preimage continuous_subtype_val
  · refine contMDiff_iff.2 ⟨hc, fun a b => ?_⟩
    simp only [extChartAt, OpenPartialHomeomorph.extend, chartAt_self_eq, mfld_simps]
    refine hf.contDiffOn.congr fun x hx => ?_
    obtain ⟨q, rfl⟩ := hx
    simp only [Function.comp_apply, (𝓡∂ 2).left_inv]
    exact hv q
  · have hd : HasMFDerivAt (𝓡∂ 2) (𝓡∂ 2)
        (fun p : EuclideanHalfSpace 2 => planeCoords (f p.1 0) (f p.1 1)) p (fderiv ℝ f p.1) := by
      refine ⟨hc.continuousAt, ?_⟩
      simp only [writtenInExtChartAt, extChartAt, OpenPartialHomeomorph.extend, chartAt_self_eq,
        mfld_simps]
      refine (hf.differentiable (by simp) p.1).hasFDerivAt.hasFDerivWithinAt.congr'
        (fun x hx => ?_) ⟨p, rfl⟩
      obtain ⟨q, rfl⟩ := hx
      simp only [Function.comp_apply, (𝓡∂ 2).left_inv]
      exact hv q
    simp only [show differential (𝓡∂ 2) (𝓡∂ 2)
      (fun p : EuclideanHalfSpace 2 => planeCoords (f p.1 0) (f p.1 1)) p = fderiv ℝ f p.1
      from hd.mfderiv]
    exact (isPositiveFrame_pair (g := fun j => fderiv ℝ f p.1 (EuclideanSpace.single j (1 : ℝ)))
      rfl rfl).2 (hpos p.1)

end Canon.Skein

end
