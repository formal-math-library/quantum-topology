import Canon.Other.Proofs.Lemmas.Skein.SpinSign.ModelCrossing

/-!
# The cut-out functions of the crossing and its B-smoothing

The reflection in the second coordinate keeps the cube, the crossing and the vertical and
exchanges the two smoothings, so it carries the functions of the A-smoothing to those of the
B-smoothing. The orientation of space plays no part in the cut-out functions or their roots.
-/

noncomputable section

open Set Filter Function
open scoped ContDiff Topology

namespace Canon.Skein

/-- The reflection in the second coordinate, as a linear map. -/
private def mirror : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  LinearMap.toContinuousLinearMap
    { toFun := flipSecond
      map_add' := fun p q => by ext i; fin_cases i <;> simp [flipSecond, add_comm]
      map_smul' := fun c p => by ext i; fin_cases i <;> simp [flipSecond] }

private lemma mirror_mirror (p : EuclideanSpace ℝ (Fin 3)) : mirror (mirror p) = p := by
  ext i; fin_cases i <;> simp [mirror, flipSecond]

private lemma abs_mirror (p : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    |mirror p i| = |p i| := by
  fin_cases i <;> simp [mirror, flipSecond]

private lemma mirror_mem_modelBox {p : EuclideanSpace ℝ (Fin 3)} :
    mirror p ∈ modelBox ↔ p ∈ modelBox := by simp [modelBox, abs_mirror]

private lemma mirror_mem_innerCube {p : EuclideanSpace ℝ (Fin 3)} :
    mirror p ∈ innerCube ↔ p ∈ innerCube := by simp [innerCube, abs_mirror]

private lemma mirror_mem_crossingModel {p : EuclideanSpace ℝ (Fin 3)} :
    mirror p ∈ crossingModel ↔ p ∈ crossingModel := by
  simp [crossingModel, mirror, flipSecond]

private lemma mirror_mem_smoothingModelA {p : EuclideanSpace ℝ (Fin 3)} :
    mirror p ∈ smoothingModelA ↔ p ∈ smoothingModelB := by
  simp [smoothingModelA, smoothingModelB, mirror, flipSecond, ← sub_eq_add_neg]

private lemma mirror_vertical : mirror vertical = vertical := by
  ext i; fin_cases i <;> simp [mirror, flipSecond, vertical]

open Classical in
private lemma IsModelCut.comp_mirror {S S' : Set (EuclideanSpace ℝ (Fin 3))}
    {f : EuclideanSpace ℝ (Fin 3) → ℂ} {q : EuclideanSpace ℝ (Fin 3) → Circle}
    {P : Finset (EuclideanSpace ℝ (Fin 3))} (h : IsModelCut S f q P)
    (hS : ∀ p, mirror p ∈ S ↔ p ∈ S') :
    IsModelCut S' (f ∘ mirror) (q ∘ mirror) (P.image mirror) := by
  have hd : ∀ p, fderiv ℝ (f ∘ mirror) p = (fderiv ℝ f (mirror p)).comp mirror := fun p => by
    rw [fderiv_comp p (h.contDiff.differentiable one_ne_zero _) mirror.differentiableAt,
      mirror.fderiv]
  have hmaps : MapsTo mirror S' S := fun p hp => (hS p).2 hp
  refine ⟨h.contDiff.comp mirror.contDiff, fun p hp => ?_, fun p hp hpS w => ?_, fun p hp => ?_,
    fun p hp hpS => ?_, fun p hp hpS hpP => ?_, fun p hp b hb => ?_⟩
  · rw [comp_apply, h.eq_zero_iff _ (mirror_mem_modelBox.2 hp), hS]
  · obtain ⟨v, hv⟩ := h.surjective _ (mirror_mem_modelBox.2 hp) ((hS p).2 hpS) w
    exact ⟨mirror v, by rw [hd, ContinuousLinearMap.comp_apply, mirror_mirror, hv]⟩
  · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hp)
    exact ⟨(hS _).1 (by rw [mirror_mirror]; exact (h.subset (Finset.mem_coe.2 hx)).1),
      mirror_mem_innerCube.2 (h.subset (Finset.mem_coe.2 hx)).2⟩
  · rw [comp_apply, h.sq _ (mirror_mem_modelBox.2 hp) ((hS p).2 hpS), hd,
      ContinuousLinearMap.comp_apply, mirror_vertical]
  · exact (h.continuousWithinAt _ (mirror_mem_modelBox.2 hp) ((hS p).2 hpS) fun hm =>
      hpP (Finset.mem_image.2 ⟨_, hm, mirror_mirror p⟩)).comp
        mirror.continuous.continuousWithinAt hmaps
  · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hp
    refine h.not_tendsto x hx b ((hb.comp (f := mirror) ?_).congr fun y => by simp [mirror_mirror])
    refine tendsto_nhdsWithin_iff.2 ⟨mirror.continuous.continuousWithinAt, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with y hy
    exact ⟨(hS _).1 (by rw [mirror_mirror]; exact hy.1),
      fun e => hy.2 (by simpa [mirror_mirror] using congrArg mirror (mem_singleton_iff.1 e))⟩

/-- Functions that cut out the crossing and the B-smoothing and agree outside the inner cube, with
roots along the vertical framing that agree there, of which only the first jumps, once. -/
theorem exists_modelCut_crossing_smoothingB :
    ∃ (f g : EuclideanSpace ℝ (Fin 3) → ℂ) (q r : EuclideanSpace ℝ (Fin 3) → Circle),
      IsModelCut crossingModel f q {0} ∧
      IsModelCut smoothingModelB g r ∅ ∧ EqOn f g (modelBox \ innerCube) ∧
      EqOn q r ((crossingModel ∩ modelBox) \ innerCube) := by
  classical
  obtain ⟨f, g, q, r, hf, hg, hfg, hqr⟩ := exists_modelCut_crossing_smoothingA
  refine ⟨f ∘ mirror, g ∘ mirror, q ∘ mirror, r ∘ mirror, ?_, ?_, fun p hp => ?_, fun p hp => ?_⟩
  · simpa using hf.comp_mirror fun _ => mirror_mem_crossingModel
  · simpa using hg.comp_mirror fun _ => mirror_mem_smoothingModelA
  · exact hfg ⟨mirror_mem_modelBox.2 hp.1, fun h => hp.2 (mirror_mem_innerCube.1 h)⟩
  · exact hqr ⟨⟨mirror_mem_crossingModel.2 hp.1.1, mirror_mem_modelBox.2 hp.1.2⟩,
      fun h => hp.2 (mirror_mem_innerCube.1 h)⟩

end Canon.Skein
