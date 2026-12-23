import Canon.Other.Proofs.Lemmas.Skein.Homotopy.EmbeddedFamily

/-!
# Translations of framed points in one chart

Framed points that depend on a parameter are translated in one chart, by a multiple of a bump of
the parameter. The result is smooth and lies in the interior where the translated points stay
inside the chart, and where the bump is not zero the translation may be steered in every
direction.
-/

noncomputable section

open Set Filter Bundle Topology
open scoped Manifold ContDiff

namespace Canon.Skein

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

variable (I) in
/-- The framed point translated by `χ • w` in the chart at `x`. -/
def translate (x : M) (χ : P → ℝ) (w : P → E) (Φ : P → TangentBundle I M) (q : P) :
    TangentBundle I M :=
  if χ q = 0 then Φ q
  else tangentPoint I x ((tangentCoord I x (Φ q)).1 + χ q • w q, (tangentCoord I x (Φ q)).2)

variable (I) in
/-- The coordinates of interior points in the chart at `x`. -/
def interiorTarget (x : M) : Set E := interior (extChartAt I x).target

omit [IsManifold I ∞ M] in
/-- Coordinates of interior points lie in the target of the chart. -/
lemma interiorTarget_subset (x : M) : interiorTarget I x ⊆ (extChartAt I x).target :=
  interior_subset

/-- An interior point of the domain of a chart has coordinates in the interior of its target. -/
lemma mem_interiorTarget {x y : M} (hy : y ∈ (extChartAt I x).source) (hi : I.IsInteriorPoint y) :
    extChartAt I x y ∈ interiorTarget I x := by
  rw [interiorTarget, mem_interior_iff_mem_nhds]
  have hi' := (isInteriorPoint_iff_extChartAt hy).1 hi
  rw [← (nhdsWithin_eq_nhds).2 (mem_interior_iff_mem_nhds.1 hi')]
  exact extChartAt_target_mem_nhdsWithin' hy

variable {x : M} {χ : P → ℝ} {w : P → E} {Φ : P → TangentBundle I M} {q : P}

omit [NormedAddCommGroup P] [NormedSpace ℝ P] in
/-- In the chart a translation adds the vector to the coordinates. -/
lemma translate_of_mem (hq : (Φ q).proj ∈ (extChartAt I x).source) :
    translate I x χ w Φ q =
      tangentPoint I x ((tangentCoord I x (Φ q)).1 + χ q • w q, (tangentCoord I x (Φ q)).2) := by
  unfold translate
  split_ifs with h
  · simp [h, tangentPoint_tangentCoord hq]
  · rfl

omit [NormedAddCommGroup P] [NormedSpace ℝ P] [IsManifold I ∞ M] in
/-- A translation fixes the points of weight zero. -/
lemma translate_of_eq_zero (h : χ q = 0) : translate I x χ w Φ q = Φ q := if_pos h

omit [NormedAddCommGroup P] [NormedSpace ℝ P] in
/-- A translation by a zero vector fixes the point. -/
lemma translate_of_smul_eq_zero (h : χ q • w q = 0)
    (hq : χ q ≠ 0 → (Φ q).proj ∈ (extChartAt I x).source) : translate I x χ w Φ q = Φ q := by
  by_cases h' : χ q = 0
  · exact translate_of_eq_zero h'
  · rw [translate_of_mem (hq h'), h, add_zero]
    exact tangentPoint_tangentCoord (hq h')

variable (hin : χ q ≠ 0 → (Φ q).proj ∈ (extChartAt I x).source ∧
  (tangentCoord I x (Φ q)).1 + χ q • w q ∈ interiorTarget I x)
include hin

omit [NormedAddCommGroup P] [NormedSpace ℝ P] in
/-- Where it moves, a translation keeps inside the chart, at interior points. -/
lemma isInteriorPoint_translate (hi : I.IsInteriorPoint (Φ q).proj) :
    I.IsInteriorPoint (translate I x χ w Φ q).proj := by
  by_cases h : χ q = 0
  · rwa [translate_of_eq_zero h]
  · obtain ⟨hs, hm⟩ := hin h
    rw [translate_of_mem hs, proj_tangentPoint, isInteriorPoint_iff_extChartAt
      ((extChartAt I x).map_target (interiorTarget_subset x hm)),
      (extChartAt I x).right_inv (interiorTarget_subset x hm)]
    exact interior_mono (extChartAt_target_subset_range x) hm

omit hin in
/-- A translation is smooth where it keeps inside the chart. -/
lemma contMDiffAt_translate (hΦ : ContMDiffAt 𝓘(ℝ, P) I.tangent ∞ Φ q)
    (hχ : ContDiffAt ℝ ∞ χ q) (hw : ContDiffAt ℝ ∞ w q)
    (hmem : q ∈ tsupport χ → (Φ q).proj ∈ (extChartAt I x).source ∧
      (tangentCoord I x (Φ q)).1 + χ q • w q ∈ interiorTarget I x) :
    ContMDiffAt 𝓘(ℝ, P) I.tangent ∞ (translate I x χ w Φ) q := by
  by_cases hq : q ∈ tsupport χ
  · obtain ⟨hs, hm⟩ := hmem hq
    have hc := contDiffAt_tangentCoord hΦ hs
    have h2 : ContMDiffAt 𝓘(ℝ, P) 𝓘(ℝ, E × E) ∞ (fun r =>
        ((tangentCoord I x (Φ r)).1 + χ r • w r, (tangentCoord I x (Φ r)).2)) q :=
      (((hc.fst.add (hχ.smul hw))).prodMk hc.snd).contMDiffAt
    have ht : ContMDiffAt 𝓘(ℝ, E × E) I.tangent ∞ (tangentPoint I x)
        ((tangentCoord I x (Φ q)).1 + χ q • w q, (tangentCoord I x (Φ q)).2) :=
      ((contMDiffOn_tangentPoint (I := I) x) _ ⟨interiorTarget_subset x hm, trivial⟩).contMDiffAt
        (prod_mem_nhds (mem_interior_iff_mem_nhds.1 hm) univ_mem)
    refine (ht.comp q h2).congr_of_eventuallyEq ?_
    filter_upwards [(contMDiffAt_proj_comp hΦ).continuousAt.eventually_mem
      ((isOpen_extChartAt_source x).mem_nhds hs)] with r hr
    exact translate_of_mem hr
  · refine hΦ.congr_of_eventuallyEq ?_
    filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hq] with r hr
    exact translate_of_eq_zero hr

omit hin in
/-- Translations in the chart steer in every direction: a curve through a translated point has an
arbitrary velocity there. -/
lemma surjective_mfderiv_translate {y : E} {c : ℝ} (hc : c ≠ 0) {a : E}
    (hm : y + c • a ∈ interiorTarget I x) :
    Function.Surjective (mfderiv 𝓘(ℝ, E) I (fun b => (extChartAt I x).symm (y + c • b)) a) := by
  have ht := interiorTarget_subset x hm
  have hr : range I ∈ 𝓝 (y + c • a) :=
    mem_of_superset (mem_interior_iff_mem_nhds.1 hm) (extChartAt_target_subset_range x)
  have hs : MDifferentiableAt 𝓘(ℝ, E) I (extChartAt I x).symm (y + c • a) :=
    (mdifferentiableWithinAt_extChartAt_symm ht).mdifferentiableAt hr
  have hl : HasFDerivAt (fun b : E => y + c • b) (c • ContinuousLinearMap.id ℝ E) a :=
    ((hasFDerivAt_id a).const_smul c).const_add y
  intro v
  obtain ⟨u, hu⟩ := (isInvertible_mfderivWithin_extChartAt_symm ht).surjective v
  refine ⟨c⁻¹ • u, ?_⟩
  rw [show (fun b => (extChartAt I x).symm (y + c • b)) =
    (extChartAt I x).symm ∘ fun b : E => y + c • b from rfl,
    mfderiv_comp a hs hl.differentiableAt.mdifferentiableAt, mfderiv_eq_fderiv, hl.fderiv,
    ← mfderivWithin_of_mem_nhds hr]
  exact (congrArg (mfderivWithin 𝓘(ℝ, E) I (extChartAt I x).symm (range I) (y + c • a))
    (show c • (c⁻¹ • u : E) = u by rw [smul_smul, mul_inv_cancel₀ hc, one_smul])).trans hu

end Canon.Skein
