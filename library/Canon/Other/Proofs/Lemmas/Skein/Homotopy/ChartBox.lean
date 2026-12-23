import Canon.Other.Proofs.Lemmas.Skein.Homotopy.EmbeddedFamily
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Geometry.Manifold.ContMDiff.Atlas

/-!
# Maps of space given in a chart

A map into the interior of the target of a chart, followed by the inverse chart, is as smooth and
as immersive as the map itself, and its tangent map is read off in the chart. A map of space with
bijective derivative at the origin is injective near it.
-/

noncomputable section

open Set Filter Bundle Function
open scoped Manifold ContDiff Topology

namespace Canon.Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {x : M} {f : V → E} {p : V}

variable (hf : ContDiffAt ℝ ∞ f p) (hint : f p ∈ interior (extChartAt I x).target)
include hf hint

/-- A smooth map into the interior of the target gives a smooth map into the manifold. -/
lemma contMDiffAt_symm_comp : ContMDiffAt 𝓘(ℝ, V) I ∞ ((extChartAt I x).symm ∘ f) p :=
  ((contMDiffOn_extChartAt_symm x).contMDiffAt (mem_interior_iff_mem_nhds.1 hint)).comp p
    hf.contMDiffAt

/-- The tangent map of a map given in a chart, in the coordinates of that chart. -/
lemma tangentCoord_tangentMap_symm_comp (v : V) :
    tangentCoord I x (tangentMap 𝓘(ℝ, V) I ((extChartAt I x).symm ∘ f)
      (⟨p, v⟩ : TangentBundle 𝓘(ℝ, V) V)) = (f p, fderiv ℝ f p v) := by
  have htgt : f p ∈ (extChartAt I x).target := interior_subset hint
  have hsrc : (extChartAt I x).symm (f p) ∈ (extChartAt I x).source :=
    (extChartAt I x).map_target htgt
  refine Prod.ext ((extChartAt I x).right_inv htgt) ?_
  have heq : extChartAt I x ∘ ((extChartAt I x).symm ∘ f) =ᶠ[𝓝 p] f := by
    filter_upwards [hf.continuousAt.eventually_mem (isOpen_interior.mem_nhds hint)] with q hq
    exact (extChartAt I x).right_inv (interior_subset hq)
  have h := mfderiv_comp p (mdifferentiableAt_extChartAt (by rwa [← extChartAt_source I]))
    ((contMDiffAt_symm_comp hf hint).mdifferentiableAt (by simp))
  rw [heq.mfderiv_eq, mfderiv_eq_fderiv] at h
  exact (DFunLike.congr_fun h v).symm

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ V]

/-- A map given in a chart by a map with bijective derivative has bijective differential. -/
lemma bijective_mfderiv_symm_comp (hbij : Bijective (fderiv ℝ f p)) :
    Bijective (mfderiv 𝓘(ℝ, V) I ((extChartAt I x).symm ∘ f) p) := by
  have hinj : Injective (mfderiv 𝓘(ℝ, V) I ((extChartAt I x).symm ∘ f) p) := by
    intro a b hab
    refine hbij.1 ?_
    have e := congrArg (fun w => (tangentCoord I x (⟨_, w⟩ : TangentBundle I M)).2) hab
    exact ((congrArg Prod.snd (tangentCoord_tangentMap_symm_comp hf hint a)).symm.trans e).trans
      (congrArg Prod.snd (tangentCoord_tangentMap_symm_comp hf hint b))
  have hd : Module.finrank ℝ V = Module.finrank ℝ E :=
    LinearEquiv.finrank_eq (LinearEquiv.ofBijective (fderiv ℝ f p).toLinearMap hbij)
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := (mfderiv 𝓘(ℝ, V) I ((extChartAt I x).symm ∘ f) p).toLinearMap) hd).1 hinj⟩

omit hint [IsManifold I ∞ M] [FiniteDimensional ℝ E] in
/-- A map with bijective derivative at a point is injective near it. -/
lemma exists_injOn_of_bijective_fderiv (hbij : Bijective (fderiv ℝ f p)) :
    ∃ U ∈ 𝓝 p, InjOn f U := by
  let L : V ≃L[ℝ] E :=
    (LinearEquiv.ofBijective (fderiv ℝ f p).toLinearMap hbij).toContinuousLinearEquiv
  have hL : HasFDerivAt f (L : V →L[ℝ] E) p := (hf.differentiableAt (by simp)).hasFDerivAt
  refine ⟨_, (hf.hasStrictFDerivAt' hL (by simp)).eventually_left_inverse, fun a ha b hb e => ?_⟩
  rw [← ha.out, ← hb.out, e]

end Canon.Skein
