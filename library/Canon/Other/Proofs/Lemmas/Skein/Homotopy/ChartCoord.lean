import Canon.Other.Proofs.Skein.FramedLink
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary

/-!
# Coordinates of framed points

The tangent map of an extended chart gives coordinates for framed points: a pair of a point and
a vector of the model space. It has an inverse on the target of the chart, both are smooth, and
linear independence of tangent vectors may be checked in the coordinates.
-/

noncomputable section

open Set Filter Bundle
open scoped Manifold ContDiff Topology

namespace Canon.Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

variable (I) in
/-- The coordinates of a framed point in the extended chart around `x`. -/
def tangentCoord (x : M) (p : TangentBundle I M) : E × E :=
  (extChartAt I x p.proj, mfderiv I 𝓘(ℝ, E) (extChartAt I x) p.proj p.2)

variable (I) in
/-- The framed point with given coordinates in the extended chart around `x`. -/
def tangentPoint (x : M) (q : E × E) : TangentBundle I M :=
  tangentMapWithin 𝓘(ℝ, E) I (extChartAt I x).symm (extChartAt I x).target ⟨q.1, q.2⟩

omit [IsManifold I ∞ M] in
lemma proj_tangentPoint (x : M) (q : E × E) :
    (tangentPoint I x q).proj = (extChartAt I x).symm q.1 := rfl

lemma contMDiffOn_tangentCoord (x : M) :
    ContMDiffOn I.tangent 𝓘(ℝ, E × E) ∞ (tangentCoord I x)
      (TotalSpace.proj ⁻¹' (extChartAt I x).source) := by
  have hs : IsOpen (extChartAt I x).source := isOpen_extChartAt_source x
  have hf : ContMDiffOn I 𝓘(ℝ, E) ∞ (extChartAt I x) (extChartAt I x).source := by
    rw [extChartAt_source]; exact contMDiffOn_extChartAt
  have h := (hf.contMDiffOn_tangentMapWithin (m := ∞) le_rfl hs.uniqueMDiffOn).congr
    fun p hp => (tangentMapWithin_eq_tangentMap (hs.uniqueMDiffWithinAt hp)
      ((hf _ hp).contMDiffAt (hs.mem_nhds hp) |>.mdifferentiableAt (by simp))).symm
  exact contMDiff_tangentBundleModelSpaceHomeomorph.comp_contMDiffOn h |>.congr fun p _ => rfl

lemma contMDiffOn_tangentPoint (x : M) :
    ContMDiffOn 𝓘(ℝ, E × E) I.tangent ∞ (tangentPoint I x)
      ((extChartAt I x).target ×ˢ univ) := by
  have hf : ContMDiffOn 𝓘(ℝ, E) I ∞ (extChartAt I x).symm (extChartAt I x).target :=
    contMDiffOn_extChartAt_symm x
  exact (hf.contMDiffOn_tangentMapWithin (m := ∞) le_rfl
    (uniqueDiffOn_extChartAt_target x).uniqueMDiffOn).comp
      contMDiff_tangentBundleModelSpaceHomeomorph_symm.contMDiffOn fun q hq => hq.1

omit [IsManifold I ∞ M] in
lemma mfderivWithin_symm_target {x : M} {y : E} (hy : y ∈ (extChartAt I x).target) :
    mfderivWithin 𝓘(ℝ, E) I (extChartAt I x).symm (extChartAt I x).target y =
      mfderivWithin 𝓘(ℝ, E) I (extChartAt I x).symm (range I) y :=
  mfderivWithin_congr_set (extChartAt_target_eventuallyEq_of_mem hy)

lemma tangentPoint_tangentCoord {x : M} {p : TangentBundle I M}
    (hp : p.proj ∈ (extChartAt I x).source) : tangentPoint I x (tangentCoord I x p) = p := by
  obtain ⟨y, v⟩ := p
  refine TotalSpace.ext ((extChartAt I x).left_inv hp) (heq_of_eq ?_)
  show mfderivWithin 𝓘(ℝ, E) I (extChartAt I x).symm (extChartAt I x).target (extChartAt I x y)
    (mfderiv I 𝓘(ℝ, E) (extChartAt I x) y v) = v
  rw [mfderivWithin_symm_target ((extChartAt I x).map_source hp)]
  exact DFunLike.congr_fun (mfderivWithin_extChartAt_symm_comp_mfderiv_extChartAt' hp) v

lemma tangentCoord_tangentPoint {x : M} {q : E × E} (hq : q.1 ∈ (extChartAt I x).target) :
    tangentCoord I x (tangentPoint I x q) = q := by
  refine Prod.ext ((extChartAt I x).right_inv hq) ?_
  show mfderiv I 𝓘(ℝ, E) (extChartAt I x) ((extChartAt I x).symm q.1)
    (mfderivWithin 𝓘(ℝ, E) I (extChartAt I x).symm (extChartAt I x).target q.1 q.2) = q.2
  rw [mfderivWithin_symm_target hq]
  exact DFunLike.congr_fun (mfderiv_extChartAt_comp_mfderivWithin_extChartAt_symm hq) q.2

/-- The derivative of an extended chart at a point of its source, as an injective linear map. -/
lemma injective_mfderiv_extChartAt {x y : M} (hy : y ∈ (extChartAt I x).source) :
    Function.Injective (mfderiv I 𝓘(ℝ, E) (extChartAt I x) y) :=
  (isInvertible_mfderiv_extChartAt hy).injective

/-- Linear independence of tangent vectors may be checked in an extended chart. -/
lemma linearIndependent_extChartAt_iff {ι : Type*} {x y : M} (hy : y ∈ (extChartAt I x).source)
    (v : ι → TangentSpace I y) :
    LinearIndependent ℝ (M := E) (fun i => mfderiv I 𝓘(ℝ, E) (extChartAt I x) y (v i)) ↔
      LinearIndependent ℝ v :=
  (mfderiv I 𝓘(ℝ, E) (extChartAt I x) y).toLinearMap.linearIndependent_iff
    (LinearMap.ker_eq_bot.2 (injective_mfderiv_extChartAt hy))

/-- Linear independence of two tangent vectors may be checked in an extended chart. -/
lemma linearIndependent_extChartAt_pair_iff {x y : M} (hy : y ∈ (extChartAt I x).source)
    (a b : TangentSpace I y) :
    LinearIndependent ℝ (M := E) ![mfderiv I 𝓘(ℝ, E) (extChartAt I x) y a,
        mfderiv I 𝓘(ℝ, E) (extChartAt I x) y b] ↔ LinearIndependent ℝ ![a, b] := by
  rw [← linearIndependent_extChartAt_iff hy,
    show (fun i => mfderiv I 𝓘(ℝ, E) (extChartAt I x) y (![a, b] i)) =
      ![mfderiv I 𝓘(ℝ, E) (extChartAt I x) y a, mfderiv I 𝓘(ℝ, E) (extChartAt I x) y b] from
        funext fun i => by fin_cases i <;> rfl]
  exact Iff.rfl

omit [IsManifold I ∞ M] in
/-- The coordinate velocity of a curve. -/
lemma mfderiv_extChartAt_curveVelocity [IsManifold I 1 M] {x : M} {γ : ℝ → M} {t : ℝ}
    (hγ : MDifferentiableAt 𝓘(ℝ) I γ t) (hx : γ t ∈ (extChartAt I x).source) :
    mfderiv I 𝓘(ℝ, E) (extChartAt I x) (γ t) (curveVelocity I γ t) =
      deriv (extChartAt I x ∘ γ) t := by
  rw [extChartAt_source] at hx
  rw [← fderiv_apply_one_eq_deriv, ← mfderiv_eq_fderiv,
    mfderiv_comp t (mdifferentiableAt_extChartAt hx) hγ]
  rfl

/-- A point is interior when a chart sends it to an interior point of the range of the model. -/
lemma isInteriorPoint_iff_extChartAt {x y : M} (hy : y ∈ (extChartAt I x).source) :
    I.IsInteriorPoint y ↔ extChartAt I x y ∈ interior (range I) := by
  have hy' : y ∈ (chartAt H x).source := by rwa [← extChartAt_source I]
  rw [I.isInteriorPoint_iff_of_mem_atlas (n := ∞) (by simp) (chart_mem_atlas H x) hy']
  exact ⟨fun h => OpenPartialHomeomorph.interior_extend_target_subset_interior_range _ h,
    fun h => (chartAt H x).mem_interior_extend_target ((chartAt H x).map_source hy') h⟩

end Canon.Skein
