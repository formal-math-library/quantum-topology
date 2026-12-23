import Canon.Other.Proofs.Skein.Stated.LocalModel
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions

/-!
# Points and curves over the half plane

Vertical vectors at points over the closed half plane, and the smoothness and derivatives of
curves of such points, in coordinates.
-/

noncomputable section

open Set
open scoped Manifold ContDiff Topology

namespace Canon.Skein

/-- A vertically framed point over the half plane. -/
def verticalPoint (x y z r : ℝ) :
    TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (EuclideanHalfSpace 2 × ℝ) :=
  ⟨(halfPlanePoint !₂[x, y, 0], z), ((0 : EuclideanSpace ℝ (Fin 2)), r)⟩

lemma val_halfPlanePoint {p : EuclideanSpace ℝ (Fin 3)} (h : 0 ≤ p 0) :
    (halfPlanePoint p).1 = !₂[p 0, p 1] := by
  simp [halfPlanePoint, max_eq_left h]

lemma halfPlanePoint_inj {p q : EuclideanSpace ℝ (Fin 3)} (hp : 0 ≤ p 0) (hq : 0 ≤ q 0)
    (h : halfPlanePoint p = halfPlanePoint q) : p 0 = q 0 ∧ p 1 = q 1 := by
  have h' := congrArg Subtype.val h
  rw [val_halfPlanePoint hp, val_halfPlanePoint hq] at h'
  exact ⟨congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) h',
    congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) h'⟩

lemma isBoundaryPoint_halfPlane (p : EuclideanHalfSpace 2) :
    (𝓡∂ 2).IsBoundaryPoint p ↔ p.1 0 = 0 := by
  simp only [ModelWithCorners.isBoundaryPoint_iff, extChartAt_self_apply,
    frontier_range_modelWithCornersEuclideanHalfSpace, mem_ofPred_eq]
  exact eq_comm

lemma isInteriorPoint_halfPlane (p : EuclideanHalfSpace 2) :
    (𝓡∂ 2).IsInteriorPoint p ↔ 0 < p.1 0 := by
  rw [ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint, isBoundaryPoint_halfPlane]
  exact ⟨fun h => lt_of_le_of_ne p.2 (Ne.symm h), ne_of_gt⟩

section Curves

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

lemma contDiffOn_val_halfPlanePoint {x y : P → ℝ} {s : Set P} (hx : ContDiffOn ℝ ∞ x s)
    (hy : ContDiffOn ℝ ∞ y s) (h0 : ∀ t ∈ s, 0 ≤ x t) :
    ContDiffOn ℝ ∞ (fun t => (halfPlanePoint !₂[x t, y t, 0]).1) s := by
  have h : ContDiffOn ℝ ∞ (fun t => (!₂[x t, y t] : EuclideanSpace ℝ (Fin 2))) s :=
    contDiffOn_euclidean.2 fun i => by fin_cases i <;> assumption
  refine h.congr fun t ht => ?_
  rw [val_halfPlanePoint (by simpa using h0 t ht)]
  simp

lemma contMDiffOn_verticalPoint {x y z : P → ℝ} {s : Set P} (r : ℝ) (hx : ContDiffOn ℝ ∞ x s)
    (hy : ContDiffOn ℝ ∞ y s) (hz : ContDiffOn ℝ ∞ z s) (h0 : ∀ t ∈ s, 0 ≤ x t) :
    ContMDiffOn 𝓘(ℝ, P) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)).tangent ∞ (fun t => verticalPoint (x t) (y t) (z t) r)
      s := by
  have hp : ContMDiffOn 𝓘(ℝ, P) (𝓡∂ 2) ∞ (fun t => halfPlanePoint !₂[x t, y t, 0]) s := by
    refine contMDiffOn_iff.2 ⟨?_, fun a b => ?_⟩
    · exact Topology.IsInducing.subtypeVal.continuousOn_iff.2
        (contDiffOn_val_halfPlanePoint hx hy h0).continuousOn
    · simp only [extChartAt, OpenPartialHomeomorph.extend, chartAt_self_eq, mfld_simps]
      exact (contDiffOn_val_halfPlanePoint hx hy h0).mono (by simp)
  have h1 : ContMDiffOn 𝓘(ℝ, P) (𝓡∂ 2).tangent ∞ (fun t =>
      (⟨halfPlanePoint !₂[x t, y t, 0], (0 : EuclideanSpace ℝ (Fin 2))⟩ :
        TangentBundle (𝓡∂ 2) (EuclideanHalfSpace 2))) s :=
    fun t ht => Bundle.contMDiffWithinAt_totalSpace.2
      ⟨hp t ht, by simp [contMDiffWithinAt_const]⟩
  have h2 : ContMDiffOn 𝓘(ℝ, P) 𝓘(ℝ, ℝ).tangent ∞
      (fun t => (⟨z t, r⟩ : TangentBundle 𝓘(ℝ, ℝ) ℝ)) s :=
    fun t ht => Bundle.contMDiffWithinAt_totalSpace.2
      ⟨hz.contMDiffOn t ht,
        by simp [contMDiffWithinAt_const]⟩
  exact (contMDiff_equivTangentBundleProd_symm (n := ∞) (I := 𝓡∂ 2) (M := EuclideanHalfSpace 2)
    (I' := 𝓘(ℝ, ℝ)) (M' := ℝ)).comp_contMDiffOn (h1.prodMk h2)

end Curves

lemma hasMFDerivWithinAt_verticalPoint {x y z : ℝ → ℝ} {t x' y' z' : ℝ} {s : Set ℝ}
    (ht : t ∈ s) (h0 : ∀ u ∈ s, 0 ≤ x u) (hx : HasDerivAt x x' t) (hy : HasDerivAt y y' t)
    (hz : HasDerivAt z z' t) (r : ℝ) :
    HasMFDerivWithinAt 𝓘(ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (fun u =>
      (verticalPoint (x u) (y u) (z u) r).proj)
      s t ((ContinuousLinearMap.toSpanSingleton ℝ (!₂[x', y'] : EuclideanSpace ℝ (Fin 2))).prod
        (ContinuousLinearMap.toSpanSingleton ℝ z')) := by
  let L : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    ContinuousLinearMap.toSpanSingleton ℝ (!₂[x', y'] : EuclideanSpace ℝ (Fin 2))
  have hv : HasFDerivWithinAt (fun u => (halfPlanePoint !₂[x u, y u, 0]).1) L s t := by
    have h : HasFDerivWithinAt (fun u => (!₂[x u, y u] : EuclideanSpace ℝ (Fin 2))) L s t := by
      refine hasFDerivWithinAt_euclidean.2 fun i => ?_
      fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one]
      · exact (hx.hasDerivWithinAt.hasFDerivWithinAt).congr_fderiv (by ext; simp [L])
      · exact (hy.hasDerivWithinAt.hasFDerivWithinAt).congr_fderiv (by ext; simp [L])
    refine h.congr' (fun u hu => ?_) ht
    rw [val_halfPlanePoint (by simpa using h0 u hu)]
    simp
  have hp : HasMFDerivWithinAt 𝓘(ℝ) (𝓡∂ 2) (fun u => halfPlanePoint !₂[x u, y u, 0]) s t L := by
    refine ⟨Topology.IsInducing.subtypeVal.continuousWithinAt_iff.2 hv.continuousWithinAt, ?_⟩
    simp only [writtenInExtChartAt, extChartAt, OpenPartialHomeomorph.extend, chartAt_self_eq,
      mfld_simps]
    exact hv
  exact hp.prodMk hz.hasFDerivAt.hasMFDerivAt.hasMFDerivWithinAt

end Canon.Skein

end
