import Canon.Other.Proofs.Lemmas.Skein.IntervalBundle.Turn
import Canon.Other.Proofs.Lemmas.Skein.IntervalBundle.Window
import Canon.Other.Proofs.Lemmas.Skein.Finiteness.ChartOrientation
import Canon.Other.Proofs.Lemmas.Skein.FramedLink.TransferredIsotopy

/-!
# Turning read in the coordinates of a window

A positive embedding of space pulls the forms that measure turning back to space. In a window of
a bundle over a surface a band then turns as much as its picture in space does over the plane.
-/

noncomputable section

open Bundle Filter Function Module Set
open scoped Manifold ContDiff Topology

namespace Canon.Skein

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold J ∞ M]
  {o : ManifoldOrientation J M}

/-- In coordinates of space the image of a fixed vector varies continuously. -/
lemma continuousAt_coord_differential {φ : EuclideanSpace ℝ (Fin 3) → M}
    (hφ : IsPositiveEmbedding o φ) (q c : EuclideanSpace ℝ (Fin 3)) :
    ContinuousAt (fun y => tangentCoordChange J (φ y) (φ q) (φ y)
      (differential (𝓡 3) J φ y c)) q := by
  have h : ContinuousAt (fun y : EuclideanSpace ℝ (Fin 3) => tangentMap (𝓡 3) J φ ⟨y, c⟩) q :=
    ((hφ.2.1.contMDiff_tangentMap (m := ∞) (by simp)).continuous.comp
      ((tangentBundleModelSpaceHomeomorph (𝓡 3)).symm.continuous.comp
        (continuous_id.prodMk continuous_const))).continuousAt
  exact ((FiberBundle.continuousAt_totalSpace E' _).1 h).2

/-- The forms of an oriented three-manifold, read in positive coordinates of space. -/
def TurnForms.pullback (w : TurnForms o) {φ : EuclideanSpace ℝ (Fin 3) → M}
    (hφ : IsPositiveEmbedding o φ) :
    TurnForms (standardOrientation 3) where
  gram q := (w.gram (φ q)).compl₁₂ (differential (𝓡 3) J φ q).toLinearMap
    (differential (𝓡 3) J φ q).toLinearMap
  vol q := (w.vol (φ q)).compLinearMap (differential (𝓡 3) J φ q).toLinearMap
  finrank_eq := finrank_euclideanSpace_fin
  gram_comm q a b := w.gram_comm _ _ _
  gram_pos q a ha := w.gram_pos _ _ fun h0 => ha
    ((hφ.bijective_mfderiv q).1 (h0.trans (map_zero _).symm))
  vol_pos q v hv := by
    refine lt_of_lt_of_eq (w.vol_pos (φ q) _
      (((hφ.preservesOrientation_differential q).2 v).1 hv)) ?_
    refine congrArg (w.vol (φ q)) (funext fun i => ?_)
    simp [frameMap]
  continuousAt_gram q a b := by
    have hs := fun c => continuousAt_coord_differential hφ q c
    refine (Canon.Skein.continuousAt_gram w hφ.2.1.continuous.continuousAt (hs a) (hs b)).congr ?_
    filter_upwards [hφ.2.1.continuous.continuousAt.preimage_mem_nhds
      ((chartAt H' (φ q)).open_source.mem_nhds (mem_chart_source H' (φ q)))] with y hy
    rw [tangentCoordChange_symm (I := J) hy (mem_chart_source H' _),
      tangentCoordChange_symm (I := J) hy (mem_chart_source H' _)]
    simp [tangentCoordChange]
  continuousAt_vol q a := by
    have hs := fun c => continuousAt_coord_differential hφ q c
    refine (Canon.Skein.continuousAt_vol w hφ.2.1.continuous.continuousAt (hs (a 0)) (hs (a 1))
      (hs (a 2))).congr ?_
    filter_upwards [hφ.2.1.continuous.continuousAt.preimage_mem_nhds
      ((chartAt H' (φ q)).open_source.mem_nhds (mem_chart_source H' (φ q)))] with y hy
    simp only [AlternatingMap.compLinearMap_apply]
    refine congrArg (w.vol (φ y)) (funext fun i => ?_)
    fin_cases i <;>
    · show tangentCoordChange J (φ q) (φ y) (φ y) _ = _
      rw [tangentCoordChange_symm (I := J) hy (mem_chart_source H' _)]
      simp [tangentCoordChange]

/-- The vector of the pulled back forms is that of the forms at the image. -/
lemma TurnForms.turnVector_pullback (w : TurnForms o) {φ : EuclideanSpace ℝ (Fin 3) → M}
    (hφ : IsPositiveEmbedding o φ) (q ξ v u : EuclideanSpace ℝ (Fin 3)) :
    (w.pullback hφ).turnVector q ξ v u = w.turnVector (φ q)
      (differential (𝓡 3) J φ q ξ) (differential (𝓡 3) J φ q v) (differential (𝓡 3) J φ q u) := by
  apply Complex.ext
  · simp [TurnForms.turnVector, TurnForms.pullback]
  · simp only [TurnForms.turnVector, TurnForms.pullback, AlternatingMap.compLinearMap_apply]
    refine congrArg (w.vol (φ q)) (funext fun i => ?_)
    fin_cases i <;> rfl

/-- Space projects onto the plane with lines as fibres. -/
lemma isLineFibred_planeProj : IsLineFibred 𝓘(ℝ, ℝ × ℝ) (𝓡 3) planeProj := by
  refine ⟨contDiff_planeProj.contMDiff, fun q v => ?_, fun _ => by simp⟩
  refine ⟨!₂[v.1, v.2, 0], ?_⟩
  let P : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ × ℝ :=
    (EuclideanSpace.proj (0 : Fin 3)).prod (EuclideanSpace.proj (1 : Fin 3))
  rw [mfderiv_eq_fderiv, show planeProj = ⇑P from rfl, P.fderiv]
  exact Prod.ext rfl rfl

end Canon.Skein

namespace Canon.FibreWindow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold J ∞ M]
  {o : ManifoldOrientation J M} {p : M → F} (W : FibreWindow I o p)
  (hp : Skein.IsLineFibred I J p)
include hp

omit [FiniteDimensional ℝ E] [IsManifold I ∞ F] in
/-- The shadow of a vector in coordinates is that of its image. -/
lemma differential_space (q v : EuclideanSpace ℝ (Fin 3)) :
    differential J I p (W.space q) (differential (𝓡 3) J W.space q v) =
      mfderiv 𝓘(ℝ, ℝ × ℝ) I W.base (planeProj q)
        (differential (𝓡 3) 𝓘(ℝ, ℝ × ℝ) planeProj q v) := by
  have h1 := mfderiv_comp q (hp.contMDiff.mdifferentiable (by simp) _)
    (W.isPositiveEmbedding.2.1.mdifferentiable (by simp) q)
  have h2 := mfderiv_comp q (W.isSurfaceWindow.1.mdifferentiable (by simp) _)
    (contDiff_planeProj.contMDiff.mdifferentiable (n := ∞) (by simp) q)
  rw [show W.base ∘ planeProj = p ∘ W.space from (funext W.proj_space).symm] at h2
  exact DFunLike.congr_fun (h1.symm.trans h2) v

omit [IsManifold I ∞ F] in
/-- The doubled angle in coordinates is that of the image. -/
theorem turnValue_space (w : Skein.TurnForms o) (q ξ v : EuclideanSpace ℝ (Fin 3)) :
    Skein.turnValue I w p (W.space q) (differential (𝓡 3) J W.space q ξ)
        (differential (𝓡 3) J W.space q v) =
      Skein.turnValue 𝓘(ℝ, ℝ × ℝ) (w.pullback W.isPositiveEmbedding) planeProj q ξ v := by
  set u := Skein.verticalVector 𝓘(ℝ, ℝ × ℝ) (𝓡 3) planeProj q
  set L := differential (𝓡 3) J W.space q
  have h0 : differential J I p (W.space q) (L u) = 0 := by
    rw [W.differential_space hp, Skein.isLineFibred_planeProj.differential_verticalVector q]
    exact map_zero _
  have hne : L u ≠ 0 := fun h => Skein.isLineFibred_planeProj.verticalVector_ne_zero q
    ((W.isPositiveEmbedding.bijective_mfderiv q).1 (h.trans (map_zero _).symm))
  obtain ⟨k, hk⟩ := hp.exists_smul_eq hne h0 (hp.differential_verticalVector (W.space q))
  have hk0 : k ≠ 0 := fun h =>
    hp.verticalVector_ne_zero (W.space q) (by rw [← hk, h, zero_smul])
  rw [Skein.turnValue, Skein.turnValue, Skein.TurnForms.turnVector_pullback, ← hk,
    Skein.TurnForms.turnVector_smul_fibre, Skein.doubledAngle_ofReal_mul hk0]

variable {P : ℝ → TangentBundle (𝓡 3) (EuclideanSpace ℝ (Fin 3))} {t : ℝ}

omit [FiniteDimensional ℝ E] [IsManifold I ∞ F] hp in
/-- The velocity of the image of a path of framed points. -/
lemma curveVelocity_space (hP : ContMDiffAt 𝓘(ℝ) (𝓡 3).tangent ∞ P t) :
    curveVelocity J (fun u => (tangentMap (𝓡 3) J W.space (P u)).proj) t =
      differential (𝓡 3) J W.space (P t).proj (curveVelocity (𝓡 3) (fun u => (P u).proj) t) :=
  DFunLike.congr_fun (mfderiv_comp t (W.isPositiveEmbedding.2.1.mdifferentiable (by simp) _)
    ((((Bundle.contMDiff_proj (IB := 𝓡 3) (TangentSpace (𝓡 3) :
        EuclideanSpace ℝ (Fin 3) → Type _)) _).comp t
      hP).mdifferentiableAt (n := ∞) (by simp))) (1 : ℝ)

omit [FiniteDimensional ℝ E] [IsManifold I ∞ F] in
/-- A band in coordinates with moving shadow is a band with moving shadow in the window. -/
theorem isShadowBandAt_space (h : Skein.IsShadowBandAt 𝓘(ℝ, ℝ × ℝ) planeProj P t) :
    Skein.IsShadowBandAt I p (tangentMap (𝓡 3) J W.space ∘ P) t := by
  have hv := W.curveVelocity_space h.band.smooth
  refine ⟨⟨((W.isPositiveEmbedding.2.1.contMDiff_tangentMap (m := ∞) (by simp)) _).comp t
    h.band.smooth, LinearIndependent.pair_iff.2 fun a b hab => ?_⟩, fun h0 => h.shadow ?_⟩
  · refine LinearIndependent.pair_iff.1 h.band.independent a b
      ((W.isPositiveEmbedding.bijective_mfderiv (P t).proj).1 ?_)
    rw [map_zero, map_add, map_smul, map_smul]
    rw [show curveVelocity J (fun u => ((tangentMap (𝓡 3) J W.space ∘ P) u).proj) t = _
      from hv]
      at hab
    exact hab
  · refine (W.isSurfaceWindow.2.2 (planeProj (P t).proj)).2 ?_
    rw [show curveVelocity J (fun u => ((tangentMap (𝓡 3) J W.space ∘ P) u).proj) t = _
      from hv]
      at h0
    exact ((W.differential_space hp _ _).symm.trans h0).trans (map_zero _).symm

omit [IsManifold I ∞ F] in
/-- The doubled angle of a band in coordinates is that of its image. -/
theorem bandTurn_space (w : Skein.TurnForms o) (hP : ContMDiffAt 𝓘(ℝ) (𝓡 3).tangent ∞ P t) :
    Skein.bandTurn I w p (tangentMap (𝓡 3) J W.space ∘ P) t =
      Skein.bandTurn 𝓘(ℝ, ℝ × ℝ) (w.pullback W.isPositiveEmbedding) planeProj P t := by
  refine (congrArg (fun ξ => Skein.turnValue I w p _ ξ _) (W.curveVelocity_space hP)).trans ?_
  exact W.turnValue_space hp w _ _ _

omit [IsManifold I ∞ F] in
/-- A band turns in the window as much as it does in coordinates over the plane. -/
theorem framingTurn_space (w : Skein.TurnForms o) {a b : ℝ}
    (hP : ∀ t ∈ uIcc a b, ContMDiffAt 𝓘(ℝ) (𝓡 3).tangent ∞ P t) :
    Skein.framingTurn I w p (tangentMap (𝓡 3) J W.space ∘ P) a b =
      Skein.framingTurn 𝓘(ℝ, ℝ × ℝ) (w.pullback W.isPositiveEmbedding) planeProj P a b :=
  Skein.angleChange_congr fun t ht => W.bandTurn_space hp w (hP t ht)

end Canon.FibreWindow
