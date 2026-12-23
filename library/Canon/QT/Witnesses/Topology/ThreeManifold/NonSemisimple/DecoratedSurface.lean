import Canon.Topology.ThreeManifold.NonSemisimple.DecoratedSurface
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.Alternating.Curry


open Set Topology unitInterval Module Manifold Bundle
open scoped Manifold ContDiff

noncomputable section

namespace QT.Witnesses.Topology.ThreeManifold.NonSemisimple.DecoratedSurface


abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

abbrev S2 : Type := Metric.sphere (0 : E3) 1

instance : Fact (finrank ℝ E3 = 2 + 1) := ⟨finrank_euclideanSpace_fin⟩

def vol3 : E3 [⋀^Fin 3]→ₗ[ℝ] ℝ := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det

def inclDeriv (x : S2) : TangentSpace (𝓡 2) x →L[ℝ] E3 :=
  mfderiv (𝓡 2) 𝓘(ℝ, E3) (Subtype.val : S2 → E3) x

def areaForm (x : S2) : TangentSpace (𝓡 2) x [⋀^Fin 2]→ₗ[ℝ] ℝ :=
  AlternatingMap.compLinearMap (AlternatingMap.curryLeft (n := 2) vol3 (x : E3))
    (inclDeriv x : TangentSpace (𝓡 2) x →ₗ[ℝ] E3)

theorem areaForm_apply (x : S2) (v : Fin 2 → TangentSpace (𝓡 2) x) :
    areaForm x v = vol3 (Matrix.vecCons (x : E3) fun i => inclDeriv x (v i)) := rfl

theorem areaForm_ne_zero (x : S2) (b : Basis (Fin 2) ℝ (TangentSpace (𝓡 2) x)) :
    areaForm x b ≠ 0 := by
  rw [areaForm_apply]
  have hli : LinearIndependent ℝ (Matrix.vecCons (x : E3) fun i => inclDeriv x (b i)) := by
    refine linearIndependent_finCons.2 ⟨?_, ?_⟩
    · exact b.linearIndependent.map' (inclDeriv x : TangentSpace (𝓡 2) x →ₗ[ℝ] E3)
        (LinearMap.ker_eq_bot.2 (injective_mvfderiv_subtypeVal_sphere (n := 2) x))
    · intro hx
      have hle : Submodule.span ℝ (range fun i => inclDeriv x (b i)) ≤
          (ℝ ∙ (x : E3))ᗮ := by
        rw [Submodule.span_le, ← range_mvfderiv_subtypeVal (n := 2) x]
        rintro _ ⟨i, rfl⟩
        exact ⟨b i, rfl⟩
      have h0 := Submodule.mem_orthogonal_singleton_iff_inner_right.1 (hle hx)
      rw [real_inner_self_eq_norm_sq] at h0
      have : ‖(x : E3)‖ = 1 := by simp
      rw [this] at h0
      norm_num at h0
  have hspan := hli.span_eq_top_of_card_eq_finrank' (by simp)
  exact ((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.is_basis_iff_det.1 ⟨hli, hspan⟩).ne_zero

def stdBasis (x : S2) : Basis (Fin 2) ℝ (TangentSpace (𝓡 2) x) :=
  (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis

def orientationAt (x : S2) : Orientation ℝ (TangentSpace (𝓡 2) x) (Fin 2) :=
  if 0 < areaForm x (stdBasis x) then (stdBasis x).orientation else -(stdBasis x).orientation

theorem orientation_eq_orientationAt_iff (x : S2) (b : Basis (Fin 2) ℝ (TangentSpace (𝓡 2) x)) :
    b.orientation = orientationAt x ↔ 0 < areaForm x b := by
  have key : areaForm x b = areaForm x (stdBasis x) * (stdBasis x).det b := by
    conv_lhs => rw [(areaForm x).eq_smul_basis_det (stdBasis x)]
    rfl
  have hd : (stdBasis x).det b ≠ 0 := ((stdBasis x).isUnit_det b).ne_zero
  have hA := areaForm_ne_zero x (stdBasis x)
  have h1 := (stdBasis x).orientation_eq_iff_det_pos b
  have h2 := (stdBasis x).orientation_ne_iff_eq_neg b.orientation
  rw [key, orientationAt]
  split_ifs with hpos
  · rw [eq_comm, h1]
    exact ⟨fun h => mul_pos hpos h, fun h => pos_of_mul_pos_right h hpos.le⟩
  · have hneg : areaForm x (stdBasis x) < 0 := lt_of_le_of_ne (not_lt.1 hpos) hA
    rw [← h2, ne_comm, Ne, h1]
    constructor
    · intro h
      exact mul_pos_of_neg_of_neg hneg (lt_of_le_of_ne (not_lt.1 h) hd)
    · intro h h'
      nlinarith

theorem continuous_vol3 : Continuous fun v : Fin 3 → E3 => vol3 v := by
  have : (fun v : Fin 3 → E3 => vol3 v) =
      fun v => ((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.toMatrix v).det := by
    funext v; exact Basis.det_apply _ _
  rw [this]
  refine Continuous.matrix_det (continuous_pi fun i => continuous_pi fun j => ?_)
  simp only [Basis.toMatrix_apply, ← Basis.coord_apply]
  exact ((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.coord i).continuous_of_finiteDimensional.comp
    (continuous_apply j)

abbrev triv (x₀ : S2) :=
  trivializationAt (EuclideanSpace ℝ (Fin 2)) (TangentSpace (𝓡 2) : S2 → Type) x₀

def frame (x₀ : S2) (i : Fin 2) (x : S2) : TangentBundle (𝓡 2) S2 :=
  ⟨x, (triv x₀).symm x (EuclideanSpace.basisFun (Fin 2) ℝ i)⟩

theorem continuousOn_frame (x₀ : S2) (i : Fin 2) :
    ContinuousOn (frame x₀ i) (triv x₀).baseSet :=
  (triv x₀).continuousOn_symm.comp (continuousOn_id.prodMk continuousOn_const)
    fun _ hx => ⟨hx, mem_univ _⟩

def frameBasis (x₀ x : S2) (hx : x ∈ (triv x₀).baseSet) :
    Basis (Fin 2) ℝ (TangentSpace (𝓡 2) x) :=
  (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.map
    ((triv x₀).continuousLinearEquivAt ℝ x hx).symm.toLinearEquiv

theorem frameBasis_apply (x₀ x : S2) (hx : x ∈ (triv x₀).baseSet) (i : Fin 2) :
    frameBasis x₀ x hx i = (frame x₀ i x).2 := by
  rw [frameBasis, Basis.map_apply, OrthonormalBasis.coe_toBasis]
  exact (congrFun (Trivialization.symm_continuousLinearEquivAt_eq (R := ℝ) _ hx) _).trans
    (Trivialization.symmL_apply (R := ℝ) _ hx _)

def frameSign (x₀ x : S2) : ℝ :=
  vol3 (Matrix.vecCons (x : E3) fun i =>
    ((tangentMap (𝓡 2) 𝓘(ℝ, E3) (Subtype.val : S2 → E3) (frame x₀ i x)).2 : E3))

theorem frameSign_eq (x₀ x : S2) (hx : x ∈ (triv x₀).baseSet) :
    frameSign x₀ x = areaForm x (frameBasis x₀ x hx) := by
  rw [areaForm_apply, frameSign]
  congr 2

theorem continuousOn_frameSign (x₀ : S2) : ContinuousOn (frameSign x₀) (triv x₀).baseSet := by
  have h1 : Continuous (tangentMap (𝓡 2) 𝓘(ℝ, E3) (Subtype.val : S2 → E3)) :=
    (contMDiff_coe_sphere (m := 1) (n := 2)).continuous_tangentMap le_rfl
  have h2 : ∀ i, ContinuousOn (fun x => ((tangentMap (𝓡 2) 𝓘(ℝ, E3)
      (Subtype.val : S2 → E3) (frame x₀ i x)).2 : E3)) (triv x₀).baseSet := fun i =>
    (continuous_snd.comp (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, E3)).continuous).comp_continuousOn
      (h1.comp_continuousOn (continuousOn_frame x₀ i))
  refine continuous_vol3.comp_continuousOn (continuousOn_pi.2 fun j => ?_)
  refine Fin.cases ?_ (fun k => ?_) j
  · simpa using continuous_subtype_val.continuousOn
  · exact (h2 k).congr fun y _ => rfl

def sphereOrientation : TangentOrientation (𝓡 2) S2 2 where
  toFun := orientationAt
  exists_frame x₀ := by
    have hx₀ : x₀ ∈ (triv x₀).baseSet := FiberBundle.mem_baseSet_trivializationAt' x₀
    have hopen := (triv x₀).open_baseSet
    have hc : ContinuousAt (frameSign x₀) x₀ :=
      (continuousOn_frameSign x₀).continuousAt (hopen.mem_nhds hx₀)
    have hne : frameSign x₀ x₀ ≠ 0 := by
      rw [frameSign_eq x₀ x₀ hx₀]; exact areaForm_ne_zero _ _
    have hU : {x | x ∈ (triv x₀).baseSet ∧ (0 < frameSign x₀ x ↔ 0 < frameSign x₀ x₀)} ∈
        𝓝 x₀ := by
      rcases hne.lt_or_gt with h | h
      · filter_upwards [hopen.mem_nhds hx₀, hc.eventually (gt_mem_nhds h)] with x hx hx'
        exact ⟨hx, fun h1 => absurd h1 (not_lt.2 hx'.le), fun h1 => absurd h1 (not_lt.2 h.le)⟩
      · filter_upwards [hopen.mem_nhds hx₀, hc.eventually (lt_mem_nhds h)] with x hx hx'
        exact ⟨hx, iff_of_true hx' h⟩
    refine ⟨_, hU, frame x₀, fun i => (continuousOn_frame x₀ i).mono fun x hx => hx.1,
      decide (0 < frameSign x₀ x₀), fun x hx => ⟨frameBasis x₀ x hx.1,
        fun i => ⟨rfl, frameBasis_apply x₀ x hx.1 i⟩, ?_⟩⟩
    rw [orientation_eq_orientationAt_iff, ← frameSign_eq x₀ x hx.1, hx.2, decide_eq_true_iff]

instance : ConnectedSpace S2 :=
  isConnected_iff_connectedSpace.1 (isConnected_sphere (by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
    exact Nat.one_lt_cast.2 (by norm_num))
    0 zero_le_one)

def sphereSurface : ClosedOrientedManifold.{0} 2 where
  carrier := S2
  orientation := sphereOrientation

def northPole : S2 := ⟨EuclideanSpace.single 2 1, by simp⟩

end QT.Witnesses.Topology.ThreeManifold.NonSemisimple.DecoratedSurface
