/-
Lifts through the projection of a smooth positive structure.
-/
import Canon.Bridge.Proofs.Knot.SphereOrientation
import Canon.Lemmas.Hyperbolic.CoordinateModels
import Canon.Lemmas.Manifold.Orientation.EuclideanBasis
import Canon.Manifold.Orientation.Sphere
import Canon.VolumeConjecture.KashaevExpansion.Proofs.ChernSimons.Conjugation
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-!
# Lifts through a smooth positive projection

Read in the stereographic chart, the projection of a smooth positive structure on an open subset
of the sphere is smooth with positive Jacobian.  A continuous lift of a smooth map with positive
Jacobian through such a map is smooth with positive Jacobian too.

## Main results

* `VolumeConjecture.Expansion.Orientation.contDiffAt_det_pos_chart`
* `VolumeConjecture.Expansion.Orientation.contDiffAt_det_pos_of_comp`
* `VolumeConjecture.Expansion.Orientation.contMDiff_proj_moved`
-/

noncomputable section

open Set Filter Topology
open scoped ContDiff Manifold MatrixGroups

namespace VolumeConjecture.Expansion.Orientation

open Canon (SphereThree ofSphereThree toSphereThree)
open Canon.SphereThree (northPole)

/-- In the stereographic chart a smooth map into an open subset of the sphere that preserves
orientation has a positive Jacobian. -/
theorem contDiffAt_det_pos_chart {U : TopologicalSpace.Opens SphereThree}
    {oU : Manifold.Orientation (𝓡 3) U}
    (hU : oU.Preserves (Manifold.sphereOrientation 3) Subtype.val)
    {P : EuclideanSpace ℝ (Fin 3) → U} (hP : ContMDiff (𝓡 3) (𝓡 3) ∞ P)
    (hpos : (Manifold.Orientation.euclidean 3).Preserves oU P) {x : EuclideanSpace ℝ (Fin 3)}
    (hx : (P x : SphereThree) ≠ northPole) :
    ContDiffAt ℝ ∞ (fun y => ofSphereThree (P y)) x ∧
      0 < (fderiv ℝ (fun y => ofSphereThree (P y)) x).det := by
  have hval : ContMDiff (𝓡 3) (𝓡 3) ∞ (fun y => (P y : SphereThree)) :=
    contMDiff_subtype_val.comp hP
  have hof : ContMDiffAt (𝓡 3) (𝓡 3) ∞ ofSphereThree (P x : SphereThree) :=
    Canon.contMDiffOn_ofSphereThree.contMDiffAt (isOpen_compl_singleton.mem_nhds hx)
  refine ⟨contMDiffAt_iff_contDiffAt.1 (hof.comp (g := ofSphereThree) x (hval x)), ?_⟩
  set a := ofSphereThree (P x : SphereThree)
  have ha : toSphereThree a = (P x : SphereThree) := Canon.toSphereThree_ofSphereThree hx
  have h1 : (Manifold.sphereOrientation 3).PreservesAt (Manifold.Orientation.euclidean 3)
      ofSphereThree (toSphereThree a) := by
    refine (Knot.toSphereThree_eq_stereoInv ▸ Knot.preserves_stereoInv a).of_comp_right ?_
      ((ha ▸ hof).mdifferentiableAt (by simp))
      ((Canon.contMDiff_toSphereThree a).mdifferentiableAt (by simp))
    exact (Manifold.Orientation.preservesAt_id _ a).congr_of_eventuallyEq
      (Eventually.of_forall fun y => (Canon.ofSphereThree_toSphereThree y).symm)
  have h2 : (Manifold.Orientation.euclidean 3).PreservesAt (Manifold.sphereOrientation 3)
      (fun y => (P y : SphereThree)) x :=
    (hU (P x)).comp (hpos x) ((contMDiff_subtype_val (n := ∞)).mdifferentiable (by simp) _)
      (hP.mdifferentiable (by simp) _)
  rw [ha] at h1
  have h3 : (Manifold.Orientation.euclidean 3).PreservesAt (Manifold.Orientation.euclidean 3)
      (fun y => ofSphereThree (P y)) x := Manifold.Orientation.PreservesAt.comp
    (f := fun y => (P y : SphereThree)) h1 h2 (hof.mdifferentiableAt (by simp))
    (hval.mdifferentiable (by simp) _)
  rw [Manifold.Orientation.euclidean_preservesAt_iff_det_pos] at h3
  revert h3
  generalize fderiv ℝ (fun y => ofSphereThree (P y)) x = D
  intro h3
  exact lt_of_lt_of_eq h3 (Manifold.Orientation.basisFun_det_apply_single
    (D : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)))

/-- A continuous lift of a map through a map with positive Jacobian is as smooth, and its
Jacobian has the sign of that of the map. -/
theorem contDiffAt_det_pos_of_comp {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] {P Ψ F : V → V} {x : V} (hF : ContinuousAt F x)
    (hP : ContDiffAt ℝ ∞ P (F x)) (hPd : 0 < (fderiv ℝ P (F x)).det)
    (hΨ : ContDiffAt ℝ ∞ Ψ x) (hΨd : 0 < (fderiv ℝ Ψ x).det) (heq : P ∘ F =ᶠ[𝓝 x] Ψ) :
    ContDiffAt ℝ ∞ F x ∧ 0 < (fderiv ℝ F x).det := by
  have : CompleteSpace V := FiniteDimensional.complete ℝ V
  let f' : V ≃L[ℝ] V := (fderiv ℝ P (F x)).toContinuousLinearEquivOfDetNeZero hPd.ne'
  have hf' : HasFDerivAt P (f' : V →L[ℝ] V) (F x) :=
    (hP.differentiableAt (by simp)).hasFDerivAt.congr_fderiv (by ext; simp [f'])
  set e := hP.toOpenPartialHomeomorph P hf' (by simp)
  have hmem : F x ∈ e.source := hP.mem_toOpenPartialHomeomorph_source hf' (by simp)
  have hinv : ContDiffAt ℝ ∞ (hP.localInverse hf' (by simp)) (P (F x)) :=
    hP.to_localInverse hf' (by simp)
  have hloc : F =ᶠ[𝓝 x] hP.localInverse hf' (by simp) ∘ Ψ := by
    filter_upwards [hF.preimage_mem_nhds (e.open_source.mem_nhds hmem), heq] with y hy hy'
    show F y = e.symm (Ψ y)
    rw [← hy']
    exact (e.left_inv hy).symm
  have hFd : ContDiffAt ℝ ∞ F x := by
    refine (ContDiffAt.comp x ?_ hΨ).congr_of_eventuallyEq hloc
    rwa [← heq.self_of_nhds]
  refine ⟨hFd, ?_⟩
  have hd : fderiv ℝ Ψ x = (fderiv ℝ P (F x)).comp (fderiv ℝ F x) := by
    rw [← heq.fderiv_eq, fderiv_comp x (hP.differentiableAt (by simp))
      (hFd.differentiableAt (by simp))]
  rw [hd, ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp] at hΨd
  exact pos_of_mul_pos_right hΨd hPd.le

/-- A structure moved by an isometry has a smooth projection when the structure has. -/
theorem contMDiff_proj_moved {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] {S : Hyperbolic.CompleteStructure M}
    (h : ContMDiff (𝓡 3) I ∞ fun x => S.proj (Hyperbolic.CoordinateModels.logChart x))
    (k : Hyperbolic.UpperHalfSpace ≃ᵢ Hyperbolic.UpperHalfSpace) :
    ContMDiff (𝓡 3) I ∞ fun x => (S.moved k).proj (Hyperbolic.CoordinateModels.logChart x) := by
  open Hyperbolic Hyperbolic.CoordinateModels in
  have hc : ContDiff ℝ ∞ fun x : EuclideanSpace ℝ (Fin 3) =>
      logChartHomeomorph.symm (k⁻¹ (logChart x)) := by
    rw [contDiff_euclidean]
    have hlog : ∀ x : EuclideanSpace ℝ (Fin 3), (k⁻¹ (logChart x)).t ≠ 0 := fun x =>
      (UpperHalfSpace.t_pos _).ne'
    have hu : ContDiff ℝ ∞ fun x : EuclideanSpace ℝ (Fin 3) =>
        ((k⁻¹ (logChart x)).z, (k⁻¹ (logChart x)).t) := by
      have hp : ∀ i : Fin 3, ContDiff ℝ ∞ fun x : EuclideanSpace ℝ (Fin 3) => x i := fun i =>
        (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff
      have hm : ContDiff ℝ ∞ fun x : EuclideanSpace ℝ (Fin 3) =>
          (((x 0 : ℂ) + x 1 * Complex.I, Real.exp (x 2)) : ℂ × ℝ) :=
        ((Complex.ofRealCLM.contDiff.comp (hp 0)).add
          ((Complex.ofRealCLM.contDiff.comp (hp 1)).mul contDiff_const)).prodMk (hp 2).exp
      have hh := (contDiffOn_coordinateMap k⁻¹).comp_contDiff hm fun x => Real.exp_pos _
      convert hh using 1
      exact funext fun x => (coordinateMap_coords (k⁻¹ : UpperHalfSpace ≃ᵢ UpperHalfSpace)
        (logChart x)).symm
    intro i
    fin_cases i
    · exact Complex.reCLM.contDiff.comp hu.fst
    · exact Complex.imCLM.contDiff.comp hu.fst
    · exact hu.snd.log hlog
  refine (h.comp hc.contMDiff).congr fun x => ?_
  rw [moved_proj]
  exact congrArg S.proj
    (Hyperbolic.CoordinateModels.logChartHomeomorph.apply_symm_apply _).symm

end VolumeConjecture.Expansion.Orientation

end
