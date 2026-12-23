/-
The lift of the identity between two positive structures on an oriented manifold.
-/
import Canon.Hyperbolic.ChernSimons
import Canon.Lemmas.Covering.SimplyConnectedCover
import Canon.Lemmas.Hyperbolic.CoordinateModels
import Canon.Lemmas.Hyperbolic.DevelopingMapExistence
import Canon.Lemmas.Manifold.Orientation.Diffeomorph
import Canon.Lemmas.Manifold.Orientation.EuclideanBasis
import Canon.VolumeConjecture.KashaevExpansion.Proofs.ChernSimons.Conjugation
import Canon.VolumeConjecture.KashaevExpansion.Proofs.ChernSimons.LiftHolonomy

/-!
# The lift of the identity

For two complete structures `S`, `S'` on a space the identity lifts to a homeomorphism of
hyperbolic space that carries the group of `S` to the group of `S'`.  If both structures are
positive for one orientation, the lift has positive Jacobian; in particular the group of a
positive structure consists of Möbius transformations.

## Main results

* `VolumeConjecture.Expansion.exists_lift_id`
* `VolumeConjecture.Expansion.exists_hasFDerivAt_det_pos_of_lift`
* `VolumeConjecture.Expansion.exists_moebius_eq_of_isPositive`
-/

noncomputable section

open Set Filter Topology
open scoped MatrixGroups Manifold

namespace VolumeConjecture.Expansion

open Hyperbolic Hyperbolic.UpperHalfSpace

variable {X : Type*} [TopologicalSpace X]

/-- The identity lifts to a homeomorphism of hyperbolic space that is equivariant for an
isomorphism of the groups. -/
theorem exists_lift_id (S S' : CompleteStructure X) :
    ∃ (F : UpperHalfSpace ≃ₜ UpperHalfSpace) (θ : S.Γ ≃* S'.Γ),
      (∀ p, S'.proj (F p) = S.proj p) ∧
        ∀ (γ : S.Γ) p, F ((γ : UpperHalfSpace ≃ᵢ UpperHalfSpace) p) =
          (θ γ : UpperHalfSpace ≃ᵢ UpperHalfSpace) (F p) := by
  have hc := S.proj_isQuotientCoveringMap
  have hc' := S'.proj_isQuotientCoveringMap
  set p₀ : UpperHalfSpace := UpperHalfSpace.mk 0 1 one_pos
  obtain ⟨p₁, hp₁⟩ := hc'.surjective (S.proj p₀)
  obtain ⟨F, hF, -⟩ :=
    hc.isCoveringMap.exists_homeomorph_of_simplyConnected hc'.isCoveringMap p₀ p₁ hp₁.symm
  have hF' : ∀ p, S'.proj (F p) = S.proj p := congrFun hF
  obtain ⟨f, hf⟩ := exists_monoidHom_of_lift (f := ContinuousMap.id X) F.continuous hF'
  refine ⟨F, MulEquiv.ofBijective f ⟨fun γ γ' hγ => eq_of_apply_eq (q := p₀) (F.injective ?_),
    fun δ => ?_⟩, hF', hf⟩
  · rw [hf, hf, hγ]
  · obtain ⟨γ, hγ⟩ := hc.apply_eq_iff_mem_orbit.1
      (show S.proj (F.symm (δ.1 (F p₀))) = S.proj p₀ by
        rw [← hF', F.apply_symm_apply, ← hF']
        exact hc'.apply_eq_iff_mem_orbit.2 ⟨δ, rfl⟩)
    refine ⟨γ, eq_of_apply_eq (q := F p₀) ?_⟩
    rw [← hf]
    exact (congrArg F hγ).trans (F.apply_symm_apply _)

section Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] {o : Manifold.Orientation I M}

/-- A continuous lift of the identity between two positive structures has positive Jacobian in
the coordinates `(x, y, log t)`. -/
theorem exists_hasFDerivAt_det_pos_of_lift {S S' : CompleteStructure M} (hS : S.IsPositive o)
    (hS' : S'.IsPositive o) {F : UpperHalfSpace → UpperHalfSpace} (hFc : Continuous F)
    (hF : ∀ p, S'.proj (F p) = S.proj p) (x : EuclideanSpace ℝ (Fin 3)) :
    ∃ D : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3),
      HasFDerivAt (fun x => CoordinateModels.logChartHomeomorph.symm
        (F (CoordinateModels.logChart x))) D x ∧ 0 < D.det := by
  set ψ := fun x => CoordinateModels.logChartHomeomorph.symm (F (CoordinateModels.logChart x))
    with hψ
  set q := fun x => S.proj (CoordinateModels.logChart x)
  set q' := fun x => S'.proj (CoordinateModels.logChart x)
  have hψc : Continuous ψ := CoordinateModels.logChartHomeomorph.symm.continuous.comp
    (hFc.comp CoordinateModels.logChartHomeomorph.continuous)
  have hq : q' ∘ ψ = q := funext fun x => by
    show S'.proj (CoordinateModels.logChartHomeomorph
      (CoordinateModels.logChartHomeomorph.symm _)) = _
    rw [Homeomorph.apply_symm_apply, hF]
  have hp : (Manifold.Orientation.euclidean 3).PreservesAt o q x := hS x
  have hp' : (Manifold.Orientation.euclidean 3).PreservesAt o q' (ψ x) := hS' _
  have hm : q' (ψ x) = q x := congrFun hq x
  set c := extChartAt I (q x)
  have hd : ∀ (f : EuclideanSpace ℝ (Fin 3) → M) (y : EuclideanSpace ℝ (Fin 3)),
      (Manifold.Orientation.euclidean 3).PreservesAt o f y →
      HasFDerivAt (fun z => extChartAt I (f y) (f z))
        (show EuclideanSpace ℝ (Fin 3) →L[ℝ] E from mfderiv (𝓡 3) I f y) y := fun f y hf => by
    have h := (Virtual.mdifferentiableAt_of_preservesAt hf).hasMFDerivAt.2
    rw [ModelWithCorners.range_eq_univ] at h
    have h' := hasFDerivWithinAt_univ.1 h
    simp only [writtenInExtChartAt, Function.comp_def, extChartAt_model_space_eq_id,
      PartialEquiv.refl_coe, PartialEquiv.refl_symm, id_eq] at h'
    exact h'
  let Dq : EuclideanSpace ℝ (Fin 3) →L[ℝ] E := mfderiv (𝓡 3) I q x
  let Dq' : EuclideanSpace ℝ (Fin 3) →L[ℝ] E := mfderiv (𝓡 3) I q' (ψ x)
  have hdq' : HasFDerivAt (fun z => c (q' z)) Dq' (ψ x) := by
    have := hd q' (ψ x) hp'
    rwa [hm] at this
  obtain ⟨A₀, hA₀, -⟩ := hp'
  let A' : EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] E := A₀
  have hfin : FiniteDimensional ℝ E := A'.finiteDimensional
  let B : E →L[ℝ] EuclideanSpace ℝ (Fin 3) := A'.symm.toLinearMap.toContinuousLinearMap
  have hA' : ∀ v, Dq' v = A' v := fun v => (hA₀ v).symm
  have hBl : Function.LeftInverse B Dq' := fun v => by
    rw [hA']
    exact A'.symm_apply_apply v
  have hder : HasFDerivAt ψ (B.comp Dq) x :=
    HasFDerivAt.of_comp_of_leftInverse (f := fun y => c (q' y)) hψc.continuousAt hdq'
      (hd q x hp) (Eventually.of_forall fun y => congrArg c (congrFun hq y)) hBl
  refine ⟨_, hder, ?_⟩
  have hinj : Function.Injective Dq := by
    obtain ⟨A, hA, -⟩ := hp
    intro v w h
    exact A.injective ((hA v).trans (Eq.trans h (hA w).symm))
  set D := B.comp Dq
  have hne : D.det ≠ 0 := by
    refine fun h0 => ?_
    have : Function.Injective D := fun v w h => hinj (A'.symm.injective h)
    have hu : IsUnit (D : Module.End ℝ (EuclideanSpace ℝ (Fin 3))) :=
      (Module.End.isUnit_iff _).2 ⟨this, LinearMap.surjective_of_injective this⟩
    exact (LinearMap.isUnit_det _ hu).ne_zero h0
  refine hne.lt_or_gt.resolve_left fun hneg => hp.not_neg ?_
  have hψn : (Manifold.Orientation.euclidean 3).PreservesAt
      (-Manifold.Orientation.euclidean 3) ψ x := by
    refine Manifold.Orientation.euclidean_preservesAt_neg_of_det_neg ?_
    rw [hder.fderiv]
    exact lt_of_eq_of_lt (Manifold.Orientation.basisFun_det_apply_single
      (D : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3))) hneg
  rw [← hq]
  exact (Manifold.Orientation.preservesAt_neg_neg_iff.2 (hS' (ψ x))).comp hψn
    (Virtual.mdifferentiableAt_of_preservesAt (hS' (ψ x)))
    hder.differentiableAt.mdifferentiableAt

/-- The group of a positive structure consists of Möbius transformations. -/
theorem exists_moebius_eq_of_isPositive {S : CompleteStructure M} (hS : S.IsPositive o)
    {γ : UpperHalfSpace ≃ᵢ UpperHalfSpace} (hγ : γ ∈ S.Γ) : ∃ A : SL(2, ℂ), moebius A = γ := by
  obtain ⟨D, hD, -, hiff⟩ := hasFDerivAt_logChart_isometry γ 0
  obtain ⟨D', hD', hpos⟩ := exists_hasFDerivAt_det_pos_of_lift hS hS γ.continuous
    (fun p => S.proj_isQuotientCoveringMap.apply_eq_iff_mem_orbit.2 ⟨⟨γ, hγ⟩, rfl⟩) 0
  exact hiff.1 (hD.unique hD' ▸ hpos)

end Manifold

end VolumeConjecture.Expansion

end
