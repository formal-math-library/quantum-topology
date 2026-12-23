import Canon.Other.Proofs.Lemmas.TQFT.Surface.CircleIndex
import Canon.Other.Proofs.Lemmas.TQFT.Surface.Isotopy
import Canon.Other.Proofs.TQFT.LabelledTensor

/-!
# Permutations of the circles of a power of the circle

Every permutation of the circles of `circlePower n` is realised by an orientation-preserving
diffeomorphism, also with a given rotation on each circle, and every orientation-preserving
diffeomorphism permutes the circles up to isotopy on each of them.

## Main results

* `exists_circlePower_permutation`, `exists_circlePerm_diffeomorph`.
* `exists_perm_connectedComponent`.
-/

open Set Function
open scoped Manifold ContDiff

noncomputable section

namespace Canon.TQFT

/-- Rotations preserve the orientation of the circle. -/
theorem isOrientationPreserving_circle_mul (w : Circle) :
    IsOrientationPreserving circleOrientation circleOrientation (fun z => w * z) := fun z => by
  obtain ⟨s, rfl⟩ := Circle.exp_surjective w
  obtain ⟨t, rfl⟩ := Circle.exp_surjective z
  have he : MDifferentiable 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp :=
    (contMDiff_circleExp (m := 1)).mdifferentiable one_ne_zero
  have hm : MDifferentiable (𝓡 1) (𝓡 1) (fun z : Circle => Circle.exp s * z) :=
    (contMDiff_const.mul (contMDiff_id (n := 1))).mdifferentiable one_ne_zero
  have hadd : Differentiable ℝ fun y : ℝ => s + y := differentiable_id.const_add s
  have hshift : IsOrientationPreserving ManifoldOrientation.real ManifoldOrientation.real
      (fun y : ℝ => s + y) := fun y => by
    rw [show differential 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun u : ℝ => s + u) y = ContinuousLinearMap.id ℝ ℝ
      from by rw [differential, mfderiv_eq_fderiv, fderiv_const_add]; exact fderiv_id]
    exact preservesOrientation_id _
  refine PreservesOrientationAt.of_comp_right (f := Circle.exp)
    (g := fun z : Circle => Circle.exp s * z) (isOrientationPreserving_circleExp t) ?_ (hm _) (he _)
  rw [show (fun z : Circle => Circle.exp s * z) ∘ Circle.exp = Circle.exp ∘ fun y : ℝ => s + y
    from funext fun y => (Circle.exp_add s y).symm]
  exact isOrientationPreserving_circleExp.comp hshift he hadd.mdifferentiable t

/-- Circles permuted and turned by given rotations. -/
theorem exists_circlePower_permutation {n : ℕ} (σ : Equiv.Perm (Fin n)) (w : Fin n → Circle) :
    ∃ (ρ : (circlePower n).manifold.carrier ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ (circlePower n).manifold.carrier),
      IsOrientationPreserving (circlePower n).manifold.orientation
          (circlePower n).manifold.orientation ρ ∧
        ∀ i z, ρ (circlePowerIncl n i z) = circlePowerIncl n (σ i) (w i * z) := by
  set j : Fin n → Circle → (circlePower n).manifold.carrier :=
    fun i z => circlePowerIncl n (σ i) (w i * z)
  have hj : ∀ i, IsLocalDiffeomorph (𝓡 1) (𝓡 1) ∞ (j i) := fun i z => by
    let r : Circle ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ Circle :=
      { toEquiv := Equiv.mulLeft (w i)
        contMDiff_toFun := contMDiff_mul_left
        contMDiff_invFun := contMDiff_mul_left }
    exact (r.isLocalDiffeomorph z).comp _ _ (isLocalDiffeomorph_circlePowerIncl n (σ i) _)
  have hor : ∀ i, IsOrientationPreserving circleOrientation (circlePower n).manifold.orientation
      (j i) := fun i =>
    (isOrientationPreserving_circlePowerIncl n (σ i)).comp
      (isOrientationPreserving_circle_mul (w i))
      ((isLocalDiffeomorph_circlePowerIncl n (σ i)).mdifferentiable (by simp))
      ((contMDiff_const.mul (contMDiff_id (n := 1))).mdifferentiable one_ne_zero)
  have hbij : Function.Bijective (circlePowerMap n j) := by
    refine ⟨fun x y hxy => ?_, fun y => ?_⟩
    · obtain ⟨i, u, rfl⟩ := exists_circlePowerIncl x
      obtain ⟨k, v, rfl⟩ := exists_circlePowerIncl y
      rw [circlePowerMap_incl, circlePowerMap_incl] at hxy
      obtain ⟨hik, huv⟩ := Prod.ext_iff.1
        (circlePowerIncl_injective n (a₁ := (σ i, w i * u)) (a₂ := (σ k, w k * v)) hxy)
      obtain rfl := σ.injective hik
      rw [mul_left_cancel huv]
    · obtain ⟨i, u, rfl⟩ := exists_circlePowerIncl y
      refine ⟨circlePowerIncl n (σ.symm i) ((w (σ.symm i))⁻¹ * u), ?_⟩
      simp [j, circlePowerMap_incl]
  refine ⟨(isLocalDiffeomorph_circlePowerMap hj).diffeomorphOfBijective hbij,
    isOrientationPreserving_circlePowerMap hj hor, fun i z => circlePowerMap_incl j i z⟩

/-- A permutation of the circles is realised by a diffeomorphism. -/
theorem exists_circlePerm_diffeomorph {n : ℕ} (π : Equiv.Perm (Fin n)) :
    ∃ d : (circlePower n).manifold.carrier ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ (circlePower n).manifold.carrier,
      IsOrientationPreserving (circlePower n).manifold.orientation
          (circlePower n).manifold.orientation d ∧
        ∀ i z, d (circlePowerIncl n i z) = circlePowerIncl n (π i) z :=
  let ⟨d, hd, hdi⟩ := exists_circlePower_permutation π fun _ => 1
  ⟨d, hd, fun i z => by rw [hdi, one_mul]⟩

/-- A homeomorphism of a power of the circle carries each circle onto a circle. -/
theorem exists_perm_connectedComponent {n : ℕ}
    (σ : (circlePower n).manifold.carrier ≃ₜ (circlePower n).manifold.carrier) :
    ∃ π : Equiv.Perm (Fin n), ∀ i z,
      connectedComponent (σ (circlePowerIncl n i z)) =
        connectedComponent (circlePowerIncl n (π i) z) := by
  have hf (i : Fin n) : ∃ j, ∀ z, connectedComponent (σ (circlePowerIncl n i z)) =
      range (circlePowerIncl n j) := by
    obtain ⟨j, w, hj⟩ := exists_circlePowerIncl (σ (circlePowerIncl n i 1))
    refine ⟨j, fun z => ?_⟩
    have h : σ.continuous.connectedComponentsMap (ConnectedComponents.mk (circlePowerIncl n i z)) =
        σ.continuous.connectedComponentsMap (ConnectedComponents.mk (circlePowerIncl n i 1)) :=
      congrArg _ (ConnectedComponents.coe_eq_coe.2
        (by rw [connectedComponent_circlePowerIncl, connectedComponent_circlePowerIncl]))
    rw [Continuous.connectedComponentsMap_mk, Continuous.connectedComponentsMap_mk,
      ConnectedComponents.coe_eq_coe] at h
    rw [h, ← hj, connectedComponent_circlePowerIncl]
  choose f hf using hf
  have hinj : Injective f := fun i j hij => by
    have h : Labelling.componentsEquiv σ (ConnectedComponents.mk (circlePowerIncl n i 1)) =
        Labelling.componentsEquiv σ (ConnectedComponents.mk (circlePowerIncl n j 1)) :=
      ConnectedComponents.coe_eq_coe.2 (by rw [hf, hf, hij])
    have h' := ConnectedComponents.coe_eq_coe.1 ((Labelling.componentsEquiv σ).injective h)
    obtain ⟨w, hw⟩ : circlePowerIncl n j 1 ∈ range (circlePowerIncl n i) := by
      rw [← connectedComponent_circlePowerIncl i 1, h']
      exact mem_connectedComponent
    exact (Prod.ext_iff.1 (circlePowerIncl_injective n (a₁ := (i, w)) (a₂ := (j, 1)) hw)).1
  exact ⟨Equiv.ofBijective f hinj.bijective_of_finite, fun i z => by
    rw [hf, connectedComponent_circlePowerIncl]; rfl⟩

end Canon.TQFT
