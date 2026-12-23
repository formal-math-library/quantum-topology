import Canon.Other.Proofs.Lemmas.Manifold.Interval.Orientation
import Canon.Other.Proofs.Lemmas.TQFT.Bordism.OrientationDouble
import Canon.Other.Proofs.Lemmas.TQFT.Surface.CircleIndex
import Canon.Other.Proofs.Lemmas.TQFT.Surface.Isotopy

/-!
# Closed one-manifolds are circles

A free involution of the circle preserves orientation, so the exchange of sheets on the orientation
cover of a closed one-manifold exchanges circles in pairs, and one of each pair maps onto a
component of the manifold. Thus every closed one-manifold is a power of the circle.

## Main results

* `exists_apply_eq_self_of_reversing`: an orientation-reversing map of the circle has a fixed point;
* `exists_circlePower_diffeomorph_unoriented`: a closed one-manifold is a power of the circle.
-/

open Set Function
open scoped Manifold ContDiff Real

noncomputable section

namespace Canon.TQFT

/-- Complex conjugation of the circle reverses its orientation. -/
theorem isOrientationReversing_circle_inv :
    IsOrientationReversing circleOrientation circleOrientation fun z : Circle ↦ z⁻¹ := fun z ↦ by
  obtain ⟨t, rfl⟩ := Circle.exp_surjective z
  have he : MDifferentiable 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp :=
    (contMDiff_circleExp (m := 1)).mdifferentiable one_ne_zero
  refine PreservesOrientationAt.of_comp_right (isOrientationPreserving_circleExp t) ?_
    ((contMDiff_id (n := 1)).inv.mdifferentiable one_ne_zero _) (he _)
  rw [show (fun z : Circle ↦ z⁻¹) ∘ Circle.exp = Circle.exp ∘ fun y : ℝ ↦ -y from
    funext fun y ↦ (Circle.exp_neg y).symm]
  exact PreservesOrientationAt.comp (o' := -ManifoldOrientation.real) (o'' := -circleOrientation)
    (show PreservesOrientationAt (-ManifoldOrientation.real) (-circleOrientation) Circle.exp (-t)
      from preservesOrientation_neg_iff.2 (isOrientationPreserving_circleExp (-t)))
    (preservesOrientationAt_line_of_deriv_neg (by simp)) (he _)
    differentiableAt_id.neg.mdifferentiableAt

/-- An orientation-reversing injective local diffeomorphism of the circle has a fixed point. -/
theorem exists_apply_eq_self_of_reversing {f : Circle → Circle}
    (hf : IsLocalDiffeomorph (𝓡 1) (𝓡 1) ∞ f) (hinj : Injective f)
    (hor : IsOrientationReversing circleOrientation circleOrientation f) : ∃ z, f z = z := by
  let r : Circle ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ Circle :=
    { toEquiv := Equiv.inv Circle
      contMDiff_toFun := contMDiff_id.inv
      contMDiff_invFun := contMDiff_id.inv }
  have hg : IsLocalDiffeomorph (𝓡 1) (𝓡 1) ∞ (f ∘ r) := fun z ↦
    (r.isLocalDiffeomorph z).comp _ _ (hf _)
  have hgo : IsOrientationPreserving circleOrientation circleOrientation (f ∘ r) := by
    have h := (isOrientationPreserving_neg_neg_iff.2 hor).comp isOrientationReversing_circle_inv
      (hf.mdifferentiable (by simp)) (r.mdifferentiable (by simp))
    rwa [neg_neg] at h
  obtain ⟨F, hF, -, hFl, hFp⟩ := exists_lift_circle hg (hinj.comp r.injective) hgo
  have hfl : ∀ t, f (Circle.exp t) = Circle.exp (F (-t)) := fun t ↦ by
    rw [hFl]
    show _ = f (Circle.exp (-t))⁻¹
    rw [Circle.exp_neg, inv_inv]
  set G : ℝ → ℝ := fun t ↦ F (-t) - t
  have hG2 : G (2 * π) = G 0 - 2 * (2 * π) := by
    have := hFp (-(2 * π))
    rw [neg_add_cancel] at this
    simp only [G, neg_zero]
    linarith
  have h2π : (0 : ℝ) < 2 * π := by positivity
  set m : ℤ := ⌊G 0 / (2 * π)⌋
  have hm₁ := Int.floor_le (G 0 / (2 * π))
  have hm₂ := Int.lt_floor_add_one (G 0 / (2 * π))
  rw [le_div_iff₀ h2π] at hm₁
  rw [div_lt_iff₀ h2π] at hm₂
  obtain ⟨t, -, ht⟩ := intermediate_value_Icc' h2π.le
    (((hF.continuous.comp continuous_neg).sub continuous_id).continuousOn (s := Icc 0 (2 * π)))
    (show (m : ℝ) * (2 * π) ∈ Icc (G (2 * π)) (G 0) from ⟨by rw [hG2]; linarith, hm₁⟩)
  exact ⟨Circle.exp t, (hfl t).trans (Circle.exp_eq_exp.2 ⟨m, by linarith [show G t = _ from ht]⟩)⟩

/-- A closed one-manifold is a power of the circle. -/
theorem exists_circlePower_diffeomorph_unoriented (X : ClosedManifold 1) :
    ∃ n, Nonempty ((circlePower n).manifold.carrier ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ X.carrier) := by
  obtain ⟨n, φ, hφ⟩ := exists_circlePower_diffeomorph X.orientationDouble
  let τ : (circlePower n).manifold.carrier ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ (circlePower n).manifold.carrier :=
    (φ.trans (OrientationCover.flipDiffeomorph (𝓡 1) X.carrier ∞)).trans φ.symm
  have hτ : ∀ x, φ (τ x) = OrientationCover.flip (φ x) := fun x ↦ φ.apply_symm_apply _
  have hττ : ∀ x, τ (τ x) = x := fun x ↦ φ.injective
    ((hτ _).trans ((congrArg _ (hτ x)).trans (OrientationCover.flip_flip _)))
  have hrev : IsOrientationReversing (circlePower n).manifold.orientation
      (circlePower n).manifold.orientation τ := by
    have h := (isOrientationPreserving_neg_neg_iff.2 hφ.symm_diffeomorph).comp
      ((OrientationCover.isOrientationReversing_flip (I := 𝓡 1) (M := X.carrier)).comp hφ
        ((OrientationCover.contMDiff_flip (n := ∞)).mdifferentiable (by simp))
        (φ.mdifferentiable (by simp)))
      (φ.symm.mdifferentiable (by simp))
      (((OrientationCover.contMDiff_flip (n := ∞)).mdifferentiable (by simp)).comp
        (φ.mdifferentiable (by simp)))
    exact h
  let σ : Fin n → Fin n := fun i ↦ circleIndex n (τ (circlePowerIncl n i 1))
  have hmem : ∀ i z, circleIndex n (τ (circlePowerIncl n i z)) = σ i := fun i z ↦
    ((isLocallyConstant_circleIndex n).comp_continuous (τ.continuous.comp
      (isLocalDiffeomorph_circlePowerIncl n i).contMDiff.continuous)).apply_eq_of_isPreconnected
      isPreconnected_univ trivial trivial
  have hincl : ∀ x, circlePowerIncl n (circleIndex n x) (circleAngle n x) = x := fun x ↦
    (bijective_circleIndex_angle n).1 (Prod.ext (circleIndex_incl _ _) (circleAngle_incl _ _))
  have hσσ : ∀ i, σ (σ i) = i := fun i ↦ by
    rw [← hmem (σ i) (circleAngle n (τ (circlePowerIncl n i 1))), hincl, hττ, circleIndex_incl]
  have hσ : ∀ i, σ i ≠ i := fun i hi ↦ by
    have hl : IsLocalDiffeomorph (𝓡 1) (𝓡 1) ∞ (τ ∘ circlePowerIncl n i) := fun z ↦
      (isLocalDiffeomorph_circlePowerIncl n i z).comp _ _ (τ.isLocalDiffeomorph _)
    have hf : ∀ z, circlePowerIncl n i (circleAngle n (τ (circlePowerIncl n i z))) =
        τ (circlePowerIncl n i z) := fun z ↦ by
      conv_rhs => rw [← hincl (τ (circlePowerIncl n i z)), hmem, hi]
    obtain ⟨z, hz⟩ := exists_apply_eq_self_of_reversing
      (f := circleAngle n ∘ τ ∘ circlePowerIncl n i)
      (fun z ↦ (hl z).comp _ _ (isLocalDiffeomorph_circleAngle n _))
      (fun a b hab ↦ by
        have h := (hf a).symm.trans ((congrArg (circlePowerIncl n i) hab).trans (hf b))
        exact (Prod.ext_iff.1 (circlePowerIncl_injective n (a₁ := (i, a)) (a₂ := (i, b))
          (τ.injective h))).2)
      (by
        have ha : IsOrientationPreserving (circlePower n).manifold.orientation circleOrientation
            (circleAngle n) :=
          isOrientationPreserving_circlePowerMap (X := TQFT.circle)
            (fun _ ↦ (Diffeomorph.refl _ _ _).isLocalDiffeomorph)
            fun _ ↦ isOrientationPreserving_id _
        exact (isOrientationPreserving_neg_neg_iff.2 ha).comp
          (hrev.comp (isOrientationPreserving_circlePowerIncl n i)
            (τ.mdifferentiable (by simp))
            ((isLocalDiffeomorph_circlePowerIncl n i).mdifferentiable (by simp)))
          ((isLocalDiffeomorph_circleAngle n).mdifferentiable (by simp))
          (hl.mdifferentiable (by simp)))
    refine OrientationCover.flip_ne (φ (circlePowerIncl n i z)) ?_
    rw [← hτ, ← hf z, show circleAngle n (τ (circlePowerIncl n i z)) = z from hz]
  -- one circle of each pair
  set m := Nat.card {i : Fin n // i < σ i}
  let e : Fin m ≃ {i : Fin n // i < σ i} := (Finite.equivFin _).symm
  let j : Fin m → Circle → X.carrier := fun k z ↦ (φ (circlePowerIncl n (e k) z)).base
  have hj : ∀ k, IsLocalDiffeomorph (𝓡 1) (𝓡 1) ∞ (j k) := fun k z ↦
    ((isLocalDiffeomorph_circlePowerIncl n (e k) z).comp _ _ (φ.isLocalDiffeomorph _)).comp _ _
      (OrientationCover.isLocalDiffeomorph_base _)
  refine ⟨m, ⟨(isLocalDiffeomorph_circlePowerMap hj).diffeomorphOfBijective
    ⟨circlePowerMap_injective fun p q h ↦ ?_, fun x ↦ ?_⟩⟩⟩
  · obtain ⟨k, z⟩ := p
    obtain ⟨l, w⟩ := q
    rcases OrientationCover.eq_or_eq_flip h with h' | h'
    · obtain ⟨h₁, rfl⟩ := Prod.ext_iff.1 (circlePowerIncl_injective n
        (a₁ := ((e k : Fin n), z)) (a₂ := ((e l : Fin n), w)) (φ.injective h'))
      exact Prod.ext (e.injective (Subtype.ext h₁)) rfl
    · rw [← hτ] at h'
      have h₁ := congrArg (circleIndex n) (φ.injective h')
      rw [circleIndex_incl, hmem] at h₁
      have hk : ((e k : Fin n)) < σ (e k) := (e k).2
      have hl : ((e l : Fin n)) < σ (e l) := (e l).2
      rw [h₁, hσσ] at hk
      exact absurd hk hl.asymm
  · obtain ⟨q, rfl⟩ : ∃ q : X.orientationDouble.carrier, q.base = x :=
      ⟨⟨x, (Module.finBasis ℝ _).orientation⟩, rfl⟩
    obtain ⟨y, rfl⟩ := φ.surjective q
    obtain ⟨i, z, rfl⟩ := exists_circlePowerIncl y
    rcases lt_or_gt_of_ne (hσ i) with h | h
    · refine ⟨circlePowerIncl m (e.symm ⟨σ i, by rwa [hσσ]⟩)
        (circleAngle n (τ (circlePowerIncl n i z))), ?_⟩
      rw [circlePowerMap_incl]
      show (φ (circlePowerIncl n (e (e.symm _) : Fin n) _)).base = _
      rw [e.apply_symm_apply, show (⟨σ i, _⟩ : {i : Fin n // i < σ i}).1 =
        circleIndex n (τ (circlePowerIncl n i z)) from (hmem i z).symm, hincl, hτ]
      rfl
    · exact ⟨circlePowerIncl m (e.symm ⟨i, h⟩) z, (circlePowerMap_incl _ _ _).trans (by
        show (φ (circlePowerIncl n (e (e.symm _) : Fin n) _)).base = _
        rw [e.apply_symm_apply]
        rfl)⟩

end Canon.TQFT
