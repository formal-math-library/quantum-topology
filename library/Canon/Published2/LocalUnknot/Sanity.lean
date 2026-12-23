/-
Tests for the unknot in a ball of a three-manifold.
-/
import Canon.Khovanov.LinkCohomology.Sanity
import Canon.Lemmas.Khovanov.Mutation.BallTurn
import Canon.Lemmas.Knot.SkeinTriple.Mirror
import Canon.Lemmas.Manifold.DiscTheoremBalls
import Canon.Published2.LocalUnknot

/-!
# Tests for the unknot in a ball of a three-manifold

* It bounds an embedded disc; diffeomorphisms carry it to the unknot in the image of the ball.
* In `ℝ³` it is isotopic to the round circle, whatever the ball; so the trefoil is no unknot in a
  ball.
-/

namespace Published2.LocalUnknot.Sanity

open Function Metric

open scoped Manifold ContDiff

/-- The round circle has radius one. -/
theorem norm_unknotCurve (t : ℝ) : ‖Knot.unknotCurve t‖ = 1 := by
  simp [Knot.unknotCurve, EuclideanSpace.norm_eq, Fin.sum_univ_three]

section General

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] {φ : EuclideanSpace ℝ (Fin 3) → M}

/-- It bounds a disc, embedded in the ball. -/
theorem exists_disc (hφ : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ φ) (hi : Injective φ) :
    ∃ F : ℂ → M, Continuous F ∧ Injective F ∧
      ∀ t : ℝ, F (Complex.exp (t * Complex.I)) = unknotInBall φ hφ hi 0 t := by
  refine ⟨fun z => φ !₂[z.re, z.im, 0], hφ.contMDiff.continuous.comp ?_, fun z w h => ?_,
    fun t => ?_⟩
  · fun_prop
  · have h' := hi h
    exact Complex.ext (by simpa using congrArg (fun x => x 0) h')
      (by simpa using congrArg (fun x => x 1) h')
  · show φ _ = φ _
    rw [Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
    rfl

/-- A diffeomorphism carries it to the unknot in the image of the ball. -/
theorem map_unknotInBall {M' : Type*} [TopologicalSpace M']
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M'] [IsManifold (𝓡 3) ∞ M'] [T2Space M']
    (hφ : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ φ) (hi : Injective φ) (ψ : M ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ M') (t : ℝ) :
    ψ (unknotInBall φ hφ hi 0 t) = unknotInBall (ψ ∘ φ)
      (fun x => (hφ x).comp (hg := ψ.isLocalDiffeomorph _)) (ψ.injective.comp hi) 0 t := rfl

/-- In a connected oriented manifold the unknots in two balls with the orientation of the manifold
differ by a diffeomorphism that preserves the orientation. -/
theorem exists_diffeomorph [PreconnectedSpace M] (o : Manifold.Orientation (𝓡 3) M)
    {φ' : EuclideanSpace ℝ (Fin 3) → M} (hφ : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ φ)
    (hi : Injective φ) (ho : (Manifold.Orientation.euclidean 3).Preserves o φ)
    (hφ' : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ φ') (hi' : Injective φ')
    (ho' : (Manifold.Orientation.euclidean 3).Preserves o φ') :
    ∃ g : M ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ M, o.Preserves o g ∧
      ∀ t, g (unknotInBall φ hφ hi 0 t) = unknotInBall φ' hφ' hi' 0 t := by
  obtain ⟨g, hg, -, h⟩ := Manifold.exists_diffeomorph_eqOn_ball_of_isPreconnected o isOpen_univ
    isPreconnected_univ (fun _ _ => BoundarylessManifold.isInteriorPoint) hφ hi ho
    (fun _ => trivial) hφ' hi' ho' fun _ => trivial
  exact ⟨g, hg o, fun t => h _ (mem_closedBall_zero_iff.2 (norm_unknotCurve t).le)⟩

end General

/-- The ball of `ℝ³` around the origin contains the round circle. -/
theorem unknotInBall_id :
    unknotInBall id (Diffeomorph.refl (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞).isLocalDiffeomorph
      injective_id = Knot.unknot := rfl

section Space

variable {φ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}

/-- The derivatives of the parametrisation are bijective. -/
theorem bijective_fderiv (hφ : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ φ) (x : EuclideanSpace ℝ (Fin 3)) :
    Bijective (fderiv ℝ φ x) := by
  rw [← mfderiv_eq_fderiv, ← hφ.mfderivToContinuousLinearEquiv_coe (by simp) x]
  exact (hφ.mfderivToContinuousLinearEquiv (by simp) x).bijective

/-- If the parametrisation preserves the orientation, the unknot in the ball is isotopic to the
round circle. -/
theorem isUnknot_of_det_pos (hφ : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ φ) (hi : Injective φ)
    (hdet : 0 < (fderiv ℝ φ 0).det) : (unknotInBall φ hφ hi).IsUnknot := by
  obtain ⟨Θ, hΘ, he⟩ := Manifold.exists_supportedFamily_eqOn_ball isOpen_univ (Set.subset_univ _)
    hφ.contMDiff.contDiff.contDiffOn hi.injOn (fun x _ => bijective_fderiv hφ x) hdet
  obtain ⟨K, hK, hK'⟩ := Knot.Link.exists_isotopicB_supportedFamily hΘ Knot.unknot
  have : K = unknotInBall φ hφ hi := Knot.Link.ext fun i t => by
    rw [hK']
    exact he.self_of_nhdsSet _ (mem_closedBall_zero_iff.2 (norm_unknotCurve t).le)
  exact this ▸ hK.symm

/-- In `ℝ³` the unknot in a ball is isotopic to the round circle, for every ball. -/
theorem isUnknot_unknotInBall (hφ : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ φ) (hi : Injective φ) :
    (unknotInBall φ hφ hi).IsUnknot := by
  have h0 : (fderiv ℝ φ 0).det ≠ 0 :=
    (LinearEquiv.ofBijective (fderiv ℝ φ 0).toLinearMap (bijective_fderiv hφ 0)).isUnit_det'.ne_zero
  obtain h | h := h0.lt_or_gt
  · have hm : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ (φ ∘ Knot.mirrorMap) := fun x =>
      (Knot.mirrorMap.toDiffeomorph.isLocalDiffeomorph x).comp (hg := hφ _)
    have he : unknotInBall φ hφ hi = unknotInBall (φ ∘ Knot.mirrorMap) hm
        (hi.comp Knot.mirrorMap.injective) := Knot.Link.ext fun i t => by
      show φ _ = φ _
      simp [Knot.mirrorMap_apply, Knot.unknot, Knot.unknotCurve]
    rw [he]
    refine isUnknot_of_det_pos _ _ ?_
    have hd : DifferentiableAt ℝ φ (Knot.mirrorMap 0) :=
      (hφ.contMDiff.contDiff.differentiable (by simp)) _
    rw [fderiv_comp 0 hd Knot.mirrorMap.differentiableAt, ContinuousLinearEquiv.fderiv, map_zero]
    have h1 : LinearMap.det ((fderiv ℝ φ 0).toLinearMap ∘ₗ (Knot.mirrorMap.toLinearEquiv :
        EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3))) = -(fderiv ℝ φ 0).det := by
      rw [LinearMap.det_comp, Knot.det_mirrorMap, mul_neg_one]
    exact (neg_pos.2 h).trans_eq h1.symm
  · exact isUnknot_of_det_pos hφ hi h

/-- **Non-example.** The trefoil is not the unknot in a ball. -/
theorem unknotInBall_ne_rightTrefoil (hφ : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ φ) (hi : Injective φ) :
    unknotInBall φ hφ hi ≠ Knot.rightTrefoil := fun h =>
  Knot.Link.KhovanovCohomologySanity.not_isotopic_rightTrefoil_unknot
    (h ▸ isUnknot_unknotInBall hφ hi)

end Space

end Published2.LocalUnknot.Sanity
