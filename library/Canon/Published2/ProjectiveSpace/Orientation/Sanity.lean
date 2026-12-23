/-
Tests for the standard orientation of real projective space of odd dimension.
-/
import Canon.Lemmas.Manifold.SmoothDomain
import Canon.Manifold3.RealProjectiveSpace
import Canon.Published2.ProjectiveSpace.Orientation
import Mathlib.Analysis.Calculus.LineDeriv.Basic

/-!
# Tests for the orientation of real projective space

The covering by the sphere preserves orientation, which determines the orientation of projective
space, and in even dimension no orientation has this property.  In the affine coordinates
`[1 : y₁ : … : yₙ]` the standard basis is positive.
-/

namespace Published2.ProjectiveSpace.OrientationSanity

open scoped Manifold ContDiff
open FinRealProjectiveSpace Module

variable {n : ℕ}

/-- Property. The covering of projective space by the sphere preserves orientation. -/
theorem preserves_proj (hn : Odd n) :
    (Manifold.sphereOrientation n).Preserves (orientation n hn) (proj n) :=
  Manifold.Orientation.preserves_descend _ _ _ _ _ _ _

/-- Uniqueness. The standard orientation is the only one for which the covering by the sphere
preserves orientation. -/
theorem eq_orientation (hn : Odd n) {o : Manifold.Orientation (𝓡 n) (FinRealProjectiveSpace n)}
    (h : (Manifold.sphereOrientation n).Preserves o (proj n)) : o = orientation n hn :=
  h.eq_of_surjective (preserves_proj hn) (surjective_proj n)

/-- Non-example. In even dimension the covering by the sphere preserves no orientation: the map
`x ↦ -x` of the sphere, which the covering does not see, reverses orientation. -/
theorem not_exists_preserves_proj (hn : Even n) :
    ¬ ∃ o : Manifold.Orientation (𝓡 n) (FinRealProjectiveSpace n),
      (Manifold.sphereOrientation n).Preserves o (proj n) := by
  rintro ⟨o, ho⟩
  have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) = n + 1) := ⟨finrank_euclideanSpace_fin⟩
  refine Nat.not_odd_iff_even.2 hn ((Manifold.preserves_neg_sphereOrientation_iff n).1 fun x => ?_)
  have hneg : proj n ∘ (fun z => -z) = proj n :=
    funext fun z => proj_eq_proj_iff.2 (Or.inr rfl)
  exact Manifold.Orientation.PreservesAt.of_comp_left (ho (-x)) (by rw [hneg]; exact ho x)
    ((contMDiff_proj _).mdifferentiableAt (by simp))
    ((contMDiff_neg_sphere (m := 1) x).mdifferentiableAt one_ne_zero)

/-- Link. Projective space of dimension three is real projective three-space in the sense of
`Manifold3.IsRealProjectiveSpace`, by the covering that defines its orientation. -/
theorem isRealProjectiveSpace_three :
    Manifold3.IsRealProjectiveSpace (𝓡 3) (FinRealProjectiveSpace 3) ∧
      (Manifold.sphereOrientation 3).Preserves (orientation 3 (by decide)) (proj 3) :=
  ⟨⟨proj 3, isLocalDiffeomorph_proj, surjective_proj 3, fun _ _ => proj_eq_proj_iff⟩,
    preserves_proj _⟩

/-- The map `y ↦ (1, y₁, …, yₙ) / ‖(1, y₁, …, yₙ)‖` of `ℝⁿ` into the sphere preserves orientation at
the origin. -/
theorem preservesAt_sphereSection (n : ℕ) :
    (Manifold.Orientation.euclidean n).PreservesAt (Manifold.sphereOrientation n)
      (sphereSection 0 (ε := 1) (by simp)) 0 := by
  have h1 : |(1 : ℝ)| = 1 := by simp
  rw [Manifold.preservesAt_euclidean_sphereOrientation_iff n
    ((contMDiff_sphereSection 0 h1 _).mdifferentiableAt (by simp))]
  have h0 : affineLift 0 (0 : EuclideanSpace ℝ (Fin n)) = EuclideanSpace.single 0 1 := by
    ext a
    refine Fin.cases ?_ (fun i => ?_) a
    · simp
    · rw [← Fin.succAbove_zero_apply, affineLift_apply_succAbove]
      simp
  have hd : Differentiable ℝ (affineLift (n := n) 0) :=
    (contDiff_affineLift 0).differentiable (by simp)
  have hL (j : Fin n) : fderiv ℝ (affineLift 0) 0 (EuclideanSpace.single j 1) =
      EuclideanSpace.single j.succ (1 : ℝ) := by
    rw [← DifferentiableAt.lineDeriv_eq_fderiv (hd 0), lineDeriv]
    have h2 : (fun t : ℝ => affineLift 0 (0 + t • (EuclideanSpace.single j 1 :
        EuclideanSpace ℝ (Fin n)))) = fun t =>
          EuclideanSpace.single 0 1 + t • EuclideanSpace.single j.succ (1 : ℝ) := by
      funext t
      ext a
      refine Fin.cases ?_ (fun i => ?_) a
      · simp
      · rw [← Fin.succAbove_zero_apply, affineLift_apply_succAbove]
        simp
    rw [h2]
    exact (((hasDerivAt_id (0 : ℝ)).smul_const _).const_add _).deriv.trans (one_smul ℝ _)
  -- the length of `(1, y)` is least at the origin, so it does not contribute to the derivative
  let c : EuclideanSpace ℝ (Fin n) → ℝ := fun y => 1 / ‖affineLift 0 y‖
  have hc0 : c 0 = 1 := by simp [c, h0]
  have hc : fderiv ℝ c 0 = 0 := by
    refine IsLocalMax.fderiv_eq_zero (Filter.Eventually.of_forall fun y => ?_)
    rw [hc0]
    have h2 : 1 ≤ ‖affineLift 0 y‖ := by
      have := PiLp.norm_apply_le (affineLift 0 y) 0
      simpa using this
    exact (div_le_one (by linarith)).2 h2
  have hcd : DifferentiableAt ℝ c 0 :=
    (contDiff_const.div ((contDiff_affineLift 0).norm ℝ (affineLift_ne_zero 0))
      fun y => norm_ne_zero_iff.2 (affineLift_ne_zero 0 y)).differentiable (by simp) 0
  have hs (j : Fin n) : fderiv ℝ (fun y => (sphereSection 0 h1 y).1) 0
      (EuclideanSpace.single j 1) = EuclideanSpace.single j.succ (1 : ℝ) := by
    have h2 : (fun y => (sphereSection 0 h1 y).1) = fun y => c y • affineLift 0 y := rfl
    rw [h2, fderiv_fun_smul hcd (hd 0), hc, hc0]
    simp [hL]
  have h2 : (Fin.cons (sphereSection 0 h1 0).1 fun j : Fin n =>
      fderiv ℝ (fun y => (sphereSection 0 h1 y).1) 0 (EuclideanSpace.single j (1 : ℝ))) =
        (EuclideanSpace.basisFun (Fin (n + 1)) ℝ).toBasis := by
    funext a
    refine Fin.cases ?_ (fun i => ?_) a
    · have h3 : (sphereSection 0 h1 (0 : EuclideanSpace ℝ (Fin n))).1 = c 0 • affineLift 0 0 := rfl
      rw [Fin.cons_zero, h3, hc0, h0]
      simp
    · rw [Fin.cons_succ, hs]
      simp
  rw [h2, Basis.det_self]
  exact one_pos

/-- Value. The affine coordinates `y ↦ [1 : y₁ : … : yₙ]` preserve orientation at the origin: the
directions of the coordinates `y₁, …, yₙ` are a positive basis at the point `[1 : 0 : … : 0]`. -/
theorem preservesAt_affineInv (hn : Odd n) :
    (Manifold.Orientation.euclidean n).PreservesAt (orientation n hn) (affineInv 0) 0 := by
  have h1 : |(1 : ℝ)| = 1 := by simp
  have h2 : affineInv 0 = proj n ∘ sphereSection 0 h1 :=
    funext fun y => ((Projectivization.mk_eq_mk_iff' ℝ _ _ _ _).2 ⟨_, rfl⟩ :
      proj n (sphereSection 0 h1 y) = affineInv 0 y).symm
  rw [h2]
  exact Manifold.Orientation.PreservesAt.comp (preserves_proj hn _) (preservesAt_sphereSection n)
    ((contMDiff_proj _).mdifferentiableAt (by simp))
    ((contMDiff_sphereSection 0 h1 _).mdifferentiableAt (by simp))

end Published2.ProjectiveSpace.OrientationSanity
