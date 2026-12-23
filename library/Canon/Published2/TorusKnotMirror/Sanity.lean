/-
Tests for the homeomorphism between the complements of a torus knot and its mirror image.
-/
import Canon.Knot.SphereMirror
import Canon.Lemmas.Knot.SpherePlaneRotation
import Canon.Lemmas.Knot.TorusKnotReflect
import Canon.Lemmas.Knot.TorusKnotSwap
import Canon.Published2.TorusKnotMirror

/-!
# Tests for `Published2.TorusKnotMirror`

* The reflection in complex coordinates; the points with real second coordinate are the fixed ones.
* It takes the knot `T(p, -q)` to `T(p, q)`, so it is the restriction to the complements of a map of
  pairs.  It is not the identity map: a point of `T(2, -3)` is not on `T(2, 3)`.
* The image of a link under the reflection is isotopic to its mirror image in the sense of
  `Knot.Link.sphereMirror`, and the property of the source: the mirror image of `T(p, q)` is
  isotopic to `T(p, -q)`.
* The reflection is orientation-reversing: it is the restriction of a linear map of `ℝ⁴` with
  determinant `-1`.
* The homeomorphism of the complements is given by the reflection, and so is its inverse.
-/

namespace Published2.TorusKnotMirror.Sanity

open Knot Metric Real Published2.TorusKnotMirror
open scoped Manifold

/-- The reflection in complex coordinates: the first coordinate is kept, the second conjugated. -/
theorem reflection_apply (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    (⟨(reflection x).1 0, (reflection x).1 1⟩ : ℂ) = ⟨x.1 0, x.1 1⟩ ∧
      (⟨(reflection x).1 2, (reflection x).1 3⟩ : ℂ) = starRingEnd ℂ ⟨x.1 2, x.1 3⟩ :=
  ⟨rfl, rfl⟩

/-- The reflection is an involution. -/
theorem reflection_reflection (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    reflection (reflection x) = x :=
  reflection.left_inv x

/-- The fixed points are the points whose second complex coordinate is real: a 2-sphere. -/
theorem reflection_eq_self_iff (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    reflection x = x ↔ x.1 3 = 0 := by
  constructor
  · intro h
    have h3 : -x.1 3 = x.1 3 := congrArg (fun y => y.1 3) h
    linarith
  · intro h
    refine Subtype.ext ?_
    ext i
    fin_cases i
    · rfl
    · rfl
    · rfl
    · show -x.1 3 = x.1 3
      rw [h, neg_zero]

/-- The reflection is the restriction of a linear isometry of `ℝ⁴` with determinant `-1`, so it
reverses the orientation of the sphere. -/
theorem reflection_reverses :
    ∃ A : EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4),
      LinearMap.det (A.toLinearEquiv : EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4)) =
        -1 ∧ ∀ x, (reflection x).1 = A x.1 := by
  let A : EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4) :=
    LinearIsometryEquiv.piLpCongrRight 2 fun i : Fin 4 =>
      if i = 3 then LinearIsometryEquiv.neg ℝ else LinearIsometryEquiv.refl ℝ ℝ
  refine ⟨A, ?_, fun x => ?_⟩
  · have hA : LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
        (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis (A.toLinearEquiv :
          EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4)) =
        Matrix.diagonal ![1, 1, 1, -1] := by
      ext i j
      rw [LinearMap.toMatrix_apply]
      fin_cases i <;> fin_cases j <;> simp [A]
    rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis, hA,
      Matrix.det_diagonal]
    simp [Fin.prod_univ_four]
  · ext i
    fin_cases i <;> simp [A, reflection] <;> rfl

/-- The reflection takes the torus knot `T(p, -q)` to `T(p, q)`, run through backwards. -/
theorem reflection_torusKnot (p q : ℤ) (h : Int.gcd p q = 1) (h' : Int.gcd p (-q) = 1) (t : ℝ) :
    reflection (torusKnot p (-q) h' 0 t) = torusKnot p q h 0 (-t) := by
  apply Subtype.ext
  rw [coe_torusKnot]
  ext i
  have h1 := congrArg (fun y => y i) (coe_torusKnot p (-q) h' t)
  fin_cases i
  · show (torusKnot p (-q) h' 0 t).1 0 = _
    refine h1.trans ?_
    simp [torusPoint]
  · show (torusKnot p (-q) h' 0 t).1 1 = _
    refine h1.trans ?_
    simp [torusPoint]
  · show (torusKnot p (-q) h' 0 t).1 2 = _
    refine h1.trans ?_
    simp [torusPoint]
  · show -(torusKnot p (-q) h' 0 t).1 3 = _
    refine (congrArg Neg.neg h1).trans ?_
    simp [torusPoint]

attribute [local instance] Manifold.fact_finrank_euclideanSpace_succ in
/-- Agreement with the mirror image of links: the image of a link under the reflection is isotopic
to its mirror image `Knot.Link.sphereMirror`, which is made with another hyperplane. -/
theorem sphereMirror_isotopic_of_reflection {n : ℕ}
    {L L' : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
    (h : ∀ i t, L' i t = reflection (L i t)) : L.sphereMirror.IsotopicB L' := by
  have h23 : (2 : Fin 4) ≠ 3 := by decide
  have e : L.sphereMirror.rotate (InnerProductGeometry.coordRotation 2 3 h23 π) = L' := by
    refine Link.ext fun i t => Subtype.ext ?_
    have hm : (L.sphereMirror i t : EuclideanSpace ℝ (Fin 4)) = sphereMirrorMap (L i t) := rfl
    have hr : (reflection (L i t)).1 =
        !₂[(L i t).1 0, (L i t).1 1, (L i t).1 2, -(L i t).1 3] := rfl
    rw [h, hr, Link.coe_rotate_apply, hm, sphereMirrorMap_apply]
    ext k
    rw [InnerProductGeometry.coordRotation_apply]
    fin_cases k <;> simp
  rw [← e]
  exact Link.isotopic_rotate_coordRotation _ h23 π

attribute [local instance] Manifold.fact_finrank_euclideanSpace_succ in
/-- The property of the source: the mirror image of the torus knot `T(p, q)` is isotopic to the
torus knot `T(p, -q)`. -/
theorem sphereMirror_torusKnot_isotopic (p q : ℤ) (h : Int.gcd p q = 1)
    (h' : Int.gcd p (-q) = 1) :
    (torusKnot p q h).sphereMirror.IsotopicB (torusKnot p (-q) h') := by
  have h12 : (1 : Fin 4) ≠ 2 := by decide
  have e : (torusKnot p q h).sphereMirror.rotate (InnerProductGeometry.coordRotation 1 2 h12 π) =
      torusKnot p (-q) h' := by
    refine Link.ext fun i t => Subtype.ext ?_
    obtain rfl : i = 0 := Subsingleton.elim _ _
    have hm : ((torusKnot p q h).sphereMirror 0 t : EuclideanSpace ℝ (Fin 4)) =
        sphereMirrorMap (torusKnot p q h 0 t) := rfl
    rw [Link.coe_rotate_apply, hm, sphereMirrorMap_apply, coe_torusKnot, coe_torusKnot]
    ext k
    rw [InnerProductGeometry.coordRotation_apply]
    fin_cases k <;> simp [torusPoint]
  rw [← e]
  exact Link.isotopic_rotate_coordRotation _ h12 π

/-- The point `(1, 0)` of the core circle `w = 0` is in the complement of every torus knot. -/
theorem mem_complement_torusKnot (p q : ℤ) (h : Int.gcd p q = 1)
    (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (hx : x.1 = !₂[1, 0, 0, 0]) :
    x ∈ (torusKnot p q h).complement := by
  rw [Link.mem_complement]
  intro i t ht
  obtain rfl : i = 0 := Subsingleton.elim _ _
  have h1 : (torusKnot p q h 0 t).1 = !₂[1, 0, 0, 0] := by rw [ht, hx]
  rw [coe_torusKnot] at h1
  have h2 := congrArg (fun y => y 2) h1
  have h3 := congrArg (fun y => y 3) h1
  have h4 := sin_sq_add_cos_sq (p * t)
  have h5 : (1 / √2 : ℝ) ≠ 0 := by positivity
  have h6 : 1 / √2 * cos (p * t) = 0 := by simpa [torusPoint] using h2
  have h7 : 1 / √2 * sin (p * t) = 0 := by simpa [torusPoint] using h3
  rw [(mul_eq_zero.1 h6).resolve_left h5, (mul_eq_zero.1 h7).resolve_left h5] at h4
  norm_num at h4

/-- The homeomorphism of the complements is the restriction of the reflection. -/
theorem complementHomeomorph_apply (p q : ℤ) (h : Int.gcd p q = 1)
    (x : (torusKnot p (-q) (Int.gcd_neg.trans h)).complement) :
    (complementHomeomorph p q h x).1 = reflection x.1 :=
  rfl

/-- Its inverse is the restriction of the reflection too. -/
theorem complementHomeomorph_symm_apply (p q : ℤ) (h : Int.gcd p q = 1)
    (x : (torusKnot p q h).complement) :
    ((complementHomeomorph p q h).symm x).1 = reflection x.1 :=
  rfl

/-- The complements are different subsets of the sphere, so the homeomorphism is not the identity
map: the point `(e^{πi/4}, e^{πi/6}) / √2` is on the trefoil `T(2, 3)` and not on its mirror image
`T(2, -3)`. -/
theorem complement_ne :
    (torusKnot 2 (-3) (by decide)).complement ≠ (torusKnot 2 3 (by decide)).complement := by
  intro hE
  have h1 : torusKnot 2 3 (by decide) 0 (π / 12) ∉ (torusKnot 2 3 (by decide)).complement := by
    rw [Link.mem_complement]
    exact fun hx => hx 0 (π / 12) rfl
  rw [← hE, Link.mem_complement] at h1
  push Not at h1
  obtain ⟨i, t, ht⟩ := h1
  obtain rfl : i = 0 := Subsingleton.elim _ _
  have h2 := congrArg Subtype.val ht
  rw [coe_torusKnot, coe_torusKnot] at h2
  have h5 : (1 / √2 : ℝ) ≠ 0 := by positivity
  obtain ⟨h3, h4⟩ := torusPoint.eq_iff.1 h2
  obtain ⟨k, hk⟩ := h3.resolve_left h5
  obtain ⟨l, hl⟩ := h4.resolve_left h5
  push_cast at hk hl
  have h6 : π * (1 + 4 * k + 6 * l) = 0 := by linear_combination -2 * hk - 3 * hl
  have h7 : (1 + 4 * k + 6 * l : ℤ) = 0 := by
    exact_mod_cast (mul_eq_zero.1 h6).resolve_left pi_ne_zero
  omega

end Published2.TorusKnotMirror.Sanity
