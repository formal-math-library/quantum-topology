/-
The fold of the half-space, which flattens the corners of a square in the boundary plane.
-/
import Canon.PL.Map.Witnesses.HalfSpace
import Canon.Lemmas.PL.HalfSpaceAffine

/-!
# The fold of the half-space and corner charts

Support for the tests of `PL.IsBoundarySubsurface` in the closed half-space
`EuclideanHalfSpace 3`, whose boundary is the plane `x₀ = 0`.

* `PL.foldPlane`: the homeomorphism `(x₀, x₁, x₂) ↦ (x₀, min x₁ x₂, x₁ - x₂)` of the half-space.
  It is piecewise linear (`PL.foldPlane_mem_plGroupoid`), with two affine pieces, and it carries
  the quadrant `0 ≤ x₁`, `0 ≤ x₂` of each plane `x₀ = c` onto the half-plane `0 ≤ x₁`.
* `PL.cornerChart s t`: the fold after the affine map `(x₀, x₁, x₂) ↦ (x₀, s x₁ + 1, t x₂ + 1)`.
  With `s` and `t` among `1` and `-1` these four homeomorphisms flatten the closed square
  `|x₁| ≤ 1`, `|x₂| ≤ 1` of the boundary plane near its four corners.
-/

namespace PL

open Set Filter Topology
open scoped Manifold

section Fold

/-- The `i`-th coordinate of Euclidean three-space as an affine function. -/
noncomputable def coord3 (i : Fin 3) : EuclideanSpace ℝ (Fin 3) →ᵃ[ℝ] ℝ :=
  ((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) :
    EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℝ).toAffineMap

/-- The value of a coordinate function. -/
theorem coord3_apply (i : Fin 3) (v : EuclideanSpace ℝ (Fin 3)) : coord3 i v = v i := rfl

/-- The fold of the closed half-space: `(x₀, x₁, x₂) ↦ (x₀, min x₁ x₂, x₁ - x₂)`, with inverse
`(y₀, y₁, y₂) ↦ (y₀, y₁ + max y₂ 0, y₁ + max (-y₂) 0)`.  It keeps the coordinate `x₀`, hence the
boundary plane, and carries the quadrant `0 ≤ x₁`, `0 ≤ x₂` onto the half-space `0 ≤ x₁`. -/
noncomputable def foldPlane : EuclideanHalfSpace 3 ≃ₜ EuclideanHalfSpace 3 where
  toFun x := ⟨vec3 (x.1 0) (min (x.1 1) (x.1 2)) (x.1 1 - x.1 2), x.2⟩
  invFun y := ⟨vec3 (y.1 0) (y.1 1 + max (y.1 2) 0) (y.1 1 + max (-y.1 2) 0), y.2⟩
  left_inv x := by
    apply Subtype.ext
    ext i
    fin_cases i
    · rfl
    · change min (x.1 1) (x.1 2) + max (x.1 1 - x.1 2) 0 = x.1 1
      rcases le_total (x.1 1) (x.1 2) with h | h
      · rw [min_eq_left h, max_eq_right (by linarith)]
        ring
      · rw [min_eq_right h, max_eq_left (by linarith)]
        ring
    · change min (x.1 1) (x.1 2) + max (-(x.1 1 - x.1 2)) 0 = x.1 2
      rcases le_total (x.1 1) (x.1 2) with h | h
      · rw [min_eq_left h, max_eq_left (by linarith)]
        ring
      · rw [min_eq_right h, max_eq_right (by linarith)]
        ring
  right_inv y := by
    apply Subtype.ext
    ext i
    fin_cases i
    · rfl
    · change min (y.1 1 + max (y.1 2) 0) (y.1 1 + max (-y.1 2) 0) = y.1 1
      rcases le_total (y.1 2) 0 with h | h
      · rw [max_eq_right h, max_eq_left (by linarith), min_eq_left (by linarith)]
        ring
      · rw [max_eq_left h, max_eq_right (by linarith), min_eq_right (by linarith)]
        ring
    · change y.1 1 + max (y.1 2) 0 - (y.1 1 + max (-y.1 2) 0) = y.1 2
      rcases le_total (y.1 2) 0 with h | h
      · rw [max_eq_right h, max_eq_left (by linarith)]
        ring
      · rw [max_eq_left h, max_eq_right (by linarith)]
        ring
  continuous_toFun := by
    have hc : ∀ i : Fin 3, Continuous fun x : EuclideanHalfSpace 3 => x.1 i := fun i =>
      (EuclideanSpace.proj i).continuous.comp continuous_subtype_val
    exact (continuous_vec3 (hc 0) ((hc 1).min (hc 2)) ((hc 1).sub (hc 2))).subtype_mk _
  continuous_invFun := by
    have hc : ∀ i : Fin 3, Continuous fun x : EuclideanHalfSpace 3 => x.1 i := fun i =>
      (EuclideanSpace.proj i).continuous.comp continuous_subtype_val
    exact (continuous_vec3 (hc 0) ((hc 1).add ((hc 2).max continuous_const))
      ((hc 1).add ((hc 2).neg.max continuous_const))).subtype_mk _

/-- The coordinates of a folded point. -/
theorem foldPlane_val (x : EuclideanHalfSpace 3) :
    (foldPlane x).1 = vec3 (x.1 0) (min (x.1 1) (x.1 2)) (x.1 1 - x.1 2) := rfl

/-- The coordinates of an unfolded point. -/
theorem foldPlane_symm_val (y : EuclideanHalfSpace 3) :
    (foldPlane.symm y).1 = vec3 (y.1 0) (y.1 1 + max (y.1 2) 0) (y.1 1 + max (-y.1 2) 0) := rfl

/-- The fold of the half-space is piecewise linear: it agrees at each point with one of two affine
maps, and so does its inverse. -/
theorem foldPlane_mem_plGroupoid : foldPlane.toOpenPartialHomeomorph ∈ plGroupoid (𝓡∂ 3) := by
  classical
  refine ⟨fun x _ => ⟨univ, univ_mem,
      {affine3 (coord3 0) (coord3 1) (coord3 1 - coord3 2),
        affine3 (coord3 0) (coord3 2) (coord3 1 - coord3 2)}, fun y _ => ?_⟩,
    fun x _ => ⟨univ, univ_mem,
      {affine3 (coord3 0) (coord3 1) (coord3 1 - coord3 2),
        affine3 (coord3 0) (coord3 1 + coord3 2) (coord3 1)}, fun y _ => ?_⟩⟩
  · rcases le_total (y.1 1) (y.1 2) with h | h
    · refine ⟨_, Finset.mem_insert_self _ _, ?_⟩
      change (foldPlane y).1 = _
      rw [foldPlane_val, affine3_apply, min_eq_left h]
      rfl
    · refine ⟨_, Finset.mem_insert_of_mem (Finset.mem_singleton_self _), ?_⟩
      change (foldPlane y).1 = _
      rw [foldPlane_val, affine3_apply, min_eq_right h]
      rfl
  · rcases le_total (y.1 2) 0 with h | h
    · refine ⟨_, Finset.mem_insert_self _ _, ?_⟩
      change (foldPlane.symm y).1 = _
      rw [foldPlane_symm_val, affine3_apply, max_eq_right h, max_eq_left (by linarith)]
      change vec3 (y.1 0) (y.1 1 + 0) (y.1 1 + -y.1 2) = vec3 (y.1 0) (y.1 1) (y.1 1 - y.1 2)
      rw [add_zero, sub_eq_add_neg]
    · refine ⟨_, Finset.mem_insert_of_mem (Finset.mem_singleton_self _), ?_⟩
      change (foldPlane.symm y).1 = _
      rw [foldPlane_symm_val, affine3_apply, max_eq_left h, max_eq_right (by linarith)]
      change vec3 (y.1 0) (y.1 1 + y.1 2) (y.1 1 + 0) = vec3 (y.1 0) (y.1 1 + y.1 2) (y.1 1)
      rw [add_zero]

end Fold

section Corner

/-- The chart of the half-space at a corner: the affine map
`(x₀, x₁, x₂) ↦ (x₀, s x₁ + 1, t x₂ + 1)` followed by the fold. -/
noncomputable def cornerChart (s t : ℝ) (hs : s ≠ 0) (ht : t ≠ 0) :
    EuclideanHalfSpace 3 ≃ₜ EuclideanHalfSpace 3 :=
  (halfSpaceDiag ![1, s, t] (vec3 0 1 1) (Matrix.cons_val_zero 1 ![s, t]) (vec3_zero 0 1 1)
    (fun i => by fin_cases i <;> simp [hs, ht])).trans foldPlane

/-- A corner chart keeps the coordinate `x₀`, hence the boundary plane. -/
theorem cornerChart_apply_zero (s t : ℝ) (hs : s ≠ 0) (ht : t ≠ 0) (x : EuclideanHalfSpace 3) :
    (cornerChart s t hs ht x).1 0 = x.1 0 := by
  rw [cornerChart, Homeomorph.trans_apply, foldPlane_val, vec3_zero, halfSpaceDiag_apply]
  simp [vec3_zero]

/-- The coordinate `x₁` of the image of a point under a corner chart. -/
theorem cornerChart_apply_one (s t : ℝ) (hs : s ≠ 0) (ht : t ≠ 0) (x : EuclideanHalfSpace 3) :
    (cornerChart s t hs ht x).1 1 = min (s * x.1 1 + 1) (t * x.1 2 + 1) := by
  rw [cornerChart, Homeomorph.trans_apply, foldPlane_val, vec3_one, halfSpaceDiag_apply,
    halfSpaceDiag_apply]
  simp [vec3_one, vec3_two]

/-- The corner charts are piecewise linear. -/
theorem cornerChart_mem_plGroupoid (s t : ℝ) (hs : s ≠ 0) (ht : t ≠ 0) :
    (cornerChart s t hs ht).toOpenPartialHomeomorph ∈ plGroupoid (𝓡∂ 3) := by
  rw [cornerChart, Homeomorph.trans_toOpenPartialHomeomorph]
  exact (plGroupoid (𝓡∂ 3)).trans (halfSpaceDiag_mem_plGroupoid _ _ _ _ _) foldPlane_mem_plGroupoid

end Corner

end PL
