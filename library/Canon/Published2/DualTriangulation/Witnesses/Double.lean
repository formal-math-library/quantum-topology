/-
The dual spine of the triangulation of the 3-sphere by two tetrahedra.
-/
import Canon.Lemmas.Links2.DualSpine.Centre
import Canon.Models.DoubledTetrahedron
import Canon.Models.SuspendedTetrahedronGraph

/-!
# The dual spine of the doubled tetrahedron

Two tetrahedra glued along their whole boundary form a 3-sphere.  The dual spine of this
triangulation is homeomorphic to the suspension of the edge graph of a tetrahedron.
-/

noncomputable section

namespace Published2.DualSpine

open Finset SpineModel Topology Canon.Models.DoubledTetrahedron

/-- The largest coordinate of `x` is attained at two different places. -/
def AttainedTwice (x : Fin 4 → ℝ) : Prop :=
  ∃ i j, i ≠ j ∧ x i = x j ∧ ∀ k, x k ≤ x i

/-- The condition is kept by increasing affine functions. -/
theorem attainedTwice_affine (x : Fin 4 → ℝ) (a : ℝ) {c : ℝ} (hc : 0 < c) :
    AttainedTwice (fun i => a + c * x i) ↔ AttainedTwice x := by
  simp only [AttainedTwice, add_le_add_iff_left, mul_le_mul_iff_right₀ hc, add_right_inj,
    mul_right_inj' hc.ne']

/-- The cone over the edges of the regular tetrahedron in barycentric coordinates. -/
theorem mem_cone_iff_centreMap (y : Fin 3 → ℝ) :
    y ∈ TetrahedralCone.space ↔ AttainedTwice (centreMap y) := by
  set c := (3 * (‖y‖ + 1))⁻¹ with hc
  have hc0 : 0 < c := by positivity
  have h1 : centreMap (c • y) = fun i => (1 - c) / 4 + c * centreMap y i := by
    ext i
    simp only [centreMap, Pi.smul_apply, smul_eq_mul, mul_assoc, ← mul_sum]
    ring
  have hn : c * ‖y‖ ≤ 1 / 3 := by
    rw [hc]
    rw [inv_mul_le_iff₀ (by positivity)]
    linarith
  have h2 : ‖c • y‖ ≤ 1 / 3 := by rwa [norm_smul, Real.norm_of_nonneg hc0.le]
  have h3 (i : Fin 4) : centreMap (c • y) i ≤ 7 / 24 := by
    have h (a : Fin 3) := abs_le.1 ((norm_le_pi_norm (c • y) a).trans h2)
    have h0 := h 0
    have h1 := h 1
    have h2 := h 2
    fin_cases i <;> simp [centreMap, tetrahedronCorner, Fin.sum_univ_three] at h0 h1 h2 ⊢ <;>
      linarith
  have h4 := mem_vertexCone_iff_centreMap (c • y)
  rw [← attainedTwice_affine (centreMap y) ((1 - c) / 4) hc0, ← h1, AttainedTwice]
  refine Iff.trans ?_ (h4.trans (and_iff_left h3))
  rw [TetrahedralCone.vertexCone_eq, Set.mem_inter_iff, mem_closedBall_zero_iff,
    and_iff_left (h2.trans (by norm_num))]
  refine ⟨TetrahedralCone.smul_mem hc0.le, fun h => ?_⟩
  simpa [smul_smul, inv_mul_cancel₀ hc0.ne'] using
    TetrahedralCone.smul_mem (inv_nonneg.2 hc0.le) h

/-- The linear isomorphism that carries the coordinates in which the doubled tetrahedron becomes
the unit sphere to those of the suspension. -/
def sphereCoordinates : EuclideanSpace ℝ (Fin 4) ≃ₗ[ℝ] (Fin 3 → ℝ) × ℝ where
  toFun v := (centreMapInv ![v 0, v 1, v 2, -(v 0 + v 1 + v 2)], v 3)
  invFun q := WithLp.toLp 2
    ![centreMap q.1 0 - 1 / 4, centreMap q.1 1 - 1 / 4, centreMap q.1 2 - 1 / 4, q.2]
  map_add' v w := by
    refine Prod.ext (funext fun a => ?_) (by simp)
    simp [centreMapInv, Fin.sum_univ_four]
    ring
  map_smul' c v := by
    refine Prod.ext (funext fun a => ?_) (by simp)
    simp [centreMapInv, Fin.sum_univ_four]
    ring
  left_inv v := by
    ext i
    fin_cases i <;> simp [centreMap, centreMapInv, tetrahedronCorner, Fin.sum_univ_four,
      Fin.sum_univ_three] <;> ring
  right_inv q := by
    refine Prod.ext (funext fun a => ?_) (by simp)
    fin_cases a <;> simp [centreMap, centreMapInv, tetrahedronCorner, Fin.sum_univ_four,
      Fin.sum_univ_three] <;> ring

/-- The radial homeomorphism from a part of the unit sphere, given by a cone, to the suspension. -/
def radialHomeomorph : {v : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
    (sphereCoordinates v.1).1 ∈ TetrahedralCone.space} ≃ₜ SuspendedTetrahedronGraph.space := by
  let A := sphereCoordinates.toContinuousLinearEquiv
  let N : (Fin 3 → ℝ) × ℝ → ℝ := fun q => ‖q.1‖ + |q.2|
  have hN (q) (hq : q ≠ 0) : 0 < N q := by
    by_contra h
    have h1 := norm_nonneg q.1
    have h2 := abs_nonneg q.2
    have h3 : N q = ‖q.1‖ + |q.2| := rfl
    exact hq (Prod.ext (norm_eq_zero.1 (by linarith)) (abs_eq_zero.1 (by linarith)))
  have hNs (c : ℝ) (hc : 0 ≤ c) (q) : N (c • q) = c * N q := by
    simp [N, norm_smul, abs_mul, abs_of_nonneg hc, mul_add]
  have hNc : Continuous N := by fun_prop
  have hA (v : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : A v.1 ≠ 0 := by
    rw [Ne, map_eq_zero_iff A A.injective]
    exact ne_zero_of_mem_unit_sphere v
  have hB (q : SuspendedTetrahedronGraph.space) : A.symm q.1 ≠ 0 := by
    rw [Ne, map_eq_zero_iff A.symm A.symm.injective]
    intro h
    have := q.2.2
    rw [h] at this
    simp at this
  exact
  { toFun v := ⟨(N (A v.1.1))⁻¹ • A v.1.1,
      TetrahedralCone.smul_mem (inv_nonneg.2 (hN _ (hA v.1)).le) v.2, by
        have := hNs _ (inv_nonneg.2 (hN _ (hA v.1)).le) (A v.1.1)
        rw [inv_mul_cancel₀ (hN _ (hA v.1)).ne'] at this
        exact this⟩
    invFun q := ⟨⟨‖A.symm q.1‖⁻¹ • A.symm q.1, by
        rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
          inv_mul_cancel₀ (norm_ne_zero_iff.2 (hB q))]⟩, by
      change (A _).1 ∈ TetrahedralCone.space
      rw [map_smul, A.apply_symm_apply]
      exact TetrahedralCone.smul_mem (by positivity) q.2.1⟩
    left_inv v := by
      refine Subtype.ext (Subtype.ext ?_)
      have h1 : ‖v.1.1‖ = 1 := mem_sphere_zero_iff_norm.1 v.1.2
      have h2 := hN _ (hA v.1)
      simp only [map_smul, A.symm_apply_apply, norm_smul, norm_inv, Real.norm_of_nonneg h2.le, h1,
        mul_one, inv_inv, smul_smul, mul_inv_cancel₀ h2.ne', one_smul]
    right_inv q := by
      refine Subtype.ext ?_
      have h1 : N q.1 = 1 := q.2.2
      have h2 := norm_pos_iff.2 (hB q)
      simp only [map_smul, A.apply_symm_apply, hNs _ (inv_nonneg.2 h2.le), h1, mul_one, inv_inv,
        smul_smul, mul_inv_cancel₀ h2.ne', one_smul]
    continuous_toFun := by
      refine Continuous.subtype_mk ?_ _
      have h : Continuous fun v : {v : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
          (sphereCoordinates v.1).1 ∈ TetrahedralCone.space} => A v.1.1 := by fun_prop
      exact ((hNc.comp h).inv₀ fun v => (hN _ (hA v.1)).ne').smul h
    continuous_invFun := by
      refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
      have h : Continuous fun q : SuspendedTetrahedronGraph.space => A.symm q.1 := by fun_prop
      exact (h.norm.inv₀ fun q => norm_ne_zero_iff.2 (hB q)).smul h }

/-- The dual spine of the doubled tetrahedron is the suspended edge graph of a tetrahedron. -/
theorem nonempty_homeomorph_double :
    Nonempty (SuspendedTetrahedronGraph.space ≃ₜ dualSpine doubleGluing) := by
  refine ⟨(radialHomeomorph.symm.trans (kHomeoSphere.subtype fun z => ?_).symm)⟩
  obtain ⟨⟨t, x⟩, rfl⟩ := Quot.exists_rep z
  have hl : 0 < ‖lift t x‖ := norm_pos_iff.2 (lift_ne_zero t x.2)
  have h1 : centreMap (sphereCoordinates (lift t x)).1 = x := by
    have h : x 0 + x 1 + x 2 + x 3 = 1 := sum_four x.2
    have h2 : (sphereCoordinates (lift t x)).1 = centreMapInv x := by
      ext a
      fin_cases a <;> simp [sphereCoordinates, lift, centreMapInv, tetrahedronCorner,
        Fin.sum_univ_four] <;> linarith
    rw [h2]
    exact centreMap_centreMapInv x.2.2
  rw [mk_mem_dualSpine_iff]
  change AttainedTwice x ↔
    (sphereCoordinates (‖lift t x‖⁻¹ • lift t x)).1 ∈ TetrahedralCone.space
  have h2 : AttainedTwice x ↔ (sphereCoordinates (lift t x)).1 ∈ TetrahedralCone.space := by
    rw [mem_cone_iff_centreMap, h1]
  rw [h2, map_smul]
  refine ⟨TetrahedralCone.smul_mem (inv_nonneg.2 hl.le), fun h => ?_⟩
  have := TetrahedralCone.smul_mem hl.le h
  rwa [Prod.smul_fst, smul_smul, mul_inv_cancel₀ hl.ne', one_smul] at this

end Published2.DualSpine
