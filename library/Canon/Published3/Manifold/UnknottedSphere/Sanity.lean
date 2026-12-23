/-
Tests for unknotted spheres.
-/
import Canon.Lemmas.Links3.Manifold.DefiningFunction
import Canon.Lemmas.Links3.Manifold.Octahedron
import Canon.Manifold3.Irreducible
import Canon.Published3.Manifold.UnknottedSphere
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph

/-!
# Tests for `Published3.IsUnknottedSphere`

Examples: every round sphere of positive radius, and every ellipsoid; the surface of an octahedron
is no unknotted sphere, since it has corners, although it is a topological sphere.

Properties: the image of an unknotted sphere under a diffeomorphism of the space is one; an
unknotted sphere is compact and homeomorphic to the round sphere; it is the boundary of a bounded
open set that is diffeomorphic to the open unit ball by a diffeomorphism of the whole space, so that
in 3-space it bounds a ball; it is the zero set of a smooth function on the whole space whose
derivative does not vanish on it.
-/

namespace Published3.UnknottedSphereSanity

open scoped Manifold ContDiff Topology

open Filter Set

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Property. A diffeomorphism of the space carries unknotted spheres to unknotted spheres, and only
these. -/
theorem isUnknottedSphere_image_iff (φ : E ≃ₘ⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ E) (S : Set E) :
    IsUnknottedSphere (φ '' S) ↔ IsUnknottedSphere S := by
  constructor
  · rintro ⟨ψ, hψ⟩
    refine ⟨ψ.trans φ.symm, ?_⟩
    rw [Diffeomorph.coe_trans, image_comp, hψ, φ.symm_image_image]
  · rintro ⟨ψ, rfl⟩
    exact ⟨ψ.trans φ, by rw [Diffeomorph.coe_trans, image_comp]⟩

/-- Example. A linear automorphism carries the unit sphere to an unknotted sphere, an ellipsoid. -/
theorem isUnknottedSphere_ellipsoid (L : E ≃L[ℝ] E) :
    IsUnknottedSphere (L '' Metric.sphere (0 : E) 1) :=
  ⟨L.toDiffeomorph, rfl⟩

/-- Example. Every round sphere of positive radius is unknotted. -/
theorem isUnknottedSphere_sphere (c : E) {r : ℝ} (hr : 0 < r) :
    IsUnknottedSphere (Metric.sphere c r) := by
  let φ : E ≃ₘ⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ E :=
    { toFun := fun x => c + r • x
      invFun := fun y => r⁻¹ • (y - c)
      left_inv := fun x => by simp [smul_smul, hr.ne']
      right_inv := fun y => by simp [smul_smul, hr.ne']
      contMDiff_toFun := (contDiff_const.add (contDiff_const.smul contDiff_id)).contMDiff
      contMDiff_invFun := (contDiff_const.smul (contDiff_id.sub contDiff_const)).contMDiff }
  refine ⟨φ, ?_⟩
  rw [φ.image_eq_preimage_symm]
  ext y
  have h : φ.symm y = r⁻¹ • (y - c) := rfl
  rw [mem_preimage, h, mem_sphere_zero_iff_norm, norm_smul, norm_inv, Real.norm_of_nonneg hr.le,
    mem_sphere_iff_norm, inv_mul_eq_div, div_eq_one_iff_eq hr.ne']

/-- Property. An unknotted sphere is compact. -/
theorem isCompact_of_isUnknottedSphere {S : Set E} (h : IsUnknottedSphere S) : IsCompact S := by
  have : ProperSpace E := FiniteDimensional.proper_real E
  obtain ⟨φ, rfl⟩ := h
  exact (isCompact_sphere 0 1).image φ.continuous

/-- Property. An unknotted sphere is homeomorphic to the round sphere. -/
theorem nonempty_homeomorph_of_isUnknottedSphere {S : Set E} (h : IsUnknottedSphere S) :
    Nonempty (Metric.sphere (0 : E) 1 ≃ₜ S) := by
  obtain ⟨φ, rfl⟩ := h
  exact ⟨φ.toHomeomorph.image _⟩

/-- Property. An unknotted sphere is the frontier of a bounded open set, the image of the open unit
ball under a diffeomorphism of the whole space: it bounds a ball. -/
theorem exists_frontier_eq_of_isUnknottedSphere {S : Set E} (h : IsUnknottedSphere S) :
    ∃ φ : E ≃ₘ⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ E, frontier (φ '' Metric.ball 0 1) = S ∧
      Bornology.IsBounded (φ '' Metric.ball 0 1) := by
  have : ProperSpace E := FiniteDimensional.proper_real E
  obtain ⟨φ, rfl⟩ := h
  refine ⟨φ, ?_, ?_⟩
  · rw [← φ.coe_toHomeomorph, ← φ.toHomeomorph.image_frontier, frontier_ball _ one_ne_zero]
  · exact ((isCompact_closedBall (0 : E) 1).image φ.continuous).isBounded.subset
      (image_mono Metric.ball_subset_closedBall)

/-- Property. An unknotted sphere in 3-space bounds a ball. -/
theorem boundsBall_of_isUnknottedSphere {S : Set (EuclideanSpace ℝ (Fin 3))}
    (h : IsUnknottedSphere S) : Manifold3.BoundsBall S := by
  obtain ⟨φ, rfl⟩ := h
  have himage : ∀ P : EuclideanSpace ℝ (Fin 3) → Prop, (∀ x, P x → ‖x‖ ≤ 1) →
      (fun x : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 => φ x) '' {x | P x} =
        φ '' {x | P x} := by
    intro P hP
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x, hx, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨⟨x, mem_closedBall_zero_iff.2 (hP x hx)⟩, hx, rfl⟩
  refine ⟨fun x => φ x, φ.toHomeomorph.isEmbedding.comp Topology.IsEmbedding.subtypeVal, ?_, ?_⟩
  · rw [himage (fun x => ‖x‖ < 1) fun x => le_of_lt]
    exact φ.toHomeomorph.isOpenMap _ (isOpen_lt continuous_norm continuous_const)
  · rw [himage (fun x => ‖x‖ = 1) fun x => le_of_eq]
    congr 1
    ext x
    simp

/-- Property. An unknotted sphere has a local defining function whose domain is the whole space: it
is a level set of a smooth function with no critical point on it. -/
theorem exists_localDefiningFunction_of_isUnknottedSphere {S : Set E} (h : IsUnknottedSphere S) :
    ∃ f : LocalDefiningFunction 𝓘(ℝ, E) ℝ S, f.domain = univ := by
  obtain ⟨φ, rfl⟩ := h
  refine ⟨(LocalDefiningFunction.unitSphere E).map φ, ?_⟩
  exact (image_univ (f := φ)).trans φ.surjective.range_eq

/-- Non-example. The surface of an octahedron is not an unknotted sphere in the smooth sense: at a
vertex it has tangent vectors in all directions.  Yet a homeomorphism of the space carries the round
sphere onto it, `Published3.exists_homeomorph_image_sphere_eq_octahedron`. -/
theorem not_isUnknottedSphere_octahedron :
    ¬ IsUnknottedSphere {x : EuclideanSpace ℝ (Fin 3) | |x 0| + |x 1| + |x 2| = 1} := by
  set octahedron : Set (EuclideanSpace ℝ (Fin 3)) := {x | |x 0| + |x 1| + |x 2| = 1}
  intro h
  obtain ⟨f, hf⟩ := exists_localDefiningFunction_of_isUnknottedSphere h
  let p : EuclideanSpace ℝ (Fin 3) := !₂[1, 0, 0]
  have hp : p ∈ octahedron := by simp [p, octahedron]
  have hpf : p ∈ f.domain := hf ▸ mem_univ p
  have hcone := f.tangentConeAt_eq hpf hp
  have hedge : ∀ v : EuclideanSpace ℝ (Fin 3),
      (∀ t : ℝ, 0 < t → t < 1 → p + t • v ∈ octahedron) → fderiv ℝ f.toFun p v = 0 := by
    intro v hv
    have : v ∈ tangentConeAt ℝ octahedron p := by
      refine mem_tangentConeAt_of_seq (𝓝[>] (0 : ℝ)) (fun t => t⁻¹) (fun t => t • v) ?_ ?_ ?_
      · have : Continuous fun t : ℝ => t • v := by fun_prop
        simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
      · filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with t ht using hv t ht.1 ht.2
      · refine tendsto_const_nhds.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with t ht
        rw [smul_smul, inv_mul_cancel₀ (ne_of_gt ht), one_smul]
    rw [hcone] at this
    exact this
  have h1 := hedge !₂[-1, 1, 0] fun t h0 h1 => by
    simp [p, octahedron, abs_of_pos h0, abs_of_pos (show 0 < 1 + -t by linarith)]
  have h2 := hedge !₂[-1, -1, 0] fun t h0 h1 => by
    simp [p, octahedron, abs_of_pos h0, abs_of_pos (show 0 < 1 + -t by linarith)]
  have h3 := hedge !₂[-1, 0, 1] fun t h0 h1 => by
    simp [p, octahedron, abs_of_pos h0, abs_of_pos (show 0 < 1 + -t by linarith)]
  obtain ⟨v, hv⟩ := f.surjective_fderiv hpf hp 1
  have hsum : v = ((v 1 - v 0 - v 2) / 2) • (!₂[-1, 1, 0] : EuclideanSpace ℝ (Fin 3)) +
      ((-v 0 - v 2 - v 1) / 2) • !₂[-1, -1, 0] + v 2 • !₂[-1, 0, 1] := by
    ext i
    fin_cases i <;> simp <;> ring
  rw [hsum, map_add, map_add, map_smul, map_smul, map_smul, h1, h2, h3] at hv
  simp at hv

end Published3.UnknottedSphereSanity
