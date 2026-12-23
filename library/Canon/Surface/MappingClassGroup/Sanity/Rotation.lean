/-
Tests for the mapping class group: a rotation that permutes marked points of the plane.
-/
import Canon.Surface.MappingClassGroup
import Canon.Lemmas.Surface.PlaneMaps
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

/-!
# Rotations in the mapping class group of a marked plane

A rotation moves the boundary of a disc, so it is no member of the group of a disc, whose members
fix the boundary pointwise. On the plane, the interior of the disc, it is a member. When the `n`-th
roots of unity are marked, the rotation by `1 / n` of a full turn has order `n` in the mapping class
group (`exists_orderOf_mk_rotation`).
-/

namespace AdditionalLemmas.MappingClassGroup

open Surface Module
open scoped Manifold ContDiff

/-- Mark the `n`-th roots of unity in the plane, and let `ζ` be a primitive one. The rotation
`z ↦ ζ z` permutes the marked points cyclically, and its mapping class has order `n`. -/
theorem exists_orderOf_mk_rotation (w : Orientation ℝ ℂ (Fin (finrank ℝ ℂ))) {n : ℕ} (hn : n ≠ 0)
    {ζ : ℂ} (hζ : IsPrimitiveRoot ζ n) :
    ∃ r : diffeoGroup (Manifold.Orientation.ofModel 𝓘(ℝ, ℂ) w) {z | z ^ n = 1},
      (∀ z, (r : ℂ ≃ₜ ℂ) z = ζ * z) ∧
        ∀ a : Mod (Manifold.Orientation.ofModel 𝓘(ℝ, ℂ) w) {z | z ^ n = 1},
          a = QuotientGroup.mk r → orderOf a = n := by
  have h0 : ζ ≠ 0 := hζ.ne_zero hn
  have hmem : Plane.affine ζ 0 h0 ∈
      diffeoGroup (Manifold.Orientation.ofModel 𝓘(ℝ, ℂ) w) {z | z ^ n = 1} := by
    refine ⟨⟨⟨contMDiff_iff_contDiff.2 (Plane.contDiff_affine ..),
      contMDiff_iff_contDiff.2 (Plane.contDiff_affine_symm ..),
      (Plane.preserves_iff w ((Plane.contDiff_affine ..).differentiable (by simp))).2
        fun z => Plane.det_fderiv_affine_pos ..⟩, fun x hx => ?_⟩, ?_⟩
    · rw [Plane.boundary_eq_empty] at hx
      exact hx.elim
    · ext z
      constructor
      · rintro ⟨y, hy : y ^ n = 1, rfl⟩
        simp [Plane.affine_apply, mul_pow, hy, hζ.pow_eq_one]
      · intro hz
        exact ⟨ζ⁻¹ * z, by simpa [mul_pow, hζ.pow_eq_one] using hz,
          by simp [Plane.affine_apply, h0]⟩
  have hpow : ∀ (k : ℕ) (z : ℂ), (Plane.affine ζ 0 h0 ^ k) z = ζ ^ k * z := by
    intro k z
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ', Homeomorph.mul_apply, ih, Plane.affine_apply, pow_succ']; ring
  have hP : IsDiscrete {z : ℂ | z ^ n = 1} := by
    refine ((Polynomial.nthRootsFinset n (1 : ℂ)).finite_toSet.subset fun z hz => ?_).isDiscrete
    exact (Polynomial.mem_nthRootsFinset (Nat.pos_of_ne_zero hn) 1).2 hz
  refine ⟨⟨_, hmem⟩, fun z => by simp [Plane.affine_apply], ?_⟩
  rintro _ rfl
  refine Nat.dvd_antisymm (orderOf_dvd_of_pow_eq_one ?_) (hζ.dvd_of_pow_eq_one _ ?_)
  · rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]
    have h : (⟨Plane.affine ζ 0 h0, hmem⟩ : diffeoGroup
        (Manifold.Orientation.ofModel 𝓘(ℝ, ℂ) w) {z | z ^ n = 1}) ^ n = 1 := by
      refine Subtype.ext (Homeomorph.ext fun z => ?_)
      simp [hpow, hζ.pow_eq_one]
    rw [h]
    exact one_mem _
  · have h := pow_orderOf_eq_one (QuotientGroup.mk (s := smoothIsotopicToOne
      (Manifold.Orientation.ofModel 𝓘(ℝ, ℂ) w) {z | z ^ n = 1}) ⟨Plane.affine ζ 0 h0, hmem⟩)
    rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff] at h
    obtain ⟨F, hF, hs, h1, h2⟩ := h
    have h3 := Set.MapsTo.apply_eq_of_isDiscrete hP (F := fun t x => F t x) hs.continuous
      (fun t y hy => (hF t).2.subset (Set.mem_image_of_mem _ hy))
      (one_pow n : (1 : ℂ) ∈ {z : ℂ | z ^ n = 1}) 0 1
    rw [h1, h2, SubmonoidClass.coe_pow, hpow, mul_one] at h3
    exact h3

end AdditionalLemmas.MappingClassGroup
