import Canon.Published2.Polyhedra.UnknottedSphere
import Canon.StatementNotions.PLHomeo.Sanity
import Mathlib.Analysis.Convex.Topology

/-!
# Tests for unknotted piecewise-linear spheres

The boundary of a simplex is one, and so is every set that arises from an unknotted sphere by a
piecewise-linear homeomorphism with compact support.  Unknotted spheres are compact, those of
dimension zero are the pairs of points, and round spheres of positive dimension are not among them.
-/

namespace Published2.UnknottedSphereTests

open Polyhedra PLBlob Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ} {S : Set E}

/-- **Example.**  The boundary of a simplex is an unknotted sphere. -/
theorem isUnknottedSphere_boundary (t : Affine.Simplex ℝ E (n + 1)) :
    IsUnknottedSphere n (t.closedInterior \ t.interior) := by
  refine ⟨.refl _, t, ?_, fun _ => Iff.rfl⟩
  simp_rw [PLHomeo.refl_apply, sub_self]
  exact .zero

/-- The boundary of a segment consists of its ends. -/
theorem boundary_segment (t : Affine.Simplex ℝ E 1) :
    t.closedInterior \ t.interior = {t.points 0, t.points 1} := by
  have h (i : Fin 2) : (t.faceOpposite i).closedInterior = {t.points i.rev} :=
    (t.faceOpposite i).closedInterior_eq_singleton.trans
      (congrArg _ (t.faceOpposite_point_eq_point_rev i 0))
  rw [t.closedInterior_sdiff_interior, iUnion_congr h, iUnion_singleton_eq_range]
  ext x
  exact (Fin.exists_fin_two (p := fun i => t.points i.rev = x)).trans
    (or_comm.trans (or_congr eq_comm eq_comm))

/-- An unknotted sphere is the image of the boundary of a simplex. -/
theorem exists_image_eq (hS : IsUnknottedSphere n S) : ∃ (k : E ≃ₜ E)
    (t : Affine.Simplex ℝ E (n + 1)), k '' (t.closedInterior \ t.interior) = S := by
  obtain ⟨h, t, -, hS⟩ := hS
  refine ⟨(Homeomorph.Set.univ E).symm.trans (h.symm.toHomeomorph.trans (Homeomorph.Set.univ E)), t,
    ?_⟩
  ext x
  refine ⟨?_, fun hx => ⟨(h ⟨x, mem_univ x⟩).1, (hS _).1 hx, ?_⟩⟩
  · rintro ⟨y, hy, rfl⟩
    refine (hS (h.symm ⟨y, mem_univ y⟩)).2 ?_
    rwa [h.apply_symm_apply]
  · exact congrArg Subtype.val (h.symm_apply_apply ⟨x, mem_univ x⟩)

/-- The spheres of dimension zero are the pairs of points. -/
theorem isUnknottedSphere_zero_iff : IsUnknottedSphere 0 S ↔ S.ncard = 2 := by
  constructor
  · intro hS
    obtain ⟨k, t, rfl⟩ := exists_image_eq hS
    rw [ncard_image_of_injective _ k.injective, boundary_segment]
    exact ncard_pair (t.independent.injective.ne zero_ne_one)
  · intro hS
    obtain ⟨a, b, hab, rfl⟩ := ncard_eq_two.1 hS
    have := isUnknottedSphere_boundary (n := 0) ⟨![a, b], affineIndependent_of_ne ℝ hab⟩
    rwa [boundary_segment] at this

/-- An unknotted sphere is a compact set. -/
theorem isCompact_of_isUnknottedSphere (hS : IsUnknottedSphere n S) : IsCompact S := by
  obtain ⟨k, t, rfl⟩ := exists_image_eq hS
  rw [t.closedInterior_sdiff_interior]
  exact (isCompact_iUnion fun i => (t.faceOpposite i).isCompact_closedInterior).image k.continuous

/-- A set that arises from an unknotted sphere by a piecewise-linear homeomorphism with compact
support is an unknotted sphere. -/
theorem isUnknottedSphere_image (hS : IsUnknottedSphere n S) (g : PLHomeo (univ : Set E) univ)
    (hg : HasCompactSupport fun x : (univ : Set E) => (g x).1 - x.1) :
    IsUnknottedSphere n {x | (g ⟨x, mem_univ x⟩).1 ∈ S} := by
  obtain ⟨h, t, hh, hS⟩ := hS
  refine ⟨g.trans h, t, ?_, fun x => hS (g x)⟩
  have e : (fun x => ((g.trans h) x).1 - x.1) =
      (fun x => (h x).1 - x.1) ∘ g.toHomeomorph + fun x => (g x).1 - x.1 :=
    funext fun x => (sub_add_sub_cancel (h (g x)).1 (g x).1 x.1).symm
  rw [e]
  exact (hh.comp_homeomorph g.toHomeomorph).add hg

/-- Non-example.  Round spheres are not piecewise linear. -/
theorem not_isUnknottedSphere_sphere {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (n : ℕ) : ¬ IsUnknottedSphere (n + 1) (Metric.sphere (0 : E) 1) := by
  rintro ⟨h, t, -, hS⟩
  let g : Icc (0 : ℝ) 1 → (univ : Set E) :=
    fun s => ⟨AffineMap.lineMap (t.points 0) (t.points 1) (s : ℝ), mem_univ _⟩
  have hg : IsPL g := isPL_of_affine (by fun_prop) _ fun _ => rfl
  have hgi : Function.Injective g := fun r s hrs => Subtype.ext
    (AffineMap.lineMap_injective ℝ (t.independent.injective.ne zero_ne_one)
      (congrArg Subtype.val hrs))
  have hm (s : Icc (0 : ℝ) 1) : (h.symm (g s)).1 ∈ Metric.sphere (0 : E) 1 := by
    refine (hS _).2 ?_
    rw [h.apply_symm_apply, t.closedInterior_sdiff_interior]
    refine mem_iUnion.2 ⟨.last _, ?_⟩
    rw [← (t.faceOpposite _).convexHull_eq_closedInterior, t.range_faceOpposite_points]
    exact (convex_convexHull ℝ _).lineMap_mem
      (subset_convexHull ℝ _ (mem_image_of_mem _ (by simp [Fin.ext_iff])))
      (subset_convexHull ℝ _ (mem_image_of_mem _ (by simp [Fin.ext_iff]))) s.2
  let s : ℕ → Icc (0 : ℝ) 1 :=
    fun k => ⟨2⁻¹ ^ k, by positivity, pow_le_one₀ (by norm_num) (by norm_num)⟩
  have hs : Filter.Tendsto s Filter.atTop (nhds ⟨0, by norm_num⟩) :=
    tendsto_subtype_rng.2 (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
  have hsi : Function.Injective s := fun k l h =>
    pow_right_injective₀ (a := (2⁻¹ : ℝ)) (by norm_num) (by norm_num) (congrArg Subtype.val h)
  obtain ⟨a, ha⟩ := PLHomeoSanity.exists_infinite_piece ((isPL_iff.1 (h.symm.isPL.comp hg)).2 _) hs
  obtain ⟨i, hi, j, hj, k, hk, hij, hik, hjk⟩ := PLHomeoSanity.exists_three ha
  have ha (l) (hl : l ∈ {k | ((h.symm (g (s k))).1 : E) = a (s k)}) :
      (h.symm (g (s l))).1 = (s l : ℝ) • (a 1 - a 0) + a 0 :=
    hl.trans (PLHomeoSanity.affine_apply a _)
  have hv : a 1 - a 0 ≠ 0 := fun hv => by
    refine hij (hsi (hgi (EquivLike.injective h.symm (Subtype.ext ?_))))
    rw [ha i hi, ha j hj, hv, smul_zero, smul_zero]
  have key (l) (hl : l ∈ {k | ((h.symm (g (s k))).1 : E) = a (s k)}) : (s l : ℝ) ^ 2 =
      s l * (-2 * inner ℝ (a 1 - a 0) (a 0) / ‖a 1 - a 0‖ ^ 2) +
        (1 - ‖a 0‖ ^ 2) / ‖a 1 - a 0‖ ^ 2 := by
    have h1 := mem_sphere_zero_iff_norm.1 (hm (s l))
    rw [ha l hl] at h1
    have h2 := norm_add_sq_real ((s l : ℝ) • (a 1 - a 0)) (a 0)
    rw [h1, norm_smul, real_inner_smul_left, mul_pow, Real.norm_eq_abs, sq_abs] at h2
    have := norm_ne_zero_iff.2 hv
    field_simp
    linarith
  exact hjk (hsi (Subtype.ext (PLHomeoSanity.eq_of_sq_eq (key i hi) (key j hj) (key k hk)
    (fun h => hij (hsi (Subtype.ext h))) fun h => hik (hsi (Subtype.ext h)))))

end Published2.UnknottedSphereTests
