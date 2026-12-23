import Canon.MarkedSurface.Skein.Sanity
import Canon.Published2.MarkedSurface.LoopRemoval

/-!
# Tests for `Published2.MarkedSurface.IsLoopRemoval` and `HasMonogon`

* The relations of the skein algebra at `q = 1`: removing a loop multiplies the class by `-2` or
  by `2`, and a diagram with a monogon has class `0`.  A diagram is irreducible when it has no
  crossing, no loop to remove around at most one marked point, and no monogon.
* The unit circle of the plane: it is removed as a loop around all marked points in the closed unit
  disc, and it is a monogon when its only marked point is on it, whether other arcs end there or
  not.
* Two concentric circles: the inner one is removed, the outer one is not.
* On the sphere a loop bounds two discs, which may contain different numbers of marked points.
* Both notions are carried along by homeomorphisms.
-/

namespace Published2.MarkedSurface.LoopRemovalSanity

open Set Metric Topology OnePoint

section General

variable {S : Type*} [TopologicalSpace S] {M K K' : Set S}

/-- Removing a loop around no marked point is the move (U) of the skein algebra. -/
theorem isLoopRemoval_zero_iff :
    IsLoopRemoval M K K' 0 ↔ _root_.MarkedSurface.IsLoopRemoval M K K' ∅ := by
  simp [IsLoopRemoval]

/-- Removing a loop around one marked point is the move (P) of the skein algebra. -/
theorem isLoopRemoval_one_iff :
    IsLoopRemoval M K K' 1 ↔ ∃ p, _root_.MarkedSurface.IsLoopRemoval M K K' {p} := by
  simp only [IsLoopRemoval, Nat.cast_one, encard_eq_one]
  exact ⟨fun ⟨_, ⟨p, hp⟩, h⟩ => ⟨p, hp ▸ h⟩, fun ⟨p, h⟩ => ⟨{p}, ⟨p, rfl⟩, h⟩⟩

/-- The monogons are those of the skein algebra. -/
theorem hasMonogon_eq : HasMonogon (S := S) = _root_.MarkedSurface.HasMonogon := rfl

/-- **Irreducible diagrams.** A diagram is irreducible exactly when it has no crossing, no loop
that surrounds at most one marked point can be removed, and it has no monogon. -/
theorem isIrreducible_iff :
    _root_.MarkedSurface.IsIrreducible M K ↔ _root_.MarkedSurface.IsCurveDiagram M K ∧
      (∀ p ∈ K, p ∉ M → _root_.MarkedSurface.PlanarAt K p {z | z.im = 0}) ∧
      (∀ K' k, k ≤ 1 → ¬IsLoopRemoval M K K' k) ∧ ¬HasMonogon M K := by
  constructor
  · rintro ⟨h1, h2, h3, h4, h5⟩
    refine ⟨h1, h2, fun K' k hk h => ?_, h5⟩
    interval_cases k
    · exact h3 K' (isLoopRemoval_zero_iff.1 h)
    · obtain ⟨p, hp⟩ := isLoopRemoval_one_iff.1 h
      exact h4 K' p hp
  · rintro ⟨h1, h2, h3, h5⟩
    exact ⟨h1, h2, fun K' h => h3 K' 0 zero_le_one (isLoopRemoval_zero_iff.2 h),
      fun K' p h => h3 K' 1 le_rfl (isLoopRemoval_one_iff.2 ⟨p, h⟩), h5⟩

/-- **The value of the unknot.** Removing a loop around no marked point multiplies the class in
the skein algebra at `q = 1` by `-2`. -/
theorem mk_eq_of_isLoopRemoval_zero (hK : _root_.MarkedSurface.IsCurveDiagram M K)
    (hK' : _root_.MarkedSurface.IsCurveDiagram M K') (h : IsLoopRemoval M K K' 0) :
    _root_.MarkedSurface.SkeinAlgebra.mk M K = -2 * _root_.MarkedSurface.SkeinAlgebra.mk M K' :=
  _root_.MarkedSurface.SkeinAlgebra.mk_eq_neg_two_mul_of_isLoopRemoval hK hK'
    (isLoopRemoval_zero_iff.1 h)

/-- **The value of a loop around a puncture.** Removing a loop around one marked point multiplies
the class in the skein algebra at `q = 1` by `2`. -/
theorem mk_eq_of_isLoopRemoval_one (hK : _root_.MarkedSurface.IsCurveDiagram M K)
    (hK' : _root_.MarkedSurface.IsCurveDiagram M K') (h : IsLoopRemoval M K K' 1) :
    _root_.MarkedSurface.SkeinAlgebra.mk M K = 2 * _root_.MarkedSurface.SkeinAlgebra.mk M K' := by
  obtain ⟨p, hp⟩ := isLoopRemoval_one_iff.1 h
  exact _root_.MarkedSurface.SkeinAlgebra.mk_eq_two_mul_of_isLoopRemoval hK hK' hp

/-- **The value of a monogon.** A diagram with a monogon at a marked point is zero in the skein
algebra at `q = 1`. -/
theorem mk_eq_zero_of_hasMonogon (hK : _root_.MarkedSurface.IsCurveDiagram M K)
    (h : HasMonogon M K) : _root_.MarkedSurface.SkeinAlgebra.mk M K = 0 :=
  _root_.MarkedSurface.SkeinAlgebra.mk_eq_zero_of_hasMonogon hK h

/-- What is removed is not empty, and the number of marked points is at most that of the
surface. -/
theorem ssubset_of_isLoopRemoval {k : ℕ} (h : IsLoopRemoval M K K' k) : K' ⊂ K ∧ k ≤ M.encard := by
  obtain ⟨P, hP, h⟩ := h
  exact ⟨h.ssubset.1, hP ▸ encard_le_encard h.ssubset.2⟩

/-- **Naturality.** A homeomorphism carries the removal of a loop to the removal of a loop around
as many marked points. -/
theorem isLoopRemoval_image {T : Type*} [TopologicalSpace T] (f : S ≃ₜ T) {k : ℕ}
    (h : IsLoopRemoval M K K' k) : IsLoopRemoval (f '' M) (f '' K) (f '' K') k := by
  obtain ⟨_, hP, _, _, ⟨e, he, rfl, rfl⟩, rfl, h1, rfl, h2⟩ := h
  refine ⟨_, (f.injective.encard_image _).trans hP, _, _,
    ⟨f ∘ e, f.isEmbedding.comp he, rfl, rfl⟩, ?_, ?_, ?_, ?_⟩
  · rw [image_union, image_comp]
  · rw [range_comp, ← image_inter f.injective, h1, image_empty]
  · rw [range_comp, ← image_inter f.injective]
  · rw [image_comp, ← image_inter f.injective, h2, image_empty]

/-- A homeomorphism carries a monogon to a monogon. -/
theorem hasMonogon_image {T : Type*} [TopologicalSpace T] (f : S ≃ₜ T) (h : HasMonogon M K) :
    HasMonogon (f '' M) (f '' K) := by
  obtain ⟨_, _, K', p, ⟨e, he, rfl, rfl⟩, hK', rfl, h1, h2, h3⟩ := h
  refine ⟨_, _, f '' K', f p, ⟨f ∘ e, f.isEmbedding.comp he, rfl, rfl⟩,
    f.isClosedMap _ hK', ?_, ?_, ?_, ?_⟩
  · rw [image_union, image_comp]
  · rw [range_comp, ← image_inter f.injective, ← image_singleton]
    exact image_mono h1
  · rw [range_comp, ← image_inter f.injective, h2, image_singleton]
  · rw [image_comp]
    exact mem_image_of_mem f h3

end General

section Plane

/-- **The unit circle of the plane.** With no marked point on it, it is removed exactly as a loop
around all the marked points in the closed unit disc, and nothing is left. -/
theorem isLoopRemoval_circle_iff {M K' : Set ℂ} {k : ℕ} (hM : M ∩ sphere (0 : ℂ) 1 = ∅) :
    IsLoopRemoval M (sphere (0 : ℂ) 1) K' k ↔
      K' = ∅ ∧ (closedBall (0 : ℂ) 1 ∩ M).encard = k := by
  simp only [IsLoopRemoval, _root_.MarkedSurface.isLoopRemoval_plane_circle_iff hM]
  exact ⟨fun ⟨_, h, h', hP⟩ => ⟨h', hP ▸ h⟩, fun ⟨h, h'⟩ => ⟨_, h', h, rfl⟩⟩

/-- The unit circle around the two punctures `1/2` and `-1/2` is a loop around two marked points,
and around no other number of them. -/
theorem isLoopRemoval_two_punctures {k : ℕ} :
    IsLoopRemoval {1 / 2, -1 / 2} (sphere (0 : ℂ) 1) ∅ k ↔ k = 2 := by
  have h1 : ({1 / 2, -1 / 2} : Set ℂ) ∩ sphere 0 1 = ∅ := by
    rw [eq_empty_iff_forall_notMem]
    rintro z ⟨rfl | rfl, hz⟩ <;> norm_num at hz
  have h2 : closedBall (0 : ℂ) 1 ∩ {1 / 2, -1 / 2} = {1 / 2, -1 / 2} := by
    rw [inter_eq_right]
    rintro z (rfl | rfl) <;> norm_num
  rw [isLoopRemoval_circle_iff h1, h2, encard_pair (by norm_num)]
  norm_cast
  simp [eq_comm]

/-- **Two concentric circles**: the inner one is an unknot that is removed. -/
theorem isLoopRemoval_inner :
    IsLoopRemoval ∅ (sphere (0 : ℂ) 1 ∪ sphere 0 2) (sphere 0 2) 0 := by
  refine isLoopRemoval_zero_iff.2 ⟨_, _, _root_.MarkedSurface.isDisk_closedBall,
    union_comm _ _, ?_, inter_empty _, empty_inter _⟩
  rw [eq_empty_iff_forall_notMem]
  rintro z ⟨h1, h2⟩
  rw [mem_closedBall_zero_iff] at h1
  rw [mem_sphere_zero_iff_norm] at h2
  norm_num [h2] at h1

/-- **Two concentric circles**: the outer one is not removed, since the inner one lies in the
disc that it bounds. -/
theorem not_isLoopRemoval_outer (k : ℕ) :
    ¬IsLoopRemoval ∅ (sphere (0 : ℂ) 1 ∪ sphere 0 2) (sphere 0 1) k := by
  rintro ⟨_, _, _, _, ⟨f, hf, rfl, rfl⟩, hK, h1, -, -⟩
  have hC : f '' {z | ‖(z : ℂ)‖ = 1} = sphere (0 : ℂ) 2 := by
    ext z
    constructor
    · intro hz
      have hz1 : z ∉ sphere (0 : ℂ) 1 := fun h =>
        notMem_empty z (h1 ▸ ⟨image_subset_range _ _ hz, h⟩)
      exact (hK ▸ Or.inr hz : z ∈ sphere (0 : ℂ) 1 ∪ sphere 0 2).resolve_left hz1
    · intro hz
      refine (hK ▸ Or.inr hz : z ∈ sphere (0 : ℂ) 1 ∪ _).resolve_left fun h => ?_
      rw [mem_sphere_zero_iff_norm] at h hz
      norm_num [h] at hz
  have hr := Surface.Disc.range_eq_closedBall hf.continuous hf.injective two_pos hC
  refine notMem_empty (1 : ℂ) (h1 ▸ ⟨?_, by simp⟩)
  rw [hr]
  norm_num

/-- **Monogons of the unit circle of the plane**: there is one exactly when the closed unit disc
contains a single marked point and this point is on the circle. -/
theorem hasMonogon_circle_iff {M : Set ℂ} :
    HasMonogon M (sphere (0 : ℂ) 1) ↔ ∃ p ∈ sphere (0 : ℂ) 1, closedBall (0 : ℂ) 1 ∩ M = {p} :=
  _root_.MarkedSurface.hasMonogon_plane_circle_iff

/-- An arc from `1` to itself around the marked point `0` is no monogon; without the point `0` it
is one. -/
theorem hasMonogon_based_circle :
    HasMonogon {1} (sphere (0 : ℂ) 1) ∧ ¬HasMonogon {1, 0} (sphere (0 : ℂ) 1) :=
  ⟨_root_.MarkedSurface.mk_plane_circle_based.1,
    _root_.MarkedSurface.isIrreducible_plane_circle_based.2⟩

/-- **Further arcs at the marked point.**  The unit circle is a monogon at its point `1` also when
an arc leads from there to the marked point `2`. -/
theorem hasMonogon_circle_union_arc :
    HasMonogon {1, 2} (sphere (0 : ℂ) 1 ∪ (↑) '' Icc (1 : ℝ) 2) := by
  refine ⟨_, _, _, 1, _root_.MarkedSurface.isDisk_closedBall,
    (isCompact_Icc.image Complex.continuous_ofReal).isClosed, union_comm _ _, ?_, ?_, by simp⟩
  · rintro _ ⟨h, x, hx, rfl⟩
    rw [mem_closedBall_zero_iff, Complex.norm_real, Real.norm_eq_abs] at h
    rw [((le_abs_self x).trans h).antisymm hx.1]
    exact Complex.ofReal_one
  · ext z
    constructor
    · rintro ⟨h, rfl | rfl⟩
      · rfl
      · norm_num at h
    · rintro rfl
      simp

end Plane

/-- **Two discs.** On the sphere with the single marked point `i` the real great circle is removed
both as a loop around no marked point and as a loop around one, and in no other way. -/
theorem isLoopRemoval_sphere_iff {k : ℕ} :
    IsLoopRemoval {((Complex.I : ℂ) : OnePoint ℂ)} ((↑) '' {z : ℂ | z.im = 0} ∪ {∞}) ∅ k ↔
      k ≤ 1 := by
  constructor
  · intro h
    have := (ssubset_of_isLoopRemoval h).2
    rw [encard_singleton] at this
    exact_mod_cast this
  · intro hk
    interval_cases k
    · refine isLoopRemoval_zero_iff.2 ⟨_, _, _root_.MarkedSurface.isDisk_lower_hemisphere,
        (empty_union _).symm, inter_empty _, ?_, empty_inter _⟩
      rw [eq_empty_iff_forall_notMem]
      rintro x ⟨hx, rfl⟩
      have : Complex.I.im ≤ 0 := _root_.MarkedSurface.coe_mem_image_coe_union_infty.1 hx
      norm_num at this
    · refine isLoopRemoval_one_iff.2 ⟨((Complex.I : ℂ) : OnePoint ℂ), _, _,
        _root_.MarkedSurface.isDisk_upper_hemisphere, (empty_union _).symm, inter_empty _, ?_, ?_⟩
      · rw [inter_eq_right, singleton_subset_iff]
        exact _root_.MarkedSurface.coe_mem_image_coe_union_infty.2 (by simp)
      · rw [singleton_inter_eq_empty]
        intro h
        have : Complex.I.im = 0 := _root_.MarkedSurface.coe_mem_image_coe_union_infty.1 h
        norm_num at this

end Published2.MarkedSurface.LoopRemovalSanity
