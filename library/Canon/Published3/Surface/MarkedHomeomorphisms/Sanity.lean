/-
Tests for the group of the homeomorphisms of a surface with marked points.
-/
import Canon.Lemmas.MarkedSurface.SphereCharts
import Canon.Published3.Surface.MarkedHomeomorphisms
import Canon.Surface.ExtendedMappingClassGroup
import Canon.Surface.Homeotopy

/-!
# Tests for `Published3.Surface.markedHomeo`

On the sphere with the marked points `0, 1, …, n - 1, ∞` the half turn that reverses the order of
`0, …, n - 1` and the reflection in the real axis belong to the group, and the translation by `1`
does not.  With the marked points `0` and `∞` only, the inversion belongs to it, which exchanges the
two. The orientation-preserving members which fix the boundary are the group `Surface.homeoGroup`,
and without marked points all homeomorphisms are members, so that the isotopy classes form
`Homeomorph.MappingClassGroup`.
-/

namespace Published3.Surface.MarkedHomeoTest

open OnePoint

/-- Example: on the sphere with the marked points `0, …, n - 1, ∞` the half turn `z ↦ n - 1 - z`
belongs to the group; it exchanges the marked points `k` and `n - 1 - k`. -/
theorem halfTurn_mem (n : ℕ) :
    (affineHomeomorph (-1 : ℂ) (n - 1) (neg_ne_zero.2 one_ne_zero)).onePointCongr ∈
      markedHomeo (insert ∞ ((fun k : ℕ => ((k : ℂ) : OnePoint ℂ)) '' Set.Iio n)) := by
  have key : ∀ k < n, (affineHomeomorph (-1 : ℂ) (n - 1) (neg_ne_zero.2 one_ne_zero)).onePointCongr
      ((k : ℂ) : OnePoint ℂ) = (((n - 1 - k : ℕ) : ℂ) : OnePoint ℂ) := fun k hk => by
    change ((-1 * (k : ℂ) + (n - 1) : ℂ) : OnePoint ℂ) = _
    rw [Nat.sub_sub, Nat.cast_sub (by omega)]
    push_cast
    congr 1
    ring
  change _ '' _ = _
  rw [Set.image_insert_eq]
  refine congrArg₂ insert rfl (Set.Subset.antisymm ?_ ?_)
  · rintro _ ⟨_, ⟨k, hk, rfl⟩, rfl⟩
    exact ⟨n - 1 - k, by simp only [Set.mem_Iio] at hk ⊢; omega, (key k hk).symm⟩
  · rintro _ ⟨k, hk, rfl⟩
    simp only [Set.mem_Iio] at hk
    refine ⟨_, ⟨n - 1 - k, by simp only [Set.mem_Iio]; omega, rfl⟩, ?_⟩
    simp only
    rw [key _ (by omega), show n - 1 - (n - 1 - k) = k by omega]

/-- Example: the reflection of the sphere in the real axis, which reverses the orientation and fixes
the marked points `0, …, n - 1, ∞`, belongs to the group. -/
theorem reflection_mem (n : ℕ) :
    Complex.conjCLE.toHomeomorph.onePointCongr ∈
      markedHomeo (insert ∞ ((fun k : ℕ => ((k : ℂ) : OnePoint ℂ)) '' Set.Iio n)) := by
  have key : ∀ x ∈ insert ∞ ((fun k : ℕ => ((k : ℂ) : OnePoint ℂ)) '' Set.Iio n),
      Complex.conjCLE.toHomeomorph.onePointCongr x = x := by
    rintro _ (rfl | ⟨k, -, rfl⟩)
    · rfl
    · change ((starRingEnd ℂ k : ℂ) : OnePoint ℂ) = _
      rw [Complex.conj_natCast]
  exact (Set.image_congr key).trans (Set.image_id _)

/-- Example: the inversion of the sphere exchanges the marked points `0` and `∞`. -/
theorem inversion_mem : MarkedSurface.sphereInv ∈ markedHomeo {((0 : ℂ) : OnePoint ℂ), ∞} := by
  change _ '' _ = _
  rw [Set.image_pair, MarkedSurface.sphereInv_zero, MarkedSurface.sphereInv_infty, Set.pair_comm]

/-- Non-example: the translation by `1` does not preserve the marked points `0, …, n - 1, ∞`. -/
theorem translation_not_mem {n : ℕ} (hn : 0 < n) :
    (affineHomeomorph (1 : ℂ) 1 one_ne_zero).onePointCongr ∉
      markedHomeo (insert ∞ ((fun k : ℕ => ((k : ℂ) : OnePoint ℂ)) '' Set.Iio n)) := by
  intro h
  have h1 : (affineHomeomorph (1 : ℂ) 1 one_ne_zero).onePointCongr
      (((n - 1 : ℕ) : ℂ) : OnePoint ℂ) ∈
        insert ∞ ((fun k : ℕ => ((k : ℂ) : OnePoint ℂ)) '' Set.Iio n) := by
    refine (show _ '' _ = _ from h).subset (Set.mem_image_of_mem _ (Or.inr ⟨n - 1, ?_, rfl⟩))
    simp only [Set.mem_Iio]
    omega
  rcases h1 with h1 | ⟨k, hk, h1⟩
  · exact OnePoint.coe_ne_infty _ h1
  · have h2 : (k : ℂ) = 1 * ((n - 1 : ℕ) : ℂ) + 1 := OnePoint.coe_injective h1
    rw [one_mul] at h2
    have h3 : k = n - 1 + 1 := by exact_mod_cast h2
    simp only [Set.mem_Iio] at hk
    omega

/-- Property: a homeomorphism belongs to the group exactly when it maps marked points to marked
points and other points to other points. -/
theorem mem_iff {S : Type*} [TopologicalSpace S] {P : Set S} {h : S ≃ₜ S} :
    h ∈ markedHomeo P ↔ ∀ x, h x ∈ P ↔ x ∈ P := by
  change h '' P = P ↔ _
  constructor
  · intro e x
    conv_lhs => rw [← e]
    exact h.injective.mem_set_image
  · intro e
    ext y
    obtain ⟨x, rfl⟩ := h.surjective y
    rw [h.injective.mem_set_image, e]

/-- Property: the orientation-preserving members that fix the boundary pointwise form the group
`Surface.homeoGroup` of an oriented surface with marked points. -/
theorem mem_homeoGroup_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I 1 S]
    (o : Manifold.Orientation I S) (P : Set S) (h : S ≃ₜ S) :
    h ∈ _root_.Surface.homeoGroup o P ↔
      h ∈ markedHomeo P ∧ o.HomeomorphPreserves o h ∧ ∀ x ∈ I.boundary S, h x = x :=
  ⟨fun e => ⟨e.2.2, e.1, e.2.1⟩, fun e => ⟨e.2.1, e.2.2, e.1⟩⟩

/-- Property: without marked points all self-homeomorphisms belong to the group, so its isotopy
classes form the extended mapping class group. -/
theorem quotient_empty (S : Type*) [TopologicalSpace S] :
    (markedHomeo (∅ : Set S) ⧸ Homeomorph.isotopicToOne (markedHomeo (∅ : Set S))) =
      Homeomorph.MappingClassGroup S := by
  rw [show markedHomeo (∅ : Set S) = ⊤ from top_unique fun _ _ => Set.image_empty _]

end Published3.Surface.MarkedHomeoTest
