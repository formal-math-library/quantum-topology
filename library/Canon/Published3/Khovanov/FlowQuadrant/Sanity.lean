/-
Tests of the Euclidean quadrants in which flow categories are embedded.
-/
import Canon.Published3.Khovanov.FlowQuadrant

/-!
# The quadrants for embeddings of flow categories, tested

The vectors in the directions of the coordinates that lie in a quadrant are found. The quadrant
between two neighbouring gradings is a Euclidean space. The face of a quadrant at a grading in
between is the product of two quadrants. A quadrant spans the vector space with the same
coordinates.
-/

namespace Published3.FlowQuadrantSanity

open StatementNotions Pointwise

variable {N : ℕ} {d : Fin N → ℕ}

/-- The space between a grading and itself is a point. -/
theorem flowQuadrant_self (a : ℕ) : flowQuadrant d a a = {0} := by
  ext v
  constructor
  · rintro ⟨⟨h1, h2⟩, -⟩
    ext (i | k)
    · exact h1 i (by omega)
    · exact h2 k (by omega)
  · rintro rfl
    exact ⟨⟨fun _ _ => rfl, fun _ _ => rfl⟩, fun _ => le_rfl⟩

/-- A vector in the direction of a half-line lies in the quadrant if it points forwards and the
half-line is one between the two gradings. -/
theorem single_inl_mem_flowQuadrant {a b : ℕ} {i : Fin N} {r : ℝ} (hr : r ≠ 0) :
    EuclideanSpace.single (.inl i) r ∈ flowQuadrant d a b ↔ 0 < r ∧ a < i ∧ i < b := by
  constructor
  · rintro ⟨⟨h1, -⟩, h2⟩
    have h3 := h2 i
    refine ⟨lt_of_le_of_ne (by simpa using h3) hr.symm, ?_⟩
    by_contra h
    exact hr (by simpa using h1 i h)
  · rintro ⟨h1, h2⟩
    refine ⟨⟨fun j hj => ?_, fun k _ => by simp⟩, fun j => ?_⟩
    · have : j ≠ i := fun h => hj (h ▸ h2)
      simp [this]
    · rcases eq_or_ne j i with rfl | h
      · simpa using h1.le
      · simp [h]

/-- A vector in the direction of a coordinate of one of the spaces `ℝ^{dᵢ}` lies in the quadrant if
this space is one between the two gradings. -/
theorem single_inr_mem_flowQuadrant {a b : ℕ} {k : Σ i : Fin N, Fin (d i)} {r : ℝ} (hr : r ≠ 0) :
    EuclideanSpace.single (.inr k) r ∈ flowQuadrant d a b ↔ a ≤ k.1 ∧ k.1 < b := by
  constructor
  · rintro ⟨⟨-, h1⟩, -⟩
    by_contra h
    exact hr (by simpa using h1 k h)
  · refine fun h => ⟨⟨fun j _ => by simp, fun l hl => ?_⟩, fun j => by simp⟩
    have : l ≠ k := fun e => hl (e ▸ h)
    simp [this]

/-- Between two neighbouring gradings there is no half-line. -/
theorem mem_flowQuadrant_succ (i : Fin N) (v : FlowSpace d) : v ∈ flowQuadrant d i (i + 1) ↔
    (∀ j, v (.inl j) = 0) ∧ ∀ k : Σ j : Fin N, Fin (d j), k.1 ≠ i → v (.inr k) = 0 := by
  constructor
  · rintro ⟨⟨h1, h2⟩, -⟩
    exact ⟨fun j => h1 j (by omega), fun k hk => h2 k fun h => hk (Fin.ext (by omega))⟩
  · rintro ⟨h1, h2⟩
    exact ⟨⟨fun j _ => h1 j, fun k hk => h2 k fun h => hk (by omega)⟩, fun j => (h1 j).ge⟩

/-- The face of a quadrant at a grading between the two gradings is the product of the quadrants
below and above it. -/
theorem flowQuadrant_face {a c : ℕ} (b : Fin N) (hab : a < b) (hbc : b < c) :
    {v ∈ flowQuadrant d a c | v (.inl b) = 0} = flowQuadrant d a b + flowQuadrant d b c := by
  ext v
  constructor
  · rintro ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
    refine ⟨.toLp 2 fun κ => if κ.level < b then v κ else 0, ⟨⟨fun i hi => ?_, fun k hk => ?_⟩,
      fun i => ?_⟩, .toLp 2 fun κ => if κ.level < b then 0 else v κ,
      ⟨⟨fun i hi => ?_, fun k hk => ?_⟩, fun i => ?_⟩, ?_⟩
    · by_cases h : i < b
      · simpa [FlowCoordinate.level, h] using h1 i (by omega)
      · simp [FlowCoordinate.level, h]
    · by_cases h : k.1 < b
      · simpa [FlowCoordinate.level, h] using h2 k (by omega)
      · simp [FlowCoordinate.level, h]
    · by_cases h : i < b <;> simp [FlowCoordinate.level, h, h3]
    · by_cases h : i < b
      · simp [FlowCoordinate.level, h]
      · rcases eq_or_ne i b with rfl | hne
        · simpa [FlowCoordinate.level] using h4
        · simpa [FlowCoordinate.level, h] using h1 i (by omega)
    · by_cases h : k.1 < b
      · simp [FlowCoordinate.level, h]
      · simpa [FlowCoordinate.level, h] using h2 k (by omega)
    · by_cases h : i < b <;> simp [FlowCoordinate.level, h, h3]
    · ext κ
      by_cases h : κ.level < b <;> simp [h]
  · rintro ⟨u, ⟨⟨h1, h2⟩, h3⟩, w, ⟨⟨h4, h5⟩, h6⟩, rfl⟩
    refine ⟨⟨⟨fun i hi => ?_, fun k hk => ?_⟩, fun i => add_nonneg (h3 i) (h6 i)⟩, ?_⟩
    · exact (congrArg₂ (· + ·) (h1 i (by omega)) (h4 i (by omega))).trans (add_zero 0)
    · exact (congrArg₂ (· + ·) (h2 k (by omega)) (h5 k (by omega))).trans (add_zero 0)
    · exact (congrArg₂ (· + ·) (h1 b (by omega)) (h4 b (by omega))).trans (add_zero 0)

/-- A quadrant spans the vector space with the same coordinates. -/
theorem mem_span_flowQuadrant (a b : ℕ) (v : FlowSpace d) :
    v ∈ Submodule.span ℝ (flowQuadrant d a b) ↔ v.IsBetween a b := by
  constructor
  · intro h
    induction h using Submodule.span_induction with
    | mem v h => exact h.1
    | zero => exact ⟨fun _ _ => rfl, fun _ _ => rfl⟩
    | add u w _ _ hu hw =>
      exact ⟨fun i hi => (congrArg₂ (· + ·) (hu.1 i hi) (hw.1 i hi)).trans (add_zero 0),
        fun k hk => (congrArg₂ (· + ·) (hu.2 k hk) (hw.2 k hk)).trans (add_zero 0)⟩
    | smul r u _ hu =>
      exact ⟨fun i hi => (congrArg (r * ·) (hu.1 i hi)).trans (mul_zero r),
        fun k hk => (congrArg (r * ·) (hu.2 k hk)).trans (mul_zero r)⟩
  · intro h
    have h1 : v = .toLp 2 (Sum.elim (fun i => max (v (.inl i)) 0) fun k => v (.inr k)) -
        .toLp 2 (Sum.elim (fun i => max (-v (.inl i)) 0) fun _ => 0) := by
      ext (i | k)
      · simp
      · simp
    rw [h1]
    refine Submodule.sub_mem _ (Submodule.subset_span ⟨⟨fun i hi => ?_, fun k hk => ?_⟩,
      fun i => ?_⟩) (Submodule.subset_span ⟨⟨fun i hi => ?_, fun k hk => ?_⟩, fun i => ?_⟩)
    · simp [h.1 i hi]
    · simp [h.2 k hk]
    · simp
    · simp [h.1 i hi]
    · simp
    · simp

end Published3.FlowQuadrantSanity
