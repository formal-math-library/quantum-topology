import Canon.Lemmas.Links2.SuturedManifold.Collar
import Canon.Published2.SuturedManifold.Parts
import Canon.Sutured.Basic.Sanity

/-!
# Tests for the sutures and the closed parts of the boundary

In every sutured manifold the two parts are compact, they meet exactly in the sutures, and together
with the toral components they make up the boundary. Removing the open annuli gives back `R₊` and
`R₋`. For the ball with one suture along the equator the parts are the two closed hemispheres.
-/

namespace Published2.SuturedManifold.Test

open scoped Manifold ContDiff
open Set Sutured.Test

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  (γ : Sutured.SuturedManifold o)

theorem collar_mem_positivePart (i : Fin γ.numAnnuli) (p : Circle × ℝ) :
    γ.collar i p ∈ positivePart γ ↔ 0 ≤ p.2 := by
  rw [positivePart, collar_mem_rPlus_union_iff, mem_Icc]
  constructor
  · rintro (h | h)
    exacts [zero_le_one.trans h, h.1]
  · intro h
    rcases le_total 1 p.2 with h' | h'
    exacts [.inl h', .inr ⟨h, h'⟩]

theorem collar_mem_negativePart (i : Fin γ.numAnnuli) (p : Circle × ℝ) :
    γ.collar i p ∈ negativePart γ ↔ p.2 ≤ 0 := by
  rw [negativePart, collar_mem_rMinus_union_iff, mem_Icc]
  constructor
  · rintro (h | h)
    exacts [h.trans (by norm_num), h.2]
  · intro h
    rcases le_total p.2 (-1) with h' | h'
    exacts [.inl h', .inr ⟨h', h⟩]

theorem mem_sutures_iff_exists (x : M) :
    x ∈ sutures γ ↔ ∃ (i : Fin γ.numAnnuli) (z : Circle), γ.collar i (z, 0) = x := by
  simp only [sutures, mem_iUnion, mem_range, Sutured.SuturedManifold.suture]

theorem positivePart_inter_negativePart : positivePart γ ∩ negativePart γ = sutures γ := by
  ext x
  rw [mem_sutures_iff_exists]
  constructor
  · rintro ⟨h1, h2⟩
    have hcollar : ∃ i p, γ.collar i p = x := by
      rcases h1 with h1 | h1
      · rcases h2 with h2 | h2
        · exact (γ.disjoint_rPlus_rMinus.le_bot ⟨h1, h2⟩).elim
        · obtain ⟨i, p, -, rfl⟩ := mem_iUnion.1 h2
          exact ⟨i, p, rfl⟩
      · obtain ⟨i, p, -, rfl⟩ := mem_iUnion.1 h1
        exact ⟨i, p, rfl⟩
    obtain ⟨i, p, rfl⟩ := hcollar
    rw [collar_mem_positivePart] at h1
    rw [collar_mem_negativePart] at h2
    exact ⟨i, p.1, by rw [← le_antisymm h2 h1]⟩
  · rintro ⟨i, z, rfl⟩
    exact ⟨(collar_mem_positivePart γ i _).2 le_rfl, (collar_mem_negativePart γ i _).2 le_rfl⟩

theorem positivePart_union_negativePart :
    positivePart γ ∪ negativePart γ ∪ γ.tori = (𝓡∂ 3).boundary M := by
  rw [γ.boundary_eq]
  ext x
  constructor
  · rintro ((h | h) | h)
    · rcases h with h | h
      · exact .inl (.inl (.inl h))
      · obtain ⟨i, p, hp, rfl⟩ := mem_iUnion.1 h
        rcases hp.2.lt_or_eq with h' | h'
        · exact .inr (mem_iUnion.2 ⟨i, p, ⟨by linarith [hp.1], h'⟩, rfl⟩)
        · exact .inl (.inl (.inl ((γ.mem_rPlus_iff i p).2 h'.ge)))
    · rcases h with h | h
      · exact .inl (.inl (.inr h))
      · obtain ⟨i, p, hp, rfl⟩ := mem_iUnion.1 h
        rcases hp.1.lt_or_eq with h' | h'
        · exact .inr (mem_iUnion.2 ⟨i, p, ⟨h', by linarith [hp.2]⟩, rfl⟩)
        · exact .inl (.inl (.inr ((γ.mem_rMinus_iff i p).2 h'.ge)))
    · exact .inl (.inr h)
  · rintro (((h | h) | h) | h)
    · exact .inl (.inl (.inl h))
    · exact .inl (.inr (.inl h))
    · exact .inr h
    · obtain ⟨i, p, -, rfl⟩ := mem_iUnion.1 h
      rcases le_total 0 p.2 with h' | h'
      exacts [.inl (.inl ((collar_mem_positivePart γ i p).2 h')),
        .inl (.inr ((collar_mem_negativePart γ i p).2 h'))]

theorem isCompact_halfAnnuli (a b : ℝ) :
    IsCompact (⋃ i, γ.collar i '' {p | p.2 ∈ Icc a b}) := by
  refine isCompact_iUnion fun i => IsCompact.image ?_ (γ.collar_isEmbedding i).continuous
  have : {p : Circle × ℝ | p.2 ∈ Icc a b} = univ ×ˢ Icc a b := by ext; simp
  rw [this]
  exact isCompact_univ.prod isCompact_Icc

theorem isCompact_positivePart : IsCompact (positivePart γ) :=
  γ.isClosed_rPlus.isCompact.union (isCompact_halfAnnuli γ 0 1)

theorem isCompact_negativePart : IsCompact (negativePart γ) :=
  γ.isClosed_rMinus.isCompact.union (isCompact_halfAnnuli γ (-1) 0)

theorem positivePart_diff_annuli :
    positivePart γ \ (⋃ i, γ.collar i '' {p | p.2 ∈ Ioo (-1 : ℝ) 1}) = γ.rPlus := by
  ext x
  constructor
  · rintro ⟨h | h, h'⟩
    · exact h
    · obtain ⟨i, p, hp, rfl⟩ := mem_iUnion.1 h
      rw [collar_mem_iUnion_iff γ i p] at h'
      exact (γ.mem_rPlus_iff i p).2 (le_of_not_gt fun h1 => h' ⟨by linarith [hp.1], h1⟩)
  · refine fun h => ⟨.inl h, fun h' => ?_⟩
    obtain ⟨i, p, hp, rfl⟩ := mem_iUnion.1 h'
    exact hp.2.not_ge ((γ.mem_rPlus_iff i p).1 h)

theorem negativePart_diff_annuli :
    negativePart γ \ (⋃ i, γ.collar i '' {p | p.2 ∈ Ioo (-1 : ℝ) 1}) = γ.rMinus := by
  ext x
  constructor
  · rintro ⟨h | h, h'⟩
    · exact h
    · obtain ⟨i, p, hp, rfl⟩ := mem_iUnion.1 h
      rw [collar_mem_iUnion_iff γ i p] at h'
      exact (γ.mem_rMinus_iff i p).2 (le_of_not_gt fun h1 => h' ⟨h1, by linarith [hp.2]⟩)
  · refine fun h => ⟨.inl h, fun h' => ?_⟩
    obtain ⟨i, p, hp, rfl⟩ := mem_iUnion.1 h'
    exact hp.1.not_ge ((γ.mem_rMinus_iff i p).1 h)

/-! ### The ball with one suture -/

theorem mem_sphere_cases {x : Manifold.ClosedBall 3} (hx : ‖x.val‖ = 1) :
    (x ∈ cap 1 ∧ 0 < x.val 2) ∨ (x ∈ cap (-1) ∧ x.val 2 < 0) ∨
      ∃ p : Circle × ℝ, band p = x ∧ (0 ≤ x.val 2 ↔ 0 ≤ p.2) ∧ (x.val 2 ≤ 0 ↔ p.2 ≤ 0) := by
  have hpos : (0 : ℝ) < (Real.sqrt 2)⁻¹ := by positivity
  by_cases h : |x.val 2| < (Real.sqrt 2)⁻¹
  · obtain ⟨p, -, rfl⟩ := exists_band_eq hx h
    refine .inr (.inr ⟨p, rfl, ?_, ?_⟩)
    · show 0 ≤ bandPoint p 2 ↔ _
      rw [bandPoint_apply_two, le_div_iff₀ (by positivity), zero_mul]
    · show bandPoint p 2 ≤ 0 ↔ _
      rw [bandPoint_apply_two, div_le_iff₀ (by positivity), zero_mul]
  · rcases le_abs.1 (not_lt.1 h) with h' | h'
    · exact .inl ⟨⟨hx, by simpa using h'⟩, hpos.trans_le h'⟩
    · exact .inr (.inl ⟨⟨hx, by simpa using h'⟩, by linarith⟩)

theorem positivePart_ballSutured :
    positivePart ballSutured = {x | ‖x.val‖ = 1 ∧ 0 ≤ x.val 2} := by
  ext x
  have key : ∀ p, band p ∈ positivePart ballSutured ↔ 0 ≤ p.2 :=
    fun p => collar_mem_positivePart ballSutured (0 : Fin 1) p
  constructor
  · intro h
    have hx : ‖x.val‖ = 1 := by
      have : x ∈ (𝓡∂ 3).boundary (Manifold.ClosedBall 3) :=
        (positivePart_union_negativePart ballSutured) ▸ .inl (.inl h)
      rwa [Manifold.ClosedBall.boundary_eq] at this
    refine ⟨hx, ?_⟩
    rcases mem_sphere_cases hx with ⟨-, h'⟩ | ⟨h1, h2⟩ | ⟨p, rfl, hp, -⟩
    · exact h'.le
    · have h3 : x ∈ sutures ballSutured :=
        (positivePart_inter_negativePart ballSutured) ▸ ⟨h, .inl h1⟩
      obtain ⟨i, z, rfl⟩ := (mem_sutures_iff_exists _ _).1 h3
      have : bandPoint (z, 0) 2 < 0 := h2
      rw [bandPoint_apply_two] at this
      norm_num at this
    · exact hp.2 ((key p).1 h)
  · rintro ⟨hx, h⟩
    rcases mem_sphere_cases hx with ⟨h', -⟩ | ⟨-, h2⟩ | ⟨p, rfl, hp, -⟩
    · exact .inl h'
    · exact (h2.not_ge h).elim
    · exact (key p).2 (hp.1 h)

theorem sutures_ballSutured : sutures ballSutured = {x | ‖x.val‖ = 1 ∧ x.val 2 = 0} := by
  ext x
  rw [mem_sutures_iff_exists]
  constructor
  · rintro ⟨i, z, rfl⟩
    refine ⟨norm_bandPoint _, ?_⟩
    show bandPoint (z, 0) 2 = 0
    rw [bandPoint_apply_two, zero_div]
  · rintro ⟨hx, h⟩
    rcases mem_sphere_cases hx with ⟨-, h'⟩ | ⟨-, h'⟩ | ⟨p, rfl, h1, h2⟩
    · exact (h'.ne' h).elim
    · exact (h'.ne h).elim
    · exact ⟨(0 : Fin 1), p.1, by rw [le_antisymm (h1.1 h.ge) (h2.1 h.le)]; rfl⟩

/-- In a sutured manifold with sutures, the positive and the negative part have only the sutures in
common. -/
theorem exists_positivePart_inter_negativePart :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : ChartedSpace (EuclideanHalfSpace 3) X)
      (_ : IsManifold (𝓡∂ 3) ∞ X) (_ : CompactSpace X) (_ : T2Space X)
      (o : Manifold.Orientation (𝓡∂ 3) X) (γ : Sutured.SuturedManifold o),
      (sutures γ).Nonempty ∧ positivePart γ ∩ negativePart γ = sutures γ :=
  ⟨_, _, _, inferInstance, inferInstance, inferInstance, _, ballSutured,
    ⟨_, (mem_sutures_iff_exists _ _).2 ⟨(0 : Fin 1), 1, rfl⟩⟩,
    positivePart_inter_negativePart _⟩

end Published2.SuturedManifold.Test
