/-
Tests for the height order on the ends of a tangle.
-/
import Canon.Lemmas.Links2.SurfaceTangle.HeightOrder
import Canon.Lemmas.Skein.TangleStates
import Canon.Lemmas.Skein.UTurnStates
import Canon.Published2.SurfaceTangle.HeightOrder
import Canon.Skein.HeightOrderState

/-!
# Tests for the height order

The height order is a strict partial order, and two different ends over one boundary edge are always
comparable.  The state of a tangle is increasing exactly when it increases in this order.

The upper end of the U-turn of the half-plane is above the lower one.  The two ends of an arc across
the strip lie over different edges, and neither is above the other.
-/

namespace Published2.HeightOrderSanity

open scoped Manifold ContDiff
open Set Skein SurfaceTangle

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  [IsManifold I ∞ S] {L : Type*}

/-- The height order is a strict partial order on the ends of a tangle. -/
theorem isStrictOrder_isAbove (T : SurfaceTangle I S L) : IsStrictOrder _ T.IsAbove where
  irrefl e h := by
    obtain ⟨p, rfl⟩ := ConnectedComponents.surjective_coe e
    exact lt_irrefl _ (h p p rfl rfl).2
  trans e f g h h' := by
    obtain ⟨q, rfl⟩ := ConnectedComponents.surjective_coe f
    intro p r hp hr
    have h1 := h p q hp rfl
    have h2 := h' q r rfl hr
    exact ⟨connectedComponentIn_eq h1.1 ▸ h2.1, h2.2.trans h1.2⟩

/-- Two different ends over the same boundary edge are comparable. -/
theorem isAbove_or_isAbove (T : SurfaceTangle I S L) {p q : ↥(T.1.1 ∩ Prod.fst ⁻¹' I.boundary S)}
    (hpq : ConnectedComponents.mk p ≠ ConnectedComponents.mk q)
    (hc : q.1.1 ∈ connectedComponentIn (I.boundary S) p.1.1) :
    T.IsAbove (ConnectedComponents.mk p) (ConnectedComponents.mk q) ∨
      T.IsAbove (ConnectedComponents.mk q) (ConnectedComponents.mk p) := by
  rw [isAbove_mk_iff, isAbove_mk_iff]
  rcases lt_trichotomy q.1.2 p.1.2 with h | h | h
  · exact .inl ⟨hpq, hc, h⟩
  · exact absurd (congrArg _ (Subtype.ext (eq_of_snd_eq T p.2.1 q.2.1 p.2.2 hc h.symm))) hpq
  · exact .inr ⟨hpq.symm, connectedComponentIn_eq hc ▸ mem_connectedComponentIn p.2.2, h⟩

/-- A state is increasing exactly when it increases in the height order. -/
theorem hasIncreasingState_iff [T2Space S] (T : SurfaceTangle I S ℤˣ) :
    StatedTangle.HasIncreasingState T ↔ ∀ p q : ↥(T.1.1 ∩ Prod.fst ⁻¹' I.boundary S),
      T.IsAbove (ConnectedComponents.mk p) (ConnectedComponents.mk q) →
        ∀ l l' : ℤˣ, p.1 ∈ T.1.2 l → q.1 ∈ T.1.2 l' → (l' : ℤ) ≤ l := by
  constructor
  · intro h p q hpq l l' hp hq
    obtain ⟨hc, hlt⟩ := hpq p q rfl rfl
    exact h l' l q.1 hq p.1 hp (connectedComponentIn_eq hc).symm hlt.le
  · intro h l l' p hp q hq hc hle
    have hb : ∀ l, ∀ p ∈ T.1.2 l, p ∈ T.1.1 ∩ Prod.fst ⁻¹' I.boundary S := fun l p hp =>
      ⟨(T.ends_subset_inter_boundary l hp).1, TangleStack.mem_boundary_prod_real_iff.1
        (T.ends_subset_inter_boundary l hp).2⟩
    have hqc : q.1 ∈ connectedComponentIn (I.boundary S) p.1 :=
      hc ▸ mem_connectedComponentIn (hb l' q hq).2
    by_cases hne : ConnectedComponents.mk (⟨q, hb l' q hq⟩ : ↥(T.1.1 ∩ Prod.fst ⁻¹' I.boundary S)) =
        ConnectedComponents.mk ⟨p, hb l p hp⟩
    · obtain ⟨l₀, -, hl₀⟩ := T.existsUnique_mem_ends (hb l' q hq).1
        (TangleStack.mem_boundary_prod_real_iff.2 (hb l' q hq).2)
      rw [hl₀ l ((mem_ends_iff_of_mk_eq hne l).2 hp), hl₀ l' hq]
    · rcases hle.lt_or_eq with hlt | he
      · exact h ⟨q, hb l' q hq⟩ ⟨p, hb l p hp⟩ (isAbove_mk_iff.2
          ⟨hne, hc ▸ mem_connectedComponentIn (hb l p hp).2, hlt⟩) l' l hq hp
      · exact absurd (congrArg _ (Subtype.ext
          (eq_of_snd_eq T (hb l p hp).1 (hb l' q hq).1 (hb l p hp).2 hqc he).symm)) hne

end General

section Examples

/-- The half-plane is a Hausdorff space. -/
local instance : T2Space (EuclideanHalfSpace 2) :=
  inferInstanceAs (T2Space {x : EuclideanSpace ℝ (Fin 2) // 0 ≤ x 0})

/-- In the U-turn of the half-plane, with heights from `2` to `0`, the first end is above the second
one. -/
theorem exists_isAbove_uTurn :
    ∃ p q : ↥((uTurnTangle 2 0 (by norm_num) false true).1.1 ∩
      Prod.fst ⁻¹' (𝓡∂ 2).boundary (EuclideanHalfSpace 2)),
      p.1 = (arch id 0, 2) ∧ q.1 = (arch id 1, 0) ∧
        IsAbove (uTurnTangle 2 0 (by norm_num) false true) (ConnectedComponents.mk p)
          (ConnectedComponents.mk q) := by
  have hb (t : ℝ) (ht : t = 0 ∨ t = 1) : arch id t ∈ (𝓡∂ 2).boundary (EuclideanHalfSpace 2) :=
    (arch_mem_boundary_iff id (by rcases ht with rfl | rfl <;> simp)).2 ht
  have hm (t : ℝ) (ht : t = 0 ∨ t = 1) : (arch id t, 2 + (0 - 2) * t) ∈
      (uTurnTangle 2 0 (by norm_num) false true).1.1 := by
    have ht' : t ∈ Icc (0 : ℝ) 1 := by rcases ht with rfl | rfl <;> simp
    rw [uTurnTangle_bands]
    obtain ⟨h0, h1⟩ := (eq_arch_iff id ht' _).1 rfl
    exact ⟨t, ht', h0, h1, by simp⟩
  refine ⟨⟨_, hm 0 (.inl rfl), hb 0 (.inl rfl)⟩, ⟨_, hm 1 (.inr rfl), hb 1 (.inr rfl)⟩, by simp,
    by simp, isAbove_mk_iff.2 ⟨fun h => ?_, ?_, ?_⟩⟩
  · have h1 := (mem_ends_iff_of_mk_eq h false).1 (by
      rw [uTurnTangle_ends]
      obtain ⟨h0, h1⟩ := (eq_arch_iff id (t := 0) (by simp) _).1 rfl
      exact ⟨by simpa using h0, .inl ⟨rfl, h1, by simp⟩⟩)
    rw [uTurnTangle_ends] at h1
    rcases h1.2 with ⟨-, e, -⟩ | ⟨e, -⟩
    · simp [arch_val_one] at e
    · exact absurd e (by decide)
  · rw [isPreconnected_boundary_halfPlane.connectedComponentIn (hb 0 (.inl rfl))]
    exact hb 1 (.inr rfl)
  · norm_num

/-- The two ends of an arc across the strip lie over different boundary edges and are not compared,
whatever their heights. -/
theorem exists_not_isAbove_strip (h₀ h₁ : ℝ) :
    ∃ p q : ↥((stripTangle h₀ h₁ 1 one_pos () ()).1.1 ∩
      Prod.fst ⁻¹' ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)),
      p.1 = (stripPath 0, h₀) ∧ q.1 = (stripPath 1, h₁) ∧
        ¬ IsAbove (stripTangle h₀ h₁ 1 one_pos () ()) (ConnectedComponents.mk p)
          (ConnectedComponents.mk q) := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
  refine ⟨⟨(stripPath 0, h₀), ?_, (stripPath_mem_boundary_iff h0).2 (.inl rfl)⟩,
    ⟨(stripPath 1, h₁), ?_, (stripPath_mem_boundary_iff h1).2 (.inr rfl)⟩, rfl, rfl, fun h => ?_⟩
  · rw [mem_stripTangle_bands, stripPath_fst_coe h0]
    exact ⟨rfl, by simp⟩
  · rw [mem_stripTangle_bands, stripPath_fst_coe h1]
    exact ⟨rfl, by simp⟩
  · exact connectedComponentIn_boundary_strip_ne
      (connectedComponentIn_eq (h _ _ rfl rfl).1)

end Examples

end Published2.HeightOrderSanity
