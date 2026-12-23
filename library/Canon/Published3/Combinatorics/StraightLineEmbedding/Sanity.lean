import Canon.Published3.Combinatorics.StraightLineEmbedding
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.SimplicialComplex.Basic
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.Tactic.FinCases

/-!
# Tests for straight-line embeddings

A placement of the vertices is a straight-line embedding exactly when the vertices and edges form a
simplicial complex. Affinely independent points embed every graph; a square with both diagonals and
a point in the middle of an edge are no embeddings.
-/

namespace Published3.StraightLineEmbeddingTest

open Set

variable {V E : Type*} [AddCommGroup E] [Module ℝ E] {G : SimpleGraph V} {f : V → E}

theorem affineIndependent_pair {s : Finset E} {a b : E} (hab : a ≠ b) (h : (s : Set E) = {a, b}) :
    AffineIndependent ℝ ((↑) : s → E) := by
  have h2 := (affineIndependent_of_ne ℝ hab).range
  rw [show range ![a, b] = (s : Set E) by rw [h]; ext x; simp [eq_comm, or_comm]] at h2
  exact h2

theorem of_inter_subset (hf : Function.Injective f)
    (h : ∀ v w x y, (v = w ∨ G.Adj v w) → (x = y ∨ G.Adj x y) →
      convexHull ℝ (f '' {v, w}) ∩ convexHull ℝ (f '' {x, y}) ⊆
        convexHull ℝ (f '' ({v, w} ∩ {x, y}))) : IsStraightLineEmbedding G f := by
  refine ⟨hf, fun {u v w} hvw hu => ?_, fun {v w x y} hvw hxy hne p hp => ?_⟩
  · have h1 := h u u v w (.inl rfl) (.inr hvw)
      ⟨subset_convexHull ℝ _ (mem_image_of_mem f (mem_insert u _)),
        by rwa [image_pair, convexHull_pair]⟩
    obtain ⟨_, a, ⟨ha, ha'⟩, -⟩ := convexHull_nonempty_iff.1 ⟨_, h1⟩
    rw [pair_eq_singleton, mem_singleton_iff] at ha
    simpa [ha] using ha'
  · have h1 := h v w x y (.inr hvw) (.inr hxy) (by simpa [image_pair, convexHull_pair] using hp)
    have h2 : (({v, w} : Set V) ∩ {x, y}).Subsingleton := by
      rintro a ⟨ha, ha'⟩ b ⟨hb, hb'⟩
      by_contra hab
      exact hne (((Sym2.mem_and_mem_iff hab).1 ⟨by simpa using ha, by simpa using hb⟩).trans
        ((Sym2.mem_and_mem_iff hab).1 ⟨by simpa using ha', by simpa using hb'⟩).symm)
    rcases h2.eq_empty_or_singleton with h3 | ⟨a, h3⟩
    · simp [h3] at h1
    · rw [h3, image_singleton, convexHull_singleton] at h1
      rwa [h3, image_singleton]

/-- Property: vertices and edges of a straight-line embedding form a geometric simplicial complex,
and conversely. -/
theorem isStraightLineEmbedding_iff (hf : Function.Injective f) :
    IsStraightLineEmbedding G f ↔ ∃ K : Geometry.SimplicialComplex ℝ E, ∀ s : Finset E,
      s ∈ K.faces ↔ (∃ v, (s : Set E) = {f v}) ∨ ∃ v w, G.Adj v w ∧ (s : Set E) = {f v, f w} := by
  classical
  constructor
  · intro h
    refine ⟨{ faces := {s | (∃ v, (s : Set E) = {f v}) ∨
                ∃ v w, G.Adj v w ∧ (s : Set E) = {f v, f w}}
              isRelLowerSet_faces := ?_, indep := ?_, inter_subset_convexHull := ?_ },
      fun s => Iff.rfl⟩
    · rintro s (⟨v, hs⟩ | ⟨v, w, hvw, hs⟩)
      · refine ⟨Finset.coe_nonempty.1 (hs ▸ singleton_nonempty _), fun t hts ht => Or.inl ⟨v, ?_⟩⟩
        exact ((Finset.coe_nonempty.2 ht).subset_singleton_iff).1 (hs ▸ Finset.coe_subset.2 hts)
      · refine ⟨Finset.coe_nonempty.1 (hs ▸ insert_nonempty _ _), fun t hts ht => ?_⟩
        rcases subset_pair_iff_eq.1 (hs ▸ Finset.coe_subset.2 hts) with h1 | h1 | h1 | h1
        · exact absurd (Finset.coe_nonempty.2 ht) (by simp [h1])
        · exact Or.inl ⟨v, h1⟩
        · exact Or.inl ⟨w, h1⟩
        · exact Or.inr ⟨v, w, hvw, h1⟩
    · rintro s (⟨v, hs⟩ | ⟨v, w, hvw, hs⟩)
      · have : Subsingleton s := ⟨fun a b => Subtype.ext
          ((hs ▸ a.2 : a.1 ∈ ({f v} : Set E)).trans (hs ▸ b.2 : b.1 ∈ ({f v} : Set E)).symm)⟩
        exact affineIndependent_of_subsingleton ℝ _
      · exact affineIndependent_pair (hf.ne hvw.ne) hs
    · rintro s t (⟨u, hs⟩ | ⟨v, w, hvw, hs⟩) (⟨u', ht⟩ | ⟨x, y, hxy, ht⟩)
      · rw [hs, ht, convexHull_singleton, convexHull_singleton]
        exact subset_convexHull ℝ _
      · rw [hs, ht, convexHull_singleton, convexHull_pair]
        rintro p ⟨rfl, hp⟩
        refine subset_convexHull ℝ _ ⟨rfl, ?_⟩
        rcases h.eq_or_eq hxy hp with rfl | rfl <;> simp
      · rw [hs, ht, convexHull_singleton, convexHull_pair]
        rintro p ⟨hp, rfl⟩
        refine subset_convexHull ℝ _ ⟨?_, rfl⟩
        rcases h.eq_or_eq hvw hp with rfl | rfl <;> simp
      · rw [hs, ht, convexHull_pair, convexHull_pair]
        by_cases he : s(v, w) = s(x, y)
        · have : ({f v, f w} : Set E) = {f x, f y} := by
            rcases Sym2.eq_iff.1 he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            exacts [rfl, pair_comm _ _]
          rw [← this, inter_self, convexHull_pair]
          exact inter_subset_left
        · refine (h.inter_subset hvw hxy he).trans (Subset.trans ?_ (subset_convexHull ℝ _))
          rw [image_inter hf, image_pair, image_pair]
  · rintro ⟨K, hK⟩
    have he : ∀ v w, (v = w ∨ G.Adj v w) → ({f v, f w} : Finset E) ∈ K.faces := by
      rintro v w (rfl | h)
      exacts [(hK _).2 (Or.inl ⟨v, by simp⟩), (hK _).2 (Or.inr ⟨v, w, h, by simp⟩)]
    refine of_inter_subset hf fun v w x y h h' => ?_
    have := K.inter_subset_convexHull (he v w h) (he x y h')
    rwa [Finset.coe_pair, Finset.coe_pair, ← image_pair, ← image_pair, ← image_inter hf] at this

/-- Example: affinely independent points embed every graph. So three points of the plane that are
not on a line embed the triangle, and four points of space that are not in a plane embed the
complete graph. -/
theorem of_affineIndependent (hf : AffineIndependent ℝ f) (G : SimpleGraph V) :
    IsStraightLineEmbedding G f := by
  classical
  refine of_inter_subset hf.injective fun v w x y _ _ => ?_
  have h : AffineIndependent ℝ ((↑) : ({f v, f w, f x, f y} : Finset E) → E) := by
    refine hf.range.mono fun a ha => ?_
    simp only [Finset.coe_insert, Finset.coe_singleton, mem_insert_iff, mem_singleton_iff] at ha
    rcases ha with rfl | rfl | rfl | rfl <;> exact mem_range_self _
  have := h.convexHull_inter (t₁ := {f v, f w}) (t₂ := {f x, f y})
    (fun a => by simp; tauto) (fun a => by simp; tauto)
  rw [Finset.coe_pair, Finset.coe_pair, ← image_pair, ← image_pair,
    ← image_inter hf.injective] at this
  exact this.superset

/-- Non-example: the corners of a square do not embed the complete graph, since the diagonals cross.
-/
theorem not_isStraightLineEmbedding_square : ¬ IsStraightLineEmbedding (⊤ : SimpleGraph (Fin 4))
    (![(0, 0), (1, 0), (1, 1), (0, 1)] : Fin 4 → ℝ × ℝ) := fun h => by
  obtain ⟨a, ha, -⟩ := h.inter_subset (v := 0) (w := 2) (x := 1) (y := 3) (by simp) (by simp)
    (by decide) (show ((1 / 2, 1 / 2) : ℝ × ℝ) ∈ _ from
      ⟨⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by simp⟩,
        ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by simp⟩⟩)
  revert ha
  fin_cases a <;> simp

/-- Non-example: an edge may not pass through a vertex, even when no edge ends there. -/
theorem not_isStraightLineEmbedding_line :
    ¬ IsStraightLineEmbedding (SimpleGraph.fromEdgeSet {s((0 : Fin 3), 2)})
      (![0, 1, 2] : Fin 3 → ℝ) := fun h => by
  have := h.eq_or_eq (u := 1) (v := 0) (w := 2) (by simp)
    ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by simp⟩
  simp at this

end Published3.StraightLineEmbeddingTest
