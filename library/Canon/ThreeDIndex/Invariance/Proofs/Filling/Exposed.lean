/-
The exposed and covering sides of the stacks of a layout.
-/
import Canon.ThreeDIndex.Invariance.Proofs.Filling.Layout

/-!
# Bridges of a layout, read at the tetrahedra

On a two-dimensional cell the sides exposed at the stages of the stack change by one flat
tetrahedron a stage, from the sides of the simplices below to sides that are glued to the
simplices above; the sides covering them change in the same way in the other direction. Solid
tetrahedra lie in their own cell only and flat ones are flat.

## Main results

* `SpineCalculus.Filling.IsLayout.carrier_succ`, `mem_stage_succ`: the sides exposed after a flip.
* `SpineCalculus.Filling.IsLayout.mate_carrier_old`, `mate_carrier_last`: what covers them.
* `SpineCalculus.Filling.IsLayout.coneDet_flat_eq_zero`: flat tetrahedra are flat.
* `SpineCalculus.Filling.IsLayout.eq_cell_of_verts_subset`: solid ones lie in one cell.
-/

noncomputable section

open Set Hyperbolic Hyperbolic.SiteCells

namespace SpineCalculus.Filling

variable {ι : Type*} [DecidableEq ι] {S : Sites ι} {L : Layout ι} (hL : IsLayout S L)
  {F : Finset ι} (hF : IsTwoCell S F)

namespace IsLayout

include hL

/-- Solid tetrahedra lie in their own cell only. -/
theorem eq_cell_of_verts_subset {A B s : Finset ι} (hA : IsCellSet S A) (hB : IsCellSet S B)
    (hs : s ∈ L.tri A) (hsB : s ⊆ B) : A = B := by
  have hT := hL.tri_isTriangulation A hA
  have hspan : Submodule.span ℝ (S.site '' s) = ⊤ := (hT.span_eq s hs).trans hA.span_eq_top
  have e : centre S B = centre S A := by
    refine sub_eq_zero.1 (EpsteinPenner.eq_zero_of_forall_polar_eq_zero fun z =>
      LinearMap.mem_ker.1 ?_)
    refine (Submodule.span_le.2 ?_ : Submodule.span ℝ (S.site '' s) ≤ _)
      (hspan.symm ▸ Submodule.mem_top)
    rintro _ ⟨a, ha, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, polar_comm, map_sub]
    exact sub_eq_zero.2
      ((hB.value_centre (hsB ha)).trans (hA.value_centre (hT.subset s hs ha)).symm)
  exact Finset.coe_injective (by rw [← hA.centre_spec.2, ← hB.centre_spec.2, e])

include hF

/-- **Four sites of a two-dimensional cell have determinant zero.** -/
theorem coneDet_flat_eq_zero {v : Fin 4 → ι} (hv : ∀ i, v i ∈ F) :
    coneDet (fun i => S.site (v i)) = 0 := by
  by_contra hne
  have hi := linearIndependent_of_coneDet_ne_zero hne
  have hle : Submodule.span ℝ (range fun i => S.site (v i)) ≤ Submodule.span ℝ (S.site '' F) := by
    refine Submodule.span_mono ?_
    rintro _ ⟨i, rfl⟩
    exact ⟨v i, hv i, rfl⟩
  have h := Submodule.finrank_mono hle
  rw [(hL.twoCell_spec hF).2.2.2.2, finrank_span_eq_card hi, Fintype.card_fin] at h
  omega

/-- The triangles exposed after a flip: the others and the two new ones. -/
theorem mem_stage_succ {k : ℕ} (hk : k < L.len F) {t : Finset ι} :
    t ∈ L.stage F (k + 1) ↔
      (t ∈ L.stage F k ∧ t ∉ oldPair (L.flip F k)) ∨ t ∈ newPair (L.flip F k) := by
  rw [(hL.isFlip F hF k hk).eq_union, Finset.mem_union, Finset.mem_sdiff]

/-- At the bottom the exposed sides are the sides of the simplices below along the cell. -/
theorem mem_stage_zero {t : Finset ι} {u : Node ι} :
    t ∈ L.stage F 0 ∧ L.IsCarrier F 0 t u ↔
      ∃ s ∈ L.tri (L.below F), t ⊆ s ∧ t ⊆ F ∧ t.card = 3 ∧ u = Sum.inl (L.below F, s) := by
  rw [hL.stage_zero F hF, hL.mem_faceTrace hF (hL.cells F hF).1, Layout.IsCarrier.eq_def]
  constructor
  · rintro ⟨⟨h1, h2, -⟩, s, hs, hts, hu⟩
    exact ⟨s, hs, hts, h1, h2, hu⟩
  · rintro ⟨s, hs, hts, h1, h2, hu⟩
    exact ⟨⟨h1, h2, s, hs, hts⟩, s, hs, hts, hu⟩

/-- **The carriers after a flip**: the new triangles are carried by the flat tetrahedron, the
others as before. -/
theorem carrier_succ {k : ℕ} (hk : k < L.len F) {t : Finset ι} {u : Node ι} :
    (t ∈ L.stage F (k + 1) ∧ L.IsCarrier F (k + 1) t u) ↔
      (t ∈ L.stage F k ∧ t ∉ oldPair (L.flip F k) ∧ L.IsCarrier F k t u) ∨
        (t ∈ newPair (L.flip F k) ∧ u = Sum.inr (F, k)) := by
  have hs := hL.isFlipSequence hF
  rw [Layout.IsCarrier.eq_def, Layout.IsCarrier.eq_def, hL.mem_stage_succ hF hk]
  constructor
  · rintro ⟨⟨ht, hno⟩ | hnew, hu⟩
    · rw [hs.owner_succ hk ht] at hu
      exact Or.inl ⟨ht, hno, hu⟩
    · rw [show owner (L.flip F) (k + 1) t = some k from if_pos hnew] at hu
      exact Or.inr ⟨hnew, hu⟩
  · rintro (⟨ht, hno, hu⟩ | ⟨hnew, hu⟩)
    · rw [hs.owner_succ hk ht]
      exact ⟨Or.inl ⟨ht, hno⟩, hu⟩
    · rw [show owner (L.flip F) (k + 1) t = some k from if_pos hnew]
      exact ⟨Or.inr hnew, hu⟩

/-- **A flat tetrahedron covers the two exposed sides on which it is laid.** -/
theorem mate_carrier_old {k : ℕ} (hk : k < L.len F) {t : Finset ι}
    (ht : t ∈ oldPair (L.flip F k)) {u : Node ι} (hu : L.IsCarrier F k t u) :
    L.Mate S u (Sum.inr (F, k)) t ∧ ∀ u', L.Mate S u u' t → u' = Sum.inr (F, k) := by
  have hm : L.Mate S u (Sum.inr (F, k)) t := Or.inl (.lay hF hk ht hu)
  obtain ⟨⟨h1, -, -⟩, h2, -, h3⟩ := hL.glued_spec (.lay hF hk ht hu)
  exact ⟨hm, fun u' h' => (hL.existsUnique_mate h1 h2 h3).unique h' hm⟩

/-- **The sides exposed last are covered by the simplices above.** -/
theorem mate_carrier_last {t : Finset ι} (ht : t ∈ L.stage F (L.len F)) {u : Node ι}
    (hu : L.IsCarrier F (L.len F) t u) :
    ∃ s ∈ L.tri (L.above F), t ⊆ s ∧ L.Mate S u (Sum.inl (L.above F, s)) t ∧
      ∀ u', L.Mate S u u' t → u' = Sum.inl (L.above F, s) := by
  have h := ht
  rw [hL.stage_len F hF, hL.mem_faceTrace hF (hL.cells F hF).2.1] at h
  obtain ⟨-, -, s, hs, hts⟩ := h
  have hm : L.Mate S u (Sum.inl (L.above F, s)) t := Or.inl (.cap hF ht hu hs hts)
  obtain ⟨⟨h1, -, -⟩, h2, -, h3⟩ := hL.glued_spec (.cap hF ht hu hs hts)
  exact ⟨s, hs, hts, hm, fun u' h' => (hL.existsUnique_mate h1 h2 h3).unique h' hm⟩

end IsLayout

end SpineCalculus.Filling
