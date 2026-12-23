import Canon.Published3.Knot.SeifertCut
import Canon.Lemmas.Links3.Knot.DiscCollar
import Canon.Lemmas.Links3.Knot.StandardSeifertSurfaces
import Canon.Lemmas.Surface.TypeCompact

/-!
# Tests for cutting the complement of a link along a Seifert surface

* The complement of the round unknot, cut along the flat disc, consists of the complement of the
  disc, an open solid cylinder and its upper and lower half.  With the halves exchanged it does not.
* The complement of the unknot cannot be cut along the empty set.
* The four pieces are open.  The complement of the surface and the bicollar cover the complement
  of the link, and they meet in the two sides of the bicollar, which are disjoint.
-/

namespace Published3.SeifertCutSanity

open Knot
open scoped Manifold Topology

/-! ### The unknot -/

/-- The complement of the round unknot, cut along the flat disc with the upward normal, consists of
the complement of the disc, the open solid cylinder and its two halves. -/
theorem isSeifertCut_planeDisc :
    IsSeifertCut unknot planeDisc (fun _ => EuclideanSpace.single 2 1) planeDiscᶜ
      {x | x 0 ^ 2 + x 1 ^ 2 < 1} {x | x 0 ^ 2 + x 1 ^ 2 < 1 ∧ 0 < x 2}
      {x | x 0 ^ 2 + x 1 ^ 2 < 1 ∧ x 2 < 0} := by
  refine ⟨StandardSeifertSurfaces.isOrientedSurface_planeDisc, rfl,
    ⟨DiscCollar.bicollar, DiscCollar.range_bicollar.symm, (DiscCollar.bicollar_image (0 < ·)).symm,
      (DiscCollar.bicollar_image (· < 0)).symm⟩, ?_, fun x hx => ?_⟩
  · rw [carrier_unknot, Set.disjoint_left]
    exact fun x hx h => hx.ne h.1
  · obtain ⟨h2, h1⟩ := DiscCollar.mem_planeDisc_diff.1 hx
    filter_upwards [self_mem_nhdsWithin] with t ht
    simpa [h2] using And.intro h1 ht

/-- The upper half is the positive side: with the two halves exchanged the pieces are not those of
the complement cut along the disc. -/
theorem not_isSeifertCut_swap :
    ¬ IsSeifertCut unknot planeDisc (fun _ => EuclideanSpace.single 2 1) planeDiscᶜ
      {x | x 0 ^ 2 + x 1 ^ 2 < 1} {x | x 0 ^ 2 + x 1 ^ 2 < 1 ∧ x 2 < 0}
      {x | x 0 ^ 2 + x 1 ^ 2 < 1 ∧ 0 < x 2} := by
  intro h
  have h0 : (0 : EuclideanSpace ℝ (Fin 3)) ∈ planeDisc \ unknot.carrier :=
    DiscCollar.mem_planeDisc_diff.2 ⟨rfl, by simp⟩
  obtain ⟨t, ht, hpos⟩ := ((h.normal 0 h0).and self_mem_nhdsWithin).exists
  have h1 := ht.2
  simp at h1
  exact h1.not_gt hpos

/-- The first piece is not all of space. -/
theorem not_isSeifertCut_univ :
    ¬ IsSeifertCut unknot planeDisc (fun _ => EuclideanSpace.single 2 1) Set.univ
      {x | x 0 ^ 2 + x 1 ^ 2 < 1} {x | x 0 ^ 2 + x 1 ^ 2 < 1 ∧ 0 < x 2}
      {x | x 0 ^ 2 + x 1 ^ 2 < 1 ∧ x 2 < 0} := by
  intro h
  have h0 : (0 : EuclideanSpace ℝ (Fin 3)) ∈ planeDiscᶜ := h.complement ▸ Set.mem_univ _
  exact h0 zero_mem_planeDisc

/-- The empty set is no Seifert surface of the round unknot, so nothing can be cut along it. -/
theorem not_isSeifertCut_empty (ν : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) :
    ¬ IsSeifertCut unknot ∅ ν Set.univ ∅ ∅ ∅ := by
  intro h
  have hp : unknot 0 0 ∈ unknot.carrier := Set.mem_iUnion.2 ⟨0, Set.mem_range_self 0⟩
  exact mem_of_isSurfaceWithEdgeAt (h.isOrientedSurface.2.2.1 _ hp) hp

/-! ### The pieces in general -/

variable {n : ℕ} {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
  {F : Set (EuclideanSpace ℝ (Fin 3))} {ν : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
  {Y N P Q : Set (EuclideanSpace ℝ (Fin 3))}

/-- The four pieces are open. -/
theorem isOpen_pieces (h : IsSeifertCut L F ν Y N P Q) :
    IsOpen Y ∧ IsOpen N ∧ IsOpen P ∧ IsOpen Q := by
  obtain ⟨⟨⟨g, hg⟩, -⟩, rfl, ⟨c, rfl, rfl, rfl⟩, -, -⟩ := h
  have hc : CompactSpace F := hg.compactSpace
  exact ⟨(isCompact_iff_compactSpace.2 hc).isClosed.isOpen_compl, c.isOpenEmbedding.isOpen_range,
    c.isOpenEmbedding.isOpenMap _ (isOpen_lt continuous_const continuous_snd),
    c.isOpenEmbedding.isOpenMap _ (isOpen_lt continuous_snd continuous_const)⟩

/-- The complement of the surface and the bicollar cover the complement of the link. -/
theorem union_eq_compl (h : IsSeifertCut L F ν Y N P Q) : Y ∪ N = L.carrierᶜ := by
  obtain ⟨⟨-, -, hedge, -⟩, rfl, ⟨c, rfl, -⟩, hd, -⟩ := h
  ext x
  constructor
  · rintro (hx | hx) hL
    · exact hx (mem_of_isSurfaceWithEdgeAt (hedge x hL) hL)
    · exact Set.disjoint_left.1 hd hx hL
  · intro hx
    by_cases hF : x ∈ F
    · exact Or.inr ⟨(⟨x, hF, hx⟩, 0), c.zero _⟩
    · exact Or.inl hF

/-- They meet in the two sides of the bicollar, which are disjoint. -/
theorem inter_eq_union (h : IsSeifertCut L F ν Y N P Q) : Y ∩ N = P ∪ Q ∧ Disjoint P Q := by
  obtain ⟨-, rfl, ⟨c, rfl, rfl, rfl⟩, hd, -⟩ := h
  have hF : ∀ p, c.toFun p ∈ F → p.2 = 0 := fun p hp => by
    have h1 := c.zero ⟨c.toFun p, hp, Set.disjoint_left.1 hd ⟨p, rfl⟩⟩
    rw [← c.isOpenEmbedding.injective h1]
  refine ⟨?_, ?_⟩
  · ext x
    constructor
    · rintro ⟨hx, p, rfl⟩
      rcases lt_trichotomy p.2 0 with h | h | h
      · exact Or.inr ⟨p, h, rfl⟩
      · refine absurd ?_ hx
        rw [show p = (p.1, 0) from Prod.ext rfl h, c.zero]
        exact p.1.2.1
      · exact Or.inl ⟨p, h, rfl⟩
    · rintro (⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩)
      · exact ⟨fun h => (show 0 < p.2 from hp).ne' (hF p h), p, rfl⟩
      · exact ⟨fun h => (show p.2 < 0 from hp).ne (hF p h), p, rfl⟩
  · rw [Set.disjoint_image_iff c.isOpenEmbedding.injective, Set.disjoint_left]
    exact fun p (h1 : 0 < p.2) (h2 : p.2 < 0) => h1.not_gt h2

end Published3.SeifertCutSanity
