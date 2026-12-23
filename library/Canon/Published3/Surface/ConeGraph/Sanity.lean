/-
Tests for cones in a disc.
-/
import Canon.Lemmas.Links3.Surface.DiscWithTree
import Canon.Lemmas.Links3.Surface.SmallFlagSurface
import Canon.Published3.Surface.ConeGraph

namespace Published3.FlagSurface.ConeGraphSanity

open DiscWithTree

/-- The empty graph is the cone on no points. -/
theorem isCone_empty {Φ : Type*} [Finite Φ] (S : FlagSurface Φ) : S.IsCone ∅ :=
  Or.inl rfl

/-- A loop has two ends at its vertex. -/
theorem valence_loop (x : Bool × Bool) :
    SmallFlagSurface.loop.valence Set.univ (SmallFlagSurface.loop.cellOf 0 x) = 2 := by
  have h : ∀ y, SmallFlagSurface.loop.cellOf 0 y = SmallFlagSurface.loop.cellOf 0 x := fun y =>
    SmallFlagSurface.cellOf_loop (by decide) y x
  simp only [valence, h, Set.mem_univ, and_self]
  exact (ncard_image_pair _ fun _ => True).trans (by decide)

/-- The ends of the edges of the tree at the vertices. -/
theorem valence_tree (x : Fin 14 × Bool) :
    disc.valence (edges {0, 1, 2, 3, 4}) (disc.cellOf 0 x) = if vertex x < 4 then 1 else 3 := by
  refine (ncard_ends {0, 1, 2, 3, 4} x).trans ?_
  revert x
  decide +kernel

/-- When a connected part of the tree, or of the boundary, is a cone. -/
theorem isCone_edges_iff {Q : Finset (Fin 9)} {e : Fin 9} (he : e ∈ Q)
    (h : ∀ x, edge x ∈ Q → ∃ y z, edge y = edge x ∧ vertex y = vertex z ∧ edge z = e) :
    disc.IsCone (edges Q) ↔ (Finset.univ.filter fun n => ends Q n ≠ 0).card = Q.card + 1 ∧
      (∀ x, 5 ≤ edge x → edge x ∉ Q ∧ ends Q (vertex x) ≤ 1) ∧
      ∀ n m, ends Q n ≠ 0 ∧ ends Q n ≠ 2 ∧ 4 ≤ n → ends Q m ≠ 0 ∧ ends Q m ≠ 2 ∧ 4 ≤ m → n = m := by
  have hv : ∀ x, disc.valence (edges Q) (disc.cellOf 0 x) = ends Q (vertex x) := ncard_ends Q
  have hQ : edges Q ≠ ∅ := fun h0 => by
    have := ncard_edges Q
    rw [h0, Set.ncard_empty] at this
    exact Finset.card_ne_zero_of_mem he this.symm
  rw [IsCone, or_iff_right hQ, and_iff_right (subsingleton_of_touch he h), ncard_edges,
    ncard_vertices (q := fun n => ends Q n ≠ 0) fun x => by rw [hv],
    subsingleton_vertices_iff (q := fun n => ends Q n ≠ 0 ∧ ends Q n ≠ 2 ∧ 4 ≤ n) fun x => by
      rw [hv, forall_boundary_ne_iff]]
  simp only [mem_boundary, mem_edges, hv]

/-- **An arc** from the boundary to the boundary is the cone on its end points. -/
theorem isCone_arc : disc.IsCone (edges {0, 2, 4}) :=
  (isCone_edges_iff (e := 4) (by decide) (by decide +kernel)).2 (by decide +kernel)

/-- **Three arcs** that meet inside the disc are the cone on their end points. -/
theorem isCone_star : disc.IsCone (edges {0, 1, 2, 4}) :=
  (isCone_edges_iff (e := 4) (by decide) (by decide +kernel)).2 (by decide +kernel)

/-- **A tree with two branch points** is not a cone. -/
theorem not_isCone_tree : ¬ disc.IsCone (edges {0, 1, 2, 3, 4}) :=
  mt (isCone_edges_iff (e := 4) (by decide) (by decide +kernel)).1 (by decide +kernel)

/-- **A circle** is not a cone. -/
theorem not_isCone_loop : ¬ SmallFlagSurface.loop.IsCone Set.univ := by
  have : Subsingleton (SmallFlagSurface.loop.Cell 0) := ⟨by
    rintro ⟨x⟩ ⟨y⟩
    exact SmallFlagSurface.cellOf_loop (by decide) x y⟩
  have hne : (Set.univ : Set (SmallFlagSurface.loop.Cell 1)).Nonempty :=
    ⟨SmallFlagSurface.loop.cellOf 1 (true, true), trivial⟩
  rintro (h | ⟨-, h, -⟩)
  · exact hne.ne_empty h
  · have := (Set.ncard_pos (Set.toFinite _)).2 hne
    have := Set.ncard_le_one_of_subsingleton {v | SmallFlagSurface.loop.valence Set.univ v ≠ 0}
    omega

/-- An arc on the boundary is not a cone. -/
theorem not_isCone_boundary : ¬ disc.IsCone (edges {5}) :=
  mt (isCone_edges_iff (e := 5) (by decide) (by decide +kernel)).1 (by decide +kernel)

end Published3.FlagSurface.ConeGraphSanity
