import Canon.Lemmas.Links3.PolyhedralGluing.BoundaryVertex
import Canon.Lemmas.Links3.PolyhedralGluing.CutVertex

/-!
# Cutting a manifold with a boundary pattern

Cut a 3-manifold with a boundary pattern along a properly embedded surface.  The pieces of the old
pattern and the boundary curves of the two copies of the surface form a boundary pattern again.  So
one can go on to cut, as in a hierarchy, and keep a record of all surfaces.

## Main definitions

* `Published3.PatternedGluing.cut`: the polyhedra cut along the surface, with the new boundary
  pattern.
-/

namespace Published3.PatternedGluing

open PolyhedralGluing Surface CutSide

variable {D : Type*} [Finite D] {G : PatternedGluing D} {S : G.Surface}

private theorem isBoundaryEdge_segment {x : Place S.count} (h : G.IsBoundaryEdge x.1) :
    (G.toPolyhedralGluing.cut S).IsBoundaryEdge (segment x) := by
  obtain ⟨s, hs, h⟩ := h
  have step : ∀ g ∈ ({G.flip, G.glue} : Set (Equiv.Perm D)), ∀ x : Place S.count,
      ∃ t ∈ Subgroup.closure {(G.toPolyhedralGluing.cut S).flip, (G.toPolyhedralGluing.cut S).glue},
        ∃ y : Place S.count, y.1 = g x.1 ∧ t (segment x) = segment y := by
    rintro g (rfl | rfl) x
    · exact ⟨_, Subgroup.subset_closure (Or.inl rfl), _, rfl, rfl⟩
    · refine ⟨_, Subgroup.subset_closure (Or.inr rfl), ?_⟩
      by_cases h : G.glue x.1 = x.1
      exacts [⟨x, h.symm, if_pos h⟩, ⟨_, rfl, if_neg h⟩]
  have inv : ∀ g ∈ ({G.flip, G.glue} : Set (Equiv.Perm D)), g⁻¹ = g := by
    rintro g (rfl | rfl)
    exacts [inv_eq_of_mul_eq_one_left (Equiv.ext G.flip_flip),
      inv_eq_of_mul_eq_one_left (Equiv.ext G.glue_glue)]
  induction hs using Subgroup.closure_induction_right generalizing x with
  | one => exact ⟨1, one_mem _, if_pos h⟩
  | mul_right s _ g hg ih =>
    obtain ⟨t, ht, y, hy, hxy⟩ := step g hg x
    obtain ⟨t', ht', h'⟩ := ih (x := y) (hy ▸ h)
    exact ⟨t' * t, mul_mem ht' ht, by rwa [Equiv.Perm.mul_apply, hxy]⟩
  | mul_inv_cancel s _ g hg ih =>
    obtain ⟨t, ht, y, hy, hxy⟩ := step g hg x
    obtain ⟨t', ht', h'⟩ := ih (x := y) (hy ▸ inv g hg ▸ h)
    exact ⟨t' * t, mul_mem ht' ht, by rwa [Equiv.Perm.mul_apply, hxy]⟩

/-- A gluing of polyhedra with a boundary pattern **cut along a surface** `S`.  The new boundary
pattern consists of the pieces of the old one and of the boundary curves of the two copies of `S`:
every arc of `S` in the boundary leaves an edge on each of its two sides.  Its vertices are those of
the old pattern and the ends of its edges.

See more: standard notion (Lackenby, Algorithms in 3-manifold theory, arXiv:2002.02179, §10, paragraph after
Theorem 10.7; Definition 10.5; Canary, McCullough, Homotopy Equivalences of 3-Manifolds and
Deformation Theory of Kleinian Groups; Purcell, Hyperbolic Knot Theory, arXiv:2002.12652) -/
noncomputable def cut (G : PatternedGluing D) (S : G.Surface) : PatternedGluing S.CutSide :=
  let P := G.toPolyhedralGluing.cut S
  let edges : Set S.CutSide := {u | (∃ x : Place S.count, x.1 ∈ G.pattern ∧ u = segment x) ∨
    ∃ p : Crossing S.count, G.glue p.1 = p.1 ∧ (u = arc p ∨ u = disc p)}
  have isBoundaryEdge : ∀ u ∈ edges, P.IsBoundaryEdge u := by
    rintro _ (⟨x, hx, rfl⟩ | ⟨p, hp, rfl | rfl⟩)
    · exact isBoundaryEdge_segment (G.isBoundaryEdge hx)
    · exact ⟨1, one_mem _, if_pos hp⟩
    · exact ⟨1, one_mem _, rfl⟩
  { toPolyhedralGluing := P
    pattern := edges
    patternVertices := {v | (∃ d, G.vertexOf d ∈ G.patternVertices ∧
      P.vertexOf (segment ⟨d, 0⟩) = v) ∨ ∃ u ∈ edges, P.vertexOf u = v}
    flip_mem_pattern := by
      rintro _ (⟨x, hx, rfl⟩ | ⟨p, hp, rfl | rfl⟩)
      · exact Or.inl ⟨_, G.flip_mem_pattern hx, rfl⟩
      · exact Or.inr ⟨p, hp, Or.inr rfl⟩
      · exact Or.inr ⟨p, hp, Or.inl rfl⟩
    glue_mem_pattern := by
      rintro _ (⟨x, hx, rfl⟩ | ⟨p, hp, rfl | rfl⟩)
      · by_cases h : G.glue x.1 = x.1
        · exact Or.inl ⟨x, hx, if_pos h⟩
        · exact Or.inl ⟨_, G.glue_mem_pattern hx, if_neg h⟩
      · exact Or.inr ⟨p, hp, Or.inl (if_pos hp)⟩
      · exact Or.inr ⟨p, hp, Or.inr rfl⟩
    isBoundaryEdge := isBoundaryEdge _
    vertexOf_mem := fun hu => Or.inr ⟨_, hu, rfl⟩
    exists_glue_eq := by
      rintro _ (⟨d, hd, rfl⟩ | ⟨u, hu, rfl⟩)
      · obtain ⟨e, he, h⟩ := G.exists_glue_eq hd
        exact ⟨segment ⟨e, 0⟩, if_pos he, vertexOf_segment_eq S h⟩
      · exact (isBoundaryEdge u hu).exists_glue_eq }

end Published3.PatternedGluing
