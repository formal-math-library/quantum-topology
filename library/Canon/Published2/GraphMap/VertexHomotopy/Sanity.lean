import Canon.Lemmas.Links2.Graph.Examples
import Canon.Lemmas.Links2.Graph.GraphMap
import Canon.Published2.GraphMap.VertexHomotopy

/-!
# Tests for sliding the image of a vertex

* The old image of an edge is the new one, with the edge along which the vertex slides in front of
  it or behind it when the vertex is an end of the edge.
* Sliding is a homotopy: the holonomies along the images of the edges change by a gauge
  transformation.
* Sliding one end of a segment along the segment contracts it to the other end.
-/

namespace Published2.GraphMap.VertexHomotopySanity

variable {V L W K : Type} {Γ : LinkGraph V L} {Δ : LinkGraph W K}

open Classical in
/-- The old image of an edge in terms of the new one. -/
theorem onEdge_eq (f : GraphMap Γ Δ) (v : V) (h : K)
    (hf : Δ.source h = f.onVertex v ∧ ∀ e, Γ.source e = v → (f.onEdge e).head? = some h) (e : L) :
    f.onEdge e = (if Γ.source e = v then [h] else []) ++ (f.slideVertex v h hf).onEdge e ++
      if Γ.target e = v then [Δ.reverse h] else [] := by
  have h1 : ∀ e, Γ.source e = v → ∃ p, f.onEdge e = h :: p := fun e he =>
    List.head?_eq_some_iff.1 (hf.2 e he)
  have h2 : ∀ e, Γ.target e = v → ∃ p, f.onEdge e = p ++ [Δ.reverse h] := fun e he => by
    obtain ⟨p, hp⟩ := h1 (Γ.reverse e) ((Graph.source_reverse Γ e).trans he)
    refine ⟨Graph.inverse Δ p, ?_⟩
    rw [← Graph.inverse_cons, ← hp, f.onEdge_reverse, Graph.inverse_inverse]
  unfold slideVertex
  dsimp only
  split_ifs with hs ht ht
  · obtain ⟨p, hp⟩ := h1 e hs
    obtain ⟨q, hq⟩ := h2 e ht
    rw [hp] at hq ⊢
    rcases List.cons_eq_append_iff.1 hq with ⟨-, hq⟩ | ⟨r, -, rfl⟩
    · exact absurd (List.cons.inj hq).1 (Δ.reverse_ne h)
    · simp
  · obtain ⟨p, hp⟩ := h1 e hs
    simp [hp]
  · obtain ⟨p, hp⟩ := h2 e ht
    simp [hp]
  · simp

open Classical in
/-- Sliding is a homotopy.  Let elements `U k` of a group be given on the oriented edges `k`,
inverse to each other for the two directions of an edge.  The products of these elements along the
images of the edges change by the gauge transformation with the value `U h` at `v` when the image
of `v` slides along `h`. -/
theorem prod_slideVertex {G : Type} [Group G] (f : GraphMap Γ Δ) (v : V) (h : K)
    (hf : Δ.source h = f.onVertex v ∧ ∀ e, Γ.source e = v → (f.onEdge e).head? = some h)
    (U : K → G) (hU : Δ.IsGraphConnection U) (e : L) :
    (((f.slideVertex v h hf).onEdge e).map U).prod =
      Γ.gaugeTransform (fun x => if x = v then U h else 1)
        (fun e => ((f.onEdge e).map U).prod) e := by
  have hr : U (Δ.reverse h) = (U h)⁻¹ := eq_inv_of_mul_eq_one_right (hU h).1
  rw [LinkGraph.gaugeTransform, onEdge_eq f v h hf e]
  split_ifs <;> simp [hr]

/-- Example. When the end `false` of a segment slides along the segment, the identity becomes the
constant map to the other end. -/
theorem slideVertex_segment (hf : Graph.segment.source true = (id Graph.segment).onVertex false ∧
    ∀ e, Graph.segment.source e = false → ((id Graph.segment).onEdge e).head? = some true) :
    (id Graph.segment).slideVertex false true hf =
      ⟨fun _ => true, fun _ => [], fun _ => rfl, fun _ => rfl⟩ := by
  ext x
  · cases x <;> simp [slideVertex, id, Graph.segment]
  · cases x <;> simp [slideVertex, id, Graph.segment, LinkGraph.source]

end Published2.GraphMap.VertexHomotopySanity
