import Canon.Lemmas.Links2.TriangleGluing.Examples
import Canon.Lemmas.Links2.TriangleGluing.MergeSphere
import Canon.Lemmas.Links2.TriangleGluing.MergeVertex
import Canon.Lemmas.Links2.TriangleGluing.Subdivide
import Canon.Published2.TriangleGluing.Merge

/-!
# Tests for the 3-1 move

* Three faces of a tetrahedron at a vertex merge to a triangle glued to the fourth face.
* The move can be performed exactly at the vertices at which three different triangles meet.
* It removes one vertex, three edges and two triangles, and a sphere remains a sphere.
* It undoes the 1-3 move.
-/

namespace Published2.TriangleGluing.MergeSanity

/-- Example. The move can be performed on the faces of a tetrahedron at its vertex `3`. They become
a triangle that is glued along its boundary to the fourth face, with corresponding vertices
together. -/
theorem exists_merge_tetrahedron :
    ∃ h : tetrahedron.CanMerge ![0, 1, 2] ![(finRotate 3)⁻¹, Equiv.swap 1 2, 1],
      ∀ k, (merge h).partner (none, k) = (some ⟨3, by decide⟩, k) ∧
        (merge h).vertexMap (none, k) = 1 := by
  let h : tetrahedron.CanMerge ![0, 1, 2] ![(finRotate 3)⁻¹, Equiv.swap 1 2, 1] :=
    ⟨by decide, by decide, by decide⟩
  have hk (k : Fin 3) : (merge h).partner (none, k) = (some ⟨3, by decide⟩, k) :=
    sideBefore_injective h.injective ((sideBefore_partner h _).trans (by revert k; decide))
  refine ⟨h, fun k => ⟨hk k, Equiv.ext fun a => ?_⟩⟩
  have h1 := vertexBefore_vertexMap h (none, k) a
  rw [hk] at h1
  exact h1.trans (by clear h1; revert k a; decide)

/-- Non-example. The move cannot be performed on a surface with two triangles. -/
theorem not_canMerge_pillow (t : Fin 3 → Bool) (e : Fin 3 → Equiv.Perm (Fin 3)) :
    ¬pillow.CanMerge t e := fun h =>
  absurd (Fintype.card_le_of_injective t h.injective) (by decide)

variable {τ : Type*} {g : TriangleGluing τ} {t : Fin 3 → τ} {e : Fin 3 → Equiv.Perm (Fin 3)}

/-- Property. The move can be performed at the vertices at which three different triangles meet:
there are three corners at the vertex, and they lie in different triangles. -/
theorem exists_canMerge_iff (v : g.Vertex) :
    (∃ t e, g.CanMerge t e ∧ g.vertexAt (t 0, e 0 0) = v) ↔
      g.degree v = 3 ∧ ∀ c d, g.vertexAt c = v → g.vertexAt d = v → c.1 = d.1 → c = d :=
  g.exists_canMerge_iff v

/-- Property. The vertices before the move are the inner point and the vertices after it. -/
theorem exists_vertexEquiv (h : g.CanMerge t e) : ∃ f : Option (merge h).Vertex ≃ g.Vertex,
    (∀ k, f none = g.vertexAt (t k, e k k)) ∧
      (∀ k a, k ≠ a → f ((merge h).vertexAt (none, a)) = g.vertexAt (t k, e k a)) ∧
        ∀ x a, f ((merge h).vertexAt (some x, a)) = g.vertexAt (x, a) :=
  ⟨h.vertexEquiv, h.vertexAt_centre 0, fun _ _ => h.vertexMk_vertexAt none,
    fun x a => h.vertexMk_vertexAt (some x) (i := a + 1) (by simp)⟩

/-- Property. The move removes one vertex, three edges and two triangles. -/
theorem card_eq [Finite τ] (h : g.CanMerge t e) :
    Nat.card g.Vertex = Nat.card (merge h).Vertex + 1 ∧
      Nat.card g.Edge = Nat.card (merge h).Edge + 3 ∧
      Nat.card τ = Nat.card (Option {x // x ∉ Set.range t}) + 2 :=
  h.card_eq

/-- Property. The surface is a sphere before the move exactly when it is one after it. -/
theorem isSphere_iff (h : g.CanMerge t e) : (merge h).IsSphere ↔ g.IsSphere :=
  h.isSphere_iff

/-- Property. If a triangle `x` is cut from an inner point into three triangles and these are
merged, then all sides are glued as in the beginning. -/
theorem merge_subdivide [DecidableEq τ] (x : τ)
    (s : Option {y : {y // y ≠ x} ⊕ Fin 3 // y ∉ Set.range Sum.inr} × Fin 3) :
    (mergedTriangle x ((merge (g.canMerge_subdivide x)).partner s).1,
        ((merge (g.canMerge_subdivide x)).partner s).2) = g.partner (mergedTriangle x s.1, s.2) ∧
      (merge (g.canMerge_subdivide x)).vertexMap s = g.vertexMap (mergedTriangle x s.1, s.2) :=
  g.merge_subdivide x s

end Published2.TriangleGluing.MergeSanity
