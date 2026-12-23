import Canon.Lemmas.Triangulation.Realization
import Canon.Published2.TriangulatedSpace.Simplex
import Canon.Triangulation.TwistedBoundary

/-!
# Tests for the simplices of a triangulated space as maps

* the image of the characteristic map is the closed simplex in the space, the map is an embedding,
  and it restricts to the characteristic maps of the faces;
* a linear singular simplex has the vertices of its list, its faces are linear, with the vertices
  in increasing order it is the singular simplex of the library, and with one vertex repeated it is
  constant.
-/

namespace Published2.TriangulatedSpace.Tests

open AbstractSimplicialComplex

variable {X : Type*} [TopologicalSpace X] (T : TriangulationB X) {s : Finset (Fin T.numVertices)}

section Characteristic

/-- The image of the characteristic map is the closed simplex. -/
theorem range_characteristicMap (hs : s ∈ T.complex.faces) :
    Set.range (characteristicMap T hs) = T.simplex s := by
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    exact ⟨_, y.2, rfl⟩
  · rintro ⟨y, hy, rfl⟩
    exact ⟨⟨y, hy⟩, rfl⟩

/-- The characteristic map is an embedding. -/
theorem isEmbedding_characteristicMap (hs : s ∈ T.complex.faces) :
    Topology.IsEmbedding (characteristicMap T hs) :=
  T.toHomeomorph.isEmbedding.comp (.inclusion (Set.subset_biUnion_of_mem hs))

/-- The characteristic map restricts to the characteristic map of a face. -/
theorem characteristicMap_inclusion {t : Finset (Fin T.numVertices)} (hs : s ∈ T.complex.faces)
    (ht : t ∈ T.complex.faces) (h : s ⊆ t) (x : closedFace s) :
    characteristicMap T ht (Set.inclusion (closedFace_mono h) x) = characteristicMap T hs x :=
  rfl

end Characteristic

section Linear

variable {n : ℕ} {v : Fin (n + 1) → Fin T.numVertices}

/-- The linear simplex carries the vertex `i` to the vertex `v i` of the triangulation. -/
theorem linearSimplex_vertex (hs : s ∈ T.complex.faces) (hv : ∀ i, v i ∈ s) (i : Fin (n + 1)) :
    linearSimplex T hs v hv (stdSimplex.vertex i) = T.vertex (v i) := by
  refine congrArg T.toHomeomorph (Subtype.ext ?_)
  rw [coe_vertex]
  exact congrArg Subtype.val (stdSimplex.map_vertex v i)

/-- The restriction of a linear simplex to a face, or its composite with any other map given by the
vertices, is the linear simplex of the new list of vertices. -/
theorem linearSimplex_map (hs : s ∈ T.complex.faces) (hv : ∀ i, v i ∈ s) {m : ℕ}
    (f : Fin (m + 1) → Fin (n + 1)) (t : stdSimplex ℝ (Fin (m + 1))) :
    linearSimplex T hs v hv (stdSimplex.map f t) =
      linearSimplex T hs (v ∘ f) (fun i => hv (f i)) t :=
  congrArg T.toHomeomorph (Subtype.ext (congrArg (fun p : stdSimplex ℝ (Fin T.numVertices) =>
    (p : Fin T.numVertices → ℝ)) (stdSimplex.map_comp_apply f v t)))

/-- With its vertices in increasing order, a simplex of the triangulation is the singular simplex of
the library. -/
theorem toSingular_eq_linearSimplex (s : T.Simplex n) :
    s.toSingular = linearSimplex T s.2.1 s.vertex (Finset.orderEmbOfFin_mem _ _) :=
  rfl

/-- The linear simplex with all vertices equal is constant. -/
theorem linearSimplex_const (w : Fin T.numVertices) (t : stdSimplex ℝ (Fin (n + 1))) :
    linearSimplex T (T.complex.singleton_mem w) (fun _ => w)
      (fun _ => Finset.mem_singleton_self w) t = T.vertex w := by
  have h : stdSimplex.map (fun _ => 0 : Fin (n + 1) → Fin 1) t = stdSimplex.vertex 0 :=
    Subsingleton.elim _ _
  refine .trans ?_ (linearSimplex_vertex (v := fun _ : Fin 1 => w) T (T.complex.singleton_mem w)
    (fun _ => Finset.mem_singleton_self w) 0)
  rw [← h, linearSimplex_map]
  rfl

end Linear

end Published2.TriangulatedSpace.Tests
