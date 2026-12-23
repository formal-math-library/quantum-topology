import Canon.Published2.Pseudomanifold.Boundary
import Canon.AlgebraicTopology.Manifold.RationalHomology
import Canon.Topology.PiecewiseLinear.CombinatorialManifold.Boundary
import Mathlib.Data.Fintype.Powerset

/-!
# Tests for the boundary and the interior simplices of a pseudomanifold

The tests compute the boundary and the interior simplices of a path, of a triangle, of two
triangles with a common edge, of a disc made of three triangles around a vertex, of the surface of
a tetrahedron and of a solid tetrahedron. Then come the first properties: the boundary is spanned
by simplices of dimension `n - 1`, no simplex of dimension `n` lies in it, and an
`(n - 1)`-simplex of a pseudomanifold is interior exactly if it is a face of two `n`-simplices.
-/

namespace Published2.PseudomanifoldSanity

open Published2.Pseudomanifold

/-- The simplicial complex spanned by a finite set of simplices. -/
def spanned {V : Type*} (T : Finset (Finset V)) : PreAbstractSimplicialComplex V where
  faces := {s | s.Nonempty ∧ ∃ t ∈ T, s ⊆ t}
  isRelLowerSet_faces := fun _ hs => ⟨hs.1, fun _ hrs hr =>
    ⟨hr, hs.2.imp fun _ ht => ⟨ht.1, hrs.trans ht.2⟩⟩⟩

instance {V : Type*} [DecidableEq V] (T : Finset (Finset V)) (s : Finset V) :
    Decidable (s ∈ spanned T) :=
  inferInstanceAs (Decidable (s.Nonempty ∧ ∃ t ∈ T, s ⊆ t))

instance {V : Type*} [DecidableEq V] [Fintype V] (T : Finset (Finset V)) (n : ℕ) (s : Finset V) :
    Decidable (s ∈ boundary (spanned T) n) :=
  inferInstanceAs (Decidable (s.Nonempty ∧ ∃ t, t ∈ spanned T ∧ s ⊆ t ∧ t.card = n ∧
    ∃ u, (u ∈ spanned T ∧ t ⊆ u ∧ u.card = n + 1) ∧
      ∀ w, (w ∈ spanned T ∧ t ⊆ w ∧ w.card = n + 1) → w = u))

instance {V : Type*} [DecidableEq V] [Fintype V] (T : Finset (Finset V)) (n : ℕ) (s : Finset V) :
    Decidable (s ∈ interiorSimplices (spanned T) n) :=
  inferInstanceAs (Decidable (s ∈ spanned T ∧ ¬ s ∈ boundary (spanned T) n))

/-- A complex whose simplices are the nonempty subsets of the members of `T` is spanned by `T`. -/
theorem eq_spanned {V : Type*} {K : PreAbstractSimplicialComplex V} {T : Finset (Finset V)}
    (h : ∀ s, s ∈ K ↔ s.Nonempty ∧ ∃ t ∈ T, s ⊆ t) : K = spanned T :=
  PreAbstractSimplicialComplex.ext (Set.ext h)

/-! ### Examples -/

/-- The boundary of a path with the edges `01` and `12` consists of its two ends; the vertex `1`
and the two edges are interior. -/
theorem path (K : PreAbstractSimplicialComplex (Fin 3))
    (hK : ∀ s, s ∈ K ↔ s.Nonempty ∧ ∃ t ∈ ({{0, 1}, {1, 2}} : Finset (Finset (Fin 3))), s ⊆ t) :
    ∀ s, (s ∈ boundary K 1 ↔ s = {0} ∨ s = {2}) ∧
      (s ∈ interiorSimplices K 1 ↔ s = {1} ∨ s = {0, 1} ∨ s = {1, 2}) := by
  rw [eq_spanned hK]
  decide

/-- The boundary of a triangle consists of its three edges and its three vertices; only the
triangle itself is interior. -/
theorem triangle : ∀ s : Finset (Fin 3),
    (s ∈ boundary ⊤ 2 ↔ s.Nonempty ∧ s ≠ Finset.univ) ∧
      (s ∈ interiorSimplices ⊤ 2 ↔ s = Finset.univ) := by
  rw [show (⊤ : PreAbstractSimplicialComplex (Fin 3)) = spanned {Finset.univ} from
    eq_spanned fun s => ⟨fun h => ⟨h, by simp⟩, fun h => h.1⟩]
  decide

/-- Two triangles with the common edge `12`: this edge is the only interior edge, and there is no
interior vertex. -/
theorem two_triangles (K : PreAbstractSimplicialComplex (Fin 4))
    (hK : ∀ s, s ∈ K ↔ s.Nonempty ∧
      ∃ t ∈ ({{0, 1, 2}, {1, 2, 3}} : Finset (Finset (Fin 4))), s ⊆ t) :
    ∀ s, s ∈ interiorSimplices K 2 ↔ s = {1, 2} ∨ s = {0, 1, 2} ∨ s = {1, 2, 3} := by
  rw [eq_spanned hK]
  decide

/-- A disc made of three triangles around the vertex `0`: the only interior vertex is `0`, and the
interior edges are the three edges at `0`. -/
theorem disc (K : PreAbstractSimplicialComplex (Fin 4))
    (hK : ∀ s, s ∈ K ↔ s.Nonempty ∧
      ∃ t ∈ ({{0, 1, 2}, {0, 2, 3}, {0, 3, 1}} : Finset (Finset (Fin 4))), s ⊆ t) :
    ∀ s, s.card ≤ 2 →
      (s ∈ interiorSimplices K 2 ↔ s = {0} ∨ s = {0, 1} ∨ s = {0, 2} ∨ s = {0, 3}) := by
  rw [eq_spanned hK]
  decide

/-- The surface of a tetrahedron is closed: its boundary is empty, and every simplex is
interior. -/
theorem sphere (K : PreAbstractSimplicialComplex (Fin 4))
    (hK : ∀ s, s ∈ K ↔ s.Nonempty ∧
      ∃ t ∈ ({{0, 1, 2}, {0, 1, 3}, {0, 2, 3}, {1, 2, 3}} : Finset (Finset (Fin 4))), s ⊆ t) :
    ∀ s, s ∉ boundary K 2 ∧ (s ∈ interiorSimplices K 2 ↔ s.Nonempty ∧ s ≠ Finset.univ) := by
  rw [eq_spanned hK]
  decide

/-- The boundary of a solid tetrahedron is its surface. -/
theorem tetrahedron : ∀ s : Finset (Fin 4),
    s ∈ boundary ⊤ 3 ↔ s.Nonempty ∧ s ≠ Finset.univ := by
  rw [show (⊤ : PreAbstractSimplicialComplex (Fin 4)) = spanned {Finset.univ} from
    eq_spanned fun s => ⟨fun h => ⟨h, by simp⟩, fun h => h.1⟩]
  decide

/-! ### Properties -/

variable {V : Type*} (K : PreAbstractSimplicialComplex V) (n : ℕ)

/-- The boundary is a subcomplex. -/
theorem boundary_le : boundary K n ≤ K := fun _ ⟨hs, _, ht, hst, _⟩ =>
  (K.isRelLowerSet_faces ht).2 hst hs

/-- A complex of dimension `0` has no boundary. -/
theorem boundary_zero : boundary K 0 = ⊥ := by
  refine le_bot_iff.1 fun s hs => ?_
  obtain ⟨-, t, ht, -, h0, -⟩ := hs
  rw [Finset.card_eq_zero.1 h0] at ht
  exact absurd (K.isRelLowerSet_faces ht).1 Finset.not_nonempty_empty

variable {K n}

/-- The boundary is spanned by simplices of dimension `n - 1`. -/
theorem exists_of_mem_boundary {s : Finset V} (h : s ∈ boundary K n) :
    ∃ t ∈ boundary K n, s ⊆ t ∧ t.card = n := by
  obtain ⟨hs, t, ht, hst, hc, hu⟩ := h
  exact ⟨t, ⟨hs.mono hst, t, ht, subset_rfl, hc, hu⟩, hst, hc⟩

/-- Every simplex of dimension `n` is interior. -/
theorem mem_interior_of_card {s : Finset V} (hs : s ∈ K) (hc : s.card = n + 1) :
    s ∈ interiorSimplices K n := by
  refine ⟨hs, fun h => ?_⟩
  obtain ⟨t, -, hst, ht⟩ := exists_of_mem_boundary h
  exact absurd (Finset.card_le_card hst) (by omega)

/-- An `(n - 1)`-simplex that is a face of some `n`-simplex is interior exactly if it is a face of
two different `n`-simplices. In a triangulated surface the interior edges are thus the edges that
lie in two triangles. -/
theorem mem_interior_iff {t u : Finset V} (hu : u ∈ K) (htu : t ⊆ u) (ht : t.Nonempty)
    (hc : t.card = n) (huc : u.card = n + 1) :
    t ∈ interiorSimplices K n ↔ ∃ w ∈ K, w ≠ u ∧ t ⊆ w ∧ w.card = n + 1 := by
  have hK : t ∈ K := (K.isRelLowerSet_faces hu).2 htu ht
  constructor
  · intro h
    by_contra hw
    refine h.2 ⟨ht, t, hK, subset_rfl, hc, u, ⟨hu, htu, huc⟩, fun w hw' => ?_⟩
    by_contra hne
    exact hw ⟨w, hw'.1, hne, hw'.2⟩
  · rintro ⟨w, hw, hwu, htw, hwc⟩
    refine ⟨hK, fun h => ?_⟩
    obtain ⟨-, t', -, htt', hc', x, -, hx⟩ := h
    obtain rfl : t = t' := Finset.eq_of_subset_of_card_le htt' (by omega)
    exact hwu ((hx w ⟨hw, htw, hwc⟩).trans (hx u ⟨hu, htu, huc⟩).symm)

/-- A vertex of a triangulated surface is interior exactly if it lies on no boundary edge. -/
theorem singleton_mem_interior_iff {v : V} :
    {v} ∈ interiorSimplices K 2 ↔ {v} ∈ K ∧ ∀ e ∈ boundary K 2, e.card = 2 → v ∉ e := by
  refine and_congr_right fun _ => ⟨fun h e he _ hve => h ?_, fun h hv => ?_⟩
  · exact ((boundary K 2).isRelLowerSet_faces he).2 (Finset.singleton_subset_iff.2 hve)
      (Finset.singleton_nonempty v)
  · obtain ⟨e, he, hve, hc⟩ := exists_of_mem_boundary hv
    exact h e he hc (Finset.singleton_subset_iff.1 hve)

/-- For a complex that contains all points of `V` as vertices, the boundary is the one that the
library uses for relative fundamental classes. -/
theorem boundary_eq (A : AbstractSimplicialComplex V) (n : ℕ) :
    boundary A.toPreAbstractSimplicialComplex n = A.boundary n := by
  refine PreAbstractSimplicialComplex.ext (Set.ext fun s => ?_)
  exact ⟨fun h => ⟨boundary_le _ _ h, h.2⟩, fun h => ⟨(A.isRelLowerSet_faces h.1).1, h.2⟩⟩

/-- For a geometric simplicial complex `K` the boundary is the one that the library defines for
combinatorial manifolds. -/
theorem boundary_geometric {E : Type*} [AddCommGroup E] [Module ℝ E]
    (K : Geometry.SimplicialComplex ℝ E) (n : ℕ) :
    boundary K.toPreAbstractSimplicialComplex n =
      (K.boundary n).toPreAbstractSimplicialComplex := by
  refine PreAbstractSimplicialComplex.ext (Set.ext fun s => ?_)
  exact ⟨fun h => ⟨boundary_le _ _ h, h.2⟩, fun h => ⟨K.nonempty_of_mem_faces h.1, h.2⟩⟩

end Published2.PseudomanifoldSanity
