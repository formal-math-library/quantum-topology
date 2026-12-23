import Canon.Published2.Triangulation.Size
import Canon.NormalSurface.Basic
import Canon.Triangulation.Basic.Sanity
import Mathlib.Combinatorics.Enumerative.DoubleCounting

/-!
# Tests for the number of tetrahedra of a triangulation

The 3-ball has a triangulation with a single tetrahedron and the 3-sphere one with five tetrahedra;
a triangulated surface has none. In a triangulated closed 3-manifold there are twice as many
triangles as tetrahedra. The normal coordinates of a surface are a vector with seven entries for
each tetrahedron.
-/

namespace Published2.TriangulationSizeTests

open Published2.Triangulation

variable {X : Type*} [TopologicalSpace X] (T : TriangulationB X)

/-- The `k`-simplices are the faces with `k + 1` vertices. -/
theorem card_simplex (k : ℕ) :
    Nat.card (T.complex.Simplex k) =
      {s : Finset (Fin T.numVertices) | s ∈ T.complex.faces ∧ s.card = k + 1}.ncard :=
  Nat.card_congr ⟨fun s => ⟨s.vertices, s.mem, s.card_eq⟩, fun s => ⟨s.1, s.2.1, s.2.2⟩,
    fun _ => rfl, fun _ => rfl⟩

/-- If any four vertices span a tetrahedron, then there are `n.choose 4` tetrahedra, where `n` is
the number of vertices. -/
theorem numTetrahedra_eq_choose
    (h : ∀ s : Finset (Fin T.numVertices), s.card = 4 → s ∈ T.complex.faces) :
    numTetrahedra T = T.numVertices.choose 4 := by
  have hset : {s : Finset (Fin T.numVertices) | s ∈ T.complex.faces ∧ s.card = 3 + 1} =
      ((Finset.univ.powersetCard 4 : Finset (Finset (Fin T.numVertices))) : Set _) := by
    ext s
    simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_powersetCard, Finset.subset_univ,
      true_and]
    exact ⟨fun hs => hs.2, fun hs => ⟨h s hs, hs⟩⟩
  rw [numTetrahedra, card_simplex, hset, Set.ncard_coe_finset, Finset.card_powersetCard,
    Finset.card_univ, Fintype.card_fin]

/-- The 3-ball has a triangulation with one tetrahedron. -/
theorem exists_ball :
    ∃ T : TriangulationB (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1),
      numTetrahedra T = 1 := by
  obtain ⟨T, hn, hT⟩ := TriangulationSanity.exists_triangulation_closedBall 3
  refine ⟨T, ?_⟩
  rw [numTetrahedra_eq_choose T fun s hs => hT s (Finset.card_pos.1 (by omega)), hn]
  rfl

/-- The 3-sphere has a triangulation with five tetrahedra, the boundary of the 4-simplex. -/
theorem exists_sphere : ∃ T : TriangulationB (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
    numTetrahedra T = 5 := by
  obtain ⟨T, hn, hT⟩ := TriangulationSanity.exists_triangulation_sphere 3
  refine ⟨T, ?_⟩
  rw [numTetrahedra_eq_choose T fun s hs => (hT s).2 ⟨Finset.card_pos.1 (by omega), ?_⟩, hn]
  · rfl
  · rintro rfl
    rw [Finset.card_univ, Fintype.card_fin, hn] at hs
    omega

/-- The surface of a tetrahedron has four triangles and no tetrahedron. -/
theorem exists_surface :
    ∃ T : TriangulationB (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1),
      Nat.card (T.complex.Simplex 2) = 4 ∧ numTetrahedra T = 0 := by
  obtain ⟨T, hn, hT⟩ := TriangulationSanity.exists_triangulation_sphere 2
  refine ⟨T, ?_, ?_⟩
  · have hset : {s : Finset (Fin T.numVertices) | s ∈ T.complex.faces ∧ s.card = 2 + 1} =
        ((Finset.univ.powersetCard 3 : Finset (Finset (Fin T.numVertices))) : Set _) := by
      ext s
      simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_powersetCard, Finset.subset_univ,
        true_and]
      refine ⟨fun hs => hs.2, fun hs => ⟨(hT s).2 ⟨Finset.card_pos.1 (by omega), ?_⟩, hs⟩⟩
      rintro rfl
      rw [Finset.card_univ, Fintype.card_fin, hn] at hs
      omega
    rw [card_simplex, hset, Set.ncard_coe_finset, Finset.card_powersetCard, Finset.card_univ,
      Fintype.card_fin, hn]
    rfl
  · rw [numTetrahedra, Nat.card_eq_zero]
    refine Or.inl ⟨fun s => ((hT _).1 s.mem).2 (Finset.eq_univ_of_card _ ?_)⟩
    rw [s.card_eq, Fintype.card_fin, hn]

open Classical in
/-- There are twice as many triangles as tetrahedra when every triangle is a face of exactly two
tetrahedra, as in a closed 3-manifold. -/
theorem card_triangles
    (h : ∀ t : T.complex.Simplex 2,
      Nat.card {s : T.complex.Simplex 3 // t.vertices ⊆ s.vertices} = 2) :
    Nat.card (T.complex.Simplex 2) = 2 * numTetrahedra T := by
  have fin (k : ℕ) : Finite (T.complex.Simplex k) :=
    Finite.of_injective AbstractSimplicialComplex.Simplex.vertices fun _ _ =>
      AbstractSimplicialComplex.Simplex.ext
  have := Fintype.ofFinite (T.complex.Simplex 2)
  have := Fintype.ofFinite (T.complex.Simplex 3)
  have key := Finset.card_mul_eq_card_mul (s := Finset.univ) (t := Finset.univ)
    (fun (t : T.complex.Simplex 2) (s : T.complex.Simplex 3) => t.vertices ⊆ s.vertices)
    (m := 2) (n := 4) (fun t _ => ?_) fun s _ => ?_
  · rw [numTetrahedra, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
    rw [Finset.card_univ, Finset.card_univ] at key
    omega
  · exact ((Fintype.card_subtype _).symm.trans (Nat.card_eq_fintype_card).symm).trans (h t)
  · have hcard : (s.vertices.powersetCard 3).card = 4 := by
      rw [Finset.card_powersetCard, s.card_eq]
      rfl
    refine (Finset.card_bij (fun t _ => t.vertices) (fun t ht => ?_) (fun _ _ _ _ =>
      AbstractSimplicialComplex.Simplex.ext) fun t ht => ?_).trans hcard
    · rw [Finset.mem_powersetCard]
      exact ⟨((Finset.mem_bipartiteBelow _).1 ht).2, t.card_eq⟩
    · rw [Finset.mem_powersetCard] at ht
      exact ⟨⟨t, (T.complex.isRelLowerSet_faces s.mem).2 ht.1 (Finset.card_pos.1 (by omega)), ht.2⟩,
        (Finset.mem_bipartiteBelow _).2 ⟨Finset.mem_univ _, ht.1⟩, rfl⟩

/-- The normal coordinates of a surface, `TriangulationB.normalCoord`, are a vector with seven
entries for each tetrahedron: this is the number of its indices. -/
theorem card_index_normalCoord :
    Nat.card ({s : Finset (Fin T.numVertices) // s ∈ T.complex ∧ s.card = 4} × Fin 7) =
      7 * numTetrahedra T := by
  have e : T.complex.Simplex 3 ≃ {s : Finset (Fin T.numVertices) // s ∈ T.complex ∧ s.card = 4} :=
    ⟨fun s => ⟨s.vertices, s.mem, s.card_eq⟩, fun s => ⟨s.1, s.2.1, s.2.2⟩, fun _ => rfl,
      fun _ => rfl⟩
  rw [Nat.card_prod, ← Nat.card_congr e, Nat.card_fin, mul_comm, numTetrahedra]

end Published2.TriangulationSizeTests
