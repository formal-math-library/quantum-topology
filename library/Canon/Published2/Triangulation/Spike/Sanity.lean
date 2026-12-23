/-
Tests for the spikes of an ideal triangulation at an ideal vertex.
-/
import Canon.Lemmas.Surface.IdealTriangulation
import Canon.Published2.Triangulation.Spike
import Canon.Surface.IdealTriangulation.Vertex.Sanity

/-!
# Tests for `Published2.Triangulation.spikes`

* Every corner of a face is a spike at exactly one ideal vertex, and every ideal vertex has a spike.
* On a surface without boundary with `n` edges there are `2 n` spikes in all.
* The ideal triangle, the square cut along its diagonal, and the once-punctured monogon.
-/

namespace Published2

namespace Triangulation

namespace SpikeSanity

open Surface

section General

variable {S : Type*} [TopologicalSpace S] {F E : Type*} (T : IdealTriangulation S F E)

/-- Property. Every corner of a face is a spike at exactly one ideal vertex. -/
theorem existsUnique_mem_spikes (p : F × Fin 3) : ∃! v, p ∈ spikes T v :=
  ⟨T.vertex p.1 p.2, rfl, fun _ hv => hv.symm⟩

/-- Property. Every ideal vertex has a spike. -/
theorem spikes_nonempty (v : T.Vertex) : (spikes T v).Nonempty := by
  obtain ⟨f, k, rfl⟩ := IdealTriangulation.exists_vertex_eq T v
  exact ⟨(f, k), rfl⟩

/-- Value. On a surface without boundary edges a triangulation with `n` edges has `2 n` spikes. -/
theorem card_spikes (h : ∀ e, ¬ T.IsBoundaryEdge e) :
    Nat.card (Σ v : T.Vertex, spikes T v) = 2 * Nat.card E := by
  have h1 : Nat.card (Σ v : T.Vertex, spikes T v) = Nat.card (F × Fin 3) :=
    Nat.card_congr (Equiv.sigmaFiberEquiv fun p : F × Fin 3 => T.vertex p.1 p.2)
  have h2 := IdealTriangulation.three_mul_card_faces T
  have h3 : Nat.card {e : E // ¬ T.IsBoundaryEdge e} = Nat.card E :=
    Nat.card_congr (Equiv.subtypeUnivEquiv h)
  have h4 : Nat.card {e : E // T.IsBoundaryEdge e} = 0 :=
    have : IsEmpty {e : E // T.IsBoundaryEdge e} := ⟨fun e => h e.1 e.2⟩
    Nat.card_of_isEmpty
  rw [h1, Nat.card_prod, Nat.card_fin, mul_comm, h2, h3, h4, add_zero]

end General

/-- Two corners of a triangulation lie at the same ideal vertex when they have the same label, for a
labelling that is constant on glued corners and separates the others. -/
theorem vertex_eq_iff {S : Type*} [TopologicalSpace S] {F E L : Type*}
    (T : IdealTriangulation S F E) (lbl : F × Fin 3 → L)
    (h : ∀ p q, CornerGlued T.side p q → lbl p = lbl q)
    (h' : ∀ p q, lbl p = lbl q → p = q ∨ CornerGlued T.side p q ∨ CornerGlued T.side q p)
    (p q : F × Fin 3) : T.vertex p.1 p.2 = T.vertex q.1 q.2 ↔ lbl p = lbl q := by
  constructor
  · exact fun e => congrArg (Quot.lift lbl h) e
  · intro e
    rcases h' p q e with rfl | e | e
    exacts [rfl, Quot.sound e, (Quot.sound e).symm]

/-- Value. A surface triangulated by a single triangle with three different sides has one spike at
each of its three ideal vertices. -/
theorem spikes_face {S : Type*} [TopologicalSpace S] (T : IdealTriangulation S Unit (Fin 3))
    (hT : T.side = fun _ k => k) (k : Fin 3) : spikes T (T.vertex () k) = {((), k)} := by
  have key := vertex_eq_iff T (fun p => p.2)
    (by rw [hT]; exact fun p q h => absurd h (VertexSanity.not_cornerGlued_triangle p q))
    (fun p q h => Or.inl (Prod.ext rfl h))
  ext p
  exact (key p ((), k)).trans ⟨fun h => Prod.ext rfl h, fun h => congrArg Prod.snd h⟩

/-- Example. The ideal triangle has one spike at its ideal vertex `0`. -/
theorem spikes_triangle :
    spikes IdealTriangulation.triangle (IdealTriangulation.triangle.vertex () 0) = {((), 0)} :=
  spikes_face _ rfl 0

/-- Value. The square cut along its diagonal has two spikes at an end of the diagonal and one at a
corner off the diagonal. -/
theorem spikes_square :
    spikes IdealTriangulation.square (IdealTriangulation.square.vertex 0 0) = {(0, 0), (1, 0)} ∧
      spikes IdealTriangulation.square (IdealTriangulation.square.vertex 0 1) = {(0, 1)} := by
  have key := vertex_eq_iff IdealTriangulation.square VertexSanity.squareLabel
    VertexSanity.squareLabel_glued (by unfold CornerGlued; decide)
  constructor
  · ext p
    refine (key p (0, 0)).trans ?_
    rw [Set.mem_insert_iff, Set.mem_singleton_iff]
    revert p
    decide
  · ext p
    refine (key p (0, 1)).trans ?_
    rw [Set.mem_singleton_iff]
    revert p
    decide

/-- Value. In the once-punctured monogon, one triangle with two sides glued together, there are two
spikes at the ideal vertex on the boundary and one at the puncture. -/
theorem spikes_monogon :
    spikes VertexSanity.monogon (VertexSanity.monogon.vertex () 0) = {((), 0), ((), 1)} ∧
      spikes VertexSanity.monogon (VertexSanity.monogon.vertex () 2) = {((), 2)} := by
  have key := vertex_eq_iff VertexSanity.monogon VertexSanity.monogonLabel
    VertexSanity.monogonLabel_glued (by unfold CornerGlued; decide)
  constructor
  · ext p
    refine (key p ((), 0)).trans ?_
    rw [Set.mem_insert_iff, Set.mem_singleton_iff]
    revert p
    decide
  · ext p
    refine (key p ((), 2)).trans ?_
    rw [Set.mem_singleton_iff]
    revert p
    decide

end SpikeSanity

end Triangulation

end Published2
