/-
Tests for isomorphisms of graphs and of fat graphs.
-/
import Canon.Combinatorics.RibbonThreeGraph
import Canon.Lemmas.Links2.Graph.Examples
import Canon.Lemmas.Links2.GraphHomology.Examples
import Canon.Published2.FatGraph.Face.Sanity
import Canon.Published2.Graph.Iso

/-!
# Tests for isomorphisms of graphs and of fat graphs

* The rotation of the triangle is an automorphism; the segment and two points are not isomorphic.
* Isomorphic fat graphs have corresponding faces.  Two loops on the torus and two loops on the
  sphere are isomorphic as graphs, and not as fat graphs.
* Two 3-graphs of the library are isomorphic if and only if their fat graphs are.
-/

namespace Published2.Graph.IsoSanity

open FockGoncharov GraphHomology

variable {V L W K : Type}

/-- An isomorphism respects the sources of the edges. -/
theorem source_onEdge {Γ : LinkGraph V L} {Δ : LinkGraph W K} (φ : Iso Γ Δ) (e : L) :
    Δ.source (φ.onEdge e) = φ.onVertex (Γ.source e) := by
  rw [LinkGraph.source, ← φ.onEdge_reverse, φ.target_onEdge, LinkGraph.source]

/-- Example. The rotation of the triangle. -/
def rotation : Iso triangle triangle where
  onVertex := Equiv.addRight 1
  onEdge := Equiv.prodCongr (Equiv.addRight 1) (Equiv.refl Bool)
  onEdge_reverse := by decide
  target_onEdge := by decide

/-- Non-example. The segment is not isomorphic to its two ends. -/
theorem isEmpty_iso_segment : IsEmpty (Iso segment twoPoints) :=
  ⟨fun φ => (φ.onEdge true).elim⟩

/-- Two edges bound one face exactly when their images do. -/
theorem faceOf_onEdge {Γ : FatGraph V L} {Δ : FatGraph W K} (φ : FatGraph.Iso Γ Δ) (i j : L) :
    FatGraph.faceOf Δ (φ.onEdge i) = FatGraph.faceOf Δ (φ.onEdge j) ↔
      FatGraph.faceOf Γ i = FatGraph.faceOf Γ j := by
  have h : Δ.facePerm = φ.onEdge.permCongrHom Γ.facePerm := Equiv.ext fun k => by
    obtain ⟨i, rfl⟩ := φ.onEdge.surjective k
    simp only [FatGraph.facePerm, Equiv.trans_apply, Equiv.permCongrHom_coe, Equiv.permCongr_apply,
      Equiv.symm_apply_apply, ← φ.onEdge_next]
    exact (φ.onEdge_reverse _).symm
  rw [FatGraph.FaceSanity.faceOf_eq_iff, FatGraph.FaceSanity.faceOf_eq_iff]
  refine exists_congr fun n => ?_
  rw [h, ← map_zpow]
  simp [Equiv.permCongrHom_coe]

/-- Example. Two loops on the torus and on the sphere are the same graph. -/
def torusSphere : Iso torusLoops.toLinkGraph sphereLoops.toLinkGraph :=
  ⟨Equiv.refl _, Equiv.refl _, fun _ => rfl, fun _ => rfl⟩

/-- Non-example. They are different fat graphs. -/
theorem isEmpty_iso_torusLoops : IsEmpty (FatGraph.Iso torusLoops sphereLoops) := by
  refine ⟨fun φ => ?_⟩
  obtain ⟨i, hi⟩ := φ.onEdge.surjective 0
  have h1 := φ.onEdge_next i
  have h2 := φ.onEdge_reverse (torusLoops.next i)
  rw [h1, hi] at h2
  have key : ∀ i, torusLoops.reverse (torusLoops.next i) ≠ i := by decide
  exact key i (φ.onEdge.injective (h2.trans hi.symm))

/-- The fat graph of a 3-graph, without marks. -/
def ofThreeGraph {E : Type} [Finite E] (G : RibbonThreeGraph E) :
    FatGraph G.Vertex (E × Bool) where
  reverse := otherEnd
  reverse_reverse _ := Prod.ext rfl (Bool.not_not _)
  reverse_ne i h := by simpa [otherEnd] using congrArg Prod.snd h
  target := Quotient.mk _
  next := G.rot
  target_next i := Quotient.sound (Equiv.Perm.sameCycle_apply_left.2 (.refl _ _))
  sameCycle _ _ := Quotient.exact
  finite_links := inferInstance
  finite_vertices := Quotient.finite _
  marked := ∅
  marked_face _ := Iff.rfl
  markedVertices := ∅
  target_ne_markedVertices _ _ h := h.elim

/-- **The isomorphisms of 3-graphs.**  Two 3-graphs are isomorphic if and only if their fat graphs
are. -/
theorem isIso_iff {E E' : Type} [Finite E] [Finite E'] (G : RibbonThreeGraph E)
    (G' : RibbonThreeGraph E') :
    G.IsIso G' ↔ Nonempty (FatGraph.Iso (ofThreeGraph G) (ofThreeGraph G')) := by
  refine ⟨fun ⟨f, h, hr⟩ => ?_, fun ⟨φ⟩ => ⟨φ.onEdge, φ.onEdge_reverse, φ.onEdge_next⟩⟩
  have h1 : G'.rot = f.permCongrHom G.rot := Equiv.ext fun k => by
    obtain ⟨i, rfl⟩ := f.surjective k
    simp [Equiv.permCongrHom_coe, hr]
  refine ⟨⟨⟨Quotient.congr f fun i j => exists_congr fun n => ?_, f, h, fun _ => rfl⟩, hr⟩⟩
  rw [h1, ← map_zpow]
  simp [Equiv.permCongrHom_coe]

end Published2.Graph.IsoSanity
