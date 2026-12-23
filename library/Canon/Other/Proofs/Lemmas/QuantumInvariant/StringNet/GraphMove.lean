import Canon.Other.Proofs.Lemmas.QuantumInvariant.StringNet.RadialMap

/-!
# Renumbering and moving coloured graphs

Graphs that differ in the numbering of their vertices and edges only have the same class in the
string-net space: they differ in the star of any vertex by nothing. On the annulus a change of
radius that fixes both circles moves every graph by an isotopy.
-/

open CategoryTheory MonoidalCategory Set

noncomputable section

namespace Canon.StringNet

universe w s v u

variable {S : Type s} [TopologicalSpace S] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [RightRigidCategory C] {B : BoundaryValue S C}

/-- A renumbering of the vertices and edges of graph data. -/
structure GraphData.Reindexing (G G' : GraphData B) where
  /-- The vertices. -/
  vertexEquiv : Fin G.numVertices ≃ Fin G'.numVertices
  /-- The edges. -/
  edgeEquiv : Fin G.numEdges ≃ Fin G'.numEdges
  /-- The vertices are at the same points. -/
  vertex_eq : ∀ v, G'.vertex (vertexEquiv v) = G.vertex v
  /-- The edges are the same paths. -/
  edge_eq : ∀ e, EqOn (G'.edge (edgeEquiv e)) (G.edge e) (Icc 0 1)
  /-- The edges have the same colours. -/
  colour_eq : ∀ e, G'.colour (edgeEquiv e) = G.colour e
  /-- The half-edges correspond, in order. -/
  halfEdges_eq : ∀ v, G'.halfEdges (vertexEquiv v) =
    (G.halfEdges v).map fun a => (edgeEquiv a.1, a.2)
  /-- The vertices have the same colours. -/
  vertexColour_eq : ∀ v, ∃ he : G.ends v = G'.ends (vertexEquiv v),
    G.vertexColour v ≫ eqToHom (congrArg (endsObject id) he) = G'.vertexColour (vertexEquiv v)

namespace GraphData.Reindexing

variable {G G' : GraphData B}

/-- A renumbering backwards. -/
def symm (r : G.Reindexing G') : G'.Reindexing G where
  vertexEquiv := r.vertexEquiv.symm
  edgeEquiv := r.edgeEquiv.symm
  vertex_eq v := by rw [← r.vertex_eq, Equiv.apply_symm_apply]
  edge_eq e := fun t ht => by
    rw [← r.edge_eq _ ht, Equiv.apply_symm_apply]
  colour_eq e := by rw [← r.colour_eq, Equiv.apply_symm_apply]
  halfEdges_eq v := by
    conv_rhs => rw [← r.vertexEquiv.apply_symm_apply v, r.halfEdges_eq, List.map_map]
    simp [Function.comp_def]
  vertexColour_eq v := by
    obtain ⟨w, rfl⟩ := r.vertexEquiv.surjective v
    rw [Equiv.symm_apply_apply]
    obtain ⟨he, hc⟩ := r.vertexColour_eq w
    exact ⟨he.symm, by rw [← hc, Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]⟩

omit [TopologicalSpace S] in
/-- A renumbered graph occurs in the other. -/
theorem occursOutside (r : G.Reindexing G') (K : Set S) : G.OccursOutside G' K := by
  refine ⟨fun e a ha b hb _ _ => ⟨r.edgeEquiv e, id, r.colour_eq e, strictMonoOn_id,
    continuousOn_id, fun t ht => ⟨ha.1.trans ht.1, ht.2.trans hb.2⟩,
    fun t ht => r.edge_eq e ⟨ha.1.trans ht.1, ht.2.trans hb.2⟩⟩, fun v _ => ?_⟩
  obtain ⟨he, hc⟩ := r.vertexColour_eq v
  refine ⟨r.vertexEquiv v, r.vertex_eq v, he, hc, fun i a ha => ⟨(r.edgeEquiv a.1, a.2), ?_,
    1, by simp, id, rfl, strictMonoOn_id, continuousOn_id, fun t ht => ht, fun t ht => ?_⟩⟩
  · simp [r.halfEdges_eq, ha]
  · simp only [GraphData.germ, id]
    refine r.edge_eq a.1 ?_
    rcases a.2
    · exact ⟨sub_nonneg.2 ht.2, sub_le_self _ ht.1⟩
    · exact ht

omit [TopologicalSpace S] in
/-- A renumbered graph presents the same pictures. -/
theorem presents (r : G.Reindexing G') {h : ℂ → S} {L : List (TangleEnd C)}
    {N : SlicedNet C L} (hp : G.Presents h N) : G'.Presents h N := by
  have hrun : ∀ s e φ, G.RunsAlong h s e φ → G'.RunsAlong h s (r.edgeEquiv e) φ :=
    fun s e φ ⟨hc, h1, h2, h3, h4⟩ => ⟨hc.trans (r.colour_eq e).symm, h1, h2, h3,
      fun t ht => (r.edge_eq e (h3 ht)).trans (h4 t ht)⟩
  refine ⟨fun s hs => ?_, fun e t ht hm => ?_, fun w hw => ?_, fun v hv => ?_⟩
  · obtain ⟨e, φ, h'⟩ := hp.segment s hs
    exact ⟨_, φ, hrun s e φ h'⟩
  · obtain ⟨e, rfl⟩ := r.edgeEquiv.surjective e
    rw [r.edge_eq e ht] at hm ⊢
    exact hp.edge_mem e t ht hm
  · obtain ⟨v, hv, he, hc, hseg⟩ := hp.vertex w hw
    obtain ⟨he', hc'⟩ := r.vertexColour_eq v
    refine ⟨r.vertexEquiv v, (r.vertex_eq v).trans hv, he'.symm.trans he, ?_, fun i => ?_⟩
    · rw [← hc', Category.assoc, eqToHom_trans]
      exact hc
    · obtain ⟨a, φ, ha, hr, hend⟩ := hseg i
      exact ⟨(r.edgeEquiv a.1, a.2), φ, by simp [r.halfEdges_eq, ha], hrun _ _ _ hr, hend⟩
  · obtain ⟨v, rfl⟩ := r.vertexEquiv.surjective v
    rw [r.vertex_eq] at hv ⊢
    exact hp.vertex_mem v hv

end GraphData.Reindexing

/-- A coloured graph is determined by its data. -/
theorem ColouredGraph.toGraphData_injective {o : SurfaceOrientation S} {U : Set S} :
    Function.Injective fun G : ColouredGraph o U B => G.toGraphData := by
  intro G H h
  cases G
  cases H
  cases h
  rfl

/-- The coloured graph with data that are those of one. -/
def ColouredGraph.ofExists {o : SurfaceOrientation S} {U : Set S} (D : GraphData B)
    (h : ∃ G : ColouredGraph o U B, G.toGraphData = D) : ColouredGraph o U B where
  toGraphData := D
  vertex_injective := by obtain ⟨G, rfl⟩ := h; exact G.vertex_injective
  continuousOn_edge := by obtain ⟨G, rfl⟩ := h; exact G.continuousOn_edge
  edge_zero := by obtain ⟨G, rfl⟩ := h; exact G.edge_zero
  edge_one := by obtain ⟨G, rfl⟩ := h; exact G.edge_one
  edge_injOn := by obtain ⟨G, rfl⟩ := h; exact G.edge_injOn
  edge_mem := by obtain ⟨G, rfl⟩ := h; exact G.edge_mem
  edge_disjoint := by obtain ⟨G, rfl⟩ := h; exact G.edge_disjoint
  existsUnique_leg := by obtain ⟨G, rfl⟩ := h; exact G.existsUnique_leg
  leg_colour := by obtain ⟨G, rfl⟩ := h; exact G.leg_colour
  nodup_halfEdges := by obtain ⟨G, rfl⟩ := h; exact G.nodup_halfEdges
  mem_halfEdges := by obtain ⟨G, rfl⟩ := h; exact G.mem_halfEdges
  star := by obtain ⟨G, rfl⟩ := h; exact G.star

variable (k : Type w) [Field k] [Preadditive C] [Linear k C] [PivotalCategory C]
  {o : SurfaceOrientation S} {U : Set S}

/-- Isotopic graphs have one class. -/
theorem ColouredGraph.IsIsotopic.toSpace_eq {G G' : ColouredGraph o U B} (h : G.IsIsotopic G') :
    toSpace k o U B G = toSpace k o U B G' :=
  (Submodule.Quotient.eq _).2 (Submodule.subset_span (Or.inr ⟨G, G', h, rfl⟩))

/-- Graphs that differ in numbering alone have one class. -/
theorem toSpace_eq_of_reindexing (G G' : ColouredGraph o U B)
    (r : G.toGraphData.Reindexing G'.toGraphData) :
    toSpace k o U B G = toSpace k o U B G' := by
  rcases Nat.eq_zero_or_pos G.numVertices with h0 | h0
  · haveI : IsEmpty (Fin G.numVertices) := h0 ▸ Fin.isEmpty
    haveI : IsEmpty (Fin G.numEdges) := Function.isEmpty G.source
    haveI := r.vertexEquiv.symm.isEmpty
    haveI := r.edgeEquiv.symm.isEmpty
    refine congrArg (toSpace k o U B) ?_
    obtain ⟨⟨nV, nE, _, _, _, _, _, _, _⟩, _⟩ := G
    obtain ⟨⟨nV', nE', _, _, _, _, _, _, _⟩, _⟩ := G'
    have hV : nV' = nV := (Fin.equiv_iff_eq.1 ⟨r.vertexEquiv⟩).symm
    have hE : nE' = nE := (Fin.equiv_iff_eq.1 ⟨r.edgeEquiv⟩).symm
    subst hV hE
    congr <;> first
      | (funext x; exact isEmptyElim x)
      | exact Function.hfunext rfl fun a => isEmptyElim a
  · obtain ⟨h, hh, -, hp⟩ := G.star ⟨0, h0⟩
    refine (Submodule.Quotient.eq _).2 (Submodule.subset_span (Or.inl ?_))
    refine ⟨2, ![1, -1], ![G, G'], _, fun _ => h,
      fun _ => .vertex [] [] .empty (G.ends ⟨0, h0⟩) (G.vertexColour ⟨0, h0⟩), fun i => ?_,
      fun i j => ⟨eqOn_refl _ _, rfl, ?_⟩, ?_, ?_⟩
    · fin_cases i
      · exact ⟨hh, hp⟩
      · exact ⟨hh, r.presents hp⟩
    · have refl : ∀ H : GraphData B, H.Reindexing H := fun H =>
        ⟨Equiv.refl _, Equiv.refl _, fun _ => rfl, fun _ => eqOn_refl _ _, fun _ => rfl,
          fun _ => by simp, fun _ => ⟨rfl, by simp⟩⟩
      fin_cases i <;> fin_cases j
      · exact ⟨(refl _).occursOutside _, (refl _).occursOutside _⟩
      · exact ⟨r.occursOutside _, r.symm.occursOutside _⟩
      · exact ⟨r.symm.occursOutside _, r.occursOutside _⟩
      · exact ⟨(refl _).occursOutside _, (refl _).occursOutside _⟩
    · simp
    · simp [sub_eq_add_neg]

end Canon.StringNet
