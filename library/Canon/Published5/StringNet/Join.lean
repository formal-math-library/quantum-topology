import Canon.Lemmas.FurtherTheorems.AnnularNets.Join
import Canon.Lemmas.Published5.StringNet.GraphOf

/-!
# Coloured graphs joined along legs

Coloured graphs on surfaces that are glued along boundary circles are composed by joining the legs
that end at the same points of the circles.

## Main definitions

* `Published5.StringNet.MeetAtLegs`: two graphs that meet only in ends of legs.
* `Published5.StringNet.MeetAtLegs.joinData`: the vertices, edges and colours of the composite.
* `Published5.StringNet.MeetAtLegs.join`: the composite graph.
-/

open CategoryTheory MonoidalCategory Set
open BordismPresentation.StringNet BordismPresentation.StringNets
open FurtherTheorems.AnnularNets
open scoped Manifold

universe s v u

namespace Published5.StringNet

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {S : Type s} [TopologicalSpace S] [ChartedSpace ℂ S] [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))]
  {σ : SurfaceOrientation S} {U : Set S}

/-- Two graphs meet only in ends of legs: at every common point a leg of the first graph ends and a
leg of the second one with the same colour starts, and both have a vertex of their own there. -/
def MeetAtLegs (G₁ G₂ : ColouredGraph C σ U) : Prop :=
  ∀ x ∈ G₁.support, x ∈ G₂.support → ∃ e₁ e₂, G₁.edge e₁ 1 = x ∧ G₂.edge e₂ 0 = x ∧
    G₁.halfEdges (G₁.target e₁) = [(e₁, false)] ∧ G₂.halfEdges (G₂.source e₂) = [(e₂, true)] ∧
      G₁.colour e₁ = G₂.colour e₂

/-- The pairs of a leg of the first graph and a leg of the second one that starts where it ends. -/
abbrev LegPair (G₁ G₂ : GraphData C S) : Type :=
  {p : Fin G₁.numEdges × Fin G₂.numEdges // G₁.edge p.1 1 = G₂.edge p.2 0}

/-- The first graph for `true` and the second one for `false`. -/
abbrev twoGraphs (G₁ G₂ : ColouredGraph C σ U) : Bool → ColouredGraph C σ U
  | true => G₁
  | false => G₂

/-- The legs of a pair: that of the first graph for `true`, that of the second one for `false`. -/
abbrev legOf (G₁ G₂ : ColouredGraph C σ U) :
    ∀ b, LegPair G₁.toGraphData G₂.toGraphData → Fin (twoGraphs G₁ G₂ b).numEdges
  | true, p => p.1.1
  | false, p => p.1.2

variable {G₁ G₂ : ColouredGraph C σ U}

/-- Only one edge ends at the end of a leg. -/
theorem eq_of_target (G : ColouredGraph C σ U) {e e' : Fin G.numEdges}
    (h : G.halfEdges (G.target e) = [(e, false)]) (h' : G.edge e' 1 = G.edge e 1) : e' = e := by
  rw [G.edge_one, G.edge_one] at h'
  have := (G.mem_halfEdges (G.target e) (e', false)).2 (G.vertex_injective h')
  rw [h] at this
  simpa using this

/-- Only one edge starts at the start of a leg. -/
theorem eq_of_source (G : ColouredGraph C σ U) {e e' : Fin G.numEdges}
    (h : G.halfEdges (G.source e) = [(e, true)]) (h' : G.edge e' 0 = G.edge e 0) : e' = e := by
  rw [G.edge_zero, G.edge_zero] at h'
  have := (G.mem_halfEdges (G.source e) (e', true)).2 (G.vertex_injective h')
  rw [h] at this
  simpa using this

namespace MeetAtLegs

/-- The legs of a pair have the same colour and vertices of their own. -/
theorem legPair (h : MeetAtLegs G₁ G₂) (p : LegPair G₁.toGraphData G₂.toGraphData) :
    G₁.halfEdges (G₁.target p.1.1) = [(p.1.1, false)] ∧
      G₂.halfEdges (G₂.source p.1.2) = [(p.1.2, true)] ∧ G₁.colour p.1.1 = G₂.colour p.1.2 := by
  obtain ⟨⟨e₁, e₂⟩, hp⟩ := p
  obtain ⟨f₁, f₂, a₁, a₂, b₁, b₂, c⟩ :=
    h _ (edge_mem_support G₁.toGraphData e₁ ⟨zero_le_one, le_rfl⟩)
      (hp ▸ edge_mem_support G₂.toGraphData e₂ ⟨le_rfl, zero_le_one⟩)
  obtain rfl := eq_of_target G₁ b₁ a₁.symm
  obtain rfl := eq_of_source G₂ b₂ (hp.symm.trans a₂.symm)
  exact ⟨b₁, b₂, c⟩

/-- The pairs of legs can be joined. -/
theorem isJoint (h : MeetAtLegs G₁ G₂) : IsJoint (twoGraphs G₁ G₂) (legOf G₁ G₂) where
  injective := by
    rintro (_ | _) p q hpq
    · have hpq : p.1.2 = q.1.2 := hpq
      refine Subtype.ext (Prod.ext ?_ hpq)
      exact eq_of_target G₁ (h.legPair q).1
        (p.2.trans ((congrArg (fun e => G₂.edge e 0) hpq).trans q.2.symm))
    · have hpq : p.1.1 = q.1.1 := hpq
      refine Subtype.ext (Prod.ext hpq ?_)
      exact eq_of_source G₂ (h.legPair q).2.1
        (p.2.symm.trans ((congrArg (fun e => G₁.edge e 1) hpq).trans q.2))
  colour p := (h.legPair p).2.2
  halfEdges := by
    rintro (_ | _) p
    · exact (h.legPair p).2.1
    · exact (h.legPair p).1
  vertex p := (G₁.edge_one p.1.1).symm.trans (p.2.trans (G₂.edge_zero p.1.2))
  support x h₁ h₂ := by
    obtain ⟨e₁, e₂, a₁, a₂, -⟩ := h x h₁ h₂
    exact ⟨⟨(e₁, e₂), a₁.trans a₂.symm⟩, a₁.symm.trans (G₁.edge_one e₁)⟩

open scoped Classical in
/-- The vertices, edges and colours of the composite. Its vertices are those of the two graphs at
which no leg of a pair has its loose end. Its edges are those of the two graphs that belong to no
pair, and for each pair the leg of the first graph followed by the leg of the second one. -/
noncomputable def joinData (h : MeetAtLegs G₁ G₂) : GraphData C S :=
  numbered (V := JoinVertex (twoGraphs G₁ G₂) (legOf G₁ G₂))
    (E := JoinEdge (twoGraphs G₁ G₂) (legOf G₁ G₂))
    (vertex := fun v => (twoGraphs G₁ G₂ v.1).vertex v.2)
    (edge := Sum.elim (fun e => (twoGraphs G₁ G₂ e.1).edge e.2)
      fun p => joinPath (G₁.edge p.1.1) (G₂.edge p.1.2))
    (source := Sum.elim
      (fun e => ⟨e.1, (twoGraphs G₁ G₂ e.1).source e.2, h.isJoint.endVertex_ne e.2.2 true⟩)
      fun p => ⟨true, G₁.source p.1.1, h.isJoint.endVertex_ne' true p⟩)
    (target := Sum.elim
      (fun e => ⟨e.1, (twoGraphs G₁ G₂ e.1).target e.2, h.isJoint.endVertex_ne e.2.2 false⟩)
      fun p => ⟨false, G₂.target p.1.2, h.isJoint.endVertex_ne' false p⟩)
    (colour := Sum.elim (fun e => (twoGraphs G₁ G₂ e.1).colour e.2) fun p => G₁.colour p.1.1)
    (halfEdges := fun v => ((twoGraphs G₁ G₂ v.1).halfEdges v.2).map
      fun a => (place (legOf G₁ G₂) v.1 a.1, a.2))
    fun v => (twoGraphs G₁ G₂ v.1).vertexColour v.2 ≫ eqToHom (congrArg lineObj (by
      rw [List.map_map]
      exact List.map_congr_left fun a _ => Prod.ext (h.isJoint.colour_place v.1 a.1).symm rfl))

/-- The laws of a coloured graph hold for the composite. -/
theorem exists_joinData (h : MeetAtLegs G₁ G₂) :
    ∃ G : ColouredGraph C σ U, G.toGraphData = h.joinData := by
  classical
  have := σ.t2Space
  exact ⟨h.isJoint.graph, rfl⟩

/-- The composite of two coloured graphs that meet only in ends of legs. It consists of the two
graphs, where each leg of the first one and the leg of the second one that starts where it ends
become one edge, without a vertex between them.

See more: kirillov-string-net-turaev-viro p.20
Convention: a leg ends at a vertex without other half-edges, whose colour plays no role; the legs of the first graph are directed outwards, those of the second one inwards. -/
noncomputable def join (h : MeetAtLegs G₁ G₂) : ColouredGraph C σ U :=
  graphOf h.joinData h.exists_joinData

end MeetAtLegs

end Published5.StringNet
