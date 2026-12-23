import Canon.Other.Proofs.Lemmas.QuantumInvariant.StringNet.SlicedNet
import Canon.Other.Proofs.QuantumInvariant.StringNet.Space
import Mathlib.LinearAlgebra.Multilinear.Basic

/-!
# String nets are linear in the colours of their vertices

The colours of the vertices of a coloured graph may be replaced by any others, and the class in
the string-net space depends linearly on each of them: the three graphs of a sum differ only in
the disc around one vertex, where their values are the colours.
-/

open CategoryTheory MonoidalCategory Set

noncomputable section

namespace Canon.StringNet

universe w s v u

variable {S : Type s} [TopologicalSpace S] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [RightRigidCategory C] {o : SurfaceOrientation S} {U : Set S} {B : BoundaryValue S C}

/-- The data of a graph with other colours at its vertices. -/
abbrev GraphData.withColours (G : GraphData B) (φ : ∀ v, 𝟙_ C ⟶ endsObject id (G.ends v)) :
    GraphData B where
  numVertices := G.numVertices
  numEdges := G.numEdges
  vertex := G.vertex
  edge := G.edge
  source := G.source
  target := G.target
  colour := G.colour
  halfEdges := G.halfEdges
  vertexColour := φ

omit [TopologicalSpace S] in
/-- A graph keeps being presented by the picture of a single vertex when its colours change, with
the new colour of that vertex. -/
theorem GraphData.presents_vertex_withColours (G : GraphData B) (hinj : Function.Injective G.vertex)
    (φ : ∀ v, 𝟙_ C ⟶ endsObject id (G.ends v)) {h : ℂ → S} {v : Fin G.numVertices}
    (hv : G.vertex v ∈ h '' unitSquare)
    (hp : G.Presents h (.vertex [] [] .empty (G.ends v) (G.vertexColour v))) :
    (G.withColours φ).Presents h (.vertex [] [] .empty (G.ends v) (φ v)) := by
  refine ⟨fun s hs => hp.segment s hs, fun e t ht ht' => hp.edge_mem e t ht ht', ?_, fun u hu => ?_⟩
  · intro w hw
    simp only [SlicedNet.vertices, List.map_nil, List.nil_append, List.mem_singleton] at hw
    subst hw
    obtain ⟨u, hu, he, -, hseg⟩ := hp.vertex
      ⟨SlicedNet.eventPoint 0 0 0 (G.ends v).length, G.ends v, G.vertexColour v,
        SlicedNet.outgoing [] [] (G.ends v)⟩ (by simp [SlicedNet.vertices])
    obtain ⟨w, hw, hvw⟩ := hp.vertex_mem v hv
    simp only [SlicedNet.vertices, List.map_nil, List.nil_append, List.mem_singleton] at hw
    subst hw
    obtain rfl : u = v := hinj (hu.trans hvw.symm)
    exact ⟨u, hu, rfl, Category.comp_id _, hseg⟩
  · obtain ⟨w, hw, hvw⟩ := hp.vertex_mem u hu
    simp only [SlicedNet.vertices, List.map_nil, List.nil_append, List.mem_singleton] at hw
    subst hw
    exact ⟨⟨SlicedNet.eventPoint 0 0 0 (G.ends v).length, G.ends v, φ v,
      SlicedNet.outgoing [] [] (G.ends v)⟩, by simp [SlicedNet.vertices], hvw⟩

/-- A coloured graph with other colours at its vertices. -/
def ColouredGraph.withColours (G : ColouredGraph o U B)
    (φ : ∀ v, 𝟙_ C ⟶ endsObject id (G.ends v)) : ColouredGraph o U B where
  toGraphData := G.toGraphData.withColours φ
  vertex_injective := G.vertex_injective
  continuousOn_edge := G.continuousOn_edge
  edge_zero := G.edge_zero
  edge_one := G.edge_one
  edge_injOn := G.edge_injOn
  edge_mem := G.edge_mem
  edge_disjoint := G.edge_disjoint
  existsUnique_leg := G.existsUnique_leg
  leg_colour := G.leg_colour
  nodup_halfEdges := G.nodup_halfEdges
  mem_halfEdges := G.mem_halfEdges
  star v := by
    obtain ⟨h, hh, hv, hp⟩ := G.star v
    exact ⟨h, hh, hv,
      G.toGraphData.presents_vertex_withColours G.vertex_injective φ hv hp⟩

/-- Two colourings that differ at one vertex alone agree outside every set containing it. -/
theorem ColouredGraph.withColours_occursOutside (G : ColouredGraph o U B)
    {φ ψ : ∀ v, 𝟙_ C ⟶ endsObject id (G.ends v)} {v : Fin G.numVertices} {K : Set S}
    (hv : G.vertex v ∈ K) (hne : ∀ u, u ≠ v → φ u = ψ u) :
    (G.withColours φ).toGraphData.OccursOutside (G.withColours ψ).toGraphData K := by
  refine ⟨fun e a ha b hb hab _ => ⟨e, id, rfl, strictMonoOn_id, continuousOn_id,
    fun t ht => ⟨ha.1.trans ht.1, ht.2.trans hb.2⟩, fun _ _ => rfl⟩, fun u hu => ⟨u, rfl, rfl, ?_,
    fun i a ha => ⟨a, ha, 1, by simp, id, rfl, strictMonoOn_id, continuousOn_id, fun t ht => ht,
      fun _ _ => rfl⟩⟩⟩
  show φ u ≫ eqToHom _ = ψ u
  rw [hne u fun h => hu (h ▸ hv)]
  exact Category.comp_id _

variable (k : Type w) [Field k] [Preadditive C] [Linear k C] [PivotalCategory C]

/-- The class of a graph is linear in the colour of one of its vertices. -/
theorem toSpace_withColours_linear [MonoidalPreadditive C] [MonoidalLinear k C]
    (G : ColouredGraph o U B) {φ ψ χ : ∀ v, 𝟙_ C ⟶ endsObject id (G.ends v)}
    (v : Fin G.numVertices) (a b : k) (hφ : φ v = a • ψ v + b • χ v)
    (hψ : ∀ u, u ≠ v → φ u = ψ u) (hχ : ∀ u, u ≠ v → φ u = χ u) :
    toSpace k o U B (G.withColours φ) =
      a • toSpace k o U B (G.withColours ψ) + b • toSpace k o U B (G.withColours χ) := by
  obtain ⟨h, hh, hv, hp⟩ := G.star v
  let col : Fin 3 → ∀ u, 𝟙_ C ⟶ endsObject id (G.ends u) := ![φ, ψ, χ]
  have hne : ∀ i j u, u ≠ v → col i u = col j u := by
    intro i j u hu
    have : ∀ i, col i u = φ u := by
      intro i
      fin_cases i
      · rfl
      · exact (hψ u hu).symm
      · exact (hχ u hu).symm
    rw [this i, this j]
  have hnull : IsNullCombination k o U B
      (∑ i, Finsupp.single (G.withColours (col i)) (![1, -a, -b] i)) := by
    refine ⟨3, ![1, -a, -b], fun i => G.withColours (col i), _, fun _ => h,
      fun i => .vertex [] [] .empty (G.ends v) (col i v), fun i => ⟨hh,
        G.toGraphData.presents_vertex_withColours G.vertex_injective (col i) hv hp⟩,
      fun i j => ⟨eqOn_refl _ _, rfl, G.withColours_occursOutside hv (hne i j),
        G.withColours_occursOutside hv (hne j i)⟩, ?_, rfl⟩
    rw [Fin.sum_univ_three]
    show (1 : k) • (SlicedNet.vertex [] [] .empty (G.ends v) (φ v)).value +
      (-a) • (SlicedNet.vertex [] [] .empty (G.ends v) (ψ v)).value +
      (-b) • (SlicedNet.vertex [] [] .empty (G.ends v) (χ v)).value = 0
    rw [hφ, SlicedNet.value_vertex_add, SlicedNet.value_vertex_smul, SlicedNet.value_vertex_smul,
      one_smul, neg_smul, neg_smul]
    abel
  have h0 : Submodule.Quotient.mk (p := relationSubspace k o U B)
      (Finsupp.single (G.withColours φ) 1 + (Finsupp.single (G.withColours ψ) (-a) +
        Finsupp.single (G.withColours χ) (-b))) = 0 := by
    refine (Submodule.Quotient.mk_eq_zero _).2 ?_
    have : _ ∈ relationSubspace k o U B := Submodule.subset_span (Or.inl hnull)
    rw [Fin.sum_univ_three, add_assoc] at this
    exact this
  rw [← Finsupp.smul_single_one _ (-a), ← Finsupp.smul_single_one _ (-b),
    Submodule.Quotient.mk_add, Submodule.Quotient.mk_add, Submodule.Quotient.mk_smul,
    Submodule.Quotient.mk_smul, neg_smul, neg_smul, ← neg_add, ← sub_eq_add_neg] at h0
  exact sub_eq_zero.1 h0

end Canon.StringNet
