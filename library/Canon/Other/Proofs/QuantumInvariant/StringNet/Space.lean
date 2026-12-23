import Canon.Other.Proofs.QuantumInvariant.StringNet.Graph
import Mathlib.CategoryTheory.Linear.Basic
import Mathlib.LinearAlgebra.Finsupp.LSum
import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# String-net spaces

The string-net space of (part of) an oriented surface is spanned by coloured graphs, modulo the
combinations that agree outside an embedded disc and whose values in that disc add up to zero and
modulo isotopies that fix the boundary points.
-/

open CategoryTheory MonoidalCategory Set

noncomputable section

namespace Canon.StringNet

universe w s v u

variable (k : Type w) [Field k] {S : Type s} [TopologicalSpace S] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [RightRigidCategory C] [PivotalCategory C]
  (o : SurfaceOrientation S) (U : Set S) (B : BoundaryValue S C)

omit [Preadditive C] [Linear k C] [PivotalCategory C] in
/-- Two coloured graphs in `U` are isotopic when there are continuous families of positions of the
vertices and of paths of the edges, leading from the first to the second, which at every time form
a coloured graph in `U` with the same boundary value, combinatorics and colours. In particular the
ends on the boundary stay fixed and punctures are avoided.


-/
def ColouredGraph.IsIsotopic {o : SurfaceOrientation S} {U : Set S} {B : BoundaryValue S C}
    (G G' : ColouredGraph o U B) : Prop :=
  ∃ (p : ℝ → Fin G.numVertices → S) (γ : ℝ → Fin G.numEdges → ℝ → S),
    (∀ v, ContinuousOn (fun t => p t v) (Icc 0 1)) ∧
    (∀ e, ContinuousOn (fun x : ℝ × ℝ => γ x.1 e x.2) (Icc 0 1 ×ˢ Icc 0 1)) ∧
    (p 0 = G.vertex ∧ γ 0 = G.edge) ∧
    (∀ t ∈ Icc (0 : ℝ) 1, ∃ H : ColouredGraph o U B,
      H.toGraphData = { G.toGraphData with vertex := p t, edge := γ t }) ∧
    G'.toGraphData = { G.toGraphData with vertex := p 1, edge := γ 1 }

/-- A null combination of graphs: there is a disc in `U`, away from the boundary points, given
for every graph of the combination by an embedded square, all with the same image and the same
values on the sides, such that the graphs agree outside, each square presents a sliced picture of
its graph, with a common bottom line, and the values of these pictures with the coefficients of
the combination add up to zero.


-/
def IsNullCombination (c : ColouredGraph o U B →₀ k) : Prop :=
  ∃ (n : ℕ) (x : Fin n → k) (G : Fin n → ColouredGraph o U B) (L : List (TangleEnd C))
    (h : Fin n → ℂ → S) (N : Fin n → SlicedNet C L),
    (∀ i, IsEmbeddedSquare o (U \ range B.point) (h i) ∧ (G i).Presents (h i) (N i)) ∧
    (∀ i j, EqOn (h i) (h j) (unitSquare \ openUnitSquare) ∧
      h i '' unitSquare = h j '' unitSquare ∧
      (G i).AgreeOutside (G j).toGraphData (h i '' unitSquare)) ∧
    ∑ i, x i • (N i).value = 0 ∧ c = ∑ i, Finsupp.single (G i) (x i)

/-- The relations of a string-net space: spanned by the null combinations and by the differences
of isotopic graphs. The latter are no combinations of the former at the ends of legs, which the
discs of null combinations avoid. -/
def relationSubspace : Submodule k (ColouredGraph o U B →₀ k) :=
  Submodule.span k ({c | IsNullCombination k o U B c} ∪
    {c | ∃ G G' : ColouredGraph o U B, G.IsIsotopic G' ∧
      c = Finsupp.single G 1 - Finsupp.single G' 1})

/-- The string-net space of the part `U` of an oriented surface with boundary value `B`: formal
linear combinations of coloured graphs there, modulo isotopy relative to the boundary points and
modulo the local relations.


-/
abbrev Space : Type _ :=
  (ColouredGraph o U B →₀ k) ⧸ relationSubspace k o U B

instance Space.instAddCommMonoid : AddCommMonoid (Space k o U B) :=
  Submodule.Quotient.addCommMonoid _

instance Space.instAddCommGroup : AddCommGroup (Space k o U B) :=
  Submodule.Quotient.addCommGroup _

instance Space.instModule : Module k (Space k o U B) :=
  Submodule.Quotient.module _

instance Space.instDistribSMul : DistribSMul k (Space k o U B) :=
  Submodule.Quotient.distribSMul _

instance Space.instSMulCommClass : SMulCommClass k k (Space k o U B) :=
  smulCommClass_self k _

/-- The class of a coloured graph in the string-net space.


-/
def toSpace (G : ColouredGraph o U B) : Space k o U B :=
  Submodule.Quotient.mk (Finsupp.single G 1)

variable {U} {U' : Set S}

/-- The map of string-net spaces induced by an inclusion `U ⊆ U'`, such as the one that fills
punctures back in.


-/
def inclusion (hU : U ⊆ U') : Space k o U B →ₗ[k] Space k o U' B :=
  Submodule.mapQ _ _ (Finsupp.lmapDomain k k (ColouredGraph.ofSubset hU))
    (Submodule.span_le.2 fun c hc => by
      rcases hc with hc | ⟨G, G', ⟨p, γ, hp, hγ, h0, ht, h1⟩, rfl⟩
      swap
      · exact Submodule.subset_span (Or.inr ⟨G.ofSubset hU, G'.ofSubset hU,
          ⟨p, γ, hp, hγ, h0,
            fun t ht' => let ⟨H, hH⟩ := ht t ht'; ⟨H.ofSubset hU, hH⟩, h1⟩,
          by simp [map_sub, Finsupp.lmapDomain_apply]⟩)
      obtain ⟨n, x, G, L, h, N, hd, ha, hv, rfl⟩ := hc
      refine Submodule.subset_span (Or.inl ⟨n, x, fun i => (G i).ofSubset hU, L, h, N, fun i => ?_,
        ha, hv, ?_⟩)
      · obtain ⟨hh, hp⟩ := hd i
        exact ⟨⟨hh.isEmbedding,
          fun _ hz => ⟨hU (hh.mapsTo hz).1, (hh.mapsTo hz).2⟩, hh.positive⟩, hp⟩
      · simp [map_sum, Finsupp.lmapDomain_apply])

end Canon.StringNet
