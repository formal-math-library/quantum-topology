/-
Proof of the embedding theorem of Jones and Penneys.
-/
import Canon.Lemmas.PlanarAlgebra.Embedding.GraphEmbedding
import Canon.PlanarAlgebra.GraphPlanarAlgebra.Statements

/-!
# The embedding theorem

A subfactor planar algebra with finite principal graph embeds into the graph planar algebra of
this graph.
-/

universe u

namespace ShadedPlanar

open PlanarEmbedding

/-- The embedding theorem of Jones and Penneys.

Route: the weights and the norm are `PlanarEmbedding.rightTrace_eq_vertexDim`,
`PlanarEmbedding.isPerronFrobenius_vertexDim` and `PlanarEmbedding.norm_adjacency`. Departure: the
published proofs go through the planar algebra of a Markov inclusion, respectively through the
category of endofunctors of a module category. So the results that they cite are not used: that the
relative commutants of a Markov inclusion form a planar algebra, which for finite-dimensional
algebras is that of the Bratteli diagram, that a planar algebra of finite depth lies in it, that
subfactor planar algebras correspond to tensor categories with a generator, and that the action on a
module category with a trace is pivotal, its endofunctors giving the graph planar algebra of the
fusion graph. Here the action on the projection category is written out: the edges of the graph are
orthonormal boxes between the representing projections (`PlanarEmbedding.VertexSystem.edgeFrame`,
moved to the graph by `PlanarEmbedding.graphFrame`), an element goes to its coefficients on the
composites of these boxes along loops (`PlanarEmbedding.graphHom`), and
`PlanarEmbedding.isStarHom_graphHom` checks extremum by extremum and disc by disc that this is a
homomorphism, with `BipartiteMultigraph.embLoop_act` for the state sum and
`PlanarEmbedding.graphHom_injective` for injectivity. -/
theorem exists_embedding_graphPlanarAlgebra_proved {P : Colour → Type u}
    [∀ c, AddCommGroup (P c)] [∀ c, Module ℂ (P c)] (O : Operations P) (δ : ℝ)
    (h : IsSubfactor O δ) [Fintype O.GraphVertex] [DecidableEq O.GraphVertex] :
    (∀ (n : ℕ) (p : P (false, n)) (hp : O.IsMinimalProjection p ∧ p ∉ O.basicIdeal n),
      O.rightTrace p = (O.vertexDim (O.vertexMk p hp) : ℂ)) ∧
    (O.principalGraph h).1.IsPerronFrobenius δ O.vertexDim ∧
    ‖Matrix.toEuclideanCLM (𝕜 := ℝ)
      (Matrix.of fun v w => ((O.principalGraph h).1.adj v w : ℝ))‖ = δ ∧
    ∃ Φ : ∀ c, P c →ₗ[ℂ] ((O.principalGraph h).1.Loop c → ℂ),
      IsStarHom O ((O.principalGraph h).1.planarAlgebra O.vertexDim (O.vertexDim_pos h)) Φ ∧
      (∀ c, Function.Injective (Φ c)) ∧
      (∀ {ι : Type} {X : ι → Colour} {Y : Colour} (T : Picture X Y)
        (x : ∀ i, (O.principalGraph h).1.Loop (X i) → ℂ), (∀ i, x i ∈ LinearMap.range (Φ (X i))) →
          ((O.principalGraph h).1.planarAlgebra O.vertexDim (O.vertexDim_pos h)).act T x ∈
            LinearMap.range (Φ Y)) ∧
      ∀ (c : Colour) (x : (O.principalGraph h).1.Loop c → ℂ), x ∈ LinearMap.range (Φ c) →
        ((O.principalGraph h).1.planarAlgebra O.vertexDim (O.vertexDim_pos h)).star x ∈
          LinearMap.range (Φ c) := by
  classical
  obtain ⟨hδ, hpos, heig⟩ :=
    isPerronFrobenius_vertexDim (graphVertexSystem h) (graphVertexSystem_rep h)
  have hG := dartGraph_graphFrame h hpos heig
  obtain ⟨r, hd, hp⟩ := exists_root_graphFrame h
  have hΦ := isStarHom_graphHom h (graphFrame h) hG
  refine ⟨fun n p hp => rightTrace_eq_vertexDim h p hp, ⟨hδ, hpos, heig⟩,
    norm_adjacency (graphVertexSystem h) (graphVertexSystem_rep h),
    graphHom h (graphFrame h), hΦ, graphHom_injective h (graphFrame h) hG hd hp, ?_, ?_⟩
  · intro ι X Y T x hx
    choose z hz using hx
    exact ⟨O.act T z, (hΦ.1 T z).trans (congrArg _ (funext hz))⟩
  · rintro c x ⟨z, rfl⟩
    exact ⟨O.star z, hΦ.2 z⟩

end ShadedPlanar
