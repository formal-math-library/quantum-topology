/-
Statements on graph planar algebras and the embedding theorem of Jones and Penneys.
-/
import Canon.PlanarAlgebra.Shaded.PrincipalGraph
import Mathlib.Analysis.CStarAlgebra.Matrix

/-!
# The bipartite graph planar algebra and the embedding theorem

## Main statements

* `BipartiteMultigraph.planarAlgebra_isPlanarStarAlgebra`
* `ShadedPlanar.principalGraph_of_finiteDepth`
* `ShadedPlanar.exists_embedding_graphPlanarAlgebra`
-/

universe u v

open ShadedPlanar

/-- For a finite connected bipartite graph with an edge, a Perron–Frobenius pair exists, is
unique up to scaling, and its eigenvalue bounds every eigenvalue; for every such pair the state
sums do not depend on the standard form within an isotopy class, make the loop functions a shaded
planar ∗-algebra in which contractible loops of both shadings count `δ`, and only depend on the
ratios of the weights.

Catalogue: qt-thm-w-the-bipartite-graph-planar-algebra-of-a-weighted
First proved or stated (we believe): Jones (2000), The planar algebra of a bipartite graph. -/
theorem BipartiteMultigraph.planarAlgebra_isPlanarStarAlgebra {V : Type u} [Fintype V]
    (G : BipartiteMultigraph V) (hconn : G.simpleGraph.Connected)
    (hedge : ∃ v w, G.adj v w ≠ 0) :
    (∃ δ lam, G.IsPerronFrobenius δ lam) ∧
      (∀ δ δ' lam lam', G.IsPerronFrobenius δ lam → G.IsPerronFrobenius δ' lam' →
        δ' = δ ∧ ∃ c : ℝ, 0 < c ∧ lam' = c • lam) ∧
      ∀ δ lam (hpf : G.IsPerronFrobenius δ lam),
        (∀ (μ : ℝ) (f : V → ℝ), f ≠ 0 → (∀ v, ∑ w, (G.adj v w : ℝ) * f w = μ * f v) → |μ| ≤ δ) ∧
        (∀ {ι : Type} {X : ι → Colour} {Y : Colour} (T T' : Picture X Y), Isotopic T T' →
          (G.planarAlgebra lam hpf.2.1).act T = (G.planarAlgebra lam hpf.2.1).act T') ∧
        IsPlanarAlgebra (G.planarAlgebra lam hpf.2.1) ∧
        HasLoopValue (G.planarAlgebra lam hpf.2.1) (δ : ℂ) ∧
        IsPlanarStarAlgebra (G.planarAlgebra lam hpf.2.1) ∧
        ∀ (c : ℝ) (hc : 0 < c) {ι : Type} {X : ι → Colour} {Y : Colour} (T : Picture X Y),
          (G.planarAlgebra (c • lam) fun v => mul_pos hc (hpf.2.1 v)).act T =
            (G.planarAlgebra lam hpf.2.1).act T :=
  sorry

namespace ShadedPlanar

/-- For a subfactor planar algebra every `P (+, n)` is a finite-dimensional C*-algebra, the Jones
projection ideals are two-sided and the relation on minimal projections outside them is an
equivalence. As in the source, this much holds for every depth, and so does the shape of the graph
apart from its finiteness: `PlanarEmbedding.principalGraph_of_isSubfactor`. With finite depth, the
principal graph is finite, connected and bipartite by parity of depth, the trace gives a
well-defined positive eigenvector with eigenvalue `δ` of its adjacency matrix, and `δ` is the
Perron–Frobenius eigenvalue and the operator norm of that matrix.

Catalogue: qt-thm-w-principal-graph-of-a-finite-depth-subfactor-plan
First proved or stated (we believe): Goodman, de la Harpe, Jones (1989), Coxeter graphs and towers of algebras. -/
theorem principalGraph_of_finiteDepth {P : Colour → Type u} [∀ c, AddCommGroup (P c)]
    [∀ c, Module ℂ (P c)] (O : Operations P) (δ : ℝ) (h : IsSubfactor O δ)
    (hfd : O.HasFiniteDepth) :
    (∀ n, ∃ (A : Type) (_ : CStarAlgebra A) (e : P (false, n) ≃ₗ[ℂ] A),
      Module.Finite ℂ A ∧ e (O.unit false n) = 1 ∧ (∀ x y, e (O.mul x y) = e x * e y) ∧
        ∀ x, e (O.star x) = star (e x)) ∧
    (∀ (n : ℕ) (x y : P (false, n)), x ∈ O.basicIdeal n →
      O.mul y x ∈ O.basicIdeal n ∧ O.mul x y ∈ O.basicIdeal n) ∧
    (∀ n, Equivalence fun p q : {p : P (false, n) //
      O.IsMinimalProjection p ∧ p ∉ O.basicIdeal n} => O.MvNEquiv p.1 q.1) ∧
    (Finite O.GraphVertex ∧ (O.principalGraph h).1.simpleGraph.Connected) ∧
    (∀ v w, (O.principalGraph h).1.adj v w ≠ 0 → (Even v.1 ↔ ¬ Even w.1)) ∧
    (∀ (n : ℕ) (p : P (false, n)) (hp : O.IsMinimalProjection p ∧ p ∉ O.basicIdeal n),
      O.rightTrace p = (O.vertexDim (O.vertexMk p hp) : ℂ) ∧
      ∀ (q : P (false, n + 1))
        (hq : O.IsMinimalProjection q ∧ q ∉ O.basicIdeal (n + 1)),
        (O.principalGraph h).1.adj (O.vertexMk p hp) (O.vertexMk q hq) = O.edgeDim p q) ∧
    ∀ [Fintype O.GraphVertex] [DecidableEq O.GraphVertex],
      (O.principalGraph h).1.IsPerronFrobenius δ O.vertexDim ∧
      (∀ (μ : ℝ) (f : O.GraphVertex → ℝ), f ≠ 0 →
        (∀ v, ∑ w, ((O.principalGraph h).1.adj v w : ℝ) * f w = μ * f v) → |μ| ≤ δ) ∧
      ‖Matrix.toEuclideanCLM (𝕜 := ℝ)
        (Matrix.of fun v w => ((O.principalGraph h).1.adj v w : ℝ))‖ = δ :=
  sorry

/-- The embedding theorem of Jones and Penneys: for a subfactor planar algebra with finite
principal graph the traces of minimal projections form a Perron–Frobenius eigenvector with
eigenvalue `δ`, the norm of the graph, and the planar algebra maps injectively, by a homomorphism
of planar ∗-algebras, to the graph planar algebra of its principal graph, the image being closed
under all operations.

Catalogue: qt-thm-w-jonespenneys-embedding-theorem-finite-depth
First proved or stated (we believe): Jones, Penneys (2011), The embedding theorem for finite depth subfactor planar algebras; Morrison, Walker (2010), The graph planar algebra embedding theorem [independent proof, includes infinite depth]. -/
theorem exists_embedding_graphPlanarAlgebra {P : Colour → Type u} [∀ c, AddCommGroup (P c)]
    [∀ c, Module ℂ (P c)] (O : Operations P) (δ : ℝ) (h : IsSubfactor O δ)
    [Fintype O.GraphVertex] [DecidableEq O.GraphVertex] :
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
          LinearMap.range (Φ c) :=
  sorry

end ShadedPlanar
