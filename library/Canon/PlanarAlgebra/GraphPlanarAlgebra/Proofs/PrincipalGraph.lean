/-
The proof of the theorem on the principal graph of a finite-depth subfactor planar algebra.
-/
import Canon.Lemmas.PlanarAlgebra.Embedding.AnyDepth
import Canon.PlanarAlgebra.GraphPlanarAlgebra.Statements

/-!
# The principal graph of a finite-depth subfactor planar algebra

The algebras `P (+, n)` have a faithful positive trace, so they embed into matrices and have a
finite structure of minimal projections; the boxes between representatives of neighbouring
vertices give the eigenvector equation at every vertex.
-/

universe u

namespace ShadedPlanar

open PlanarEmbedding

/-- For a subfactor planar algebra of finite depth the principal graph is finite, connected and
bipartite, and the trace is a Perron–Frobenius eigenvector of it with eigenvalue the loop value,
which is the norm of its adjacency matrix.

Route: only the finiteness of the graph needs finite depth
(`PlanarEmbedding.principalGraph_of_isSubfactor`).  That the spaces with their positive trace are
finite-dimensional C*-algebras is `PlanarEmbedding.exists_cstarAlgebra_equiv`, and that the numbers
of edges depend on the classes of projections alone is `PlanarEmbedding.adj_vertexMk`.  Instead of
the Bratteli diagram of the tower and Jones's basic construction, the boxes from a minimal
projection outside the ideal into the projection one level below with a string added are shown to
resolve that projection (`PlanarEmbedding.VertexSystem.complete`), and closing all strings gives
the eigenvector equation (`PlanarEmbedding.EdgeFrame.eigen`); finiteness and connectedness come
from `PlanarEmbedding.VertexSystem.finite_vertices` and
`PlanarEmbedding.VertexSystem.exists_count_ne_zero`; the norm from the Perron–Frobenius theorem
(`PlanarEmbedding.l2_opNorm_eq_of_pos_eigenvector`). -/
theorem principalGraph_of_finiteDepth_proved {P : Colour → Type u} [∀ c, AddCommGroup (P c)]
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
        (Matrix.of fun v w => ((O.principalGraph h).1.adj v w : ℝ))‖ = δ := by
  obtain ⟨hC, hI, hE, hconn, hbip, htr, hfin, hPF⟩ := principalGraph_of_isSubfactor O δ h
  exact ⟨hC, hI, hE, ⟨hfin hfd, hconn⟩, hbip, htr, @hPF⟩

end ShadedPlanar
