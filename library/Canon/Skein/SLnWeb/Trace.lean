import Canon.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup.Core
import Canon.Skein.Graph.TensorEvaluation

/-!
# Trace functions of webs

A graph in a space `X`, together with a path from the base point to the image of every vertex and
to a point of every circle component, gives an element of the fundamental group on every edge and
on every circle.  For a representation of the fundamental group in `SL_n`, its trace function is
the contraction of the matrices of the edges with the alternating tensors at the vertices, times
the traces of the circles.

## Main definitions

* `Skein.GraphRep.BasePaths x₀ D`: the paths from the base point.
* `Skein.GraphRep.edgeClass`, `Skein.GraphRep.circleClass`: the elements of `π₁(X, x₀)`.
* `Skein.GraphRep.webTrace`: the trace function.
-/

universe u v

open unitInterval

open scoped MatrixGroups

noncomputable section

namespace Skein

open SikoraGraph

variable {X : Type u} [TopologicalSpace X] {n : ℕ}

namespace GraphRep

/-- A choice, for the graph `D` in `X`, of a path from the base point `x₀` to the image of every
vertex, and of a path from `x₀` to the image of a point of every circle component.

See more: sikora-sln-character-varieties-graphs p.11
Convention: on a circle the chosen point is the one with parameter `0`. -/
structure BasePaths (x₀ : X) (D : GraphRep X n) where
  vertex : ∀ v, Path x₀ (D.map (D.graph.vertex v))
  circle : ∀ l, Path x₀ (D.map (D.graph.cellPoint (.inr l) 0))

/-- The path in `X` along the edge `e`, from the image of its beginning to that of its end. -/
def edgePath (D : GraphRep X n) (e : D.graph.E) :
    Path (D.map (D.graph.vertex (D.graph.src e))) (D.map (D.graph.vertex (D.graph.tgt e))) where
  toFun t := D.map (D.graph.cellPoint (.inl e) t)
  continuous_toFun := D.map.continuous.comp (continuous_quot_mk.comp (continuous_inr.comp
    (continuous_inl.comp (continuous_const.prodMk continuous_id))))
  source' := congrArg D.map (Quot.sound (Glue.src e))
  target' := congrArg D.map (Quot.sound (Glue.tgt e))

/-- The loop in `X` along the circle component `l`. -/
def circlePath (D : GraphRep X n) (l : D.graph.L) :
    Path (D.map (D.graph.cellPoint (.inr l) 0)) (D.map (D.graph.cellPoint (.inr l) 0)) where
  toFun t := D.map (D.graph.cellPoint (.inr l) t)
  continuous_toFun := D.map.continuous.comp (continuous_quot_mk.comp (continuous_inr.comp
    (continuous_inr.comp (continuous_const.prodMk continuous_id))))
  source' := rfl
  target' := congrArg D.map (Quot.sound (Glue.loop l)).symm

variable {x₀ : X}

/-- The element of `π₁(X, x₀)` of the edge `e` from `u` to `w`: the loop along the chosen path to
`u`, then along `e`, then back along the chosen path to `w`, the left factor of a product being
traversed first. -/
def edgeClass (D : GraphRep X n) (α : D.BasePaths x₀) (e : D.graph.E) :
    FundamentalGroup.Concat X x₀ :=
  .mk (((α.vertex (D.graph.src e)).trans (D.edgePath e)).trans (α.vertex (D.graph.tgt e)).symm)

/-- The element of `π₁(X, x₀)` of the circle component `l`: the loop along the chosen path to the
circle, once around it, and back. -/
def circleClass (D : GraphRep X n) (α : D.BasePaths x₀) (l : D.graph.L) :
    FundamentalGroup.Concat X x₀ :=
  .mk (((α.circle l).trans (D.circlePath l)).trans (α.circle l).symm)

/-- The trace `tr_D(ρ)` of the graph `D` in `X` at a representation `ρ` of `π₁(X, x₀)` in
`SL_n(K)`, for the chosen paths `α`: every edge `e` gets an index `a e` at its beginning and an
index `b e` at its end; the product of the entries `ρ(g_e)` in row `a e` and column `b e` and of
the sign at each vertex of the indices at it, in the order of the numbering, is summed over all
assignments, and multiplied by the trace of `ρ(g_c)` for every circle `c`.

See more: sikora-sln-character-varieties-graphs p.14
Convention: products in `π₁` traverse the left factor first, so the beginning of an edge gives the row; `K` is any commutative ring. -/
def webTrace {K : Type v} [CommRing K] (D : GraphRep X n) (α : D.BasePaths x₀)
    (ρ : FundamentalGroup.Concat X x₀ →* SL(n, K)) : K :=
  (∏ᶠ l : D.graph.L,
      Matrix.trace (ρ (D.circleClass α l) : Matrix (Fin n) (Fin n) K)) *
    ∑ᶠ f : D.graph.E × Bool → Fin n,
      (∏ᶠ e : D.graph.E,
          (ρ (D.edgeClass α e) : Matrix (Fin n) (Fin n) K) (f (e, false)) (f (e, true))) *
        ∏ᶠ v : D.graph.V, D.graph.vertexTensor K n v f

end GraphRep

variable (X) in
/-- The element `L_g` of the skein algebra `A_n(X)` of graphs in `X`: the class of the graph that
is one circle without vertices, mapped along a loop at `x₀` that represents `g`.  It depends only
on the conjugacy class of `g`.

See more: sikora-sln-character-varieties-graphs p.7
See more: sikora-sln-character-varieties-graphs p.10
Convention: `L_g` denotes the class of this graph in `A_n(X)`; `X` is any space and `n` any natural number, where the source takes `X` path connected and `n` positive. -/
def GraphSkeinAlgebra.loop (R : Type v) [CommRing R] (n : ℕ) {x₀ : X}
    (g : FundamentalGroup.Concat X x₀) : GraphSkeinAlgebra X R n :=
  GraphSkeinAlgebra.of X R n (loopGraph n g)

end Skein
