import Canon.Skein.Graph.TensorEvaluation

/-!
# Contraction of graphs with matrices on the edges

Consider a graph whose vertices are `n`-valent sources and sinks, with an `n × n` matrix on every
edge and on every circle component. It is a network of tensors: at a vertex stands the alternating
tensor. The contraction of the network is a number.

A relative graph has in addition one univalent source `s` and one univalent sink `t`. Its
contraction leaves one index at `s` and one at `t`, so it is an `n × n` matrix.

If all matrices are the identity, the indices at the two ends of an edge agree. Then the values are
state sums: sums over the colourings of the edges with `n` colours of the products of the signs at
the vertices.

## Main definitions

* `Published.Skein.graphScalar D A B`: the number of the graph `D` with the matrices `A e` on the
  edges and `B l` on the circles.
* `Published.Skein.graphMatrix D s t A B`: the matrix of the relative graph `D`.
-/

noncomputable section

namespace Published.Skein

open _root_.Skein

variable {n : ℕ} {R : Type*} [CommRing R] (D : SikoraGraph)

/-- The **contraction `θ(D)`** of a graph `D` of `n`-valent sources and sinks, for the matrix `A e`
on every edge `e` and the matrix `B l` on every circle component `l`.

It is the product of the traces of the matrices `B l` with the sum over all ways to put an index
from `1` to `n` on both ends of every edge. The summand is the product of the entries of the
matrices `A e`, in the row of the index at the end of `e` and the column of the index at its
beginning, and of the signs of the indices at the vertices, read in the order of the edges there.

See more: sikora-sln-character-varieties-graphs p.14
Convention: any matrices are allowed, where the source takes the values of a representation in `SL(n, R)` at the labels of the edges and circles; for vertices of other valencies the formula is kept. -/
def graphScalar (A : D.E → Matrix (Fin n) (Fin n) R) (B : D.L → Matrix (Fin n) (Fin n) R) : R :=
  (∏ᶠ l, (B l).trace) * ∑ᶠ f : D.E × Bool → Fin n,
    (∏ᶠ e, A e (f (e, true)) (f (e, false))) * ∏ᶠ v, D.vertexTensor R n v f

open Classical in
/-- The **contraction `Θ(D)`** of a relative graph `D` with the univalent source `s` and the
univalent sink `t`, for the matrix `A e` on every edge `e` and the matrix `B l` on every circle
component `l`.

It is the matrix whose entry in row `i` and column `j` is given by the formula of
`Published.Skein.graphScalar`, where the sum runs over the indices which are `j` at `s` and `i` at
`t`, and the signs are taken at the other vertices only.

See more: sikora-sln-character-varieties-graphs p.14
Convention: any matrices are allowed, where the source takes the values of a representation in `SL(n, R)` at the labels of the edges and circles; for vertices of other valencies the formula is kept. -/
def graphMatrix (s t : D.V) (A : D.E → Matrix (Fin n) (Fin n) R)
    (B : D.L → Matrix (Fin n) (Fin n) R) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j => (∏ᶠ l, (B l).trace) * ∑ᶠ f : D.E × Bool → Fin n,
    if (∀ e, D.src e = s → f (e, false) = j) ∧ ∀ e, D.tgt e = t → f (e, true) = i then
      (∏ᶠ e, A e (f (e, true)) (f (e, false))) *
        ∏ᶠ v : {v : D.V // v ≠ s ∧ v ≠ t}, D.vertexTensor R n v f
    else 0

end Published.Skein
