import Canon.PlanarAlgebra.GraphPlanarAlgebra
import Mathlib.Algebra.Colimit.DirectLimit
import Mathlib.Data.Matrix.Block

/-!
# String algebras

The string algebra of a bipartite graph is spanned by the pairs of paths of the same length that
start at a distinguished vertex `⋆` and end at a common vertex.  The pairs of paths of length `n`
are the matrix units of a finite-dimensional algebra, and every pair is identified with the sum of
its prolongations by one edge.

The vertex `⋆` stands outside the graph and is joined to it by finitely many edges.  A single edge,
to a vertex of the graph, gives the strings that start at that vertex; in general, the numbers of
edges from `⋆` are the sizes of the matrix algebras that make up the first level.

## Main definitions

* `Published2.Paragroup.WeightedGraph`: a graph with Perron–Frobenius weights.
* `Published2.Paragroup.StringGraph`: a graph with weights and with edges from `⋆`.
* `Published2.Paragroup.StringGraph.Level`: the algebra spanned by the pairs of paths of one length.
* `Published2.Paragroup.StringGraph.string`: a pair of paths.
* `Published2.Paragroup.StringGraph.startProj`: the projection onto the paths from one vertex.
* `Published2.Paragroup.StringGraph.incl`: the inclusion of a level in the next one.
* `Published2.Paragroup.StringGraph.Alg`: the string algebra, the union of all levels.
-/

open Matrix

namespace Published2.Paragroup

/-- An edge of a graph that ends at the vertex `w`.

See more: standard textbooks -/
@[ext]
structure EdgeTo {V : Type} (G : BipartiteMultigraph V) (w : V) where
  /-- The vertex at which it starts. -/
  source : V
  /-- Which of the edges between the two vertices it is. -/
  index : Fin (G.adj source w)

/-- A bipartite graph with positive weights on its vertices that satisfy the Perron–Frobenius
condition: the weights of the neighbours of a vertex, counted with multiplicity, add up to a
constant times its own weight. Every vertex has finitely many edges.

See more: jones-penneys-embedding-theorem-finite p.15
Convention: the graph may be infinite or disconnected, and the weights are not normalised. -/
structure WeightedGraph (V : Type) where
  /-- The graph. -/
  graph : BipartiteMultigraph V
  /-- There are finitely many edges at a vertex. -/
  finite_edge : ∀ w, Finite (EdgeTo graph w)
  /-- The weights of the vertices. -/
  weight : V → ℝ
  /-- The weights are positive. -/
  weight_pos : ∀ v, 0 < weight v
  /-- The Perron–Frobenius eigenvalue. -/
  eigenvalue : ℝ
  /-- The eigenvalue is positive. -/
  eigenvalue_pos : 0 < eigenvalue
  /-- The Perron–Frobenius condition, a sum over the edges at a vertex. -/
  sum_weight : ∀ w, ∑ᶠ e : EdgeTo graph w, weight e.source = eigenvalue * weight w

/-- A graph from which a string algebra is made: a graph with weights, and a distinguished vertex
`⋆` outside it that is joined to it by finitely many edges, at least one.

See more: jones-penneys-embedding-theorem-finite p.14
Convention: `⋆` may be joined to vertices on both sides. -/
structure StringGraph (V : Type) extends WeightedGraph V where
  /-- The edges from `⋆` to a vertex. -/
  Start : V → Type
  /-- There are finitely many edges from `⋆`. -/
  finite_start : Finite (Σ v, Start v)
  /-- There is an edge from `⋆`. -/
  nonempty_start : Nonempty (Σ v, Start v)

namespace StringGraph

variable {V : Type} (Γ : StringGraph V)

/-- The paths of length `n` from `⋆` to a vertex: an edge from `⋆`, then `n` edges of the graph.

See more: jones-penneys-embedding-theorem-finite p.14 -/
inductive Path : ℕ → V → Type
  /-- An edge from `⋆`. -/
  | start {v : V} (s : Γ.Start v) : Path 0 v
  /-- A path prolonged by an edge. -/
  | snoc {n : ℕ} {w : V} (e : EdgeTo Γ.graph w) (p : Path n e.source) : Path (n + 1) w

/-- A path of positive length is a shorter path with a last edge. -/
def pathSuccEquiv (n : ℕ) (w : V) :
    Γ.Path (n + 1) w ≃ Σ e : EdgeTo Γ.graph w, Γ.Path n e.source where
  toFun | .snoc e p => ⟨e, p⟩
  invFun q := .snoc q.1 q.2
  left_inv | .snoc _ _ => rfl
  right_inv _ := rfl

/-- The vertex at which a path enters the graph. -/
def Path.entry {Γ : StringGraph V} : ∀ {n : ℕ} {v : V}, Γ.Path n v → V
  | _, v, .start _ => v
  | _, _, .snoc _ p => p.entry

noncomputable instance (w : V) : Fintype (EdgeTo Γ.graph w) := @Fintype.ofFinite _ (Γ.finite_edge w)

noncomputable instance (w : V) : DecidableEq (EdgeTo Γ.graph w) := Classical.decEq _

instance finite_path : ∀ (n : ℕ) (v : V), Finite (Γ.Path n v)
  | 0, v =>
    have := Γ.finite_start
    .of_injective (fun | .start s => (⟨v, s⟩ : Σ v, Γ.Start v)) fun
      | .start s, .start t, h => by rw [sigma_mk_injective h]
  | n + 1, w =>
    have := finite_path n
    .of_equiv _ (Γ.pathSuccEquiv n w).symm

noncomputable instance (n : ℕ) (v : V) : Fintype (Γ.Path n v) := Fintype.ofFinite _

noncomputable instance (n : ℕ) (v : V) : DecidableEq (Γ.Path n v) := Classical.decEq _

/-- The algebra spanned by the pairs of paths of length `n` from `⋆` to a common vertex: for every
vertex, the matrices indexed by the paths to it.

See more: jones-penneys-embedding-theorem-finite p.14
See more: asaeda-haagerup-exotic-subfactors p.14 -/
abbrev Level (n : ℕ) : Type := ∀ v, Matrix (Γ.Path n v) (Γ.Path n v) ℂ

variable {Γ}

open Classical in
/-- The string made of two paths of length `n` with a common end, an element of the algebra of the
pairs of such paths: the matrix unit which they index.

See more: asaeda-haagerup-exotic-subfactors p.14 -/
noncomputable def string {n : ℕ} {v : V} (p q : Γ.Path n v) : Γ.Level n :=
  Pi.single v (Matrix.single p q 1)

variable (Γ)

open Classical in
/-- The projection onto the paths of length `n` that enter the graph at the vertex `v`.

See more: standard textbooks -/
noncomputable def startProj (n : ℕ) (v : V) : Γ.Level n :=
  fun _ => Matrix.diagonal fun p => if p.entry = v then 1 else 0

/-- The inclusion of the algebra of a level in that of the next one: a pair of paths becomes the sum
over all edges from their common end of the pairs of paths prolonged by that edge.

See more: jones-penneys-embedding-theorem-finite p.14 -/
noncomputable def incl (n : ℕ) : Γ.Level n →⋆ₐ[ℂ] Γ.Level (n + 1) where
  toFun x w := (Matrix.blockDiagonal' fun e : EdgeTo Γ.graph w => x e.source).submatrix
    (Γ.pathSuccEquiv n w) (Γ.pathSuccEquiv n w)
  map_one' := funext fun w => by
    change (blockDiagonal' 1).submatrix _ _ = 1
    rw [blockDiagonal'_one, submatrix_one_equiv]
  map_mul' x y := funext fun w => by
    simp only [Pi.mul_apply, blockDiagonal'_mul, submatrix_mul_equiv]
  map_zero' := by
    ext w p q
    simp [blockDiagonal'_apply]
  map_add' x y := by
    ext w p q
    simp only [submatrix_apply, blockDiagonal'_apply, Pi.add_apply, Matrix.add_apply]
    split_ifs <;> simp
  commutes' r := funext fun w => by
    simp only [Pi.algebraMap_apply, algebraMap_eq_diagonal]
    change (blockDiagonal' fun _ => diagonal fun _ => r).submatrix _ _ = diagonal fun _ => r
    rw [blockDiagonal'_diagonal, submatrix_diagonal_equiv]
    rfl
  map_star' x := funext fun w => by
    simp only [Pi.star_apply, star_eq_conjTranspose, conjTranspose_submatrix,
      blockDiagonal'_conjTranspose]

/-- The inclusion of a level in any later one. -/
noncomputable def inclOfLE {m n : ℕ} (h : m ≤ n) : Γ.Level m →⋆ₐ[ℂ] Γ.Level n :=
  Nat.leRec (motive := fun n _ => Γ.Level m →⋆ₐ[ℂ] Γ.Level n) (StarAlgHom.id ℂ _)
    (fun n _ f => (Γ.incl n).comp f) h

theorem inclOfLE_self (n : ℕ) : Γ.inclOfLE le_rfl = StarAlgHom.id ℂ (Γ.Level n) :=
  Nat.leRec_self _ _

theorem inclOfLE_succ {m n : ℕ} (h : m ≤ n) :
    Γ.inclOfLE (h.trans n.le_succ) = (Γ.incl n).comp (Γ.inclOfLE h) :=
  Nat.leRec_succ _ _ h

instance : DirectedSystem Γ.Level fun _ _ h => Γ.inclOfLE h where
  map_self n x := by simp [inclOfLE_self]
  map_map k m n hkm hmn x := by
    induction hmn with
    | refl => simp [inclOfLE_self]
    | step h ih =>
      rw [Γ.inclOfLE_succ h, Γ.inclOfLE_succ (hkm.trans h), StarAlgHom.comp_apply, ih,
        StarAlgHom.comp_apply]

/-- The string algebra of a graph: the union of the algebras of all levels, each of them included in
the next one.

See more: asaeda-haagerup-exotic-subfactors p.14
Convention: this is the algebra before its completion to a von Neumann algebra. -/
abbrev Alg : Type := DirectLimit Γ.Level fun _ _ h => Γ.inclOfLE h

/-- The element of the string algebra given by an element of a level. -/
noncomputable def ofLevel (n : ℕ) : Γ.Level n →⋆ₐ[ℂ] Γ.Alg where
  __ := DirectLimit.Algebra.of Γ.Level _ n
  map_star' _ := (DirectLimit.star_def ..).symm

end StringGraph

end Published2.Paragroup
