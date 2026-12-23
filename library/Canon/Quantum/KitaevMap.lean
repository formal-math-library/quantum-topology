import Canon.CombinatorialMap.Basic
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Dynamics.PeriodicPts.Defs

/-!
# Kitaev's quantum double model on a cell decomposition

The quantum double model of a finite group `G` on a cell decomposition of a closed oriented
surface, given as a combinatorial map `M`, with one copy of `ℂ[G]` on each edge. An orientation of
the edges chooses for each edge the dart at which it starts. The gauge transformation by `g` at a
vertex multiplies labels of edges leaving the vertex by `g` on the left and labels of edges
entering it by `g⁻¹` on the right; a loop is conjugated. The face term keeps the labellings whose
ordered product around the face is trivial.

## Main definitions

* `CombinatorialMapB.gaugeTransform`: the gauge transformation at a vertex on labellings.
* `CombinatorialMapB.quantumDoubleVertexTerm`: the average `A_v` of the gauge transformations.
* `CombinatorialMapB.quantumDoubleFaceTerm`: the projection `B_f` onto trivial holonomy.
* `CombinatorialMapB.quantumDoubleHamiltonian`: the Hamiltonian `-∑ A_v - ∑ B_f`.
-/

namespace CombinatorialMapB

variable {D V E F : Type*} [Finite D] {G : Type*} [Group G]

/-- The gauge transformation by `g` at the vertex `v` for edges oriented by `o`, the edge `e`
starting at the dart `o e`: the label of an edge is multiplied by `g` on the left if it starts at
`v` and by `g⁻¹` on the right if it ends at `v`. -/
def gaugeTransform [DecidableEq V] (M : CombinatorialMapB D V E F)
    (o : {dir : E → D // ∀ e, M.edge (dir e) = e}) (v : V) (g : G) (x : E → G) : E → G :=
  fun e => (if M.vert (o.1 e) = v then g else 1) * x e *
    (if M.vert (M.flip (o.1 e)) = v then g⁻¹ else 1)

/-- The group element read along the dart `d`: the label of its edge if the edge starts at `d`,
and its inverse otherwise. -/
def dartValue [DecidableEq D] (M : CombinatorialMapB D V E F)
    (o : {dir : E → D // ∀ e, M.edge (dir e) = e}) (x : E → G) (d : D) : G :=
  if o.1 (M.edge d) = d then x (M.edge d) else (x (M.edge d))⁻¹

/-- The ordered product of the group elements read once around the face of the dart `d`, starting
along `d`. -/
noncomputable def faceHolonomy [DecidableEq D] (M : CombinatorialMapB D V E F)
    (o : {dir : E → D // ∀ e, M.edge (dir e) = e}) (x : E → G) (d : D) : G :=
  ((List.range (Function.minimalPeriod (M.rot⁻¹ * M.flip) d)).map fun k =>
    M.dartValue o x (((M.rot⁻¹ * M.flip) ^ k) d)).prod

variable [Fintype E] [DecidableEq E] [Fintype G] [DecidableEq G]

/-- The vertex term `A_v = |G|⁻¹ ∑_g A_v^g` of the quantum double model: the average over `g` of
the operators that send the basis vector of a labelling of the edges to that of its gauge
transform by `g` at `v`, in which a label `x` becomes `g x` on an edge pointing away from `v` and
`x g⁻¹` on an edge pointing towards it.

See more: fhhw-topological-entanglement-renyi p.5
Convention: a loop at v both leaves and enters it, so its label is conjugated. -/
noncomputable def quantumDoubleVertexTerm [DecidableEq V] (M : CombinatorialMapB D V E F)
    (o : {dir : E → D // ∀ e, M.edge (dir e) = e}) (G : Type*) [Group G] [Fintype G]
    [DecidableEq G] (v : V) :
    EuclideanSpace ℂ (E → G) →L[ℂ] EuclideanSpace ℂ (E → G) :=
  (Fintype.card G : ℂ)⁻¹ • ∑ g : G, Matrix.toEuclideanCLM (𝕜 := ℂ)
    (Matrix.of fun y x : E → G => if y = M.gaugeTransform o v g x then 1 else 0)

open Classical in
/-- The face term `B_f` of the quantum double model: the orthogonal projection onto the span of
the labellings of the edges whose ordered product around `f` is the identity, a label entering as
itself when its edge is run through along the orientation and as its inverse otherwise.

See more: fhhw-topological-entanglement-renyi p.5
Convention: the walk follows the face, lying on its left, and may start at any of its darts; all starts are asked, which is no restriction, as they give conjugate products. -/
noncomputable def quantumDoubleFaceTerm [DecidableEq D] (M : CombinatorialMapB D V E F)
    (o : {dir : E → D // ∀ e, M.edge (dir e) = e}) (G : Type*) [Group G] [Fintype G]
    [DecidableEq G] (f : F) :
    EuclideanSpace ℂ (E → G) →L[ℂ] EuclideanSpace ℂ (E → G) :=
  Matrix.toEuclideanCLM (𝕜 := ℂ)
    (Matrix.diagonal fun x : E → G =>
      if ∀ d, M.face d = f → M.faceHolonomy o x d = 1 then 1 else 0)

/-- The Hamiltonian `H = -∑_v A_v - ∑_f B_f` of Kitaev's quantum double model of the finite group
`G` on a cell decomposition `M` of a closed oriented surface, with edges oriented by `o`. Its
Hilbert space has the labellings `E → G` as orthonormal basis: it is the tensor product of one
`ℂ[G]` for each edge.

See more: fhhw-topological-entanglement-renyi p.5
Convention: the source's ∑ (1 - A) + ∑ (1 - B) less the number of vertices and faces; any cell decomposition of a closed oriented surface in place of its square lattice. -/
noncomputable def quantumDoubleHamiltonian [DecidableEq D] [Fintype V] [DecidableEq V]
    [Fintype F] (M : CombinatorialMapB D V E F)
    (o : {dir : E → D // ∀ e, M.edge (dir e) = e}) (G : Type*) [Group G] [Fintype G]
    [DecidableEq G] : EuclideanSpace ℂ (E → G) →L[ℂ] EuclideanSpace ℂ (E → G) :=
  -(∑ v, M.quantumDoubleVertexTerm o G v) - ∑ f, M.quantumDoubleFaceTerm o G f

end CombinatorialMapB
