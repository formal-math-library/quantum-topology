import Mathlib.Data.Setoid.Basic
import Mathlib.Data.Fintype.Quotient
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-!
# Transfer matrices of the Potts model on connectivity states

By the expansion of Fortuin and Kasteleyn, the partition function of the Potts model on a graph is a
sum over the sets of edges: every edge has one weight when it is absent and another one when it is
present, and every connected component has the weight `c`, the number of colours. When the graph is
built up in steps from a row of sites, all that matters at each moment is which sites are connected,
a partition of the row. So the steps act on the linear combinations of partitions.

## Main definitions

* `Published3.PottsModel.joinOperator d i j`: joins the blocks of the sites `i` and `j`.
* `Published3.PottsModel.detachOperator c i`: takes the site `i` out of its block.
* `Published3.PottsModel.Step`: the steps in which a graph is built.
* `Published3.PottsModel.Step.operator c d`: the action of a step on the partitions.
* `Published3.PottsModel.transferMatrix c d`: the action of a sequence of steps.
* `Published3.PottsModel.partitionFunction c d`: the value of the sum over the sets of edges.
-/

namespace Published3.PottsModel

variable {ι R : Type*} [CommSemiring R]

open scoped Classical in
/-- The **join operator** `J_{ij}` on the linear combinations of the partitions of a set of sites:
it joins the blocks of `i` and `j` into one block. A partition that has `i` and `j` in one block
already is multiplied by `d`, the weight of a new cycle.

See more: standard notion (Salas and Sokal, Transfer matrices and partition-function zeros for
antiferromagnetic Potts models I, arXiv:cond-mat/0004330, §3.2, eq. (3.33) (after Blöte and
Nightingale, 1982))
Convention: the Potts model has `d = 1`; the general `d` counts cycles. -/
noncomputable def joinOperator (d : R) (i j : ι) : Module.End R (Setoid ι →₀ R) :=
  Finsupp.linearCombination R fun r =>
    if r i j then .single r d else .single (r ⊔ Relation.EqvGen.setoid fun x y => x = i ∧ y = j) 1

open scoped Classical in
/-- The **detach operator** `D_i` on the linear combinations of the partitions of a set of sites: it
takes `i` out of its block and makes it a block of its own. A partition in which `i` is a block of
its own already is multiplied by `c`, the weight of a component of the graph: no later edge reaches
this block.

See more: standard notion (Salas and Sokal, Transfer matrices and partition-function zeros for antiferromagnetic Potts models I) -/
noncomputable def detachOperator (c : R) (i : ι) : Module.End R (Setoid ι →₀ R) :=
  Finsupp.linearCombination R fun r =>
    if ∀ x, r i x → x = i then .single r c else .single (r ⊓ Setoid.ker (· = i)) 1

/-- A **step in the construction of a graph** with weighted edges. At each moment every site of the
row `ι` carries one vertex of the graph, and only these vertices get new edges. Each new edge has
the weights `a` and `p`, for the edge sets that do not and that do contain it. The Potts model with
the coupling `v` on an edge has `a = 1` and `p = v`.

See more: standard notion (Salas and Sokal, Transfer matrices and partition-function zeros for antiferromagnetic Potts models I) -/
inductive Step (ι R : Type*)
  /-- An edge between the vertices at `i` and `j`. -/
  | edge (i j : ι) (a p : R)
  /-- A new vertex takes the place of the vertex at `i`. -/
  | vertex (i : ι)
  /-- A new vertex takes the place of the vertex at `i`, with an edge between the two. -/
  | verticalEdge (i : ι) (a p : R)

/-- The **elementary factor of the transfer matrix** that belongs to a step: `a + p J_{ij}` for an
edge between `i` and `j`, `D_i` for a new vertex at `i`, and `a D_i + p` for a new vertex at `i`
with an edge to the old one.

See more: standard notion (Salas and Sokal, Transfer matrices and partition-function zeros for antiferromagnetic Potts models I) -/
noncomputable def Step.operator (c d : R) : Step ι R → Module.End R (Setoid ι →₀ R)
  | edge i j (a := a) (p := p) => a • 1 + p • joinOperator d i j
  | vertex i => detachOperator c i
  | verticalEdge i (a := a) (p := p) => a • detachOperator c i + p • 1

/-- The **transfer matrix** of a sequence of steps: the product of their operators, where the first
step acts first.

See more: standard notion (Salas and Sokal, Transfer matrices and partition-function zeros for antiferromagnetic Potts models I) -/
noncomputable def transferMatrix (c d : R) (l : List (Step ι R)) : Module.End R (Setoid ι →₀ R) :=
  (l.map (Step.operator c d)).reverse.prod

open scoped Classical in
/-- The **partition function** of the graph that the steps `l` build from a row of sites without
edges, computed with the transfer matrix: the sum over the sets of edges of the product of the
weights of the edges, a factor `c` for each connected component and a factor `d` for each
independent cycle.

See more: standard notion (Salas and Sokal, Transfer matrices and partition-function zeros for
antiferromagnetic Potts models I, arXiv:cond-mat/0004330, eq. (2.4); §3.2 (after Fortuin and
Kasteleyn, 1972)) -/
noncomputable def partitionFunction [Fintype ι] (c d : R) (l : List (Step ι R)) : R :=
  Finsupp.linearCombination R (fun r : Setoid ι => c ^ Fintype.card (Quotient r))
    (transferMatrix c d l (.single ⊥ 1))

end Published3.PottsModel
