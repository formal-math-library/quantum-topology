/-
Extended surgered ribbon graphs, after Walker, On Witten's 3-manifold invariants.
-/
import Canon.RibbonGraph.Isotopy
import Canon.RibbonGraph.Monoidal

/-!
# Extended surgered ribbon graphs

An extended surgered ribbon graph is a coloured ribbon graph in the cube over the square, taken
up to isotopy, together with finitely many pairwise disjoint closed ribbons in its complement,
the surgery ribbons, which carry neither colours nor directions.

The ribbon graph is a ribbon diagram over the square (`RibbonGraphB.Diagram`).  The surgery
ribbons are recorded by their points, with the tangent line and the framing at each point; they
are the ribbons of some ribbon diagram without ends and without coupons, stripped of their
colours and directions.

## Main definitions

* `RibbonGraphB.Figure.bands`: the ribbons of a figure, stripped of colours and directions.
* `RibbonGraphB.Diagram.IsSurgeryLink`: a diagram of closed ribbons beside a diagram, with given
  stripped ribbons.
* `RibbonGraphB.ESRG.Rep`: ribbon diagrams with surgery ribbons, with their graph
  `RibbonGraphB.ESRG.Rep.graph` and their surgery ribbons
  `RibbonGraphB.ESRG.Rep.ribbons`.
* `RibbonGraphB.ESRG.Rep.IsIsotopy`, `RibbonGraphB.ESRG.Rep.Isotopic`: isotopy of
  ribbon diagrams with surgery ribbons.
* `RibbonGraphB.ESRG`: extended surgered ribbon graphs.

The equivalence of extended surgered ribbon graphs that have the same result of surgery is not
defined in this file.
-/

open CategoryTheory MonoidalCategory Set

universe v u

namespace RibbonGraphB

open FurtherNotions.CouponTurn

variable {C : Type u} [Category.{v} C]

/-- The ribbons of a figure stripped of their colours and directions: the set of all
`(p, τ, n)` such that `p` is a point of a ribbon of the figure, `τ` is a multiple, by a non-zero
number of either sign, of a tangent vector of the ribbon at `p` in its direction, and `n` is a
framing vector of the ribbon at `p`. The front side of a ribbon is kept. -/
def Figure.bands (T : Figure C) : Set ((ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)) :=
  {z | ∃ w ∈ T.1, ∃ a : ℝ, a ≠ 0 ∧ z = (w.1, a • w.2.1, w.2.2.1)}

variable [MonoidalCategory C] [RightRigidCategory C] {A B : Boundary C}

/-- The diagram `Λ` without ends is a family of closed ribbons beside the diagram `Γ` that puts
directions and colours on the surgery ribbons `S`: it has no coupon, it has no point in common
with `Γ`, and its ribbons stripped of their colours and directions are `S`. -/
def Diagram.IsSurgeryLink (Γ : Diagram A B)
    (S : Set ((ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)))
    (Λ : Diagram (Boundary.empty : Boundary C) Boundary.empty) : Prop :=
  Λ.graph.coupons = 0 ∧ Disjoint Γ.support Λ.support ∧ Λ.figure.bands = S

/-- The type of the `C`-coloured ribbon diagrams with surgery ribbons, from the boundary `A` to
the boundary `B`, with colours in the set `P` of objects of `C`.

Such a diagram is a pair. Its first component, the graph, is a ribbon diagram over the square
from `A` to `B`, every ribbon of which has its colour in `P`. Its second component is the set of
the surgery ribbons: finitely many pairwise disjoint closed ribbons in the open cube, which meet
neither the graph nor each other, and which have neither colours nor directions. It is the set
of the `(p, τ, n)` where `p` is a point of a surgery ribbon, the line of `τ` is tangent to it at
`p`, and `n` is a framing vector at `p`: some ribbon diagram without ends and without coupons
that does not meet the graph has these as its ribbons, stripped of their colours and
directions. -/
def ESRG.Rep (P : Set C) (A B : Boundary C) : Type (max u v) :=
  {R : Diagram A B × Set ((ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)) //
    (∀ r, R.1.colouring.ribbon r ∈ P) ∧
      ∃ Λ : Diagram (Boundary.empty : Boundary C) Boundary.empty, R.1.IsSurgeryLink R.2 Λ}

namespace ESRG.Rep

variable {P : Set C}

/-- The ribbon graph of a ribbon diagram with surgery ribbons. -/
def graph (R : ESRG.Rep P A B) : Diagram A B :=
  R.1.1

/-- The surgery ribbons of a ribbon diagram with surgery ribbons: their points, each with a
tangent vector of either direction and a framing vector. -/
def ribbons (R : ESRG.Rep P A B) : Set ((ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)) :=
  R.1.2

/-- The deformation `H` of space is an isotopy from the ribbon diagram with surgery ribbons `R`
to `R'`, fixed outside the interior of a 3-ball of the cube.

For some directions and colours put on the surgery ribbons of `R` and of `R'`, which makes them
ordinary closed ribbons, `H` is an isotopy of ribbon diagrams from the graph of `R` together
with its surgery ribbons to the graph of `R'` together with its surgery ribbons, as in
`RibbonGraphB.Diagram.IsIsotopy`, and `H 1` carries the graph of `R` onto the graph of `R'`,
with its colours, directions and coupons, where the coupons are taken without their
parameters. -/
def IsIsotopy (H : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) (R R' : ESRG.Rep P A B) : Prop :=
  ∃ (Λ Λ' : Diagram (Boundary.empty : Boundary C) Boundary.empty) (E E' : Diagram A B),
    R.graph.IsSurgeryLink R.ribbons Λ ∧ R'.graph.IsSurgeryLink R'.ribbons Λ' ∧
    E.figure = R.graph.figure ⊔ Λ.figure ∧ E'.figure = R'.graph.figure ⊔ Λ'.figure ∧
    E.IsIsotopy H E' ∧
    forgetParameters R'.graph.figure = forgetParameters (R.graph.figure.map (H 1))

/-- Two ribbon diagrams with surgery ribbons are isotopic when the second is obtained from the
first by finitely many isotopies in succession, run in either direction. As for ribbon graphs
(`RibbonGraphB.Diagram.IsotopicB`), every one of them is of one of two kinds.

* A deformation of space, fixed outside the interior of a 3-ball of the cube, carries the graph
  and the surgery ribbons along.
* The graph alone moves smoothly through ribbon diagrams that do not meet the surgery ribbons,
  which stay in place. -/
def Isotopic (R R' : ESRG.Rep P A B) : Prop :=
  Relation.EqvGen (fun R R' : ESRG.Rep P A B => (∃ H, R.IsIsotopy H R') ∨
    R'.ribbons = R.ribbons ∧
      R.graph.IsDeformationWithin {p | ∀ z ∈ R.ribbons, z.1 ≠ p} R'.graph) R R'

end ESRG.Rep

/-- An extended surgered ribbon graph from the boundary `A` to the boundary `B`, with colours in
the set `P` of objects of `C`: a `C`-coloured ribbon graph from `A` to `B`, all of whose ribbons
have their colours in `P`, together with finitely many pairwise disjoint closed ribbons in its
complement, the surgery ribbons, which carry neither colours nor directions.

It is a class of ribbon diagrams with surgery ribbons (`RibbonGraphB.ESRG.Rep`). Two of
them are identified when finitely many isotopies in succession lead from the first to the
second, each of which carries the ribbon graph of one onto the ribbon graph of the other, with
its colours, its directions and its coupons, and the surgery ribbons onto the surgery ribbons.
This is the identification under which a ribbon graph is a morphism of the category of ribbon
graphs. The source and the target of an extended surgered ribbon graph are those of its ribbon
graph.

The equivalence of extended surgered ribbon graphs, under which two of them are equivalent when
surgery along their surgery ribbons gives equivalent ribbon graphs in oriented 3-manifolds and
their linking matrices have the same signature, is a relation between elements of this type,
coarser than equality.

In the source `C` is the category of the representations of a ribbon Hopf algebra `U`, and `P`
consists of the representations generated by the labels `L` of a modular Hopf algebra `(U, L)`.

See more: standard textbooks
Convention: an ESRG is taken up to isotopy of its graph with its surgery ribbons, as a morphism of Graph U is an isotopy class (entries p.13141); the equivalence of ESRGs is a relation on this type (entries p.8265), not its equality; any set `P` in a monoidal category with right duals stands for `R(L)`. -/
def ESRG (P : Set C) (A B : Boundary C) : Type (max u v) :=
  Quot (ESRG.Rep.Isotopic (P := P) (A := A) (B := B))

end RibbonGraphB
