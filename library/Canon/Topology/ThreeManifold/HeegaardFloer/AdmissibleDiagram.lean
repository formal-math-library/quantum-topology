import Canon.Topology.ThreeManifold.HeegaardFloer.PointedDiagram
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.Ring.Int

namespace PointedHeegaardDiagram

variable (D : PointedHeegaardDiagram)

/-- A generator of ĈF: a formal sum x = x₁ + ⋯ + x_{g+k−1} of `g + k − 1` distinct points of
α ∩ β (a set of points of that size). Each α circle contains some x_i and each β circle
contains some x_j.
See more: Sucharit Sarkar and Jiajun Wang, An algorithm for computing some Heegaard Floer
  homologies, §2.2, pdf p. 3.
Catalogue: qt-def-admissible-heegaard-diagram. -/
structure Generator where
  /-- The points x₁, …, x_{g+k−1}. -/
  points : Finset D.Point
  /-- There are `g + k − 1` of them, all distinct. -/
  card_points : points.card = D.g + D.k - 1
  /-- Each α circle contains some x_i. -/
  alpha_mem : ∀ i, ∃ p ∈ points, D.alphaOf p = i
  /-- Each β circle contains some x_j. -/
  beta_mem : ∀ j, ∃ p ∈ points, D.betaOf p = j

variable {D}

/-- A generator as a 0-chain: coefficient 1 at each of its points, 0 elsewhere.

See more: Sucharit Sarkar and Jiajun Wang, An algorithm for computing some Heegaard Floer
  homologies, §2.2, pdf p. 3 (⸤y − x⸥).
Catalogue: qt-def-admissible-heegaard-diagram. -/
def Generator.chain [DecidableEq D.Point] (x : D.Generator) (p : D.Point) : ℤ :=
  if p ∈ x.points then 1 else 0

variable (D)

/-- ∂(φ)|_α: the coefficient of the α arc `a` in the boundary of the 2-chain `φ`, namely
φ(left of a) − φ(right of a).

See more: Sucharit Sarkar and Jiajun Wang, An algorithm for computing some Heegaard Floer
  homologies, §2.2, pdf p. 3.
Catalogue: qt-def-admissible-heegaard-diagram. -/
def alphaPart (φ : D.Region → ℤ) (a : D.AlphaArc) : ℤ :=
  φ (D.alphaLeft a) - φ (D.alphaRight a)

/-- ∂(∂(φ)|_α): the boundary of the α part of ∂(φ), a 0-chain on the points of α ∩ β; an α arc
from `p` to `q` adds its coefficient times `q − p`, an α circle without points adds nothing.

See more: Sucharit Sarkar and Jiajun Wang, An algorithm for computing some Heegaard Floer
  homologies, §2.2, pdf p. 3.
Catalogue: qt-def-admissible-heegaard-diagram. -/
def alphaBoundary [DecidableEq D.Point] (φ : D.Region → ℤ) (x : D.Point) : ℤ :=
  ∑ a, (D.alphaEnds a).elim 0 (fun e =>
    D.alphaPart φ a * ((if e.2 = x then 1 else 0) - (if e.1 = x then 1 else 0)))

/-- π₂(x, y): the 2-chains φ with ∂(∂(φ)|_α) = y − x, called domains.
See more: Sucharit Sarkar and Jiajun Wang, An algorithm for computing some Heegaard Floer
  homologies, §2.2, pdf p. 3.
Catalogue: qt-def-admissible-heegaard-diagram. -/
def domains [DecidableEq D.Point] (x y : D.Generator) : Set (D.Region → ℤ) :=
  {φ | D.alphaBoundary φ = y.chain - x.chain}

/-- A 2-chain is positive if its coefficient at every region is at least zero (n_p(φ) ≥ 0 for
every point p off α and β; every region holds such points).
See more: Sucharit Sarkar and Jiajun Wang, An algorithm for computing some Heegaard Floer
  homologies, §2.2, pdf p. 3.
Catalogue: qt-def-admissible-heegaard-diagram. -/
def IsPositive (φ : D.Region → ℤ) : Prop :=
  ∀ r, 0 ≤ φ r

/-- π⁰₂(x, y): the domains in π₂(x, y) whose coefficient at the region of every basepoint is
zero (n_{w_i}(φ) = 0 for all i).
See more: Sucharit Sarkar and Jiajun Wang, An algorithm for computing some Heegaard Floer
  homologies, §2.2, pdf p. 3.
Catalogue: qt-def-admissible-heegaard-diagram. -/
def domainsZero [DecidableEq D.Point] (x y : D.Generator) : Set (D.Region → ℤ) :=
  {φ | φ ∈ D.domains x y ∧ ∀ i, φ (D.basepoint i) = 0}

/-- A pointed Heegaard diagram is admissible if, for every generator x, every positive domain
φ ∈ π⁰₂(x, x) is trivial, that is, the zero 2-chain. A diagram with no generator is admissible,
since the condition is then vacuous.
See more: Sucharit Sarkar and Jiajun Wang, An algorithm for computing some Heegaard Floer
  homologies, §2.2, pdf p. 3.
Catalogue: qt-def-admissible-heegaard-diagram. -/
def IsAdmissible [DecidableEq D.Point] : Prop :=
  ∀ x : D.Generator, ∀ φ ∈ D.domainsZero x x, D.IsPositive φ → φ = 0

end PointedHeegaardDiagram
