/-
The special atlas on the moduli space of framed local systems of a marked surface.
-/
import Canon.FockGoncharov.HigherTeichmuller.InnerCoordinates
import Mathlib.LinearAlgebra.Matrix.Block

/-!
# The special atlas and total positivity

Let `M` be a surface with a finite set `P` of marked points.  Every marked trivalent graph on it
gives a chart on the moduli space of framed `PGL_m`-local systems, with one coordinate for each
inner vertex of the `m`-triangulation dual to the graph.  These charts form the special atlas.  A
function is special good positive when it is a Laurent polynomial with natural coefficients in
each of them, and a matrix of functions is totally positive when its minors are such functions,
other than zero.

## Main definitions

* `HigherTeichmuller.MarkedGraphData P`: the marked trivalent graphs, which index the atlas.
* `HigherTeichmuller.MarkedGraphData.IsSpecialChartValue Γ X L`: the chart of the graph `Γ`.
* `HigherTeichmuller.MarkedGraphData.IsSpecialGoodPositive f`: the function `f` is a Laurent
  polynomial with natural coefficients in every chart.
* `HigherTeichmuller.MarkedGraphData.IsSpecialGoodTotallyPositive A`, and the same with the
  endings `UpperTriangular` and `LowerTriangular`: totally positive matrices of functions.
-/

open FockGoncharov

universe u v

namespace HigherTeichmuller

/-- A **marked trivalent graph** on the surface `M` with the finite set `P` of marked points, given
by the ideal triangulation dual to it.  The graphs on this one surface are the indices of its
special atlas, `HigherTeichmuller.MarkedGraphData.IsSpecialChartValue`.

See more: fock-goncharov-moduli-local-systems p.46
Convention: a graph is given by its dual ideal triangulation (p.46: the two determine each other up to isotopy), with triangles for trivalent vertices, arcs for edges and boundary arcs for univalent vertices; P holds the punctures, to which holes are shrunk, and a point of each boundary arc. -/
structure MarkedGraphData {M : Type u} [TopologicalSpace M] (P : Finset M) where
  /-- The trivalent vertices of the graph, one in each triangle. -/
  Vertex : Type
  /-- The edges of the graph, each across an arc. -/
  Edge : Type
  /-- The triangulation dual to the graph. -/
  triangulation : Surface.IdealTriangulation ↥((P : Set M)ᶜ) Vertex Edge

namespace MarkedGraphData

variable {M : Type u} [TopologicalSpace M] {P : Finset M} {K : Type v} [Field K] {m : ℕ}

/-- The **special atlas** on the moduli space of framed `PGL_m`-local systems of the surface `M`
with the marked points `P`: the family of the charts `ψ_Γ` of all marked trivalent graphs `Γ` on
this surface.  The chart takes the point `X` of the torus, with one coordinate for each inner vertex
of the `m`-triangulation dual to `Γ`, to the framed local system `L` which has the `X`-coordinates
`X` for `Γ`, and which is unique up to isomorphism.  Isotopic graphs are different indices with one
chart.

See more: standard textbooks
See more: fock-goncharov-moduli-local-systems p.146
See more: fock-goncharov-moduli-local-systems p.147
Convention: ψ_Γ (p.146) takes X-coordinates, m-1 for each inner edge of Γ and (m-1)(m-2)/2 for each trivalent vertex, to the framed local system that has them (Theorem 9.2b); it is given by its graph, the pairs (X, L). Both orientations of M are allowed; the opposite one inverts X. -/
def IsSpecialChartValue (Γ : MarkedGraphData P)
    (X : Cluster.InnerVertex Γ.triangulation.side m → K) (L : FramedLocalSystem K m P) : Prop :=
  HasInnerCoordinates Γ.triangulation L X

end MarkedGraphData

end HigherTeichmuller

namespace ComplementaryLemmas

open HigherTeichmuller

variable {M : Type u} [TopologicalSpace M] {P : Finset M} {K : Type v} [Field K] {m : ℕ}

/-- In the chart of the graph `Γ` the function `f` is the Laurent polynomial with the coefficients
`p`, which are natural numbers: `p d` is that of the monomial with the exponents `d`. -/
def HasLaurentForm (Γ : MarkedGraphData P) (f : FramedLocalSystem K m P → K)
    (p : (Cluster.InnerVertex Γ.triangulation.side m →₀ ℤ) →₀ ℕ) : Prop :=
  ∀ X L, Γ.IsSpecialChartValue X L →
    f L = p.sum fun d c => (c : K) * d.prod fun v e => X v ^ e

end ComplementaryLemmas

namespace HigherTeichmuller.MarkedGraphData

open ComplementaryLemmas

variable {M : Type u} [TopologicalSpace M] {P : Finset M} {K : Type v} [Field K] {m k : ℕ}

/-- The function `f` on the moduli space is a **special good positive Laurent polynomial**: in every
chart of the special atlas it is a Laurent polynomial whose coefficients are natural numbers.

See more: standard textbooks
See more: fock-goncharov-moduli-local-systems p.147
Convention: a rational function is given by its values at framed local systems over one field K of characteristic 0, and only those in the charts matter; the function 0 is included, as these functions form a semiring; without a graph every function qualifies by default. -/
def IsSpecialGoodPositive [CharZero K] (f : FramedLocalSystem K m P → K) : Prop :=
  ∀ Γ : MarkedGraphData P, ∃ p, HasLaurentForm Γ f p

/-- The matrix `A` of functions on the moduli space is a **special good totally positive Laurent
matrix**: in every chart of the special atlas each minor of `A` is a Laurent polynomial with
natural coefficients, and it is not zero.

See more: standard textbooks
See more: fock-goncharov-moduli-local-systems p.147
See more: fock-goncharov-moduli-local-systems p.13
Convention: totally positive means that no minor is zero, as for real matrices on p.13; the minors take rows and columns in increasing order; without a graph every matrix qualifies by default. -/
def IsSpecialGoodTotallyPositive [CharZero K]
    (A : Matrix (Fin k) (Fin k) (FramedLocalSystem K m P → K)) : Prop :=
  ∀ (r : ℕ) (a b : Fin r ↪o Fin k) (Γ : MarkedGraphData P),
    ∃ p ≠ 0, HasLaurentForm Γ (A.submatrix a b).det p

/-- The matrix `A` of functions on the moduli space is a **special good totally positive upper
triangular Laurent matrix**: in every chart of the special atlas each minor of `A` is a Laurent
polynomial with natural coefficients, which is zero exactly when that minor vanishes on all upper
triangular matrices.  In particular the entries below the diagonal are zero.

See more: standard textbooks
See more: fock-goncharov-moduli-local-systems p.147
See more: fock-goncharov-moduli-local-systems p.13
Convention: the minors not identically zero are those which some upper triangular matrix over K does not annul, as on p.13; without a graph every matrix qualifies by default. -/
def IsSpecialGoodTotallyPositiveUpperTriangular [CharZero K]
    (A : Matrix (Fin k) (Fin k) (FramedLocalSystem K m P → K)) : Prop :=
  ∀ (r : ℕ) (a b : Fin r ↪o Fin k) (Γ : MarkedGraphData P),
    ∃ p, HasLaurentForm Γ (A.submatrix a b).det p ∧
      (p = 0 ↔ ∀ B : Matrix (Fin k) (Fin k) K, B.IsUpperTriangular → (B.submatrix a b).det = 0)

/-- The matrix `A` of functions on the moduli space is a **special good totally positive lower
triangular Laurent matrix**: its transpose is a totally positive upper triangular one.

See more: standard textbooks
See more: fock-goncharov-moduli-local-systems p.147
Convention: the minors of the transpose are those of A. -/
def IsSpecialGoodTotallyPositiveLowerTriangular [CharZero K]
    (A : Matrix (Fin k) (Fin k) (FramedLocalSystem K m P → K)) : Prop :=
  IsSpecialGoodTotallyPositiveUpperTriangular A.transpose

end HigherTeichmuller.MarkedGraphData
