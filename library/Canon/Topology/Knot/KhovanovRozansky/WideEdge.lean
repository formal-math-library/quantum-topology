import Canon.KhovanovRozansky.MarkedGraph
import Canon.KhovanovRozansky.Potential

/-!
# The potential and the two quotients of a wide edge of a graph

In a planar graph with wide edges, such as a resolution of a link diagram, a wide edge `t` has two
oriented edges leaving it at one end, with variables `x₁`, `x₂`, and two entering it at the other
end, with variables `x₃`, `x₄`.  Khovanov and Rozansky attach to it the potential
`w_t = x₁ⁿ⁺¹ + x₂ⁿ⁺¹ - x₃ⁿ⁺¹ - x₄ⁿ⁺¹` in the polynomial ring with one variable for each oriented
edge, and fix two polynomials `u₁`, `u₂` with
`w_t = (x₁ + x₂ - x₃ - x₄) u₁ + (x₁ x₂ - x₃ x₄) u₂`.

Neither depends on which of the two leaving edges is called `1` or on which of the two entering
edges is called `3`, so both are defined from the two sets of edges.

## Main definitions

* `KhovanovRozansky.MarkedGraph.outgoingEdges`, `KhovanovRozansky.MarkedGraph.incomingEdges`: the
  oriented edges leaving and entering a wide edge.
* `KhovanovRozansky.wideEdgePotential`: the potential `w_t`.
* `KhovanovRozansky.wideEdgeQuotients`: the pair `(u₁, u₂)`.
-/

open MvPolynomial

noncomputable section

namespace KhovanovRozansky

variable {a b c : ℕ}

open Classical in
/-- The oriented edges leaving the wide edge `t`: those that start at its end `wide t 1`.  There
are exactly two. -/
def MarkedGraph.outgoingEdges (Γ : MarkedGraph a b c) (t : Fin a) : Finset (Fin b) :=
  {i | Γ.edge i 0 = Γ.wide t 1}

open Classical in
/-- The oriented edges entering the wide edge `t`: those that end at its end `wide t 0`.  There
are exactly two. -/
def MarkedGraph.incomingEdges (Γ : MarkedGraph a b c) (t : Fin a) : Finset (Fin b) :=
  {i | Γ.edge i 1 = Γ.wide t 0}

/-- The potential of the wide edge `t` of the graph `Γ`: in the ring of polynomials with rational
coefficients in one variable `xᵢ` for each oriented edge `i` of `Γ`, each of degree `2`, the sum
of the powers `xᵢⁿ⁺¹` over the two edges `1`, `2` leaving `t` minus their sum over the two edges
`3`, `4` entering it, `w_t = x₁ⁿ⁺¹ + x₂ⁿ⁺¹ - x₃ⁿ⁺¹ - x₄ⁿ⁺¹`.  It is homogeneous of degree
`2 n + 2`.

See more: khovanov-rozansky-matrix-factorizations-i p.6
See more: khovanov-rozansky-matrix-factorizations-i p.48
See more: khovanov-rozansky-matrix-factorizations-i p.6
Convention: `Γ` is any marked graph in the disc, so it may have oriented loops, edges to the boundary and edges with both ends at `t`, and its marks play no part; `R` is `MvPolynomial (Fin b) ℚ`, its grading the weight `2` on every variable. -/
def wideEdgePotential (Γ : MarkedGraph a b c) (n : ℕ) (t : Fin a) : MvPolynomial (Fin b) ℚ :=
  ∑ i ∈ Γ.outgoingEdges t, X i ^ (n + 1) - ∑ i ∈ Γ.incomingEdges t, X i ^ (n + 1)

/-- The pair `(u₁, u₂)` attached to the wide edge `t` of the graph `Γ`, with the edges `1`, `2`
leaving `t` and the edges `3`, `4` entering it.  With `g` the polynomial for which
`g(x + y, x y) = xⁿ⁺¹ + yⁿ⁺¹` (`KhovanovRozansky.powerSumPoly`), `u₁` is the quotient of
`x₁ⁿ⁺¹ + x₂ⁿ⁺¹ - g(x₃ + x₄, x₁ x₂)` by `x₁ + x₂ - x₃ - x₄` and `u₂` is the quotient of
`g(x₃ + x₄, x₁ x₂) - x₃ⁿ⁺¹ - x₄ⁿ⁺¹` by `x₁ x₂ - x₃ x₄`.  Each is taken as the difference quotient
of a polynomial in one variable `T` between two places: of `g(T, x₁ x₂)` between `x₁ + x₂` and
`x₃ + x₄`, and of `g(x₃ + x₄, T)` between `x₁ x₂` and `x₃ x₄`.  So it is defined in every case;
for four different edges, as in the source, the divisors are not zero and it is the only pair
with these two equations.

See more: khovanov-rozansky-matrix-factorizations-i p.6
See more: khovanov-rozansky-matrix-factorizations-i p.48
Convention: `Γ` and the ring as for `wideEdgePotential`; the sums and products over the sets of the leaving and of the entering edges stand for `x₁ + x₂`, `x₁ x₂`, `x₃ + x₄`, `x₃ x₄`; `g` is the Dickson polynomial of the first kind of degree `n + 1`. -/
def wideEdgeQuotients (Γ : MarkedGraph a b c) (n : ℕ) (t : Fin a) :
    MvPolynomial (Fin b) ℚ × MvPolynomial (Fin b) ℚ :=
  ((Polynomial.evalSubFactor
      (powerSumPoly n Polynomial.X (Polynomial.C (∏ i ∈ Γ.outgoingEdges t, X i)))
      (∑ i ∈ Γ.outgoingEdges t, X i) (∑ i ∈ Γ.incomingEdges t, X i)).val,
    (Polynomial.evalSubFactor
      (powerSumPoly n (Polynomial.C (∑ i ∈ Γ.incomingEdges t, X i)) Polynomial.X)
      (∏ i ∈ Γ.outgoingEdges t, X i) (∏ i ∈ Γ.incomingEdges t, X i)).val)

end KhovanovRozansky

end
