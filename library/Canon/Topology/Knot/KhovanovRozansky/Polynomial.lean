import Canon.Topology.Knot.KhovanovRozansky.Basic

universe u

namespace MarkedDiagram

variable (D : MarkedDiagram) (k : Type u) [Field k] [CharZero k] (n : ℕ) [NeZero n]

/-- `h_n(D) = ∑_{i,j} tⁱ qʲ dim_k H_n^{i,j}(D)`, the two-variable Poincaré polynomial of
Khovanov–Rozansky homology of the marked diagram `D` with crossing data `E`, in
`ℤ[t^{±1}, q^{±1}] = AddMonoidAlgebra ℤ (ℤ × ℤ)` (`t` the cohomological, `q` the internal
degree). For the crossing data of the source this is its `h_n(D)`, and `h_n(L)` for the link `L`
of `D`.
See more: Khovanov–Rozansky, Matrix factorizations and link homology I, §7, unnumbered
(p. 84, formula).
Catalogue: qt-def-h-n-l-the-two-variable-polynomial-invariant-from-h-n-d. -/
noncomputable def krPolynomial (E : D.CrossingData k n) : AddMonoidAlgebra ℤ (ℤ × ℤ) :=
  KhovanovRozansky.poincarePolynomial fun i j => Module.finrank k (D.krHomology k n E i j)

end MarkedDiagram
