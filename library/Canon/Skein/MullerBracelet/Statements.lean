/-
Thurston's positivity conjectures for the quantum bracelets of a marked surface.
-/
import Canon.Skein.MullerBracelet
import Canon.Skein.Muller.QuantumBracelet
import Canon.Skein.Muller.SkeinAlgebra
import Canon.MarkedSurface.Lamination
import Canon.Algebra.PositiveBasis
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Positivity conjectures for the quantum bracelets

Let `Σ = (S, P)` be a compact oriented marked surface whose marked points lie on the boundary
of `S`, and `Sk_q(Σ)` its skein algebra, in the sense of Muller.  Every integer lamination of `Σ`
has a quantum bracelet in `Sk_q(Σ)`: the class of Muller of its bracelet, in the sense of
`Skein.MullerSkein.IsBraceletClass`.

* `Skein.MullerSkein.bracelets_positive`: the quantum bracelets form a positive basis of
  `Sk_q(Σ)` over `ℤ[q ^ (1/2), q ^ (-1/2)]` (Thurston, Conjecture 4.20).
* `Skein.MullerSkein.exists_positive_basis_lifting_bracelets`: the algebra `Sk_q(Σ)` has a
  positive basis that the specialisation `q = 1` carries bijectively onto the bracelets of the
  skein algebra at `q = 1` (Thurston, Conjecture 1.3).
-/

open scoped Manifold ContDiff LaurentPolynomial

namespace Skein.MullerSkein

/-- **Positivity conjecture for the quantum bracelets** (Thurston, Conjecture 4.20).  Let
`(S, P)` be a marked surface, with `S` compact and with an orientation `o`, all of whose marked
points lie on the boundary of `S`.  Let `Sk_q` be the skein algebra of Muller of `(S, P)` over
the Laurent polynomials `ℤ[v, v⁻¹]`, at the parameter `q = v ^ 2`.  Then the quantum bracelets
of the integer laminations of `(S, P)`, the classes of Muller of their bracelets, form a
positive basis of `Sk_q`: they are a basis over `ℤ[v, v⁻¹]`, and every product of two of them is
a combination of quantum bracelets whose coefficients are Laurent polynomials in `v` with
nonnegative integer coefficients.

First proved or stated (we believe): Fock, Goncharov (2006), Moduli spaces of local systems and higher Teichmüller theory [essentially the same conjecture]; Thurston (2014), A positive basis for surface skein algebras [precise version]; Mandel, Qin (2023), Bracelets bases are theta bases [proof: unpunctured, boundary on every component].
See more: muller-skein-cluster-marked-surfaces p.10
Convention: Muller's classes, the source's normalisation, need `q ^ (1/2)`: two arcs with one common marked end and their union are bracelets with `a * b = q ^ (±1/2) • (a ∪ b)`, a constant that is no Laurent polynomial in `q`. So the ring is Muller's: Laurent polynomials in `v = q ^ (1/2)`, positivity in `v`.
Catalogue: qt-prop-fock-goncharov-positivity-conjecture-precise-quantum-bracele -/
theorem bracelets_positive
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {S : Type*} [TopologicalSpace S] [T2Space S] [SecondCountableTopology S] [CompactSpace S]
    [ChartedSpace H S] [IsManifold I ∞ S] (o : Manifold.Orientation I S)
    {P : Set S} (hSP : MarkedSurface.IsMarkedSurface I S P) (hPb : P ⊆ I.boundary S) :
    Algebra.IsLaurentPositiveBasis ℤ
      (fun b : {x : mullerSkeinAlgebra o P ℤ[T;T⁻¹] ((LaurentPolynomial.isUnit_T 1).unit ^ 2) |
          ∃ μ, IsBraceletClass o P ℤ[T;T⁻¹] (LaurentPolynomial.isUnit_T 1).unit μ x} =>
        (b : mullerSkeinAlgebra o P ℤ[T;T⁻¹] ((LaurentPolynomial.isUnit_T 1).unit ^ 2))) :=
  sorry

/-- **Quantum positivity conjecture for the bracelets basis** (Thurston, Conjecture 1.3).  Let
`(S, P)` be a marked surface, with `S` compact and with an orientation `o`, all of whose marked
points lie on the boundary of `S`.  Then the skein algebra `Sk_q` of `(S, P)` over the Laurent
polynomials `ℤ[q, q⁻¹]` at the variable `q` has a set `B` of elements such that

* `B` is a positive basis of `Sk_q`: it is a basis over `ℤ[q, q⁻¹]`, and every product of two of
  its members is a combination of members of `B` whose coefficients are Laurent polynomials
  with nonnegative integer coefficients;
* `B` lifts the bracelets: the specialisation `q = 1` maps `B` bijectively onto the set of the
  bracelets of the integer laminations of `(S, P)` in the skein algebra over `ℤ` at `q = 1`.

Convention: the marked points lie on the boundary, where the source defines the quantum skein algebra (Muller's); the algebra at `q = 1` is that algebra over `ℤ` at the parameter `1`, by the base change `q ↦ 1`; its bracelets are Muller's classes for `q ^ (1/2) = 1`: the products of the factors in any order.
Catalogue: qt-prop-quantum-lift-of-positivity-of-the-bracelets-basis
First proved or stated (we believe): Fock, Goncharov (2006), Moduli spaces of local systems and higher Teichmüller theory [essentially the same conjecture]; Thurston (2014), A positive basis for surface skein algebras [stated for the skein algebra]; Mandel, Qin (2023), Bracelets bases are theta bases [proof: unpunctured, boundary on every component]. -/
theorem exists_positive_basis_lifting_bracelets
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {S : Type*} [TopologicalSpace S] [T2Space S] [SecondCountableTopology S] [CompactSpace S]
    [ChartedSpace H S] [IsManifold I ∞ S] (o : Manifold.Orientation I S)
    {P : Set S} (hSP : MarkedSurface.IsMarkedSurface I S P) (hPb : P ⊆ I.boundary S) :
    ∃ B : Set (mullerSkeinAlgebra o P ℤ[T;T⁻¹] (LaurentPolynomial.isUnit_T 1).unit),
      Algebra.IsLaurentPositiveBasis ℤ
        (fun b : B => (b : mullerSkeinAlgebra o P ℤ[T;T⁻¹] (LaurentPolynomial.isUnit_T 1).unit)) ∧
      Set.BijOn (specialize o P (1 : ℤˣ)) B
        {x : mullerSkeinAlgebra o P ℤ 1 | ∃ μ, IsBraceletClass o P ℤ 1 μ x} :=
  sorry

end Skein.MullerSkein
