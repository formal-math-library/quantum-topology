/-
The polynomial core of the quantum Teichmüller space.
-/
import Canon.QuantumTeichmuller.QuantumTeichmullerSpace

/-!
# The polynomial core of the quantum Teichmüller space

The chart of an ideal triangulation `T` identifies the fraction algebra of the Chekhov–Fock
algebra of `T` with the quantum Teichmüller space, and so makes the Chekhov–Fock algebra of `T`
a subalgebra of the quantum Teichmüller space.  The polynomial core is the family of these
subalgebras, one for every ideal triangulation.

## Main definitions

* `FareySet.polynomialCore G p cusp ι κ`: the polynomial core, the family that assigns to an
  ideal triangulation `T` the copy of its Chekhov–Fock algebra in the quantum Teichmüller space.
-/

namespace FareySet

variable {S : Type*} [TopologicalSpace S] (G : Type*) {C : Type*} [Group G] [CircularOrder C]
  [MulAction G C] {E : Type*} [TopologicalSpace E] [MulAction G E] [SimplyConnectedSpace E]
  (p : E → S) (cusp : C → Filter E) (ι : Type*) [Fintype ι] [DecidableEq ι] {R : Type*}
  [CommRing R] [IsDomain R]

/-- The *polynomial core* of the quantum Teichmüller space of a surface: the family of
subalgebras of the quantum Teichmüller space, indexed by the ideal triangulations `T` of the
surface, whose member at `T` is the Chekhov–Fock algebra of `T`, regarded as a subalgebra of
the space through the chart of `T`.  An element of the space belongs to the member at `T` when
its representative in the fraction algebra of `T` is an element of the Chekhov–Fock algebra
`T.InnerChekhovFock R κ`, that is, a Laurent polynomial in the generators of `T`.

See more: bonahon-liu-quantum-teichmuller-representations p.21
See more: bonahon-liu-quantum-teichmuller-representations p.20
Convention: the family is a function of the ideal triangulation with edges indexed by `ι`; the Chekhov–Fock algebras are those on the inner edges (on a punctured surface without boundary every edge is an inner edge), over a commutative domain `R` with a unit `κ` in the place of the complex numbers and of `q`. -/
noncomputable def polynomialCore (κ : Rˣ) (T : IdealTriangulation G p cusp ι) :
    Subalgebra R (quantumTeichmullerSpace G p cusp ι κ) :=
  Subalgebra.comap
    ((Pi.evalAlgHom R (fun T' : IdealTriangulation G p cusp ι => T'.InnerFractionAlgebra R κ)
      T).comp (quantumTeichmullerSpace G p cusp ι κ).val)
    (Skein.QuantumTorus.toFractionField κ T.edgeFormInner).range

end FareySet
