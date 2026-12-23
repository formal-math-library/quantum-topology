/-
The quantum Teichmüller space of Chekhov and Fock.
-/
import Canon.Lemmas.QuantumTeichmuller.CoordinateChangeFamily
import Mathlib.Algebra.Algebra.Pi
import Mathlib.Algebra.Algebra.Subalgebra.Basic

/-!
# The quantum Teichmüller space

The quantum Teichmüller space of a surface is obtained by gluing the fraction algebras of the
Chekhov–Fock algebras of all its ideal triangulations along the Chekhov–Fock coordinate
changes: an element `x'` of the fraction algebra of `T'` is identified with the element
`Φ_{T T'} x'` of the fraction algebra of `T`.  By the composition law every class of the
disjoint union has exactly one representative in each fraction algebra, and the algebra
operations are performed on the representatives in any one of them.

The coordinate changes are the family of isomorphisms that satisfies
`FareySet.IdealTriangulation.IsCoordinateChange`.  By the theorem of Chekhov–Fock, Kashaev and
Liu there is exactly one such family, for every surface, every commutative domain and every
unit; the definition takes this family.

## Main definitions

* `FareySet.quantumTeichmullerSpace G p cusp ι κ`: the quantum Teichmüller space, as the algebra
  of the families of representatives.

## Main results

* `FareySet.IdealTriangulation.existsUnique_isCoordinateChange`: there is exactly one family of
  Chekhov–Fock coordinate changes.
-/

namespace FareySet

variable {S : Type*} [TopologicalSpace S] (G : Type*) {C : Type*} [Group G] [CircularOrder C]
  [MulAction G C] {E : Type*} [TopologicalSpace E] [MulAction G E] [SimplyConnectedSpace E]
  (p : E → S) (cusp : C → Filter E) (ι : Type*) [Fintype ι] [DecidableEq ι] {R : Type*}
  [CommRing R] [IsDomain R]

variable (R) in
/-- **The theorem of Chekhov–Fock, Kashaev and Liu.**  For the ideal triangulations of a surface
with edges indexed by `ι`, over a commutative domain `R` and for a unit `κ`, there is exactly
one family of Chekhov–Fock coordinate changes between the fraction algebras of the
triangulations. -/
theorem IdealTriangulation.existsUnique_isCoordinateChange (κ : Rˣ) :
    ∃! Θ : ∀ T T' : IdealTriangulation G p cusp ι,
      T'.InnerFractionAlgebra R κ ≃ₐ[R] T.InnerFractionAlgebra R κ,
      IdealTriangulation.IsCoordinateChange κ Θ :=
  let ⟨Θ, hΘ⟩ := IdealTriangulation.exists_isCoordinateChange G p cusp ι R κ
  ⟨Θ, hΘ, fun _ h => h.unique hΘ⟩

/-- The *quantum Teichmüller space* of Chekhov and Fock of a surface, for its ideal
triangulations with edges indexed by `ι`: the algebra obtained by gluing the fraction algebras
`T.InnerFractionAlgebra R κ` of all the ideal triangulations `T` along the Chekhov–Fock
coordinate changes `Φ T T'`, from the fraction algebra of `T'` to that of `T`.  Here `Φ` is the
one family of isomorphisms that satisfies `IsCoordinateChange`: it exists and is unique, and the
definition takes it from this theorem.  A class of the disjoint union of the fraction algebras,
for the relation that identifies `x'` in the fraction algebra of `T'` with `Φ T T' x'` in that
of `T`, has one representative in each fraction algebra, and an element of the space is given by
the family `x` of these representatives: `x T` lies in the fraction algebra of `T`, and
`x T = Φ T T' (x T')` for all triangulations `T` and `T'`.  Sums, products and multiples by
scalars are taken on the representatives, in all the fraction algebras at once, so that the
space is a subalgebra of the product of the fraction algebras.

See more: bonahon-wong-quantum-traces p.7
See more: bonahon-wong-quantum-traces p.8
See more: hiatt-quantum-traces p.6
Convention: a class of the quotient of the disjoint union is recorded as the family of its representatives, one in each fraction algebra, with operations on representatives; a commutative domain `R` and a unit `κ` stand for the complex numbers and `q`; without ideal triangulations the space is the zero algebra; the fraction algebras are those on the inner edges (on a punctured surface without boundary every edge is an inner edge). -/
noncomputable def quantumTeichmullerSpace (κ : Rˣ) :
    Subalgebra R (∀ T : IdealTriangulation G p cusp ι, T.InnerFractionAlgebra R κ) where
  carrier := {x | ∀ T T' : IdealTriangulation G p cusp ι, x T =
    Exists.choose (show ∃! Θ : ∀ T T' : IdealTriangulation G p cusp ι,
        T'.InnerFractionAlgebra R κ ≃ₐ[R] T.InnerFractionAlgebra R κ,
        IdealTriangulation.IsCoordinateChange κ Θ from
      IdealTriangulation.existsUnique_isCoordinateChange G p cusp ι R κ) T T' (x T')}
  mul_mem' := fun hx hy T T' => by
    rw [Pi.mul_apply, Pi.mul_apply, hx T T', hy T T', map_mul]
  add_mem' := fun hx hy T T' => by
    rw [Pi.add_apply, Pi.add_apply, hx T T', hy T T', map_add]
  algebraMap_mem' := fun r T T' => by
    rw [Pi.algebraMap_apply, Pi.algebraMap_apply, AlgEquiv.commutes]

end FareySet
