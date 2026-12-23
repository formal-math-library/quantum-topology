import Canon.Other.Proofs.Skein.QuantumTrace.Axioms
import Canon.Other.Proofs.Skein.Stated.Algebra

/-!
# Families of quantum trace maps

The stated skein algebra of Bonahon and Wong of a marked surface, and families of algebra maps
from it to balanced Chekhov–Fock algebras having the two characteristic properties.
-/

noncomputable section

open scoped Manifold

namespace Canon

open Skein

namespace MarkedSurface

/-- The Bonahon–Wong stated skein algebra of the punctured surface of a marked surface at the
parameter `A`.


-/
abbrev BWSkein (S : MarkedSurface) {R : Type*} [CommRing R] (A : Rˣ) : Type _ :=
  BWStatedSkein S.puncturedOrientation A

/-- The class of a combination of stated tangles on the punctured surface of a marked surface. -/
abbrev bwClass (S : MarkedSurface) {R : Type*} [CommRing R] (A : Rˣ)
    (x : TangleModule S.punctured R) : S.BWSkein A :=
  MulOpposite.op (Ideal.Quotient.mk _ x)

end MarkedSurface

/-- A family of algebra maps from stated skein algebras at `A = ω⁻²` to balanced Chekhov–Fock
algebras, one for each connected surface with an ideal triangulation.


-/
abbrev TraceFamily (ω : ℂˣ) : Type 1 :=
  ∀ (S : MarkedSurface) (T : IdealTriangulation S), ConnectedSpace S.carrier →
    (S.BWSkein (ω ^ (-2 : ℤ)) →ₐ[ℂ] T.gluing.balancedAlgebra ω)

/-- The value of a family of trace maps on a stated tangle, read in the Chekhov–Fock algebra. -/
def TraceFamily.value {ω : ℂˣ} (Tr : TraceFamily ω) : TraceAssignment ω :=
  fun S T hS α => (Tr S T hS (S.bwClass _ (freeClass ℂ α)) : T.gluing.ChekhovFockAlgebra ω)

/-- A family of algebra homomorphisms is a quantum trace family when its values on stated tangles
have the State Sum Property and take the Elementary values on arcs in a triangle.


-/
def IsQuantumTraceFamily {ω : ℂˣ} (Tr : TraceFamily ω) : Prop :=
  HasStateSumProperty ω Tr.value ∧ HasElementaryValues ω Tr.value

end Canon
