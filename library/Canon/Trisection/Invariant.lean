/-
The trisection invariant of a Hopf triplet.
-/
import Canon.Trisection.Diagram
import Mathlib.Analysis.Complex.Basic

/-!
# The trisection invariant

For a Hopf triplet and a unit `ξ` of the field whose cube is the bracket of the standard
stabilising datum, the trisection invariant computed from a diagram of genus `g` is `ξ^(-g)` times
the trisection bracket of that diagram.  Over `ℂ` and for a positive bracket the
root is the positive real one, unless another is named.

## Main definitions

* `Trisection.IsInvariantValueAt P Q R ξ T z`: `z` is that number for the root `ξ`.
* `Trisection.IsInvariantValue P Q R T z`: `z` is that number over `ℂ`, for the positive real
  root.
-/

noncomputable section

namespace Trisection

variable {k A B C : Type*} [Field k] [Ring A] [HopfAlgebra k A] [FiniteDimensional k A]
  [Ring B] [HopfAlgebra k B] [FiniteDimensional k B]
  [Ring C] [HopfAlgebra k C] [FiniteDimensional k C]

/-- The number `z` is the **trisection invariant with the root `ξ`** of the Hopf triplet given
by the pairings `P`, `Q`, `R`, as computed from the diagram `T`: the unit `ξ` has for its cube
the bracket of the standard stabilising datum, and `z` is `ξ^(-g)` times the bracket of a datum of
`T`, `g` being the genus of `T`.

The source has diagrams with one number `k` for the three pairs of systems.  On any other diagram of
a 4-manifold the value is the invariant of the manifold times a factor of the three numbers:
`FurtherTheorems.TrisectionInvariant.exists_invariantValueAt_eq_mul`.

See more: ccc-4-manifold-invariants p.51
Convention: `Diagram` allows different `k` for the three pairs of systems (p.27: one): the same formula, as p.52 for pseudotrisections, then not fixed by the manifold; any field, involutivity where it is used; a relation: no value without a datum, but every diagram has one, and its data give one number. -/
def IsInvariantValueAt (P : A →ₗ[k] B →ₗ[k] k) (Q : B →ₗ[k] C →ₗ[k] k) (R : C →ₗ[k] A →ₗ[k] k)
    (ξ : kˣ) (T : Diagram) (z : k) : Prop :=
  Hopf.IsTriplet P Q R ∧ (ξ : k) ^ 3 = Code.stabilising.bracket P Q R ∧
    ∃ D : Code T.genus, IsCode T D ∧ z = ((ξ : k) ^ T.genus)⁻¹ * D.bracket P Q R

variable {A B C : Type*} [Ring A] [HopfAlgebra ℂ A] [FiniteDimensional ℂ A]
  [Ring B] [HopfAlgebra ℂ B] [FiniteDimensional ℂ B]
  [Ring C] [HopfAlgebra ℂ C] [FiniteDimensional ℂ C]

/-- The number `z` is the **trisection invariant** of the Hopf triplet over `ℂ` given by the
pairings `P`, `Q`, `R`, as computed from the diagram `T`: it is that of the positive real cube
root of the bracket of the standard stabilising datum.

The source has diagrams with one number `k` for the three pairs of systems.  Of other diagrams the
theorems of the library say that moves keep the value, as on p.52; the value itself they use only
with triplets for which all diagrams of a 4-manifold have one value:
`FurtherTheorems.TrisectionInvariant.isInvariantValue_quasitriangularTriplet_iff`.  For any triplet the
value is that of the 4-manifold times a factor of the three numbers:
`FurtherTheorems.TrisectionInvariant.exists_invariantValueAt_eq_mul`.

See more: ccc-4-manifold-invariants p.51
Convention: this is the convention of p.51 for a triplet over `ℂ` with positive bracket of the stabilising datum, the root then being the real one; `IsInvariantValueAt` is the invariant for an arbitrary fixed root, and without a positive bracket there is no value here. -/
def IsInvariantValue (P : A →ₗ[ℂ] B →ₗ[ℂ] ℂ) (Q : B →ₗ[ℂ] C →ₗ[ℂ] ℂ) (R : C →ₗ[ℂ] A →ₗ[ℂ] ℂ)
    (T : Diagram) (z : ℂ) : Prop :=
  ∃ (r : ℝ) (hr : 0 < r),
    IsInvariantValueAt P Q R (Units.mk0 (r : ℂ) (Complex.ofReal_ne_zero.2 hr.ne')) T z

end Trisection
