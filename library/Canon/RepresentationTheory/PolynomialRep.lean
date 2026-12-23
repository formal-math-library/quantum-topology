/-
Polynomial representations of a monoid of matrices, and the vector representation.
-/
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.CategoryTheory.ObjectProperty.Basic
import Mathlib.RepresentationTheory.FDRep

/-!
# Polynomial representations of a monoid of matrices

Let `G` be a monoid with a homomorphism `ι : G →* Matrix n n k` to square matrices over a
field `k`, infinite where polynomial functions enter, for instance the inclusion of Mathlib's `Matrix.orthogonalGroup` or
`Matrix.symplecticGroup`.

* `FDRep.IsPolynomial ι`: the property of a finite-dimensional representation of `G` that its
  matrix coefficients are polynomials in the entries of `ι g`.
* `FDRep.vector ι`: the vector representation, `G` acting on column vectors through `ι`.

The polynomial representations form a full subcategory
`(FDRep.IsPolynomial ι).FullSubcategory` of Mathlib's `FDRep k G`; its Grothendieck ring, with
the classes of the simple objects, is the representation ring of the matrix group.
-/

universe u v

namespace FDRep

open CategoryTheory

variable {k : Type u} [Field k] {G : Type v} [Monoid G] {n : Type} [Fintype n] [DecidableEq n]

/-- A finite-dimensional representation `V` of `G` is **polynomial** with respect to
`ι : G →* Matrix n n k` when every matrix coefficient `g ↦ φ (g • v)`, for a vector `v` and a
linear form `φ`, is a polynomial function of the `n × n` entries of the matrix `ι g`. This is
J. A. Green's notion, in which the field is infinite: over a finite field every function on
`n × n` matrices is polynomial.

Over an algebraically closed field, and for a group of matrices cut out by polynomial equations
on which the inverse has polynomial entries, such as the special linear, orthogonal and
symplectic groups, these are the algebraic (rational) representations of the algebraic group.

Convention: the group is given by its matrices `ι g`; regular means polynomial in the entries, which for `GL_n` singles out polynomial representations among algebraic ones; the field is infinite, as the sources' algebraically closed fields are, so a polynomial function has one polynomial.

See more: egno-tensor-categories p.44
See more: egno-tensor-categories p.68
See more: tuba-wenzl-braided p.14 -/
def IsPolynomial [Infinite k] (ι : G →* Matrix n n k) : ObjectProperty (FDRep k G) := fun V =>
  ∀ (v : V) (φ : V →ₗ[k] k), ∃ p : MvPolynomial (n × n) k, ∀ g : G,
    φ (V.ρ g v) = MvPolynomial.eval (Function.uncurry (ι g)) p

/-- The **vector representation** (defining representation) of a monoid `G` of matrices: the
space `n → k` of column vectors, on which `g` acts by multiplication with the matrix `ι g`.
Its dimension is the size of the matrices.

See more: tuba-wenzl-braided p.14 -/
noncomputable def vector (ι : G →* Matrix n n k) : FDRep k G :=
  FDRep.of (V := n → k)
    ((Matrix.toLinAlgEquiv' : Matrix n n k ≃ₐ[k] _).toAlgHom.toMonoidHom.comp ι)

end FDRep
