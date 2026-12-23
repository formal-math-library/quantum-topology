/-
Hyperbolic planes of alternating forms.
-/
import Mathlib.LinearAlgebra.BilinearForm.Properties

/-!
# Hyperbolic planes

A module of rank two with a unimodular alternating form is a hyperbolic plane: it has a basis of two
vectors `a` and `b` with `ω(a, b) = 1`.  The first homology of a torus with its intersection form is
the main example.

## Main definition

* `Published3.IsHyperbolicPlane ω a b`: the module is a hyperbolic plane with the basis `a`, `b`.
-/

namespace Published3

/-- The module `M` with the alternating form `ω` is a **hyperbolic plane** with the **hyperbolic
pair** `a`, `b`: these two vectors span `M`, and `ω(a, b) = 1`.  They are then a basis of `M`, in
which `ω` has the matrix with the rows `(0, 1)` and `(-1, 0)`.

See more: standard notion (symplectic planes: Nakajima, Yamaguchi, On the nonexistence of good involutions on
symplectic quandles, arXiv:2604.24497, Section 6; Wikipedia, Symplectic vector space)
Convention: the form is alternating, not symmetric, and it takes the value `1` at `(a, b)`, so `-1` at `(b, a)`; the module is over any commutative ring. -/
structure IsHyperbolicPlane {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (ω : LinearMap.BilinForm R M) (a b : M) : Prop where
  /-- The form is alternating. -/
  isAlt : ω.IsAlt
  /-- The two vectors are a hyperbolic pair. -/
  apply_eq_one : ω a b = 1
  /-- The two vectors span the module. -/
  span_eq_top : Submodule.span R {a, b} = ⊤

end Published3
