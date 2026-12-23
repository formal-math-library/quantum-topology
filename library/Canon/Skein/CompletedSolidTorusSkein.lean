/-
The completed skein module of the solid torus: formal sums of the Jones–Wenzl skeins.
-/
import Canon.Skein.SolidTorus
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.RingTheory.Polynomial.Chebyshev

/-!
# Formal sums of Jones–Wenzl skeins

For `S¹ × D²` the Jones–Wenzl skeins `S_c`, `c = 0, 1, 2, …`, the closures of the Jones–Wenzl
idempotents around the core, are a basis of the skein module.  The completion of this module
consists of the formal sums `∑ z_c S_c` in which infinitely many coefficients may be nonzero.

Here the skein module of the solid torus is `Skein.SolidTorusSkein`, in which the core `α` is the
class of the longitude `(1, 0)_T` of the boundary torus, and `S_c` is `S_c(α)`, the Chebyshev
polynomial with `S_0 = 1`, `S_1 = α` and `S_(c + 2) = α S_(c + 1) - S_c`.

## Main definitions

* `Skein.CompletedSolidTorusSkein t`: the completed skein module, a complex vector space.
* `Skein.CompletedSolidTorusSkein.term t c`: the `c`-th term of a formal sum.
-/

namespace Skein

open QuantumTorus Polynomial

/-- The **completed skein module** `K̂_t(S¹ × D²)` of the solid torus at a nonzero complex number
`t`: the complex vector space of the formal sums `∑ z_c S_c` over all natural numbers `c`, with
complex coefficients `z_c`, of which infinitely many may be nonzero.  Here `S_c` is the
Jones–Wenzl skein, the closure of the `c`-th Jones–Wenzl idempotent around the core of the solid
torus, which is the element `S_c(α)` of the skein module: the Chebyshev polynomial `S_0 = 1`,
`S_1 = α`, `S_(c + 2) = α S_(c + 1) - S_c` of the core `α`, the class of the longitude `(1, 0)_T`
of the boundary torus.  A formal sum is given by its terms: an element of the completed module is
a family `(x_c)` of elements of the skein module of the solid torus, one for each natural number
`c`, in which `x_c` is a complex multiple `z_c S_c` of `S_c`.  Sums and multiples by complex
numbers are taken term by term.

See more: frohman-gelca-lofaro-a-polynomial p.10
Convention: the Jones–Wenzl skein `S_c` is taken in its standard form `S_c(α)`, the Chebyshev polynomial of the core with `S_0 = 1`, `S_1 = α`, `S_(c + 2) = α S_(c + 1) - S_c`; the skein module of the solid torus is `Skein.SolidTorusSkein` over `ℂ` at `t`; a formal sum is the family of its terms `z_c S_c`; `t` is any nonzero complex number, a root of unity or not. -/
noncomputable def CompletedSolidTorusSkein (t : ℂˣ) : ModuleCat ℂ :=
  ModuleCat.of ℂ ((c : ℕ) → Submodule.span ℂ
    {SolidTorusSkein.mk ℂ t (aeval (threaded t detForm (1, 0)) (Chebyshev.S ℂ c))})

/-- The `c`-th term `z_c S_c` of a formal sum `∑ z_c S_c`, an element of the skein module of the
solid torus, as a linear map on the completed skein module. -/
noncomputable def CompletedSolidTorusSkein.term (t : ℂˣ) (c : ℕ) :
    CompletedSolidTorusSkein t →ₗ[ℂ] SolidTorusSkein ℂ t :=
  (Submodule.subtype _).comp (LinearMap.proj c)

end Skein
