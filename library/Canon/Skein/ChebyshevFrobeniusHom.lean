/-
The Chebyshev–Frobenius homomorphism between the Kauffman bracket skein algebras of a surface at
a root of unity.
-/
import Canon.Knot.Basic
import Canon.Skein.CurveClass
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.RingTheory.Polynomial.Chebyshev

/-!
# The Chebyshev–Frobenius homomorphism of a surface

Let `ζ` be a complex root of unity, `m` the order of `ζ ^ 4` and `ε = ζ ^ (m ^ 2)`.  For an
oriented surface `F` the Chebyshev–Frobenius homomorphism goes from the Kauffman bracket skein
algebra of `F` at the parameter `ε` to the one at the parameter `ζ`.  It is the homomorphism of
algebras which sends the class of every simple loop `α` of `F` to `T_m (α)`, the value at the
class of `α` of the Chebyshev polynomial `T_m` of the first kind, computed in the skein algebra
at `ζ`.

## Main definitions

* `Skein.IsChebyshevFrobeniusHom.order ζ`: the number `m`, the order of `ζ ^ 4`.
* `Skein.IsChebyshevFrobeniusHom.parameter ζ`: the parameter `ε = ζ ^ (m ^ 2)`.
* `Skein.IsChebyshevFrobeniusHom.polynomial ζ`: the polynomial `T_m`.
* `Skein.IsChebyshevFrobeniusHom o ζ Ch`: the homomorphism of algebras `Ch` is the
  Chebyshev–Frobenius homomorphism of the oriented surface at the root of unity `ζ`.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Skein

/-- The number `m` attached to a complex unit `ζ`: the order of `ζ ^ 4`.  When `ζ` is a root of
unity of order `n` this is `n / gcd n 4`; when `ζ` is not a root of unity it is `0`. -/
def IsChebyshevFrobeniusHom.order (ζ : ℂˣ) : ℕ :=
  orderOf (ζ ^ 4)

/-- The parameter `ε = ζ ^ (m ^ 2)` attached to a complex unit `ζ`, where `m` is the order of
`ζ ^ 4`.  When `ζ` is not a root of unity it is `1`. -/
def IsChebyshevFrobeniusHom.parameter (ζ : ℂˣ) : ℂˣ :=
  ζ ^ IsChebyshevFrobeniusHom.order ζ ^ 2

/-- The polynomial `T_m` attached to a complex unit `ζ`, where `m` is the order of `ζ ^ 4`: the
Chebyshev polynomial of the first kind of index `m`, in the normalisation `T_0 = 2`, `T_1 = X`,
`T_k = X T_(k-1) - T_(k-2)`. -/
def IsChebyshevFrobeniusHom.polynomial (ζ : ℂˣ) : Polynomial ℂ :=
  Polynomial.Chebyshev.C ℂ (IsChebyshevFrobeniusHom.order ζ)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F]

/-- The homomorphism of algebras `Ch` is the *Chebyshev–Frobenius homomorphism* of the oriented
surface `F` at the root of unity `ζ`.  Put `m = ord (ζ ^ 4)` and `ε = ζ ^ (m ^ 2)`, and let `T_m`
be the Chebyshev polynomial of the first kind with `T_0 = 2`, `T_1 = X` and
`T_k = X T_(k-1) - T_(k-2)`.  The map `Ch` goes from the Kauffman bracket skein algebra of `F`
over `ℂ` at the parameter `ε` to the one at the parameter `ζ`, and the condition is that `ζ` is a
root of unity and that for every simple loop `α` of `F`, a smooth embedded circle in the interior
of `F` given by a link `K` with one component, `Ch` sends the class of `α` at `ε` to `T_m (α)`:
the polynomial `T_m` evaluated, with the product of the skein algebra at `ζ`, at the class of `α`
at `ζ`.  The classes of loops are those of `Skein.curveClass`, with the vertical framing.

See more: fkl-unicity p.15
Convention: stated for an oriented smooth manifold `F` of any finite dimension, with or without boundary, the surfaces of finite type being the case of the source; simple loops are smooth and lie in the interior; `T_m` is `Polynomial.Chebyshev.C ℂ m` of Mathlib; for a unit `ζ` that is not a root of unity `m = 0` and `ε = 1` by Mathlib's convention for the order, and no map satisfies the condition. -/
def IsChebyshevFrobeniusHom [T2Space F] (o : Manifold.Orientation I F) (ζ : ℂˣ)
    (Ch : SkeinAlgebra o ℂ (IsChebyshevFrobeniusHom.parameter ζ) →ₐ[ℂ] SkeinAlgebra o ℂ ζ) : Prop :=
  IsOfFinOrder ζ ∧
    ∀ K : Knot.Link I F 1, (∀ t, I.IsInteriorPoint (K 0 t)) →
      Ch (curveClass o ℂ (IsChebyshevFrobeniusHom.parameter ζ) K.carrier) =
        Polynomial.aeval (curveClass o ℂ ζ K.carrier) (IsChebyshevFrobeniusHom.polynomial ζ)

end Skein
