/-
The change of Walker's invariant between two slopes of a knot.
-/
import Canon.Casson.Walker

/-!
# The change of Walker's invariant between two slopes

Two surgeries on one knot in a rational homology sphere give manifolds whose Walker invariants
differ by a number that depends only on the two slopes, on the rational longitude and on the
Alexander polynomial of the knot.

## Main definition

* `Published3.walkerSlopeChange a b ℓ Γ`: the difference for the slopes `a` and `b`.
-/

namespace Published3

open Casson.IsWalkerInvariant

/-- **The right-hand side of Walker's surgery formula**: the number by which the invariant `λ_W` of
the surgery with slope `b` exceeds that of the surgery with slope `a`, for a knot with the rational
longitude `ℓ` and with `Γ = Δ''(1)`, `Δ` the normalised Alexander polynomial.  It is

`τ(a, b; ℓ) + ⟨a, b⟩ / (⟨a, ℓ⟩ ⟨b, ℓ⟩) · Γ` with
`τ(a, b; ℓ) = s(⟨x, b⟩, ⟨y, b⟩) - s(⟨x, a⟩, ⟨y, a⟩) + (δ² - 1) / 12 · ⟨a, b⟩ / (⟨a, ℓ⟩ ⟨b, ℓ⟩)`,

where `ℓ = δ y` with `δ > 0` and `y` primitive, `x` is a class with `⟨x, y⟩ = 1`, and `s` is the
Dedekind sum.  The result does not depend on `x`.

See more: Hanselman, Heegaard Floer homology and cosmetic surgeries in S^3, arXiv:1906.06773, Theorem
18; Walker, An extension of Casson's invariant to rational homology spheres (Bull. AMS 22, 1990)
Convention: classes of the boundary torus are pairs, with `⟨(p, q), (r, s)⟩ = p s - q r`; `x` is given by Bézout's identity; the normalisation is `λ_W = 2 λ_C` on integral homology spheres; if `⟨a, ℓ⟩` or `⟨b, ℓ⟩` is zero, so that one of the surgeries is not a rational homology sphere, the fraction `⟨a, b⟩ / (⟨a, ℓ⟩ ⟨b, ℓ⟩)` is taken to be zero. -/
def walkerSlopeChange (a b ℓ : ℤ × ℤ) (Γ : ℚ) : ℚ :=
  let δ := Int.gcd ℓ.1 ℓ.2
  let y : ℤ × ℤ := (ℓ.1 / δ, ℓ.2 / δ)
  let x : ℤ × ℤ := (Int.gcdB y.1 y.2, -Int.gcdA y.1 y.2)
  signedDedekindSum (bracket x b) (bracket y b) - signedDedekindSum (bracket x a) (bracket y a) +
    (((δ : ℚ) ^ 2 - 1) / 12 + Γ) * (bracket a b / (bracket a ℓ * bracket b ℓ))

end Published3
