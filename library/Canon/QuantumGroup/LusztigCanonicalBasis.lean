/-
Lusztig's canonical basis of the algebra `f`.
-/
import Mathlib.RingTheory.LaurentSeries
import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Canon.QuantumGroup.LusztigIntegralForm
import Canon.QuantumGroup.IntegralForm

/-!
# Lusztig's canonical basis of `f`

Lusztig's canonical basis `B` of the algebra `f` of a Cartan datum is a basis of the integral
form `A_f` over `ℤ[q, q⁻¹]` whose elements are fixed by the bar involution and almost
orthonormal for Lusztig's form: `(b, b') ∈ δ_{b,b'} + q ℤ[[q]]`, the values of the form being
expanded as Laurent series in `q`.  These properties determine `B` up to the sign of each
element.

## Main definitions

* `QuantumGroup.LusztigAlgebraB.IsAlmostOrthonormal C B`: `(b, b') ∈ δ_{b,b'} + q ℤ[[q]]` on `B`.
* `QuantumGroup.LusztigAlgebra.IsCanonicalBasisUpToSign C B`: `B` is a basis of `A_f`, fixed by
  the bar involution and almost orthonormal.
* `QuantumGroup.LusztigAlgebraB.signedBasis C`: Lusztig's signed basis `B ∪ -B`.
* `QuantumGroup.LusztigAlgebraB.canonicalBasis C`: Lusztig's canonical basis `B`.
-/

namespace QuantumGroup

namespace LusztigAlgebraB

variable {I : Type*} (C : CartanDatum I)

open Classical RatFunc in
/-- A set `B` of elements of `f` is almost orthonormal when `(b, b') ∈ δ_{b,b'} + q ℤ[[q]]` for
all `b`, `b'` in `B`: the Laurent expansion at `q = 0` of the value `(b, b') ∈ ℚ(q)` of Lusztig's
form is `δ_{b,b'}` plus `q` times a power series in `q` with integer coefficients.

See more: standard textbooks -/
def IsAlmostOrthonormal (B : Set (LusztigAlgebraB C)) : Prop :=
  ∀ b ∈ B, ∀ b' ∈ B, ∃ p : PowerSeries ℤ,
    algebraMap (RatFunc ℚ) (LaurentSeries ℚ) (form C b b') =
      (if b = b' then 1 else 0) +
        HahnSeries.ofPowerSeries ℤ ℚ (PowerSeries.X * PowerSeries.map (Int.castRingHom ℚ) p)

/-- A canonical basis of `f` up to signs: a basis `B` of the integral form `A_f` as a module over
`ℤ[q, q⁻¹]` such that every element of `B` is fixed by the bar involution and `B` is almost
orthonormal for Lusztig's form.  By Lusztig's theorem these are the properties that determine
his canonical basis up to the sign of each element.

See more: standard textbooks -/
def IsCanonicalBasisUpToSign (B : Set (LusztigAlgebraB C)) : Prop :=
  LinearIndependent (laurentSubalgebra ℤ ℚ) (fun b : B => (b : LusztigAlgebraB C)) ∧
    Submodule.span (laurentSubalgebra ℤ ℚ) B = Subalgebra.toSubmodule (integralForm C) ∧
    (∀ b ∈ B, bar C b = b) ∧ IsAlmostOrthonormal C B

/-- Lusztig's signed basis of `f`: the homogeneous elements `x` of the integral form `A_f` that
are fixed by the bar involution and satisfy `(x, x) ∈ 1 + q ℤ[[q]]`.  It is the union `B ∪ -B`
of Lusztig's canonical basis and its negative. -/
def signedBasis : Set (LusztigAlgebraB C) :=
  {x | (∃ ν : I →₀ ℕ, x ∈ weightSpace C ν) ∧ x ∈ integralForm C ∧
    bar C x = x ∧ IsAlmostOrthonormal C {x}}

/-- Lusztig's canonical basis `B` of `f`: a basis of the integral form `A_f` over `ℤ[q, q⁻¹]`.
It is the part of the signed basis `B ∪ -B` generated from `1` by the following rule: if `b'`
lies in `B` and not in `θ_i f`, and `n ≥ 0`, then the element `b` of the signed basis with
`b - θ_i^(n) b' ∈ θ_i^(n+1) f` lies in `B`.  Formally, `B` is the smallest set containing `1`
and closed under this rule.

Lusztig constructs `B` for the Cartan datum of a finite graph without loops from the simple perverse
sheaves on the spaces of representations of a quiver.  That their classes form this set `B` is
proved in `ComparisonTheorems.GeometricCanonicalBasis.geometricBasis_eq_canonicalBasis_proved`.

See more: khovanov-lauda-i p.3
Convention: Lusztig's algebraic form of his canonical basis: inside the signed basis `B ∪ -B` of his Theorem 14.2.3, signs are fixed from `1` by `b ≡ θ_i^(n) b'` modulo `θ_i^(n+1) f` (14.3.2, 14.4.3). Kashiwara's form `{G(b)}` of the same set is `integralGlobalBasis`; the two agree by Grojnowski–Lusztig. -/
def canonicalBasis : Set (LusztigAlgebraB C) :=
  ⋂₀ {S | (1 : LusztigAlgebraB C) ∈ S ∧
    ∀ (i : I) (n : ℕ) (b b' : LusztigAlgebraB C), b' ∈ S → (¬ ∃ y, b' = theta C i * y) →
      b ∈ signedBasis C →
      (∃ y, b - dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
          (theta C i) n * b' = theta C i ^ (n + 1) * y) →
      b ∈ S}

end LusztigAlgebraB

end QuantumGroup
