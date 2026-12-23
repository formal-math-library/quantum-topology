/-
The unified invariant of Witten, Reshetikhin and Turaev of an integral homology sphere, as a
coloured Jones polynomial of a surgery link with the twist elements as colours.
-/
import Canon.ColoredJones.MultilinearExtension
import Canon.HabiroRing.Basic
import Canon.Kirby.Admissible
import Canon.Kirby.Surgery
import Canon.Knot.SelfLinking
import Canon.Lemmas.Knot.FramedComponent
import Canon.Lemmas.QuantumSl2.ChebyshevTop
import Canon.Lemmas.WRT.BracketVariable
import Canon.Manifold3.HomologySphere
import Canon.RepresentationTheory.QuantumGroup.Habiro.TwistElement

/-!
# The unified invariant as a coloured Jones polynomial of a surgery link

Habiro's invariant `J_M` of an integral homology sphere `M` is computed on an admissible framed
link `L = L_1 ∪ ⋯ ∪ L_m` in the 3-sphere, algebraically split with framings `f_i = ±1`, on which
surgery gives `M`: it is the coloured Jones polynomial of the link `L⁰`, the link `L` with all
framings changed to `0`, with the twist element `ω^{-f_i}` of the completed ring `P̂` as the
colour of the `i`-th component,

`J_M = J_{L⁰}(ω^{-f_1}, …, ω^{-f_m})`,

an element of the Habiro ring.  The coloured Jones polynomial of a framed link with colours in
the representation ring is `ColoredJones.multilinearExtension`; here its values are taken in the
field `ℚ(A)` with `A = v^{1/2}`, and the colours in the ring `ℚ(A)[V₁]`, which contains Habiro's
ring `P`.  Two facts used by the formula are theorems: that the coloured Jones polynomial of an
algebraically split link with framings `0` extends from `P` to the completion `P̂` with values
in the Habiro ring, and that the result does not depend on the link `L`.  The definitions of
this file are therefore relations.

## Main definitions

* `WRT.IsLaurentClass n x J`: the element `x` of `ℚ(A)` is a Laurent polynomial in `q = A⁴` with
  integer coefficients, and its class modulo `(q)_n` is that of the element `J` of the Habiro
  ring.
* `WRT.coloredJonesAt K y`: the coloured Jones polynomial in `ℚ(A)` of the framed link `K` with
  the colours `y` in `ℚ(A)[V₁]`.
* `WRT.IsCompletedJonesValue K x J`: the element `J` of the Habiro ring is the coloured Jones
  polynomial of the framed link `K` with the colours `x` in `P̂`.
* `WRT.IsTwistLink K s L`: the framed link `K` in `ℝ³` is the framed link `L` of the 3-sphere
  with all framings changed to `0`, and the signs `s i` are minus the framings of `L`.
* `WRT.IsUnifiedSurgeryValue M o J`: the element `J` of the Habiro ring is a value of the formula
  `J_{L⁰}(ω^{-f_1}, …, ω^{-f_m})` for the oriented integral homology sphere `(M, o)`.
-/

open scoped Manifold ContDiff
open Polynomial Metric
open scoped LaurentPolynomial

namespace WRT

/-- The element `x` of the field `ℚ(A)` is a Laurent polynomial in `q = A⁴` with integer
coefficients whose class modulo `(q)_n` is the class of the element `J` of the Habiro ring: for
some exponent `e` and some polynomial `g` with integer coefficients, `q^e x = g(q)` in `ℚ(A)`
and `q^e J ≡ g` modulo `(q)_n`.  The variable `q` is invertible modulo `(q)_n`, so this does not
depend on `e` and `g`. -/
def IsLaurentClass (n : ℕ) (x : RatFunc ℚ) (J : HabiroRingB) : Prop :=
  ∃ (e : ℕ) (g : ℤ[X]),
    x * (bracketVariable : RatFunc ℚ) ^ (4 * e) = aeval ((bracketVariable : RatFunc ℚ) ^ 4) g ∧
      HabiroRingB.proj n (HabiroRingB.ofPolynomial X ^ e * J) = Ideal.Quotient.mk _ g

/-- The coloured Jones polynomial `J_K(y_1, …, y_m)` of the framed link `K` in `ℝ³`, as an
element of the field `ℚ(A)` with `A = v^{1/2}`, for colours `y_i` in the representation ring
over `ℚ(A)`: the polynomial ring `ℚ(A)[V₁]`, in which the class `V_n` of the irreducible
representation of rank `n + 1` is the Chebyshev polynomial `S_n(V₁)`.  It is linear over `ℚ(A)`
in each colour, and on the classes `V_{n_1}, …, V_{n_m}` it is the coloured Jones function of
`K` at the dimensions `n_i + 1`, a Laurent polynomial in `T`, at `T = A⁻¹ = v^{-1/2}`. -/
noncomputable def coloredJonesAt {m : ℕ} (K : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) m)
    (y : Fin m → (RatFunc ℚ)[X]) : RatFunc ℚ :=
  letI : Algebra ℤ[T;T⁻¹] (RatFunc ℚ) :=
    (LaurentPolynomial.eval₂ (Int.castRingHom (RatFunc ℚ)) bracketVariable⁻¹).toAlgebra
  ColoredJones.multilinearExtension (QuantumSl2.IsRepresentationRing.chebyshev_top (RatFunc ℚ))
    K y

/-- The element `J` of the Habiro ring is the coloured Jones polynomial `J_K(x_1, …, x_m)` of
the framed link `K` in `ℝ³`, where the colour of the `i`-th component is the element `x i` of
Habiro's completion `P̂` of the ring `P` over `ℚ(A)`, with `v = A²`.

The coloured Jones polynomial with colours `p i` in `P` is `WRT.coloredJonesAt`.  It is extended
to the completion by continuity: for every `n` there is `N` such that for all colours `p i` in
`P` that agree with `x i` modulo the ideal `P_N`, the coloured Jones polynomial is a Laurent
polynomial in `q = A⁴` with integer coefficients whose class modulo `(q)_n` is that of `J`. -/
def IsCompletedJonesValue {m : ℕ} (K : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) m)
    (x : Fin m →
      QuantumSl2.pCompletion (bracketVariable ^ 2) not_isOfFinOrder_bracketVariable_sq)
    (J : HabiroRingB) : Prop :=
  ∀ n : ℕ, ∃ N : ℕ, ∀ p : Fin m →
      QuantumSl2.pSubalgebra (bracketVariable ^ 2) not_isOfFinOrder_bracketVariable_sq,
    (∀ i, Ideal.Quotient.mk
        (QuantumSl2.pIdeal (bracketVariable ^ 2) not_isOfFinOrder_bracketVariable_sq N) (p i) =
          (x i).1 N) →
      IsLaurentClass n (coloredJonesAt K fun i => (p i : (RatFunc ℚ)[X])) J

/-- The framed link `K` in `ℝ³` with the signs `s` prepares the framed link `L` of the 3-sphere
for the twist colours: `K` is the link `L⁰`, the link `L` with all framings changed to `0`, and
the sign `s i` is minus the framing `f_i` of the `i`-th component of `L`, so that the twist
element `ω^{s i}` is `ω^{-f_i}`.  That is: the link of `L` is isotopic, with the numbers of the
components kept, to the link of `K` seen in the 3-sphere `ℝ³ ∪ {∞}`; every component of `K` has
self-linking number `0`, so that its field pushes it to a parallel that does not link it; and
`f_i = -s i` for every `i`. -/
def IsTwistLink {m : ℕ} (K : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) m) (s : Fin m → ℤˣ)
    (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m) : Prop :=
  L.toLink.IsotopicB K.toLink.toSphere ∧ (∀ i, (K.component i).IsSelfLinkingNumber 0) ∧
    ∀ i, L.framing i = -((s i : ℤˣ) : ℤ)

/-- The element `J` of the Habiro ring is a value of Habiro's formula for the **unified
invariant** `J_M` of Witten, Reshetikhin and Turaev of the oriented integral homology sphere
`(M, o)`: the manifold `M` is an integral homology sphere, and there is an admissible framed link
`L = L_1 ∪ ⋯ ∪ L_m` in the 3-sphere, with framings `f_i = ±1`, on which surgery gives `(M, o)`,
such that

`J = J_{L⁰}(ω^{-f_1}, …, ω^{-f_m})`.

Here `L⁰` is the link `L` with all framings changed to `0`, a framed link `K` in `ℝ³`, and the
sign `s i` is `-f_i` (`WRT.IsTwistLink`); the element `ω^{±1} = ω_±` is the twist element of the
completion `P̂` (`QuantumSl2.twistElement`); and `J_{L⁰}` is the coloured Jones polynomial of
`L⁰` with colours in `P̂` (`WRT.IsCompletedJonesValue`).  So the component `L_i⁰` has the colour
`ω_-` when `f_i = 1` and the colour `ω_+` when `f_i = -1`.

See more: habiro-unified-wrt p.35
See more: habiro-unified-wrt p.34
See more: habiro-unified-wrt p.35
See more: habiro-unified-wrt p.34
Convention: a relation between manifold and element, since the independence of the link `L` and the extension of the coloured Jones polynomial to `P̂` are theorems; `L⁰` is taken in `ℝ³`, where the coloured Jones polynomial is read off closed braids; values are taken in `ℚ(A)` with `v = A²` and `q = A⁴`. -/
def IsUnifiedSurgeryValue (M : Type*) [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    (o : Manifold.Orientation (𝓡 3) M) (J : HabiroRingB) : Prop :=
  Manifold3.IsIntegralHomologySphere (𝓡 3) M ∧
    ∃ (m : ℕ) (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m),
      DehnSurgery.IsAdmissible L ∧ Kirby.IsSurgery L M o ∧
        ∃ (K : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) m) (s : Fin m → ℤˣ),
          IsTwistLink K s L ∧
            IsCompletedJonesValue K
              (fun i => QuantumSl2.twistElement (bracketVariable ^ 2)
                not_isOfFinOrder_bracketVariable_sq (s i)) J

end WRT
