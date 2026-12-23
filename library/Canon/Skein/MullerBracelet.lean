/-
Lifts of curves, bracelets and the specialisation of the quantum parameter in the skein algebra
of a marked surface.
-/
import Canon.Skein.MullerAlgebra
import Canon.Skein.VerticalBand
import Canon.MarkedSurface.Lamination
import Canon.Lemmas.Skein.MullerSpecialization
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.RingTheory.Polynomial.Chebyshev

/-!
# Bracelets in the skein algebra of a marked surface

Let `(S, P)` be a marked surface and `Sk_q(S, P)` its skein algebra, in the sense of Muller.  A
simple curve of the surface, a loop or an arc between marked points, gives an element of
`Sk_q(S, P)`: the class of a tangle that stands vertically over the curve.  A collection of
curves with multiplicities gives the products of the elements `Brac_a(C)`, where `Brac_a(C)` is
the Chebyshev polynomial `T_a` of the class of `C` for a loop `C`, and the `a`-th power of the
class of `C` for an arc `C`.  For an integer lamination these products are its quantum
bracelets, in the sense of Thurston.

## Main definitions

* `Skein.StatedTangle.IsCurveLift T C`: the tangle `T` is the vertical band over the curve `C`
  of the surface, covered once.
* `Skein.MullerSkein.IsBraceletProduct o P R q μ x`: the element `x` is a product of the
  elements `Brac_a(C)` over the curves of the weighted collection `μ`.
* `Skein.MullerSkein.IsBracelet o P R q μ x`: `μ` is an integer lamination and the element `x`
  is a bracelet of it.
* `Skein.MullerSkein.specialize o P a`: the specialisation of the quantum parameter to the unit
  `a`, from the skein algebra over the Laurent polynomials to the skein algebra at `a`.
-/

open scoped Manifold ContDiff LaurentPolynomial

noncomputable section

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]

/-- The stated boundary tangle `T` is a *lift of the curve* `C`, a subset of the surface `S`:
`T` has a single component, which stands vertically over `C` and covers it once.  That is,
there are a parametrisation `γ` of `C` over `[0, 1]` that passes through no point twice, except
that its two end points may coincide, a height function `η` and a half-width `r > 0`, such
that the points of `T` are the points `(γ t, η t + r s)` with `0 ≤ t ≤ 1` and `-1 ≤ s ≤ 1`, and
the vertical band `(t, s) ↦ (γ t, η t + r s)` parametrises a boundary tangle: as one closed
band, when `C` is a loop, or as one rectangle with its two ends over the end locus `X`, when
`C` is an arc.  So `T` is `C` with the vertical framing, raised into the thickened surface by
the height function `η`.

This is how a simple curve of a marked surface, a simple loop or a simple arc between marked
points, given as a subset of the surface, is regarded as a tangle.  The two ends of an arc that
returns to its marked point are at different heights, in either order. -/
def StatedTangle.IsCurveLift {X : Set S} {L : Type*} (T : StatedTangle I X L) (C : Set S) :
    Prop :=
  ∃ (γ : ℝ → S) (η : ℝ → ℝ) (r : ℝ), 0 < r ∧ γ '' Set.Icc 0 1 = C ∧
    (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ t' ∈ Set.Icc (0 : ℝ) 1, γ t = γ t' →
      t = t' ∨ (t = 0 ∧ t' = 1) ∨ (t = 1 ∧ t' = 0)) ∧
    T.1.1 = verticalBand γ η r '' bandRect ∧
    (IsTangleParam I X (fun _ : Fin 1 => verticalBand γ η r) (fun j : Fin 0 => j.elim0) ∨
      IsTangleParam I X (fun i : Fin 0 => i.elim0) (fun _ : Fin 1 => verticalBand γ η r))

namespace MullerSkein

variable [FiniteDimensional ℝ E] [IsManifold I ∞ S] (o : Manifold.Orientation I S) (P : Set S)

open Classical in
/-- The element `x` of the skein algebra of the marked surface `(S, P)`, over `R` at `q`, is a
*product of the bracelet factors* of the weighted collection `μ` of curves: it is a product,
over the curves `C` of `μ` taken once each in some order, of the elements `Brac_a(C)`, where
`a = μ C`, the class `⟨C⟩` is the class of a `P`-tangle that is a lift of `C`, and

* `Brac_a(C) = T_a(⟨C⟩)` if `C` contains no marked point (a loop),
* `Brac_a(C) = ⟨C⟩ ^ a` if `C` contains a marked point (an arc).

Here `T_a` is the Chebyshev polynomial with `T_0 = 2`, `T_1 = z`, `T_(n+1) = z T_n - T_(n-1)`,
which is `Polynomial.Chebyshev.C R a`.  The only such product of the empty collection is `1`.
The collection need not be an integer lamination. -/
def IsBraceletProduct (R : Type*) [CommRing R] (q : Rˣ) (μ : Set S →₀ ℕ)
    (x : MullerSkein o P R q) : Prop :=
  ∃ (l : List (Set S)) (T : Set S → MarkedTangle I P), l.Perm μ.support.toList ∧
    (∀ C ∈ l, (T C).IsCurveLift C) ∧
    x = (l.map fun C =>
      if C ∩ P = ∅ then
        Polynomial.aeval (mk o P R q (T C)) (Polynomial.Chebyshev.C R (μ C))
      else mk o P R q (T C) ^ μ C).prod

/-- The element `x` of the skein algebra of the marked surface `(S, P)`, over `R` at `q`, is a
*bracelet* of the integer lamination `μ`: the weighted collection `μ` of curves is an integer
lamination of `(S, P)`, and `x` is a product, over the curves `C` of `μ` taken once each in
some order, of the elements `Brac_a(C)`, where `a = μ C` is the weight of `C` and

* `Brac_a(C) = T_a(⟨C⟩)` if `C` is a loop: it contains no marked point,
* `Brac_a(C) = ⟨C⟩ ^ a` if `C` is an arc: it contains a marked point.

Here `⟨C⟩` is the class of a `P`-tangle that is a lift of `C`, and `T_a` is the Chebyshev
polynomial with `T_0 = 2`, `T_1 = z`, `T_(n+1) = z T_n - T_(n-1)`.  The only bracelet of the
empty lamination is `1`, and a collection that is no integer lamination has no bracelet.

See more: thurston-positive-basis-skein p.6
Convention: the source orders neither the factors nor the end heights of an arc returning to its marked point, and Muller's order-free form needs a square root of `q`: every order gives a bracelet, so a lamination may have several; a curve through a marked point, also off the boundary, is an arc. -/
def IsBracelet (R : Type*) [CommRing R] (q : Rˣ) (μ : Set S →₀ ℕ) (x : MullerSkein o P R q) :
    Prop :=
  MarkedSurface.IsIntegerLamination P μ ∧ IsBraceletProduct o P R q μ x

/-- The *specialisation* of the quantum parameter at the unit `a` of `R`, from the skein algebra
of the marked surface `(S, P)` over the Laurent polynomials `R[q, q⁻¹]`, at the variable `q`, to
the skein algebra over `R` at `a`: it is induced by the homomorphism of rings `R[q, q⁻¹] → R`
with `q ↦ a`, which is applied to the coefficient of every tangle, and it sends the class of each
tangle to the class of the same tangle.  For `R = ℤ` and `a = 1` it is the map `π` from the
quantum skein algebra `Sk_q(Σ)` to the classical skein algebra `Sk(Σ)`, the algebra `Sk_q(Σ)`
with `q` set equal to `1`.

See more: thurston-positive-basis-skein p.1
Convention: any commutative ring of constants, any unit `a` of it and any set of marked points are allowed; the source's case is integer constants, `a = ±1` and a surface, with or without marked points. -/
def specialize {R : Type*} [CommRing R] (a : Rˣ)
    (x : MullerSkein o P R[T;T⁻¹] (LaurentPolynomial.isUnit_T 1).unit) : MullerSkein o P R a :=
  baseChange o P (LaurentPolynomial.eval₂ (RingHom.id R) a) (eval₂_isUnit_T_unit a) x

end MullerSkein

end Skein
