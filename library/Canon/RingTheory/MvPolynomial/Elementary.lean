import Canon.Algebra.Polynomial.Elementary
import Canon.RingTheory.Ideal.Elementary
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.RingTheory.MvPolynomial.Homogeneous

noncomputable section

universe u

open scoped Polynomial

namespace MvPolynomial

variable {R σ : Type*} [CommSemiring R]

/-- **Total degree `Deg(g)`.** The maximum, over the monomials `X^s` occurring in `g` with
non-zero coefficient, of the total degree `s₁ + ⋯ + sₙ` of the monomial, and `−∞` (`⊥`) for the
zero polynomial: the weighted total degree with all weights `1`. For `g ≠ 0` this is Mathlib's
`g.totalDegree`, which instead sets `totalDegree 0 = 0`.
See more: shoup-computational-intro, §7.2.4, unnumbered (monomials and total degree).
Catalogue: nt-def-total-degree-of-a-polynomial. -/
def totalDegree' (p : MvPolynomial σ R) : WithBot ℕ :=
  weightedTotalDegree' 1 p

/-- **Partial degree `deg_{Xᵢ}(g)`.** The degree of `g` viewed as a polynomial in the single
indeterminate `Xᵢ` over the polynomial ring in the remaining variables (Mathlib's
`optionEquivLeft` after renaming `Xᵢ` to the distinguished variable), with `deg 0 = −∞` (`⊥`)
as for univariate polynomials. For `g ≠ 0` this is Mathlib's `g.degreeOf i`, which instead
sets `degreeOf i 0 = 0`. In two variables `deg_X = degreeOf' 0` and `deg_Y = degreeOf' 1`.
See more: shoup-computational-intro, §7.2.4, unnumbered (degX_i notation).
Catalogue: nt-not-partial-degree-of-a-multivariate-polynomial. -/
def degreeOf' [DecidableEq σ] (i : σ) (p : MvPolynomial σ R) : WithBot ℕ :=
  (optionEquivLeft R {j // j ≠ i} (rename (Equiv.optionSubtypeNe i).symm p)).degree

variable {F : Type u} [Field F]

/-- **The zero locus `V(f)` of a bivariate polynomial.** For a field `F` and `f ∈ F[X,Y]`, the
set of points `(x, y) ∈ F × F` with `f(x, y) = 0`. No case is excluded: `V(0) = F × F`, and
`V(c) = ∅` for a non-zero constant `c`.
See more: shoup-computational-intro, Exercise 7.44, unnumbered (definition of V(f)).
Catalogue: nt-def-affine-plane-curve-2. -/
def planeZeroLocus (f : MvPolynomial (Fin 2) F) : Set (F × F) :=
  {P | eval ![P.1, P.2] f = 0}

/-- **The coordinate ring `E := F[X,Y]/(f)`** of the plane zero locus of `f`, the quotient of
`F[X,Y]` by the principal ideal `(f)`; `[g]_f` is `Ideal.Quotient.mk _ g`.
See more: shoup-computational-intro, Exercise 7.44(a), unnumbered (evaluation of an element of E at
a point of V(f)).
Catalogue: nt-con-evaluation-of-a-coordinate-ring-element-at-a-point-of-a-vari. -/
abbrev PlaneCoordinateRing (f : MvPolynomial (Fin 2) F) : Type u :=
  MvPolynomial (Fin 2) F ⧸ Ideal.span {f}

namespace PlaneCoordinateRing

variable {f : MvPolynomial (Fin 2) F}

/-- **Evaluation `α ↦ α(P)` of the coordinate ring at a point `P = (x, y) ∈ V(f)`.** For
`α = [g]_f`, `α(P) := g(x, y)`; this is independent of the representative `g` because `f`
vanishes at `P`. It is the ring homomorphism `E → F` induced by `g ↦ g(x, y)`, so Shoup's
function `V(f) → F` attached to `α` is `P ↦ evalAt P α`.
See more: shoup-computational-intro, Exercise 7.44(a), unnumbered (evaluation of an element of E at
a point of V(f)).
Catalogue: nt-con-evaluation-of-a-coordinate-ring-element-at-a-point-of-a-vari. -/
def evalAt (P : planeZeroLocus f) : PlaneCoordinateRing f →+* F :=
  Ideal.Quotient.lift _ (eval ![P.1.1, P.1.2]) fun a ha => by
    obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton'.1 ha
    obtain ⟨P, hP⟩ := P
    simp only [planeZeroLocus, Set.mem_ofPred_eq] at hP
    simp_all only [map_mul, mul_zero]

/-- **The ideal `M_P` of a point `P ∈ V(f)`.** The elements `α` of `E = F[X,Y]/(f)` with
`α(P) = 0`, i.e. the kernel of evaluation at `P`. (Shoup asks to show that it is maximal and
equals `[X − x]_f E + [Y − y]_f E`.)
See more: shoup-computational-intro, Exercise 7.44(b), unnumbered (definition of M_P).
Catalogue: nt-def-maximal-ideal-associated-to-a-point-of-an-affine-variety. -/
def pointIdeal (P : planeZeroLocus f) : Ideal (PlaneCoordinateRing f) :=
  RingHom.ker (evalAt P)

end PlaneCoordinateRing

/-- **The polynomial `f = Y² − φ(X)`** of `F[X,Y]`, for `φ ∈ F[X]` a non-zero polynomial with
no multiple root in `F`: the argument is `φ` bundled with these two conditions, where `x ∈ F` is
a multiple root of `φ` when its multiplicity `m_x(φ)` (`Polynomial.rootMultiplicity x φ`) is
`> 1`. The two conditions only restrict the domain: the value depends on `φ.1` alone and
no body uses the proofs (the formula needs neither). Its zero locus is the affine curve
`y² = φ(x)` of Exercise 7.45.
Regime: the source has `char F ≠ 2`; here `F` is any field, with the same formula.
Characteristic 2 is admitted: over the field with two elements, `φ = X` is non-zero with the
single simple root `0`, so it is an allowed argument and gives `Y² − X`.
See more: Shoup, *A Computational Introduction to Number Theory and Algebra*, Exercise 7.45,
unnumbered (conjugate point P̄ on f = Y^2 − φ).
Catalogue: nt-con-hyperelliptic-involution. -/
def hyperellipticPolynomial
    (φ : {φ : F[X] // φ ≠ 0 ∧ ∀ x : F, Polynomial.rootMultiplicity x φ ≤ 1}) :
    MvPolynomial (Fin 2) F :=
  X 1 ^ 2 - Polynomial.aeval (X 0) φ.1

end MvPolynomial















