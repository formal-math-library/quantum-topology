/-
The skew polynomial ring of a ring endomorphism.
-/
import Canon.RingTheory.WittVector.Cohen

/-!
# Skew polynomial rings

A ring `R` with an endomorphism `σ` has a ring of skew, or twisted, polynomials: sums of monomials
`a xⁿ` as for polynomials, multiplied with the rule `x a = σ(a) x`.

## Main definitions

* `Published3.SkewPolynomialRing σ`: the skew polynomial ring `R[x; σ]`, with its constants
  `SkewPolynomialRing.C`, its variable `SkewPolynomialRing.X` and the coefficients
  `SkewPolynomialRing.coeff`.
* `SkewPolynomialRing.lift`: ring homomorphisms from the skew polynomial ring.
-/

universe u v

noncomputable section

namespace Published3

variable {R : Type u} [Ring R]

/-- The **skew polynomial ring** `R[x; σ]`, or twisted polynomial ring, of a ring `R` with an
endomorphism `σ`.  Its elements are the polynomials `∑ aₙ xⁿ` with coefficients on the left, they
are added like polynomials, and they are multiplied by the rule `x a = σ(a) x`, so that
`(a xⁱ) (b xʲ) = a σⁱ(b) xⁱ⁺ʲ`.

Original citation: Poonen (2017), Rational points on varieties, p.36.
See more: Richter, Burchnall-Chaundy theory for Ore extensions, arXiv:1309.4415, Definition 1.1 (with δ
= 0); Edixhoven, van der Geer, Moonen, Abelian Varieties; Lorensen, Öinert, The rank condition and
strong rank conditions for Ore extensions, arXiv:2505.21030
See more: brinon-conrad-cmi p.96
Convention: `R` is any ring and `σ` any ring endomorphism; in the sources they are a field and an automorphism. -/
def SkewPolynomialRing (σ : R →+* R) : Type u :=
  TwistedPolynomial σ
deriving Ring

namespace SkewPolynomialRing

variable {σ : R →+* R}

/-- The **constants** of the skew polynomial ring, as a ring homomorphism from `R`.

Original citation: Poonen (2017), Rational points on varieties, p.36.
See more: Sharifi, Abstract Algebra, Definition 3.2.11; Edixhoven, van der Geer, Moonen, Abelian
Varieties -/
abbrev C (σ : R →+* R) : R →+* SkewPolynomialRing σ :=
  TwistedPolynomial.C _

/-- The **variable** `x` of the skew polynomial ring.

Original citation: Poonen (2017), Rational points on varieties, p.36.
See more: Richter, Burchnall-Chaundy theory for Ore extensions, arXiv:1309.4415, Definition 1.1 (with δ
= 0); Edixhoven, van der Geer, Moonen, Abelian Varieties; Lorensen, Öinert, The rank condition and
strong rank conditions for Ore extensions, arXiv:2505.21030 -/
abbrev X (σ : R →+* R) : SkewPolynomialRing σ :=
  TwistedPolynomial.X _

/-- The coefficient `aₙ` of `xⁿ` in a skew polynomial `∑ aₙ xⁿ`, written with coefficients on the
left. -/
def coeff (p : SkewPolynomialRing σ) (n : ℕ) : R :=
  SkewPolynomial.coeff p n

/-- The coefficients of a sum. -/
theorem coeff_add (p q : SkewPolynomialRing σ) (n : ℕ) : coeff (p + q) n = coeff p n + coeff q n :=
  SkewPolynomial.coeff_add p q n

/-- The product with a constant on the left multiplies the coefficients. -/
theorem coeff_C_mul (a : R) (p : SkewPolynomialRing σ) (n : ℕ) :
    coeff (C σ a * p) n = a * coeff p n :=
  letI := σ.iterateMulSemiringAction
  SkewMonoidAlgebra.coeff_single_one_mul p a (Multiplicative.ofAdd n)

/-- The rule `x a = σ(a) x`. -/
theorem X_mul_C (a : R) : X σ * C σ a = C σ (σ a) * X σ :=
  letI := σ.iterateMulSemiringAction
  (SkewPolynomial.X_mul_monomial 0 a).trans
    (SkewPolynomial.C_mul_X_eq_monomial (a := (σ ^ 1) a)).symm

/-- If `t f(a) = f(σ(a)) t` for all `a`, then the same holds for the powers of `t` and of `σ`. -/
theorem pow_mul_comm {T : Type v} [Semiring T] (f : R →+* T) (t : T)
    (h : ∀ a, t * f a = f (σ a) * t) (n : ℕ) (a : R) : t ^ n * f a = f ((σ ^ n) a) * t ^ n := by
  induction n generalizing a with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, mul_assoc, h, ← mul_assoc, ih, mul_assoc, pow_succ, RingHom.mul_def,
      RingHom.comp_apply]

/-- The ring homomorphism from the skew polynomial ring to a ring `T` that is `f` on the constants
and takes the variable to `t`.  It exists when `t f(a) = f(σ(a)) t` for all `a`. -/
def lift {T : Type v} [Semiring T] (f : R →+* T) (t : T) (h : ∀ a, t * f a = f (σ a) * t) :
    SkewPolynomialRing σ →+* T :=
  letI := σ.iterateMulSemiringAction
  SkewMonoidAlgebra.liftNCRingHom f (powersHom T t) fun {a n} =>
    (pow_mul_comm f t h n.toAdd a).symm

/-- The homomorphism `lift f t` is `f` on the constants. -/
theorem lift_C {T : Type v} [Semiring T] (f : R →+* T) (t : T) (h : ∀ a, t * f a = f (σ a) * t)
    (a : R) : lift f t h (C σ a) = f a :=
  (SkewMonoidAlgebra.liftNC_single (f : R →+ T) (powersHom T t) 1 a).trans <| by
    rw [map_one, mul_one]
    rfl

/-- The homomorphism `lift f t` takes the variable to `t`. -/
theorem lift_X {T : Type v} [Semiring T] (f : R →+* T) (t : T) (h : ∀ a, t * f a = f (σ a) * t) :
    lift f t h (X σ) = t :=
  (SkewMonoidAlgebra.liftNC_single (f : R →+ T) (powersHom T t) (Multiplicative.ofAdd 1) 1).trans <|
    by simp

end SkewPolynomialRing

end Published3
