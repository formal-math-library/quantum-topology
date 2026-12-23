import Canon.Algebra.Ring.Elementary
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Tactic.LinearCombination

/-- A formal fraction over a commutative ring `D`: a pair `(a, b)` of elements of `D`, with
numerator `a` and non-zero denominator `b`.

See more: Shoup, *A Computational Introduction to Number Theory and Algebra*, §16.2, unnumbered
(p. 427, prose).
Catalogue: nt-con-formal-fractions-and-their-equivalence-relation. -/
structure FormalFraction (D : Type*) [CommRing D] where
  /-- The numerator `a` of the formal fraction `(a, b)`. -/
  num : D
  /-- The denominator `b` of the formal fraction `(a, b)`. -/
  den : D
  /-- The denominator is non-zero. -/
  den_ne_zero : den ≠ 0

namespace FormalFraction

variable {D : Type*} [CommRing D]

/-- The relation `∼` on formal fractions: `(a₁, b₁) ∼ (a₂, b₂)` exactly when `a₁ b₂ = a₂ b₁`.

See more: Shoup, *A Computational Introduction to Number Theory and Algebra*, §16.2, unnumbered
(p. 427, prose).
Catalogue: nt-con-formal-fractions-and-their-equivalence-relation. -/
def Rel (x y : FormalFraction D) : Prop :=
  x.num * y.den = y.num * x.den

variable (D) [IsDomain D]

/-- Over an integral domain the relation `∼` on formal fractions is an equivalence relation;
transitivity cancels the middle denominator, which is non-zero.

See more: Shoup, *A Computational Introduction to Number Theory and Algebra*, §16.2, unnumbered
(p. 428, prose).
Catalogue: nt-def-addition-and-multiplication-of-formal-fraction-equivalence-c. -/
def setoid : Setoid (FormalFraction D) where
  r := Rel
  iseqv :=
    { refl := fun _ => rfl
      symm := fun h => h.symm
      trans := fun {x y z} hxy hyz => by
        unfold Rel at *
        refine mul_right_cancel₀ y.den_ne_zero ?_
        linear_combination z.den * hxy + x.den * hyz }

variable {D}

/-- The sum `(a₁ b₂ + a₂ b₁, b₁ b₂)` of formal fractions `(a₁, b₁)` and `(a₂, b₂)`; the
denominator is non-zero because `D` is a domain.

See more: Shoup, *A Computational Introduction to Number Theory and Algebra*, §16.2, unnumbered
(p. 428, prose).
Catalogue: nt-def-addition-and-multiplication-of-formal-fraction-equivalence-c. -/
def add (x y : FormalFraction D) : FormalFraction D :=
  ⟨x.num * y.den + y.num * x.den, x.den * y.den, mul_ne_zero x.den_ne_zero y.den_ne_zero⟩

/-- The product `(a₁ a₂, b₁ b₂)` of formal fractions `(a₁, b₁)` and `(a₂, b₂)`.

See more: Shoup, *A Computational Introduction to Number Theory and Algebra*, §16.2, unnumbered
(p. 428, prose).
Catalogue: nt-def-addition-and-multiplication-of-formal-fraction-equivalence-c. -/
def mul (x y : FormalFraction D) : FormalFraction D :=
  ⟨x.num * y.num, x.den * y.den, mul_ne_zero x.den_ne_zero y.den_ne_zero⟩

end FormalFraction

/-- The set `K` of equivalence classes `[a, b]` of formal fractions over an integral domain `D`.

See more: Shoup, *A Computational Introduction to Number Theory and Algebra*, §16.2, unnumbered
(p. 428, prose).
Catalogue: nt-def-addition-and-multiplication-of-formal-fraction-equivalence-c. -/
def FormalFractionClass (D : Type*) [CommRing D] [IsDomain D] : Type _ :=
  Quotient (FormalFraction.setoid D)

namespace FormalFractionClass

variable {D : Type*} [CommRing D] [IsDomain D]

/-- The class `[a, b]` of the formal fraction `(a, b)`, for `b ≠ 0`.

See more: Shoup, *A Computational Introduction to Number Theory and Algebra*, §16.2, unnumbered
(p. 428, prose).
Catalogue: nt-def-addition-and-multiplication-of-formal-fraction-equivalence-c. -/
def mk (a b : D) (hb : b ≠ 0) : FormalFractionClass D :=
  Quotient.mk (FormalFraction.setoid D) ⟨a, b, hb⟩

/-- Addition of classes, `[a₁, b₁] + [a₂, b₂] = [a₁ b₂ + a₂ b₁, b₁ b₂]`, well defined on classes.

See more: Shoup, *A Computational Introduction to Number Theory and Algebra*, §16.2, unnumbered
(p. 428, prose).
Catalogue: nt-def-addition-and-multiplication-of-formal-fraction-equivalence-c. -/
instance : Add (FormalFractionClass D) where
  add := Quotient.map₂ FormalFraction.add fun x x' hx y y' hy => by
    change x.num * x'.den = x'.num * x.den at hx
    change y.num * y'.den = y'.num * y.den at hy
    change (x.num * y.den + y.num * x.den) * (x'.den * y'.den) =
      (x'.num * y'.den + y'.num * x'.den) * (x.den * y.den)
    linear_combination (y.den * y'.den) * hx + (x.den * x'.den) * hy

/-- Multiplication of classes, `[a₁, b₁] · [a₂, b₂] = [a₁ a₂, b₁ b₂]`, well defined on classes.

See more: Shoup, *A Computational Introduction to Number Theory and Algebra*, §16.2, unnumbered
(p. 428, prose).
Catalogue: nt-def-addition-and-multiplication-of-formal-fraction-equivalence-c. -/
instance : Mul (FormalFractionClass D) where
  mul := Quotient.map₂ FormalFraction.mul fun x x' hx y y' hy => by
    change x.num * x'.den = x'.num * x.den at hx
    change y.num * y'.den = y'.num * y.den at hy
    change (x.num * y.num) * (x'.den * y'.den) = (x'.num * y'.num) * (x.den * y.den)
    linear_combination (y.num * y'.den) * hx + (x'.num * x.den) * hy

/-- The fraction `a / b` in the field of fractions `FractionRing D` named by the class `[a, b]`:
`[a, b] ↦ τ(a) / τ(b)` with `τ = algebraMap D (FractionRing D)`; well defined because `τ` is
injective, so `τ(a₁)/τ(b₁) = τ(a₂)/τ(b₂)` exactly when `a₁ b₂ = a₂ b₁`.

See more: Shoup, *A Computational Introduction to Number Theory and Algebra*, §16.2, unnumbered
(p. 429, prose).
Catalogue: nt-not-fraction-notation-a-b-for-elements-of-the-field-of-fractions. -/
noncomputable def toFractionRing : FormalFractionClass D → FractionRing D :=
  Quotient.lift
    (fun x => algebraMap D (FractionRing D) x.num / algebraMap D (FractionRing D) x.den)
    fun x y (h : x.num * y.den = y.num * x.den) => by
      have hτ : ∀ {b : D}, b ≠ 0 → algebraMap D (FractionRing D) b ≠ 0 := fun hb h0 =>
        hb (IsFractionRing.injective D (FractionRing D) (by rw [h0, map_zero]))
      rw [div_eq_div_iff (hτ x.den_ne_zero) (hτ y.den_ne_zero), ← map_mul, ← map_mul, h]

/-- The class `[a, b]` is the fraction `τ(a) / τ(b)` in `FractionRing D`.

See more: Shoup, *A Computational Introduction to Number Theory and Algebra*, §16.2, unnumbered
(p. 429, prose).
Catalogue: nt-not-fraction-notation-a-b-for-elements-of-the-field-of-fractions. -/
@[simp] lemma toFractionRing_mk (a b : D) (hb : b ≠ 0) :
    toFractionRing (mk a b hb) =
      algebraMap D (FractionRing D) a / algebraMap D (FractionRing D) b :=
  rfl

end FormalFractionClass
