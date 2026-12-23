import Canon.NumberTheory.LocalField.Henselian
import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs
import Mathlib.RingTheory.Henselian

namespace ValuationSubring

variable {K : Type*} [Field K]

/-- A valued field with valuation ring `O` is *Henselian* if `O` is a Henselian local ring:
every monic `f ∈ O[X]` whose reduction has a simple root `ā` in the residue field `O/𝔪_O` has a
root in `O` lifting `ā`. The valuation may have any rank. The trivial valuation (`O = K`) is
Henselian.
Original citation: Poonen, Rational Points on Varieties, §B.3.
See more: Kuhlmann, The defect, arXiv:1004.2135, §1; Sharifi, Algebraic Number Theory, Remark 5.3.34.
Catalogue: nt-def-henselian-field. -/
def IsHenselian (O : ValuationSubring K) : Prop :=
  HenselianLocalRing O

end ValuationSubring

namespace Valuation

variable {K Γ₀ : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ₀]

/-- A field `K` with a valuation `v : K → Γ₀` is *Henselian* if the valuation subring
`{x | v x ≤ 1}` of `v` is a Henselian local ring. Equivalently, `v.valuationSubring` is Henselian in
the sense of `ValuationSubring.IsHenselian`.
Original citation: Poonen, Rational Points on Varieties, §B.3.
See more: Kuhlmann, The defect, arXiv:1004.2135, §1; Sharifi, Algebraic Number Theory, Remark 5.3.34.
Catalogue: nt-def-henselian-field. -/
def IsHenselian (v : Valuation K Γ₀) : Prop :=
  v.valuationSubring.IsHenselian

end Valuation

namespace ValuationSubring

variable (K : Type*) {Ks : Type*} [Field K] [Field Ks] [Algebra K Ks]

/-- The *henselization* `F^h = Frac(R^h)` of the valued field `F = K` whose valuation ring is
`R = W ∩ K`, for a valuation subring `W` of a separable closure `Ks` of `K`. Here
`R^h = K^dec ∩ W` is the henselization of `R` inside `Ks` (`ValuationSubring.henselization`), and
its fraction field is the intermediate field `K(R^h) ⊆ Ks` that it generates. This field is the
decomposition field `K^dec` of `W` over `K`. A standard treatment defines the henselization of the valued
field as the fraction field of `R^h` and chooses no larger field; the field inside `Ks`
is the henselization only when `Ks` is a separable closure of `K`, which is the hypothesis
`[IsSepClosure K Ks]` (the formula does not use it): for `Ks = K` the field would be `K` for
every valuation.
Original citation: Poonen, Rational Points on Varieties, §B.3.
See more: Kuhlmann, The defect, arXiv:1004.2135, §4.
Catalogue: nt-con-henselization-of-a-valued-field. -/
noncomputable def henselizationField [IsSepClosure K Ks] (W : ValuationSubring Ks) :
    IntermediateField K Ks :=
  IntermediateField.adjoin K (W.henselization K : Set Ks)

end ValuationSubring
