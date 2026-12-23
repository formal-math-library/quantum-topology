/-
The integral over the classes of representations whose restriction is irreducible.
-/
import Canon.SU2Rep.LiouvilleMeasure
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# The integral over the sheets of the restriction of representations

Let `f : Γ' →* Γ` be a homomorphism of groups.  Restriction along `f` sends the classes of
representations of `Γ` in `SU(2)` to those of `Γ'`, and the classes of `Γ` whose restriction is
irreducible lie in sheets over the irreducible locus `X(Γ')`.  When `Γ` is the fundamental group
of the product `Σ × S¹` of a surface and a circle and `f` comes from the inclusion of the fibre
`Σ`, the class of the circle is central and goes to `1` or to `-1`, so there are two sheets:
`X(Σ × S¹)` is two copies of `X(Σ)`.  The Liouville measure of `X(Σ)`, put on each sheet,
integrates the functions on the classes of `Γ`.

## Main definitions

* `SU2Rep.RepSpace.sheetIntegral g f F`: the integral of `F` over the classes of `Γ` whose
  restriction along `f` is irreducible, for the Liouville measure of genus `g` on each sheet.
-/

namespace SU2Rep

variable {Γ Γ' : Type*} [Group Γ] [Group Γ']

/-- The integral of a function `F` on the classes of representations of `Γ` over the sheets of
the restriction along `f : Γ' →* Γ`, for a measure `ν` on the representation space of `Γ'` put on
each sheet: the integral with respect to `ν` of the sum of the values of `F` at the classes of
`Γ` that restrict to the given class of `Γ'`. -/
noncomputable def RepSpace.sheetIntegral.ofMeasure (f : Γ' →* Γ)
    [MeasurableSpace (RepSpace Γ')] (ν : MeasureTheory.Measure (RepSpace Γ'))
    (F : RepSpace Γ → ℝ) : ℝ :=
  ∫ x, ∑ᶠ (y : RepSpace Γ) (_ : RepSpace.IsRestriction f y x), F y ∂ν

/-- The integral `∫_{X(Σ × S¹)} F dν` of a function `F` on the classes of representations of `Γ`
in `SU(2)`, taken over the classes whose restriction along `f : Γ' →* Γ` is irreducible, for the
Liouville measure `ν` of genus `g` on each sheet over the irreducible locus `X(Γ')` of `Γ'`.  It
is the integral over the classes of `Γ'`, with respect to the Liouville measure of `Γ'`, for
which almost every class is irreducible, of the sum of the values of `F` at the classes of `Γ`
that restrict to the given class of `Γ'`.

When `Γ'` is the fundamental group of a closed surface `Σ` of genus `g`, `Γ` that of the product
`Σ × S¹` and `f` is induced by the inclusion of the fibre `Σ`, exactly two classes restrict to
each irreducible class of `Γ'`, one for each of the values `1` and `-1` of the central class of
the circle.  Then `X(Σ × S¹)` is the disjoint union of two copies of `X(Σ)`, and this is the
integral of `F` over `X(Σ × S¹)` for the measure that is the Liouville measure of `X(Σ)` on each
copy, of total mass `2 ν_g`.

See more: marche-santharoubane-asymptotics p.7
Convention: ν is the Liouville measure of the surface group Γ', ω normalised by 1/(4π²); the source's f is the inclusion of the fibre Σ in Σ × S¹, with the two copies of X(Σ) above X(Σ); here f is any homomorphism, each class above counted once; infinitely many above with F ≠ 0 count 0; not integrable: 0. -/
noncomputable def RepSpace.sheetIntegral (g : ℕ) (f : Γ' →* Γ)
    [MeasurableSpace (RepSpace Γ')] [BorelSpace (RepSpace Γ')] (F : RepSpace Γ → ℝ) : ℝ :=
  RepSpace.sheetIntegral.ofMeasure f (liouvilleMeasure g Γ') F

end SU2Rep
