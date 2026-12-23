import Canon.Other.Proofs.Category.PartialTrace
import Canon.Other.Proofs.Category.Ribbon.Pivotal
import Canon.Other.Proofs.Lemmas.QuantumGroup.Unrolled.TypicalModules
import Canon.Other.Proofs.QuantumGroup.Unrolled.Ribbon
import Mathlib.Algebra.BigOperators.Finsupp.Basic

/-!
# Kirby colours of the unrolled quantum group of `sl₂`

The Kirby colour of a complex number that is no integer is a formal combination of typical
modules in one degree, weighted by their modified dimensions. A strand of the same degree,
encircled by a circle of framing `±1` with such a colour, is a scalar multiple of the strand once
it is untwisted; the two scalars normalise the invariants of manifolds obtained by surgery.

## Main definitions

* `Canon.UnrolledWeightModule.kirbyColour`, `Canon.UnrolledWeightModule.IsKirbyColour`
* `Canon.UnrolledWeightModule.encircledPlus`, `Canon.UnrolledWeightModule.encircledMinus`
* `Canon.UnrolledWeightModule.deltaPlus`, `Canon.UnrolledWeightModule.deltaMinus`
-/

noncomputable section

open CategoryTheory MonoidalCategory

namespace Canon.UnrolledWeightModule

variable (r : ℕ) [r.AtLeastTwo]

/-- The Kirby colour `Ω_α = ∑ d(α + k) V_(α+k)` over `k ∈ {1 - r, 3 - r, …, r - 1}`, a formal
linear combination of modules.


-/
def kirbyColour (α : ℂ) : UnrolledWeightModule r →₀ ℂ :=
  ∑ i ∈ Finset.range r, Finsupp.single (highestWeightModule r (α + r - 1 - 2 * i))
    (modifiedDim r (α + r - 1 - 2 * i))

/-- A Kirby colour of degree `g`: the colour `Ω_α` of some `α`, not an integer, whose class
modulo `2` is `g`.


-/
def IsKirbyColour (g : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
    (Ω : UnrolledWeightModule r →₀ ℂ) : Prop :=
  ∃ α : ℂ, (∀ n : ℤ, α ≠ n) ∧ QuotientAddGroup.mk α = g ∧ Ω = kirbyColour r α

variable {r}

/-- A strand `W` with a positive curl, encircled by a circle coloured by the single module `U`, of
framing `+1` and linking number `-1` with the strand. -/
def encircledPlusBy (U W : UnrolledWeightModule r) : W ⟶ W :=
  (RibbonCategory.twist W).hom ≫
    rightPartialTrace U ((β_ U W).inv ≫ (β_ W U).inv ≫ W ◁ (RibbonCategory.twist U).hom)

/-- A strand `W` with a positive curl, encircled by a circle of framing `+1` whose linking number
with the strand is `-1` and which is coloured by the formal combination `Ω` of modules, as an
endomorphism of `W`: the evaluation of the figure, linear in the colour `Ω`.


-/
def encircledPlus (Ω : UnrolledWeightModule r →₀ ℂ) (W : UnrolledWeightModule r) : W ⟶ W :=
  Ω.sum fun U c => c • encircledPlusBy U W

/-- A strand `W` with a negative curl, encircled by a circle coloured by the single module `U`, of
framing `-1` and linking number `+1` with the strand. -/
def encircledMinusBy (U W : UnrolledWeightModule r) : W ⟶ W :=
  (RibbonCategory.twist W).inv ≫
    rightPartialTrace U ((β_ W U).hom ≫ (β_ U W).hom ≫ W ◁ (RibbonCategory.twist U).inv)

/-- A strand `W` with a negative curl, encircled by a circle of framing `-1` whose linking number
with the strand is `+1` and which is coloured by the formal combination `Ω` of modules, as an
endomorphism of `W`: the evaluation of the figure, linear in the colour `Ω`.


-/
def encircledMinus (Ω : UnrolledWeightModule r →₀ ℂ) (W : UnrolledWeightModule r) : W ⟶ W :=
  Ω.sum fun U c => c • encircledMinusBy U W

variable (r)

/-- The constant `Δ₊`: the scalar of a strand coloured by a generic simple module, encircled by a
`+1`-framed unknot with a Kirby colour and untwisted.


-/
def deltaPlus : ℂ :=
  endScalar ℂ (h := hasScalarEnd_highestWeightModule Complex.I)
    (encircledPlus (kirbyColour r (Complex.I + r - 1)) (highestWeightModule r Complex.I))

/-- The constant `Δ₋`: the scalar of a strand coloured by a generic simple module, encircled by a
`-1`-framed unknot with a Kirby colour and untwisted.


-/
def deltaMinus : ℂ :=
  endScalar ℂ (h := hasScalarEnd_highestWeightModule Complex.I)
    (encircledMinus (kirbyColour r (Complex.I + r - 1)) (highestWeightModule r Complex.I))

end Canon.UnrolledWeightModule
