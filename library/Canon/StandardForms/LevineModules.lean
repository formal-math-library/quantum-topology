/-
The rational Alexander module of a group with a surjection onto the integers.
-/
import Canon.Alexander.RationalModule

/-!
# Rational Alexander modules

Levine's description of the Alexander modules of knots with rational coefficients speaks of the
first rational homology of the infinite cyclic covering of the knot exterior, a module over the
rational Laurent polynomials.  It is obtained from the integral Alexander module by extension of
the coefficients.

## Main definition

* `StandardForms.LevineModules.rationalAlexanderModule φ hφ`: the Alexander module of `(G, φ)`
  with rational coefficients.
-/

open scoped LaurentPolynomial

namespace StandardForms.LevineModules

/-- The *rational Alexander module* of a group `G` with a surjective homomorphism `φ` onto the
infinite cyclic group: the integral Alexander module `Alexander.Module φ hφ` tensored with the
rationals, as a module over `ℚ[T;T⁻¹]`, with `T` acting as conjugation by an element that `φ`
sends to the generator.  For the group of a knot and an abelianisation map `φ` it is `H₁(X̃; ℚ)`,
the first rational homology of the infinite cyclic covering of the knot exterior, with `T` the
generator of the deck group that corresponds to `φ`.

See more: moussard-alexander-modules-blanchfield p.2
See more: moussard-alexander-modules-blanchfield p.1
Convention: `φ` is any surjection of any group onto the integers, a knot entering through the group of its complement; `H₁` of the infinite cyclic covering is taken as the abelianised kernel of `φ`; tensoring with `ℚ` over `ℤ` is written as tensoring with `ℚ[T;T⁻¹]` over `ℤ[T;T⁻¹]`. -/
noncomputable def rationalAlexanderModule {G : Type*} [Group G] (φ : G →* Multiplicative ℤ)
    (hφ : Function.Surjective φ) : ModuleCat ℚ[T;T⁻¹] :=
  Alexander.rationalModule φ hφ

end StandardForms.LevineModules
