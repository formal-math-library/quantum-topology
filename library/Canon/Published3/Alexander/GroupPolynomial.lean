/-
The Alexander polynomials of a group with a surjection onto the integers.
-/
import Canon.Alexander.Module

/-!
# The Alexander polynomials of a group

Let `G` be a finitely presented group and `φ : G → ℤ` a surjective homomorphism.  The Alexander
polynomial of `(G, φ)` is the order of its Alexander module, the abelianised kernel of `φ` with
`T` acting as conjugation by an element that `φ` sends to `1`.  It is defined up to a unit
`± T ^ k`.  The Alexander polynomial of a knot is that of its group, for the abelianisation.

## Main definitions

* `Published3.IsGroupAlexanderPolynomial φ hφ Δ`: `Δ` is an Alexander polynomial of `(G, φ)`.
-/

open LaurentPolynomial

namespace Published3

/-- The Laurent polynomial `Δ` is an **Alexander polynomial of the group `G`** for the surjective
homomorphism `φ` from `G` onto the integers: it is an order of the Alexander module of `(G, φ)`,
the abelianised kernel of `φ`.  This module is the first homology of `G` with coefficients twisted
by `φ`, up to the direction in which `T` acts.  The source takes `G` finitely presented, and then
the module is finitely presented; the order of a module without a finite presentation is `0`.

See more: McMullen, The Alexander polynomial of a 3-manifold and the Thurston norm on cohomology, Section 2
See more: friedl-vidussi-survey-twisted-alexander p.29
See more: friedl-vidussi-survey-twisted-alexander p.5
Convention: `T` acts as conjugation by an element that `φ` sends to `1`, as in Fox calculus; if `T` acts by the inverse conjugation, the polynomial is `Δ(T⁻¹)`. It is determined up to a unit `± T ^ k`. -/
def IsGroupAlexanderPolynomial {G : Type*} [Group G] (φ : G →* Multiplicative ℤ)
    (hφ : Function.Surjective φ) (Δ : ℤ[T;T⁻¹]) : Prop :=
  Module.IsOrderB ℤ[T;T⁻¹] (Alexander.Module φ hφ) Δ

end Published3
