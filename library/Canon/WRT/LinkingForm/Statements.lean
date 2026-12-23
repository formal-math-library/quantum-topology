/-
The invariant of Witten, Reshetikhin and Turaev at a primitive third root of unity and the
linking form: statement.
-/
import Canon.WRT.KirbyMelvin
import Canon.AlgebraicTopology.BettiNumber
import Canon.Manifold.LinkingForm
import Canon.AlgebraicTopology.CupProduct
import Canon.Bordism.Basic

/-!
# The invariant of Witten, Reshetikhin and Turaev of level three and the linking form

The theorem of Kirby and Melvin on the invariant `τ_3`: for a closed oriented 3-manifold `M` the
invariant of level `3`, in the normalisation of Kirby and Melvin, is determined by `H_1(M; ℤ)`
and the linking form of `M`; it is a Gauss sum of the linking form over the torsion subgroup of
`H_1(M; ℤ)`, and it vanishes exactly when some class of `H^1(M; ℤ/2)` has non-zero cube.
-/

open scoped Manifold ContDiff
open AlgebraicTopology CategoryTheory

namespace WRT

/-- The theorem of Kirby and Melvin on the invariant `τ_3` of Witten, Reshetikhin and Turaev at
`q = exp(2πi/3)`, in the normalisation of Kirby and Melvin, of closed connected oriented
3-manifolds.  Here `H_1(M) = H_1(M; ℤ)`, its rank is `b_1(M)`, and `λ_M` is the linking form on its
torsion subgroup, with values in `ℚ/ℤ`.

1. The invariant is determined by `H_1` and the linking form: if `φ : H_1(M) → H_1(M')` is an
   isomorphism of groups such that `λ_{M'}(φ y, φ z) = λ_M(y, z)` for all torsion classes `y`, `z`
   (the same elements of `ℚ/ℤ` are values of the two linking forms), then `M` and `M'` have the
   same values of `τ_3`.
2. A value of `τ_3(M)` is zero if and only if some `x` in `H^1(M; ℤ/2)` has `x ∪ x ∪ x ≠ 0`; if
   there is no such `x`, the value is the product of an eighth root of unity and of `√2` to the
   power the dimension of `H^1(M; ℤ/2)` over `ℤ/2`.
3. There is a sign `ε = ±1`, the same for all manifolds, such that for every `M` the linking
   form has a value `λ_M(y, y)` at every torsion class `y`, and for every choice `ℓ y` of rational
   numbers representing these values the invariant has exactly one value,

   `τ_3(M) = (√2) ^ b_1(M) * |Tors H_1(M)| ^ (-1/2) * ∑_y exp(2πi ε ℓ(y))`,

   the sum being over the torsion subgroup of `H_1(M)`.

Catalogue: qt-thm-newst-017
Convention: the manifold is connected, since the invariant is defined by surgery on a framed link in the 3-sphere; the linking form is the relation `Manifold.IsLinkingValue`, so its values are quantified, and that they exist is part of the claim; the sum is Mathlib's finite sum.
First proved or stated (we believe): Kirby–Melvin (1991), The 3-manifold invariants of Witten and Reshetikhin-Turaev for sl(2,C). -/
theorem isKirbyMelvinValue_three :
    (∀ (M M' : BordismB.ClosedOrientedManifold 3) [ConnectedSpace M.carrier]
        [ConnectedSpace M'.carrier]
        (φ : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
            (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of M.carrier) ≃+
          ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
            (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of M'.carrier)),
        (∀ y z, y ∈ AddCommGroup.torsion _ → z ∈ AddCommGroup.torsion _ →
            ∀ q, Manifold.IsLinkingValue M.orientation y z q ↔
              Manifold.IsLinkingValue M'.orientation (φ y) (φ z) q) →
          ∀ t : ℂ, IsKirbyMelvinValue 3 M.carrier M.orientation t ↔
            IsKirbyMelvinValue 3 M'.carrier M'.orientation t) ∧
    (∀ (M : BordismB.ClosedOrientedManifold 3) [ConnectedSpace M.carrier] (t : ℂ),
        IsKirbyMelvinValue 3 M.carrier M.orientation t →
          (t = 0 ↔ ∃ x : singularCohomologyB (ZMod 2) M.carrier (ZMod 2) 1,
            cupProductB (LinearMap.mul (ZMod 2) (ZMod 2))
              (cupProductB (LinearMap.mul (ZMod 2) (ZMod 2)) x x) x ≠ 0) ∧
          ((∀ x : singularCohomologyB (ZMod 2) M.carrier (ZMod 2) 1,
            cupProductB (LinearMap.mul (ZMod 2) (ZMod 2))
              (cupProductB (LinearMap.mul (ZMod 2) (ZMod 2)) x x) x = 0) →
            ∃ w : ℂ, w ^ 8 = 1 ∧ t = w * ((Real.sqrt 2 : ℝ) : ℂ) ^
              Module.finrank (ZMod 2) (singularCohomologyB (ZMod 2) M.carrier (ZMod 2) 1))) ∧
    ∃ ε : ℤˣ, ∀ (M : BordismB.ClosedOrientedManifold 3) [ConnectedSpace M.carrier],
        (∃ ℓ : AddCommGroup.torsion (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
            (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of M.carrier)) → ℚ,
          ∀ y, Manifold.IsLinkingValue M.orientation y.1 y.1 (ℓ y : AddCircle (1 : ℚ))) ∧
        ∀ ℓ : AddCommGroup.torsion (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
            (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of M.carrier)) → ℚ,
          (∀ y, Manifold.IsLinkingValue M.orientation y.1 y.1 (ℓ y : AddCircle (1 : ℚ))) →
          ∀ t : ℂ, IsKirbyMelvinValue 3 M.carrier M.orientation t ↔
            t = ((Real.sqrt 2 : ℝ) : ℂ) ^ (bettiNumber 1 M.carrier).toNat *
              ((Real.sqrt (Nat.card (AddCommGroup.torsion
                (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
                  (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of M.carrier)))) : ℝ) : ℂ)⁻¹ *
              ∑ᶠ y : AddCommGroup.torsion (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
                (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of M.carrier)),
                Complex.exp (2 * Real.pi * Complex.I * ((ε : ℤ) : ℂ) * (ℓ y : ℂ)) :=
  sorry

end WRT
