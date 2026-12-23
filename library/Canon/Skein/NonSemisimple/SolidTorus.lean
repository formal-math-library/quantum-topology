import Canon.Topology.ThreeManifold.NonSemisimple.Invariant
import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
import Mathlib.GroupTheory.Abelianization.Defs

open Set Topology CategoryTheory unitInterval QuantumSl2
open scoped Manifold

noncomputable section

local notation "ℂ₂" => ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)

/-- `ℂ/2ℤ → ℂ*`, `α ↦ e^{π√−1 α}`, as a group homomorphism (`expPiI` with values in `ℂˣ`).
This is the coefficient homomorphism only, not `φ_ω`; the printed
`φ_ω(h) = e^{π√−1 ⟨ω, h⟩}` is `FirstCohomologyClass.holonomy`, which composes this map with `ω`.
See more: bcgp-non-semisimple-tqft, §6.7, unnumbered, prose preceding Theorem 6.23.
Catalogue: qt-def-homomorphism-associated-to-a-c-2z-cohomology-class. -/
def QuantumSl2.expPiIHom : ℂ₂ →+ Additive ℂˣ :=
  QuotientAddGroup.lift _
    { toFun := fun z =>
        .ofMul (Units.mk0 (Complex.exp (Real.pi * Complex.I * z)) (Complex.exp_ne_zero _))
      map_zero' := Additive.toMul.injective (Units.ext (by simp only [mul_zero, Complex.exp_zero,
        Units.mk0_one, ofMul_one, toMul_zero, Units.val_one]))
      map_add' := fun a b =>
        Additive.toMul.injective (Units.ext (by simp only [mul_add, Complex.exp_add, Units.mk0_mul,
          ofMul_mul, toMul_add, toMul_ofMul, Units.val_mul, Units.val_mk0])) }
    fun z hz => by
      obtain ⟨n, rfl⟩ := AddSubgroup.mem_zmultiples_iff.1 hz
      refine (AddMonoidHom.mem_ker).2 (Additive.toMul.injective (Units.ext ?_))
      show Complex.exp (Real.pi * Complex.I * (n • (2 : ℂ))) = 1
      rw [show (Real.pi : ℂ) * Complex.I * (n • (2 : ℂ)) = n * (2 * Real.pi * Complex.I) by
        rw [zsmul_eq_mul]; ring]
      exact Complex.exp_int_mul_two_pi_mul_I n

namespace FirstCohomologyClass

variable {X : Type*} [TopologicalSpace X]

/-- `φ_ω : H₁(X) → ℂ*`, `φ_ω(h) = e^{π√−1 ⟨ω, h⟩} = √−1^{2⟨ω, h⟩}`, for `ω ∈ H¹(X; ℂ/2ℤ)`: an
element of `Hom(H₁(X), ℂ*)`, carried like `ω` by its values on loops (a class with values in `ℂˣ`).
The carrier, a class given by its values on loops, is this library's model, matched with
`Hom(H₁(X), ℂ*)` through Hurewicz; the source prints no such model, only universal coefficients.
`X` is any topological space, where the source has a closed 3-manifold; users of this definition
carry that hypothesis. For path-connected `X` the equivalence
`FirstCohomologyClass X A ≃ Hom(H₁(X; ℤ), A)` is `FirstCohomologyClass.SolidTorusChecks.equivHom`
(Widening.FurtherChecks).
See more: bcgp-non-semisimple-tqft, §6.7, unnumbered, prose preceding Theorem 6.23.
Catalogue: qt-def-homomorphism-associated-to-a-c-2z-cohomology-class. -/
def holonomy (ω : FirstCohomologyClass X ℂ₂) : FirstCohomologyClass X (Additive ℂˣ) where
  toFun := fun γ => expPiIHom (ω.toFun γ)
  homotopic := fun h => congrArg expPiIHom (ω.homotopic h)
  trans := fun γ γ' => by rw [ω.trans, map_add]
  conj := fun p γ => congrArg expPiIHom (ω.conj p γ)

/-- `ω` is *irrational*: `ω(x) ∉ ℤ/2ℤ` for all `x ≠ 0` in `H₁(X; ℤ)`, read on loops through
`H₁ = π₁^{ab}` of a path component (Hurewicz): a loop on which `ω` is integral is `0` in `π₁^{ab}`.
Every class on a simply connected space is irrational. The source's genus and connectedness
hypotheses are dropped: on a disconnected `X` the condition is tested only on loops inside each
path component, which is weaker than the condition on all of `H₁(X; ℤ)`. For path-connected
`X` this is equivalent to the printed condition (its contrapositive):
`FirstCohomologyClass.SolidTorusChecks.isIrrational_iff` (Widening.FurtherChecks).
See more: bcgp-non-semisimple-tqft, §6.4, unnumbered.
Catalogue: qt-def-irrational-cohomology-class. -/
def IsIrrational (ω : FirstCohomologyClass X ℂ₂) : Prop :=
  ∀ (x : X) (γ : Path x x), ω.toFun γ ∈ range (fun n : ℤ => ((n : ℂ) : ℂ₂)) →
    Abelianization.of (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)) = 1

end FirstCohomologyClass
