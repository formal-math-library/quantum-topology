import Canon.Other.Proofs.Lemmas.QuantumInvariant.Hennings.FullTwistManifold
import Canon.Other.Proofs.HopfAlgebra.Clasp
import Canon.Other.Proofs.HopfAlgebra.Factorizable
import Canon.Other.Proofs.HopfAlgebra.Integral
import Canon.Other.Proofs.Manifold.HomologySphere
import Canon.Other.Proofs.Manifold.SphereOrientation
import Canon.Other.Proofs.QuantumInvariant.Hennings.FullTwist

/-!
# The Hennings invariant of homology spheres by full twist forms: proof
-/

noncomputable section

open scoped TensorProduct

namespace Canon

/-- On integral homology spheres the invariant of the full twist forms is the Hennings invariant.

Route: the full twist forms are the integral multiplied by the inverse powers of the ribbon
element and normalised; an algebraically split presentation with unit framings then has the
normalised Hennings number (`IsFactorizable.fullTwist_hennings`). That this number belongs
to the manifold comes from invariance under Kirby moves and Kirby's theorem
(`IsHenningsTangleInvariant.unique`). -/
theorem fullTwistInvariant_eq_hennings_proved {k H : Type*} [Field k] [Ring H] [HopfAlgebra k H]
    [FiniteDimensional k H] {R : H ⊗[k] H} {r : H} (hr : IsRibbonElement R r)
    (hR : IsFactorizable R) (lam : H →ₗ[k] k) (hlam : IsLeftIntegral lam) (hne : lam ≠ 0) :
    let r' : H := ((hr.isUnit.unit⁻¹ : Hˣ) : H)
    (lam r ≠ 0 ∧ lam r' ≠ 0) ∧
    Function.Bijective (claspMap R) ∧
    (∀ Tp Tm : H →ₗ[k] k, claspMap R Tp = r → claspMap R Tm = r' →
      IsFullTwistForms hr Tp Tm ∧
        ∀ M : ClosedOrientedManifold 3, IsIntegralHomologySphere M.carrier →
          (∃! x : k, IsFullTwistInvariant hr Tp Tm M x) ∧
            ∀ x : k, IsFullTwistInvariant hr Tp Tm M x ↔
              IsHenningsTangleInvariant hr lam M x) ∧
    (∀ M : ClosedOrientedManifold 3, ConnectedSpace M.carrier →
      ∃! z : k, IsHenningsTangleInvariant hr lam M z) ∧
    ∀ M : ClosedOrientedManifold 3,
      AreOrientedHomeomorphic (M := SphereThree) (ManifoldOrientation.sphere 3) M.orientation →
        IsHenningsTangleInvariant hr lam M 1 := by
  exact hR.fullTwist_hennings hr hlam hne

end Canon

end
