/-
The curvature of the prequantum line bundle on the moduli space of flat connections.
-/
import Canon.StatementNotions.PublishedConnection

/-!
# The curvature of the prequantum line bundle

The symplectic form of Atiyah and Bott on the moduli space of flat `SU(n)`-connections needs an
invariant form on the Lie algebra, which is unique up to a factor.  For one such factor it gives the
curvature of the prequantum line bundle.

## Main definition

* `StatementNotions.HasAtiyahBottCurvature`
-/

open QuantumRep.SUn
open scoped Manifold

namespace StatementNotions

/-- The connection of the prequantum line bundle `L` on the moduli space of flat
`SU(n)`-connections has the **curvature** `-√-1 c ω` for the symplectic form
`ω(φ₁, φ₂) = ∫ {φ₁ ∧ φ₂}` of Atiyah and Bott.  The tangent vectors are the velocities of curves of
representations, and `φ₁`, `φ₂` are the cocycles of these velocities.

See more: andersen-asymptotic-faithfulness p.5
Convention: `{X, Y} = tr(XY)/8π²`; p.5 prints the factor `c = -1/2π`, and the true one is `4πn / gcd(n, d)` (proved); on a singular moduli space this is the curvature over its smooth locus. -/
def HasAtiyahBottCurvature {g n : ℕ} {d : ZMod n} (Q : QuantumModuli g n d) (c : ℝ) : Prop :=
  letI := Q.charted
  ∀ (γ γ' : ℝ → IrreducibleRep g n d) (hγ : IsSmoothRepCurve γ) (hγ' : IsSmoothRepCurve γ')
    (h : γ 0 = γ' 0),
    (prequantumCircleBundle Q).form (γ 0).toModuli
        (mfderiv 𝓘(ℝ) (𝓡 (moduliDim g n)) (fun t => (γ t).toModuli) 0 (1 : ℝ))
        (mfderiv 𝓘(ℝ) (𝓡 (moduliDim g n)) (fun t => (γ' t).toModuli) 0 (1 : ℝ) :
          EuclideanSpace ℝ (Fin (moduliDim g n))) =
      c * atiyahBottPairing (hγ.velocityCocycle rfl) (hγ'.velocityCocycle h.symm)

end StatementNotions
