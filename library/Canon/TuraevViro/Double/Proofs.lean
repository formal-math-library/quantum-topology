import Canon.Bridge.Proofs.TuraevViro.Double
import Canon.Bridge.Proofs.TuraevViro.Transport
import Canon.Bridge.Proofs.TuraevViro.Values
import Canon.TuraevViro.Double.Statements
import Canon.Other.Proofs.QuantumInvariant.TuraevViro.Double.Proofs

/-!
# Proof that the Turaev–Viro invariant is the Reshetikhin–Turaev invariant of the double

The theorem of the other part of the library on triangulated manifolds of the lowest universe
(`Canon.so3TuraevViroSum_eq_rtInvariant_double_proved`) is read on a small model of the manifold
and of its double.

## Main results

* `TuraevViro.turaevViroSO3_eq_zpow_mul_isSO3Value_double_proved`
-/

open scoped Manifold ContDiff

namespace TuraevViro

/-- **The Turaev–Viro invariant as the Reshetikhin–Turaev invariant of the double.**  The root of
unity may be taken to be `1`.

Proves: `TuraevViro.turaevViroSO3_eq_zpow_mul_isSO3Value_double`.
Route: the source gives no proof. It refers to Roberts and to Walker and Turaev for closed
manifolds, here `Canon.RobertsDouble.so3TuraevViroSum_eq_of_boundary_empty`, and for manifolds with
boundary to Benedetti and Petronio, whose proof Detcherry, Kalfagianni and Yang carry over to
`SO(3)`, here `Canon.RobertsDouble.so3TuraevViroSum_eq_mul_of_presentation`. Both cases are proved
by Roberts' chain mail at odd level: for an ordered complex with ideal vertices its even Kirby
bracket is the state sum (`Canon.RobertsDouble.bracketEval_word_eq_sum`,
`Canon.Sl2Level.colouringSum_integer_eq_bracketEval`), by Lickorish's lemma on circles in the Kirby
colour (`Canon.kirbyLoop_eq`) and the fusion rule (`Canon.kirbyLoop_tensor`), and it presents the
double beside split unknots framed zero (`Canon.TruncatedGluing.exists_presentation`), so Kirby's
theorem compares the two. Two barycentric subdivisions of a given triangulation lead to such a
complex (`Canon.GluedTriangulation.exists_orderedComplex`) and keep the sum, by the identities of
the elementary moves (`Canon.RobertsDouble.hasMoveIdentities_of_odd`). Departures: the chain mail is
drawn on that complex, not on the given triangulation; several components are allowed
(`Canon.so3TuraevViroSum_eq_of_connected`); and the theorem is proved first in the lowest universe
(`Canon.so3TuraevViroSum_eq_rtInvariant_double_proved`) and then read on small models of the
manifold and of its double (`Manifold.IsDouble.exists_smallModel`), to which
`TuraevViro.GluedTetrahedra.turaevViroSO3_eq_other_of_homeomorph`,
`AlgebraicTopology.eulerCharacteristic_eq_other_of_homeomorph` and
`WRT.IsSO3ValueOfComponents.isMultiplicativeSO3RTInvariant` carry the state sum, the Euler
characteristic and the value. -/
theorem turaevViroSO3_eq_zpow_mul_isSO3Value_double_proved
    {M : Type*} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M] [CompactSpace M]
    [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
    (oM : Manifold.Orientation (𝓡∂ 3) M)
    {N : Type*} [TopologicalSpace N] [T2Space N] [SecondCountableTopology N] [CompactSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]
    (oN : Manifold.Orientation (𝓡 3) N)
    (j₀ j₁ : M → N) (hj : Manifold.IsDouble oM oN j₀ j₁)
    (T : GluedTetrahedra M)
    (r : ℕ) (hr : Odd r) (h3 : 3 ≤ r)
    (z : ℂ) (hz : WRT.IsSO3ValueOfComponents r N oN z) :
    ∃ ζ : ℂ, ζ ^ (2 * r) = 1 ∧
      T.turaevViroSO3 r
          (Units.mk0 (Complex.exp (Real.pi * Complex.I / r)) (Complex.exp_ne_zero _)) =
        ζ * ((2 * Real.sin (2 * Real.pi / r) / Real.sqrt r : ℝ) : ℂ) ^
          (-AlgebraicTopology.eulerCharacteristic M) * z := by
  obtain ⟨M₀, _, _, _, _, _, o₀, D, ⟨e⟩, hD, hN⟩ := hj.exists_smallModel
  have hM₀ : Canon.IsTopologicalManifoldWithBoundary 3 M₀ :=
    ⟨inferInstance, e.symm.secondCountableTopology, fun x => ⟨chartAt _ x, mem_chart_source _ x⟩⟩
  obtain ⟨-, -, -, h⟩ := Canon.so3TuraevViroSum_eq_rtInvariant_double_proved M₀ o₀ r h3 hr
    (WRT.IsSO3Value.root r ^ 2) (by
      rw [Units.val_pow_eq_pow_val, WRT.IsSO3Value.root, Units.val_mk0, ← Complex.exp_nat_mul]
      congr 1
      push_cast
      ring)
    (WRT.IsSO3Value.root r) (Units.val_mk0 _)
  obtain ⟨x, -, hx⟩ := h D hD
  refine ⟨1, one_pow _, ?_⟩
  rw [one_mul, AlgebraicTopology.eulerCharacteristic_eq_other_of_homeomorph e,
    ← hx z (hz.isMultiplicativeSO3RTInvariant hN) ((T.mapHomeo e).toOtherTriangulation hM₀)]
  exact T.turaevViroSO3_eq_other_of_homeomorph e hM₀ (by omega) (WRT.IsSO3Value.root r)

end TuraevViro
