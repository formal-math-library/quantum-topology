import Canon.Bridge.Proofs.Manifold.HomologySphereModel
import Canon.Bridge.Proofs.WRT.Manifold
import Canon.Lemmas.Manifold.Orientation.Diffeomorph
import Canon.Other.Proofs.QuantumInvariant.KirbyMelvin.Proofs.TauSix
import Canon.WRT.HomologySphere.Statements

/-!
# The invariant of an integral homology sphere at a sixth root of unity: proof
-/

open scoped Manifold ContDiff

noncomputable section

namespace WRT

/-- The theorem of Kirby, Melvin and Zhang at a primitive sixth root of unity.

Route: a fourth root of a primitive sixth root of unity has order `24`. A homology sphere over
any model and in any universe has a diffeomorphic copy in the other part of the library
(`Manifold.Orientation.exists_orientedHomologySphere_other`), which has exactly one value
(`WRT.existsUnique_isValue`), the invariant `τ_ζ` there (`WRT.IsValue.isWRTInvariant`), equal to
`1` by `Canon.wrt_six_eq_one_proved`. As in the proof of Kirby, Melvin and Zhang the Kirby colour is
a combination of cables (`Canon.LinkDiagram.bracketEval_kirbyJones_six_eq_sum`). Departure: Gauss
sums modulo three (`Canon.UnorientedDiagram.Shading.bracketEval_kauffmanBracket_eq_sum_markedState`)
stand in for the value of the Jones polynomial at a sixth root of unity by the double branched
cover. -/
theorem isValue_six_iff_of_isIntegralHomologySphere_proved (M : Type*) [TopologicalSpace M]
    [T2Space M] [SecondCountableTopology M] [ChartedSpace (EuclideanHalfSpace 3) M]
    [IsManifold (𝓡∂ 3) ∞ M] (hM : Manifold3.IsIntegralHomologySphere (𝓡∂ 3) M)
    (o : Manifold.Orientation (𝓡∂ 3) M) (ζ : ℂ) (hζ : IsPrimitiveRoot ζ 6) (A : ℂˣ)
    (hA : (A : ℂ) ^ 4 = ζ) (t : ℂ) :
    IsValue 6 A M o t ↔ t = 1 := by
  have h24 : IsPrimitiveRoot ((-A : ℂˣ) : ℂ) (4 * 6) := by
    have h4 : ((-A : ℂˣ) : ℂ) ^ 4 = ζ := by
      rw [Units.val_neg, neg_pow, hA]
      norm_num
    refine IsPrimitiveRoot.iff_orderOf.2 ?_
    have hdvd : orderOf ((-A : ℂˣ) : ℂ) ∣ 24 := orderOf_dvd_of_pow_eq_one <| by
      rw [show 24 = 4 * 6 from rfl, pow_mul, h4, hζ.pow_eq_one]
    have h6 := hζ.eq_orderOf
    rw [← h4, orderOf_pow' _ (by norm_num : (4 : ℕ) ≠ 0)] at h6
    generalize orderOf ((-A : ℂˣ) : ℂ) = d at hdvd h6
    have := Nat.le_of_dvd (by norm_num) hdvd
    interval_cases d <;> first | rfl | (norm_num at hdvd; done) | norm_num at h6
  obtain ⟨T, Φ, hΦ⟩ := o.exists_orientedHomologySphere_other hM
  let B := BordismB.ClosedOrientedManifold.ofOther T.toClosedOrientedManifold
  have hd : o.Diffeomorphic B.orientation := ⟨Φ, hΦ⟩
  have := T.isIntegralHomologySphere.connectedSpace
  have key : ∀ s, IsValue 6 A B.carrier B.orientation s → s = 1 := fun s hs => by
    have hs' : IsValue 6 (-(-A)) B.carrier B.orientation s := by rwa [neg_neg]
    exact (Canon.wrt_six_eq_one_proved _ T.isIntegralHomologySphere _ h24 s).1
      (hs'.isWRTInvariant (by norm_num) h24)
  refine ⟨fun h => key t (h.of_diffeomorphic hd), ?_⟩
  rintro rfl
  obtain ⟨s, hs, -⟩ := existsUnique_isValue (a := -A) (Or.inr ⟨by norm_num, h24⟩) B
  rw [neg_neg] at hs
  exact key s hs ▸ hs.of_diffeomorphic ⟨Φ.symm, hΦ.diffeomorph_symm⟩

end WRT

end
