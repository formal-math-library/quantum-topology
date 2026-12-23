import Canon.Bridge.Proofs.KnotPolynomial.KnotJones
import Canon.VolumeConjecture.WhiteheadDouble.Proofs.Diagram
import Canon.VolumeConjecture.WhiteheadDouble.Proofs.Jones

/-!
# Growth of the coloured Jones polynomials of twisted Whitehead doubles of `T(2, b)`

The coloured Jones polynomials of a double with any number of full twists are read off a doubled
diagram, and those of the companion are given by Morton's formula.

## Main result

* `VolumeConjecture.TwistedDouble.eventually_ne_zero_and_tendsto_log_ofLink`
-/

noncomputable section

open Finset Filter Topology Real LaurentPolynomial
open scoped Manifold
open Canon.TorusKnotAsymptotics (valueAt rootArg valueAt_invert)
open Canon.TorusKnotJones (mortonSum mortonSum_neg_right sub_mul_bracketQInt
  coloredJones_eq_mortonSum)

namespace VolumeConjecture.TwistedDouble

/-- The coloured Jones polynomials of a double of `T(2, b)` with any number of full twists have, at
the roots of unity, values that grow at the rate `8 Λ(π/4)`. -/
theorem eventually_ne_zero_and_tendsto_log_ofLink {b : ℤ} (hb : Odd b) (hb' : 3 ≤ |b|)
    {C K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {t : ℤ} {ε : Bool}
    (hK : Knot.IsWhiteheadDouble (Manifold.sphereOrientation 3) C t ε K)
    {c : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1} (hc : C.IsotopicB c.toSphere)
    (hcT : c.toPeriodOne.IsIsotopic (Canon.Link.torusLink 2 b)) :
    (∀ᶠ N : ℕ in atTop, valueAt (rootArg N) (ColoredJones.ofLink K N) ≠ 0) ∧
      Tendsto (fun N : ℕ => 2 * π / N * log ‖valueAt (rootArg N) (ColoredJones.ofLink K N)‖) atTop
        (𝓝 (8 * Canon.lobachevsky (π / 4))) := by
  obtain ⟨k, hk⟩ := K.exists_isotopic_toSphere
  obtain ⟨D, D', X, ψ, σ, hD, hD', hψ, hiso, hw⟩ := exists_doubled_diagram hK hc hk
  have hT := coloredJones_eq_mortonSum two_ne_zero (Int.isCoprime_two_left.2 hb)
    (hD.of_isIsotopic hcT)
  have hR : ∀ N : ℕ, (T (2 * (N : ℤ)) - T (-(2 * (N : ℤ)))) * ColoredJones.ofLink C N =
      mortonSum 2 b N := fun N => by
    rw [← sub_mul_bracketQInt, mul_assoc,
      ← ColoredJones.coloredJones_eq_bracketQInt_mul_ofLink hc.symm hD, hT]
  have hP : ∀ N : ℕ, 0 < N → (T (2 * (N : ℤ)) - T (-(2 * (N : ℤ)))) * ColoredJones.ofLink K N =
      ∑ c ∈ range N, (if σ then invert (twistedCoeff (-D.writhe) N c) else
        twistedCoeff D.writhe N c) * mortonSum 2 b (2 * c + 1) := fun N hN => by
    rw [← sub_mul_bracketQInt, mul_assoc,
      ← ColoredJones.coloredJones_eq_bracketQInt_mul_ofLink hk.symm hD',
      coloredJones_eq_sum_twistedCoeff (hD.isKnotDiagram_iff.2 rfl) (hD'.isKnotDiagram_iff.2 rfl) X
        ψ hψ σ hiso hw hN.ne', mul_sum]
    exact sum_congr rfl fun c _ => by rw [mul_left_comm, hT]
  cases σ
  · exact eventually_ne_zero_and_tendsto_log D.writhe hb hb' (by simpa using hP) fun N _ => hR N
  · -- the other clasp is the mirror image, a double of `T(2, -b)`
    have hinv : ∀ {N : ℕ} {P Q : ℤ[T;T⁻¹]}, (T (2 * (N : ℤ)) - T (-(2 * (N : ℤ)))) * P = Q →
        (T (2 * (N : ℤ)) - T (-(2 * (N : ℤ)))) * invert P = -invert Q := by
      rintro N P _ rfl
      rw [map_mul, map_sub, invert_T, invert_T, neg_neg]
      ring
    refine (eventually_ne_zero_and_tendsto_log (-D.writhe) hb.neg (by rwa [abs_neg])
      (fun N hN => (hinv (hP N hN)).trans ?_)
      fun N _ => (hinv (hR N)).trans (mortonSum_neg_right 2 b N).symm).imp (fun h => ?_) fun h => ?_
    · simp [mortonSum_neg_right, involutive_invert _]
    · simpa only [rootArg, valueAt_invert, ne_eq, map_eq_zero] using h
    · simpa only [rootArg, valueAt_invert, RCLike.norm_conj] using h

end VolumeConjecture.TwistedDouble
