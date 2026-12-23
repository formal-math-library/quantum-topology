import Canon.Bridge.Proofs.JSJ.Complement
import Canon.Bridge.Proofs.JSJ.Decompositions
import Canon.Bridge.Proofs.Knot.Families.TorusKnot
import Canon.Bridge.Proofs.Knot.WhiteheadDouble
import Canon.Lemmas.Knot.ExteriorRetraction
import Canon.Lemmas.Knot.TorusKnotSwap
import Canon.Manifold3.GeometricVolume
import Canon.VolumeConjecture.WhiteheadDouble.Proofs.Growth

/-!
# The volume conjecture for Whitehead doubles of torus knots with every number of twists

The growth rate of the coloured Jones polynomials of a double and the volume along a torus
decomposition of its complement are both `8 Λ(π/4)`, however often the double is twisted; all
geometric decompositions of the complement have one volume.

## Main results

* `VolumeConjecture.TwistedDouble.eventually_ne_zero_and_tendsto_jsjVolume`: the growth rate of the
  coloured Jones polynomials of a Whitehead double of `T(2, b)`, with any number of full twists and
  either clasp, is the volume of the hyperbolic pieces of its complement.
-/

open scoped Manifold
open Filter

namespace VolumeConjecture.TwistedDouble

/-- **The volume conjecture for the Whitehead doubles of the torus knots `T(2, b)`, with every
number `t` of full twists and either clasp.** -/
theorem eventually_ne_zero_and_tendsto_jsjVolume {b : ℤ} (h : Int.gcd 2 b = 1) (hb : 3 ≤ |b|)
    {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {t : ℤ} {ε : Bool}
    (hK : Knot.IsWhiteheadDouble (Manifold.sphereOrientation 3) (Knot.torusKnot 2 b h) t ε K) :
    (∀ᶠ N : ℕ in atTop,
        LaurentPolynomial.eval₂ (Int.castRingHom ℂ)
          (Units.mk0 (Complex.exp (2 * Real.pi * Complex.I / N / 4)) (Complex.exp_ne_zero _))
          (ColoredJones.ofLink K N) ≠ 0) ∧
      Tendsto
        (fun N : ℕ =>
          ((2 * Real.pi / N *
            Real.log ‖LaurentPolynomial.eval₂ (Int.castRingHom ℂ)
              (Units.mk0 (Complex.exp (2 * Real.pi * Complex.I / N / 4))
                (Complex.exp_ne_zero _))
              (ColoredJones.ofLink K N)‖ : ℝ) : EReal))
        atTop
        (nhds ((Manifold3.jsjVolume ↥K.complement : ENNReal) : EReal)) := by
  have hodd : Odd b := Int.isCoprime_two_left.1 (Int.isCoprime_iff_gcd_eq_one.2 h)
  have h' : Int.gcd b 2 = 1 := by rwa [Int.gcd_comm]
  obtain ⟨c, hc, hcT⟩ := Knot.exists_torusKnot_eq_toSphere h'
  have hC : (Knot.torusKnot 2 b h).IsotopicB c.toSphere :=
    hc ▸ Knot.torusKnot_isotopic_swap 2 b h h'
  have hval : ∀ N : ℕ, Canon.MelvinMorton.expC (Canon.TorusKnotAsymptotics.rootArg N) =
      Units.mk0 (Complex.exp (2 * Real.pi * Complex.I / N / 4)) (Complex.exp_ne_zero _) :=
    fun N => Units.ext (by rw [Canon.TorusKnotAsymptotics.rootArg_eq]; simp)
  obtain ⟨h₀, hlim⟩ := eventually_ne_zero_and_tendsto_log_ofLink hodd hb hK hC hcT
  simp only [Canon.TorusKnotAsymptotics.valueAt, hval] at h₀ hlim
  refine ⟨h₀, ?_⟩
  have hv := hasJSJVolume_complement hodd hb hK hC hcT
  have := K.pathConnectedSpace_complement_knot
  rw [Manifold3.jsjVolume_eq_of_hasJSJVolume hv K.isTopologicalManifold_complement
      K.boundary_complement_eq_empty Knot.Link.isOrientableManifold_complement
      K.isOrientableManifold3_complement, EReal.coe_ennreal_ofReal, max_eq_left hv.nonneg]
  exact EReal.tendsto_coe.2 hlim

end VolumeConjecture.TwistedDouble
