import Canon.VolumeConjecture.TorusKnot.Statements
import Canon.Knot.Torus.Witnesses.Isotopies
import Canon.Knot.Torus.Witnesses.Mirror
import Canon.Manifold3.GeometricVolume.Witnesses.TorusKnot
import Canon.Lemmas.ColoredJones.OfLink
import Canon.Lemmas.ColoredJones.TorusKnotLimit

/-!
# The volume conjecture for torus knots: proof

For a torus knot the coloured Jones polynomials at the roots of unity `exp (2πi/N)` grow
subexponentially, and the complement, which is Seifert fibred and has no hyperbolic piece, has
volume `0`.
-/

open scoped Manifold

namespace VolumeConjecture

open Braid ColoredJones

attribute [local instance 2000] chartedSpaceSelf

/-- The volume conjecture for torus knots: for a knot `K` of the 3-sphere that is isotopic to a
torus knot `T(p, q)`, the values of the coloured Jones polynomials of `K` at `exp (2πi/N)` are
not zero for large `N` and `log |J_N| / N` tends to `0`; and the volume of the complement is `0`.

Route: the argument of Kashaev and Tirkkonen, from the formula of Rosso–Jones and Morton for the
coloured Jones polynomials of a torus knot.
The knot is isotopic to the image in the 3-sphere of a knot of `ℝ³`
(`Knot.Link.exists_isotopic_toSphere`), which is a closure of the braid of a word by Alexander's
theorem (`ColoredJones.exists_isClosure_mk`); the values of the coloured Jones polynomials of the
knot at `exp (2πi/(4N))` are the complex conjugates of those of the polynomials of the word
(`ColoredJones.eval₂_exp_ofLink`), which have the same moduli. By Markov's theorem two words with
isotopic closures have the same polynomials
(`ColoredJones.normalized_eq_of_isClosure_of_isotopic`), so one word for each knot is enough.
When `p ∣ q` or `q ∣ p` the knot is an unknot (`Knot.torusKnot_isotopic_unknot_of_dvd`) and its
polynomials are `1` (`ColoredJones.eventually_ne_zero_and_tendsto_of_isotopic_unknot`).
Otherwise `|p|, |q| ≥ 2`; the signs are removed by reversing the orientation
(`Knot.torusKnot_neg_neg`, `Knot.torusKnot_isotopic_reverse`) and by passing to the mirror image
(`Knot.mirror_toSphere_isotopic_torusKnot_neg`), which conjugates the values
(`ColoredJones.eventually_ne_zero_and_tendsto_of_mirror`). For `p, q ≥ 2` the knot is the closure
of the torus braid on `q` strands with `p` twists (`Braid.exists_isClosure_torusBraid`), and
`ColoredJones.eventually_ne_zero_and_tendsto_of_isotopic_torusKnot` concludes in two steps.
The polynomials of this braid are given by the formula of Rosso–Jones and Morton
(`ColoredJones.unnormalized_torusBraid`): the full twist is a scalar on the highest weight
vectors of each weight (`ColoredJones.mulVec_braidRep_torusBraid_self`), which determines the
traces of the torus braid on these vectors up to their values at `T = 1`, where the braid
permutes the tensor factors (`ColoredJones.eval₂_one_weightTrace_torusBraid`). At the root of
unity the quantum integer `[N]` of the formula vanishes, and the value of the polynomial is found
by differentiating (`ColoredJones.norm_eval₂_eq_of_torus_formula`): its modulus is
`1 / (4 p q N)` times that of a sum of Gaussian phases weighted by squares, and lies between
`1 / (4 p q)` and `p q (N + 1)²` for large `N` (`GaussSum.eventually_le_norm_torusSum`,
`GaussSum.norm_torusSum_le`), whence the limit
(`ColoredJones.eventually_ne_zero_and_tendsto_of_torus_formula`).
The complement of the knot is Seifert fibred (`Knot.nonempty_seifertFibration_complement_torusKnot`)
and carries no complete hyperbolic structure of finite volume, the centre of the knot group being
not trivial (`Knot.volume_eq_top_of_completeStructure_complement_torusKnot`); so the empty family
is its torus decomposition, no piece is hyperbolic and the volume is `0`
(`Manifold3.jsjVolume_complement_of_isotopic_torusKnot`).
Departures: Kashaev and Tirkkonen write the polynomial as an integral and read the limit off its
asymptotic expansion; here the finite sum of Gaussian phases is treated by a finite Fourier
transform and summation by parts, which gives the two bounds that the limit needs and no
expansion. The formula of Rosso–Jones is proved with the matrices of the tensor power (the
Casimir operator and an induction on the strands for the full twist, the value `T = 1` for the
traces) and not with the ribbon category. The statement also covers the unknots among the torus
knots and all signs of `p` and `q`. -/
theorem volumeConjecture_torusKnot_proved (p q : ℤ) (h : Int.gcd p q = 1)
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (hK : K.IsotopicB (Knot.torusKnot p q h)) :
    (∀ᶠ N : ℕ in Filter.atTop,
        LaurentPolynomial.eval₂ (Int.castRingHom ℂ)
          (Units.mk0 (Complex.exp (2 * Real.pi * Complex.I / N / 4)) (Complex.exp_ne_zero _))
          (ColoredJones.ofLink K N) ≠ 0) ∧
      Filter.Tendsto
        (fun N : ℕ =>
          Real.log ‖LaurentPolynomial.eval₂ (Int.castRingHom ℂ)
            (Units.mk0 (Complex.exp (2 * Real.pi * Complex.I / N / 4))
              (Complex.exp_ne_zero _))
            (ColoredJones.ofLink K N)‖ / N)
        Filter.atTop (nhds 0) ∧
      Manifold3.jsjVolume ↥K.complement = 0 := by
  -- the knot comes from a knot of `ℝ³`, which is a closure of the braid of a word
  obtain ⟨K₀, hK₀⟩ := Knot.Link.exists_isotopic_toSphere K
  have hK' : K₀.toSphere.IsotopicB (Knot.torusKnot p q h) := hK₀.symm.trans hK
  obtain ⟨m, w, hw⟩ := exists_isClosure_mk K₀
  have e : ∀ N : ℕ,
      LaurentPolynomial.eval₂ (Int.castRingHom ℂ)
          (Units.mk0 (Complex.exp (2 * Real.pi * Complex.I / N / 4)) (Complex.exp_ne_zero _))
          (ofLink K N) =
        starRingEnd ℂ (LaurentPolynomial.eval₂ (Int.castRingHom ℂ)
          (Units.mk0 (Complex.exp (2 * Real.pi * Complex.I / N / 4)) (Complex.exp_ne_zero _))
          (normalized N m w)) :=
    fun N => eval₂_exp_ofLink hw hK₀.symm N N
  simp only [e, map_ne_zero, RCLike.norm_conj]
  rw [← and_assoc]
  refine ⟨?_, ?_⟩
  · -- the limit
    by_cases hd : p ∣ q ∨ q ∣ p
    · exact eventually_ne_zero_and_tendsto_of_isotopic_unknot
        (Knot.Link.isotopic_toSphere_iff.1
          (hK'.trans (Knot.torusKnot_isotopic_unknot_of_dvd p q h hd))) w hw
    · obtain ⟨a, rfl | rfl⟩ := Int.eq_nat_or_neg p <;>
        obtain ⟨b, rfl | rfl⟩ := Int.eq_nat_or_neg q
      all_goals
        have ha : 2 ≤ a := by
          by_contra hlt
          obtain rfl | rfl : a = 0 ∨ a = 1 := by omega
          · exact hd (Or.inr (by simp))
          · exact hd (Or.inl (by simp))
        have hb : 2 ≤ b := by
          by_contra hlt
          obtain rfl | rfl : b = 0 ∨ b = 1 := by omega
          · exact hd (Or.inl (by simp))
          · exact hd (Or.inr (by simp))
        have h0 : Int.gcd (a : ℤ) (b : ℤ) = 1 := by simpa using h
      · exact eventually_ne_zero_and_tendsto_of_isotopic_torusKnot a b ha hb h0 hK' w hw
      · refine eventually_ne_zero_and_tendsto_of_mirror (fun m' w' hw' => ?_) w hw
        have hm := Knot.mirror_toSphere_isotopic_torusKnot_neg a (-b) h
          (by simpa using h0) K₀ hK'
        have e : Knot.torusKnot (a : ℤ) (- -(b : ℤ)) (by simpa using h0) =
            Knot.torusKnot a b h0 := by
          congr 1
          exact neg_neg _
        rw [e] at hm
        exact eventually_ne_zero_and_tendsto_of_isotopic_torusKnot a b ha hb h0 hm w' hw'
      · refine eventually_ne_zero_and_tendsto_of_mirror (fun m' w' hw' => ?_) w hw
        have hm := Knot.mirror_toSphere_isotopic_torusKnot_neg (-a) b h
          (by simpa using h0) K₀ hK'
        rw [Knot.torusKnot_neg_neg a b h0] at hm
        exact eventually_ne_zero_and_tendsto_of_isotopic_torusKnot a b ha hb h0
          (hm.trans (Knot.torusKnot_isotopic_reverse a b h0).symm) w' hw'
      · rw [Knot.torusKnot_neg_neg a b h0] at hK'
        exact eventually_ne_zero_and_tendsto_of_isotopic_torusKnot a b ha hb h0
          (hK'.trans (Knot.torusKnot_isotopic_reverse a b h0).symm) w hw
  · -- the volume
    exact Manifold3.jsjVolume_complement_of_isotopic_torusKnot p q h K hK

end VolumeConjecture
