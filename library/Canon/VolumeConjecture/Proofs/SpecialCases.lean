import Canon.VolumeConjecture.Statements
import Canon.VolumeConjecture.Generalized.Statements
import Canon.VolumeConjecture.TorusKnot.Proofs
import Canon.VolumeConjecture.FigureEight.Proofs
import Canon.VolumeConjecture.FiveTwo.Proofs
import Canon.VolumeConjecture.SixOne.Proofs
import Canon.VolumeConjecture.Kashaev.Proofs
import Canon.Bridge.Proofs.TuraevViro.FigureEightExterior
import Canon.Lemmas.StateIntegral.Volume
import Canon.Manifold3.GeometricVolume
import Canon.Lemmas.Manifold3.HyperbolicPieces

/-!
# Special cases of the general volume conjecture

In print the general volume conjecture asserts, for every knot, that the sequence of logarithms has
a limit; the assertion for one knot is `HoldsFor`.  It gives the statement
`VolumeConjecture.generalVolumeConjecture`, with an upper limit, for that knot, and as we read it, it fails for
some cable knots (`Canon.VolumeConjecture.Proofs.Counterexample`).  This file proves it for the
torus knots and for the knots `4₁`, `5₂` and `6₁`, and shows that Kashaev's conjecture gives it for
hyperbolic knots and their sums.  For a hyperbolic knot the case `a = 0` of the generalized
conjecture is the volume conjecture, so the same knots satisfy that case.

## Main results

* `ConjectureProofs.VolumeConjecture.HoldsFor.exists_limsup_eq`: the printed assertion gives the
  one with an upper limit.
* `ConjectureProofs.VolumeConjecture.holdsFor_torusKnot`, `holdsFor_figureEight`,
  `holdsFor_fiveTwo`, `holdsFor_sixOne`, `holdsFor_of_kashaev`.
* `ConjectureProofs.VolumeConjecture.generalized_at_zero`.
-/

open scoped Manifold
open Filter Topology

namespace ConjectureProofs.VolumeConjecture

open _root_.VolumeConjecture

/-- A knot of the 3-sphere. -/
abbrev SphereKnot := Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1

/-- The coloured Jones polynomial of colour `N` at `exp (2πi r / N)`. -/
noncomputable def value (K : SphereKnot) (r : ℂ) (N : ℕ) : ℂ :=
  LaurentPolynomial.eval₂ (Int.castRingHom ℂ)
    (Units.mk0 (Complex.exp (2 * Real.pi * Complex.I * r / N / 4)) (Complex.exp_ne_zero _))
    (ColoredJones.ofLink K N)

/-- The assertion of the volume conjecture for one knot in its printed form, with a limit. -/
def HoldsFor (K : SphereKnot) : Prop :=
  (∀ᶠ N : ℕ in atTop,
      LaurentPolynomial.eval₂ (Int.castRingHom ℂ)
        (Units.mk0 (Complex.exp (2 * Real.pi * Complex.I / N / 4)) (Complex.exp_ne_zero _))
        (ColoredJones.ofLink K N) ≠ 0) ∧
    ∃ L : ℝ,
      Tendsto
        (fun N : ℕ =>
          Real.log ‖LaurentPolynomial.eval₂ (Int.castRingHom ℂ)
            (Units.mk0 (Complex.exp (2 * Real.pi * Complex.I / N / 4)) (Complex.exp_ne_zero _))
            (ColoredJones.ofLink K N)‖ / N)
        atTop (𝓝 L) ∧
      ((2 * Real.pi * L : ℝ) : EReal) =
        ((Manifold3.jsjVolume ↥K.complement : ENNReal) : EReal) ∧
      (K.IsHyperbolic →
        Manifold3.jsjVolume ↥K.complement = Hyperbolic.volume ↥K.complement)

/-- If the printed form of the general volume conjecture holds for a knot, so does
`VolumeConjecture.generalVolumeConjecture`, its form with an upper limit.  For a hyperbolic knot the
sequence then converges to the same number. -/
theorem HoldsFor.exists_limsup_eq {K : SphereKnot} (h : HoldsFor K) :
    ∃ L : ℝ,
      limsup
          (fun N : ℕ =>
            ENNReal.log ‖LaurentPolynomial.eval₂ (Int.castRingHom ℂ)
              (Units.mk0 (Complex.exp (2 * Real.pi * Complex.I / N / 4)) (Complex.exp_ne_zero _))
              (ColoredJones.ofLink K N)‖ₑ / N)
          atTop = L ∧
        ((2 * Real.pi * L : ℝ) : EReal) =
          ((Manifold3.jsjVolume ↥K.complement : ENNReal) : EReal) ∧
        (K.IsHyperbolic →
          Tendsto
              (fun N : ℕ =>
                ENNReal.log ‖LaurentPolynomial.eval₂ (Int.castRingHom ℂ)
                  (Units.mk0 (Complex.exp (2 * Real.pi * Complex.I / N / 4))
                    (Complex.exp_ne_zero _))
                  (ColoredJones.ofLink K N)‖ₑ / N)
              atTop (𝓝 (L : EReal)) ∧
            Manifold3.jsjVolume ↥K.complement = Hyperbolic.volume ↥K.complement) := by
  obtain ⟨h0, L, hL, hvol, hhyp⟩ := h
  have hlim := (continuous_coe_real_ereal.tendsto L).comp hL
  refine ⟨L, Tendsto.limsup_eq (hlim.congr' ?_), hvol, fun hK => ⟨hlim.congr' ?_, hhyp hK⟩⟩
  all_goals
    filter_upwards [h0] with N hN
    rw [Function.comp_apply, ← ofReal_norm, ENNReal.log_ofReal_of_pos (norm_pos_iff.2 hN),
      EReal.coe_div, EReal.coe_natCast]

private theorem jsjVolume_complement_eq_volume {K : SphereKnot} (h : K.IsHyperbolic) :
    Manifold3.jsjVolume ↥K.complement = Hyperbolic.volume ↥K.complement := by
  obtain ⟨S, -, hS⟩ := h
  unfold Manifold3.jsjVolume
  rw [Manifold3.iInf_minimal_tsum_eq_of_completeStructure S hS _
      (fun P => Hyperbolic.volume
        ↥(P \ TopManifold.boundary 3 ↥K.complement))
      (Manifold3.exists_completeStructure_univ_diff_boundary S hS),
    Manifold3.volume_univ_diff_boundary S]

theorem value_one (K : SphereKnot) (N : ℕ) :
    value K 1 N =
      LaurentPolynomial.eval₂ (Int.castRingHom ℂ)
        (Units.mk0 (Complex.exp (2 * Real.pi * Complex.I / N / 4)) (Complex.exp_ne_zero _))
        (ColoredJones.ofLink K N) := by
  rw [value]; simp only [mul_one]

/-- A growth rate equal to the hyperbolic volume gives the conjecture for a hyperbolic knot. -/
theorem holdsFor_of_isHyperbolic {K : SphereKnot} {v : ℝ} (hK : K.IsHyperbolic)
    (h0 : ∀ᶠ N : ℕ in atTop, value K 1 N ≠ 0)
    (hlim : Tendsto (fun N : ℕ => 2 * Real.pi / N * Real.log ‖value K 1 N‖) atTop (𝓝 v))
    (hv : v = (Hyperbolic.volume ↥K.complement).toReal) : HoldsFor K := by
  have hfin : Hyperbolic.volume ↥K.complement ≠ ⊤ := by
    obtain ⟨S, -, hS⟩ := hK
    exact ne_top_of_le_ne_top hS.ne (iInf_le _ S)
  simp only [value_one] at h0 hlim
  refine ⟨h0, v / (2 * Real.pi), ?_, ?_, fun h =>
    jsjVolume_complement_eq_volume h⟩
  · refine (hlim.div_const (2 * Real.pi)).congr fun N => ?_
    field_simp
  · rw [mul_div_cancel₀ v (by positivity), hv,
      jsjVolume_complement_eq_volume hK,
      EReal.coe_ennreal_toReal hfin]

/-- The volume conjecture holds for every torus knot, the unknot included. -/
theorem holdsFor_torusKnot (p q : ℤ) (h : Int.gcd p q = 1) (K : SphereKnot)
    (hK : K.IsotopicB (Knot.torusKnot p q h)) : HoldsFor K := by
  obtain ⟨h0, hlim, hvol⟩ := volumeConjecture_torusKnot_proved p q h K hK
  exact ⟨h0, 0, hlim, by simp [hvol], fun hh =>
    jsjVolume_complement_eq_volume hh⟩

/-- The volume conjecture holds for the figure-eight knot. -/
theorem holdsFor_figureEight (K : SphereKnot) (hK : K.IsotopicB Knot.figureEight.toSphere) :
    HoldsFor K := by
  obtain ⟨-, U, hU, hconj⟩ := generalizedVolumeConjecture_figureEight_proved K hK
  obtain ⟨h0, hlim⟩ := hconj 1 (mem_of_mem_nhds hU) (Or.inl rfl)
  obtain ⟨hhyp, hvol⟩ := Knot.isHyperbolic_and_volume_figureEight hK
  simp only [sub_self, abs_zero, mul_zero, div_one, Complex.ofReal_natCast] at h0 hlim
  refine holdsFor_of_isHyperbolic hhyp (v := Hyperbolic.figureEightVolume 0) ?_ ?_ ?_
  · simpa only [value_one] using h0
  · simpa only [value_one] using hlim
  · rw [Hyperbolic.figureEightVolume_zero, hvol, Hyperbolic.v3]
    have hb := Hyperbolic.three_mul_lobachevsky_pi_div_three_bounds.1
    rw [show Hyperbolic.UpperHalfSpace.hyperbolicVolume
          Hyperbolic.v3.regularIdealTetrahedron =
        ENNReal.ofReal (3 * Hyperbolic.lobachevsky (Real.pi / 3)) from
        Hyperbolic.TetrahedronAux.volume_tetrahedron,
      ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (by linarith)]
    ring

/-- Kashaev's values are the values at `r = 1` of the coloured Jones polynomials. -/
theorem eventually_value_one (K : SphereKnot) :
    ∀ᶠ N : ℕ in atTop, Kashaev.ofLink K N = value K 1 N :=
  (eventually_ne_atTop 0).mono fun N hN => by
    rw [value_one, Kashaev.ofLink_eq_eval₂_ofLink K hN]

/-- The volume conjecture holds for the knot `5₂`. -/
theorem holdsFor_fiveTwo (K : SphereKnot) (hK : Knot.IsFiveTwo K) : HoldsFor K := by
  obtain ⟨hhyp, h0, hlim⟩ := volumeConjecture_fiveTwo_proved K hK
  refine holdsFor_of_isHyperbolic hhyp ?_ ?_ rfl
  · filter_upwards [h0, eventually_value_one K] with N h he using he ▸ h
  · refine hlim.congr' ?_
    filter_upwards [eventually_value_one K] with N he
    rw [he]; ring

/-- The volume conjecture holds for the knot `6₁`. -/
theorem holdsFor_sixOne (K : SphereKnot) (hK : Knot.IsSixOne K) : HoldsFor K := by
  obtain ⟨hhyp, -, h0, L, hlim, hvol⟩ := volumeConjecture_sixOne_proved K hK
  refine holdsFor_of_isHyperbolic hhyp (v := 2 * Real.pi * L) ?_ ?_ ?_
  · filter_upwards [h0, eventually_value_one K] with N h he using he ▸ h
  · refine (hlim.const_mul (2 * Real.pi)).congr' ?_
    filter_upwards [eventually_value_one K] with N he
    rw [he]; ring
  · have := congrArg EReal.toReal hvol
    rw [EReal.toReal_coe, EReal.toReal_coe_ennreal] at this
    exact this

/-- Kashaev's conjecture gives the volume conjecture for hyperbolic knots and for connected sums
of hyperbolic knots, the clause on hyperbolic volume included. -/
theorem holdsFor_of_kashaev
    (hKashaev : ∀ K : SphereKnot, K.IsHyperbolic →
      ∃ L : ℝ, Tendsto (fun N : ℕ => Real.log ‖Kashaev.ofLink K N‖ / N) atTop (𝓝 L) ∧
        ((Hyperbolic.volume ↥K.complement : ENNReal) : EReal) =
          ((2 * Real.pi * L : ℝ) : EReal))
    (K : SphereKnot)
    (hK : K.IsHyperbolic ∨
      ∃ (Ks : List (Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1))
        (K₀ : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1),
        (∀ P ∈ Ks, P.toSphere.IsHyperbolic) ∧ Knot.IsIteratedConnectedSum Ks K₀ ∧
          K₀.toSphere.IsotopicB K) : HoldsFor K := by
  obtain ⟨h0, L, hlim, hvol⟩ := volumeConjecture_of_kashaev_proved hKashaev K hK
  exact ⟨h0, L, hlim, hvol, fun h =>
    jsjVolume_complement_eq_volume h⟩

/-- For a hyperbolic knot the volume conjecture gives the case `a = 0` of the generalized volume
conjecture. -/
theorem generalized_at_zero (K : SphereKnot) (hK : K.IsHyperbolic) (h : HoldsFor K) :
    Hyperbolic.deformedVolume K.carrier 0 ≠ ⊤ ∧
      (∀ᶠ n : ℕ in atTop,
          LaurentPolynomial.eval₂ (Int.castRingHom ℂ)
            (Units.mk0 (Complex.exp (2 * Real.pi * Complex.I * (1 + (0 : ℝ)) / n / 4))
              (Complex.exp_ne_zero _))
            (ColoredJones.ofLink K n) ≠ 0) ∧
        Tendsto
          (fun n : ℕ =>
            2 * Real.pi * (1 + (0 : ℝ)) / n *
              Real.log ‖LaurentPolynomial.eval₂ (Int.castRingHom ℂ)
                (Units.mk0 (Complex.exp (2 * Real.pi * Complex.I * (1 + (0 : ℝ)) / n / 4))
                  (Complex.exp_ne_zero _))
                (ColoredJones.ofLink K n)‖)
          atTop (𝓝 (Hyperbolic.deformedVolume K.carrier 0).toReal) := by
  obtain ⟨h0, L, hlim, hvol, hjsj⟩ := h
  have hd : Hyperbolic.deformedVolume K.carrier 0 = Manifold3.jsjVolume ↥K.complement := by
    rw [hjsj hK, Hyperbolic.deformedVolume, if_pos rfl]
    rfl
  have hL := congrArg EReal.toReal hvol
  rw [EReal.toReal_coe, EReal.toReal_coe_ennreal] at hL
  simp only [Complex.ofReal_zero, add_zero, mul_one]
  refine ⟨?_, h0, ?_⟩
  · rw [hd]
    intro htop
    rw [htop] at hvol
    exact EReal.coe_ne_top _ (hvol.trans EReal.coe_ennreal_top)
  · rw [hd, ← hL]
    refine (hlim.const_mul (2 * Real.pi)).congr fun N => ?_
    ring

end ConjectureProofs.VolumeConjecture
