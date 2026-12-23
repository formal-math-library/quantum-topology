/-
Proof of the exponential growth of the Turaev–Viro invariants of link exteriors.
-/
import Canon.TuraevViro.GromovNorm.Statements
import Canon.Bridge.Proofs.TuraevViro.BorromeanValue
import Canon.Bridge.Proofs.TuraevViro.FigureEightValue
import Canon.Bridge.Proofs.TuraevViro.SublinkFamilies
import Canon.Bridge.Proofs.TuraevViro.SublinkGrowth
import Canon.Bridge.Proofs.TuraevViro.GrowthComparison
import Canon.Lemmas.Hyperbolic.TetrahedronVolume

/-!
# Exponential growth of the Turaev–Viro invariants of link exteriors: proof

At an odd level the invariant of a link exterior is a sum of squares of coloured brackets, so it is
at least that of the exterior of a sublink. The growth of the figure-eight knot and of the
Borromean rings is known, and adding components gives infinitely many exteriors.

* `TuraevViro.two_mul_v3_le_lowerGrowthRate_proved`
-/

open scoped Manifold Real Topology
open Filter Set Metric

noncomputable section

namespace TuraevViro

/-- The Borromean rings and the values of the invariants of one of their exteriors. -/
theorem exists_borromean_values :
    ∃ (V : ℝ) (T₀ : Knot.Tube Knot.borromeanRings)
      (G₀ : GluedTetrahedra ↥T₀.exterior) (v : ℕ → ℝ), 2 * Hyperbolic.v3 ≤ V ∧
        (∀ r : ℕ, Odd r → 3 ≤ r → G₀.invariantSO3 r
            (Units.mk0 (Complex.exp (π * Complex.I / r)) (Complex.exp_ne_zero _)) = (v r : ℂ) ∧
          0 < v r) ∧
        Tendsto (fun r : ℕ => 2 * π / r * Real.log (v r)) (atTop ⊓ 𝓟 {r : ℕ | Odd r}) (𝓝 V) := by
  have hL : Knot.borromeanRings.IsBorromeanRings := Knot.Link.UnorientedEquivalent.refl _
  obtain ⟨T₀⟩ := Knot.Tube.nonempty_sphere Knot.borromeanRings
  obtain ⟨G₀⟩ := T₀.nonempty_gluedTetrahedra
  refine ⟨_, T₀, G₀, fun r => VolumeConjecture.borromeanTuraevViro (r / 2),
    VolumeConjecture.two_mul_v3_le_sixteen_mul_lobachevsky,
    fun r ho h3 => ⟨hL.invariantSO3_eq T₀ G₀ ho h3,
      VolumeConjecture.borromeanTuraevViro_pos (by omega)⟩, ?_⟩
  refine (VolumeConjecture.tendsto_log_borromeanTuraevViro.comp
    ((Nat.tendsto_div_const_atTop two_ne_zero).mono_left inf_le_left)).congr'
      (eventually_inf_principal.2 (Eventually.of_forall fun r hr => ?_))
  obtain ⟨m, rfl⟩ := hr
  simp only [Function.comp_apply, show (2 * m + 1) / 2 = m by omega]

/-- The figure-eight knot and the values of the invariants of one of its exteriors. -/
theorem exists_figureEight_values :
    ∃ (V : ℝ) (T₀ : Knot.Tube Knot.figureEight.toSphere) (G₀ : GluedTetrahedra ↥T₀.exterior)
      (v : ℕ → ℝ), 2 * Hyperbolic.v3 ≤ V ∧
        (∀ r : ℕ, Odd r → 3 ≤ r → G₀.invariantSO3 r
            (Units.mk0 (Complex.exp (π * Complex.I / r)) (Complex.exp_ne_zero _)) = (v r : ℂ) ∧
          0 < v r) ∧
        Tendsto (fun r : ℕ => 2 * π / r * Real.log (v r)) (atTop ⊓ 𝓟 {r : ℕ | Odd r}) (𝓝 V) := by
  obtain ⟨T₀⟩ := Knot.Tube.nonempty_sphere Knot.figureEight.toSphere
  obtain ⟨G₀⟩ := T₀.nonempty_gluedTetrahedra
  refine ⟨_, T₀, G₀, fun r => Knot.figureEightTuraevViro (r / 2), ?_,
    fun r ho h3 => ⟨T₀.invariantSO3_figureEight G₀ ho h3,
      Knot.figureEightTuraevViro_pos (by omega)⟩,
    (Knot.tendsto_log_figureEightTuraevViro.comp
      ((Nat.tendsto_div_const_atTop two_ne_zero).mono_left inf_le_left)).congr'
        (eventually_inf_principal.2 (Eventually.of_forall fun r hr => ?_))⟩
  · have hb := Hyperbolic.three_mul_lobachevsky_pi_div_three_bounds.1
    rw [Hyperbolic.v3,
      show Hyperbolic.UpperHalfSpace.hyperbolicVolume Hyperbolic.v3.regularIdealTetrahedron =
        ENNReal.ofReal (3 * Hyperbolic.lobachevsky (π / 3)) from
        Hyperbolic.TetrahedronAux.volume_tetrahedron,
      ENNReal.toReal_ofReal (by positivity)]
    linarith
  · obtain ⟨m, rfl⟩ := hr
    simp only [Function.comp_apply, show (2 * m + 1) / 2 = m by omega]

/-- Every exterior of a link with a given sublink grows at least as fast. -/
theorem growth_of_sublink {n m : ℕ} (hm : 0 < m)
    {J : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
    {K₀ : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
    (hK₀ : ∃ (V : ℝ) (T₀ : Knot.Tube K₀) (G₀ : GluedTetrahedra ↥T₀.exterior) (v : ℕ → ℝ),
      2 * Hyperbolic.v3 ≤ V ∧
        (∀ r : ℕ, Odd r → 3 ≤ r → G₀.invariantSO3 r
            (Units.mk0 (Complex.exp (π * Complex.I / r)) (Complex.exp_ne_zero _)) = (v r : ℂ) ∧
          0 < v r) ∧
        Tendsto (fun r : ℕ => 2 * π / r * Real.log (v r)) (atTop ⊓ 𝓟 {r : ℕ | Odd r}) (𝓝 V))
    (f : Fin m ↪ Fin n) (hf : (J.sublink f).UnorientedEquivalent K₀) {X}
    (hX : J.IsCompactComplement X) (T : GluedTetrahedra ↥X) :
    ((2 * Hyperbolic.v3 : ℝ) : EReal) ≤ T.lowerGrowthRate ∧
      ∃ B : ℝ, 0 < B ∧ ∀ᶠ r : ℕ in atTop ⊓ 𝓟 {r : ℕ | Odd r},
        Real.exp (B * r) ≤ ‖T.invariantOdd r‖ := by
  obtain ⟨V, T₀, G₀, v, hV, hv, hlim⟩ := hK₀
  obtain ⟨TJ, rfl⟩ := hX
  refine T.lowerGrowthRate_of_le_invariantSO3 (by linarith [Hyperbolic.one_lt_v3]) hV
    (fun r ho h3 => (hv r ho h3).2) (fun r ho h3 => ?_) hlim
  obtain ⟨x, y, hx, hy, -, hyx⟩ :=
    Knot.Tube.exists_invariantSO3_sublink_le hm f hf TJ T T₀ G₀ ho h3 (A := Units.mk0
      (Complex.exp (π * Complex.I / r)) (Complex.exp_ne_zero _)) rfl
  obtain rfl : y = v r := Complex.ofReal_injective (hy.symm.trans (hv r ho h3).1)
  exact ⟨x, hx, hyx⟩

/-- Infinitely many exteriors of links with the given sublink grow exponentially. -/
theorem growth_family {m : ℕ} (hm : 0 < m)
    {K₀ : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
    (hK₀ : ∃ (V : ℝ) (T₀ : Knot.Tube K₀) (G₀ : GluedTetrahedra ↥T₀.exterior) (v : ℕ → ℝ),
      2 * Hyperbolic.v3 ≤ V ∧
        (∀ r : ℕ, Odd r → 3 ≤ r → G₀.invariantSO3 r
            (Units.mk0 (Complex.exp (π * Complex.I / r)) (Complex.exp_ne_zero _)) = (v r : ℂ) ∧
          0 < v r) ∧
        Tendsto (fun r : ℕ => 2 * π / r * Real.log (v r)) (atTop ⊓ 𝓟 {r : ℕ | Odd r}) (𝓝 V)) :
    ∃ (n : ℕ → ℕ)
      (J : ∀ i, Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (n i))
      (X : ℕ → Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)),
      (∀ i, (J i).IsCompactComplement (X i) ∧
        (∃ f : Fin m ↪ Fin (n i), ((J i).sublink f).UnorientedEquivalent K₀) ∧
        ∃ T : GluedTetrahedra ↥(X i), 0 < T.lowerGrowthRate ∧ 0 < T.upperGrowthRate) ∧
      Pairwise fun i j => IsEmpty (↥(X i) ≃ₜ ↥(X j)) := by
  choose J hJ using fun i => K₀.exists_sublink_isotopicB i
  let TJ := fun i => (Knot.Tube.nonempty_sphere (J i)).some
  refine ⟨fun i => m + i, J, fun i => (TJ i).exterior, fun i => ⟨⟨TJ i, rfl⟩,
    ⟨_, (hJ i).equivalent.unorientedEquivalent⟩, ?_⟩, fun i j hij => ⟨fun e => hij ?_⟩⟩
  · obtain ⟨G⟩ := (TJ i).nonempty_gluedTetrahedra
    have h := (growth_of_sublink hm hK₀ _ (hJ i).equivalent.unorientedEquivalent
      ⟨TJ i, rfl⟩ G).1
    have h0 : (0 : EReal) < ((2 * Hyperbolic.v3 : ℝ) : EReal) :=
      EReal.coe_pos.2 (by linarith [Hyperbolic.one_lt_v3])
    exact ⟨G, h0.trans_le h, h0.trans_le (h.trans G.lowerGrowthRate_le_upperGrowthRate)⟩
  · have := (TJ i).eq_of_homeomorph_exterior (TJ j) e
    omega

/-- **Exponential growth for link exteriors in the exteriors of the figure-eight knot and of the
Borromean rings.**

Route: the proof of Corollary 1.4 of Detcherry and Kalfagianni, with a departure. The rates of the
two base cases, which they take from Corollary 5.2 of their paper with Yang, are
`Knot.tendsto_log_figureEightTuraevViro` and `VolumeConjecture.tendsto_log_borromeanTuraevViro`; the
volumes are compared with `2 * v3` by `Hyperbolic.TetrahedronAux.volume_tetrahedron` and
`VolumeConjecture.two_mul_v3_le_sixteen_mul_lobachevsky`. Their Corollary 7.2 is
`TuraevViro.growth_of_sublink`.

Departure: their Corollary 5.3 on Dehn filling, on which it rests, is replaced by the state sum of
an exterior at an odd level as a sum of squares of coloured brackets, among which are those of each
sublink, `Knot.Tube.exists_invariantSO3_sublink_le`. The infinite families add components
(`Knot.Link.exists_sublink_isotopicB`), which the first homology of the complement counts
(`Knot.Tube.eq_of_homeomorph_exterior`). -/
theorem two_mul_v3_le_lowerGrowthRate_proved :
    (∀ (n : ℕ) (J : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n),
      ((∃ f : Fin 1 ↪ Fin n, (J.sublink f).UnorientedEquivalent Knot.figureEight.toSphere) ∨
        ∃ f : Fin 3 ↪ Fin n, (J.sublink f).IsBorromeanRings) →
      ∀ X, J.IsCompactComplement X → ∀ T : GluedTetrahedra ↥X,
        ((2 * Hyperbolic.v3 : ℝ) : EReal) ≤ T.lowerGrowthRate ∧
          ∃ B : ℝ, 0 < B ∧ ∀ᶠ r : ℕ in atTop ⊓ 𝓟 {r : ℕ | Odd r},
            Real.exp (B * r) ≤ ‖T.invariantOdd r‖) ∧
    (∃ (n : ℕ → ℕ)
      (J : ∀ i, Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (n i))
      (X : ℕ → Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)),
      (∀ i, (J i).IsCompactComplement (X i) ∧
        (∃ f : Fin 1 ↪ Fin (n i),
          ((J i).sublink f).UnorientedEquivalent Knot.figureEight.toSphere) ∧
        ∃ T : GluedTetrahedra ↥(X i), 0 < T.lowerGrowthRate ∧ 0 < T.upperGrowthRate) ∧
      Pairwise fun i j => IsEmpty (↥(X i) ≃ₜ ↥(X j))) ∧
    (∃ (n : ℕ → ℕ)
      (J : ∀ i, Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (n i))
      (X : ℕ → Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)),
      (∀ i, (J i).IsCompactComplement (X i) ∧
        (∃ f : Fin 3 ↪ Fin (n i), ((J i).sublink f).IsBorromeanRings) ∧
        ∃ T : GluedTetrahedra ↥(X i), 0 < T.lowerGrowthRate ∧ 0 < T.upperGrowthRate) ∧
      Pairwise fun i j => IsEmpty (↥(X i) ≃ₜ ↥(X j))) := by
  refine ⟨fun n J hJ X hX T => ?_, growth_family one_pos exists_figureEight_values,
    growth_family (by norm_num) exists_borromean_values⟩
  rcases hJ with ⟨f, hf⟩ | ⟨f, hf⟩
  · exact growth_of_sublink one_pos exists_figureEight_values f hf hX T
  · exact growth_of_sublink (by norm_num) exists_borromean_values f hf hX T

end TuraevViro

end
