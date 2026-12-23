import Canon.Lemmas.Analysis.FilterFunction
import Canon.Lemmas.Quantum.HallConductance.LineFlux
import Canon.Lemmas.Quantum.HallConductance.Transport
import Canon.Quantum.HallConductance.Statements

/-!
# Proof of the quantisation of the Hall conductance

On a large torus the conductance for fluxes through one line in each direction is the expectation
of the commutator of the averaged currents of a pair of cuts, and for fluxes spread over the torus
it is the average of these expectations over all pairs; they are nearly equal, and one of them is
nearly an integer over `2 π`, up to every inverse power of the linear size.  On the finitely many
remaining sizes the conductances are bounded.
-/

open MeasureTheory
open scoped ContDiff

namespace Quantum.HallTorus

/-- The common core of both results: smoothness, reality and nearness to one integer, both for
fluxes spread over the torus and for fluxes through one line in each direction. -/
theorem exists_hallConductance_bound (m R : ℕ) {J Δ : ℝ} (hJ : 0 ≤ J) (hΔ : 0 < Δ) (k : ℕ) :
    ∃ C : ℝ, ∀ (L : ℕ) [NeZero L], ∀ h : Finset (Fin 2 → ZMod L) → Observable L m,
      (∀ X, IsChargeConservingTerm X (h X)) → (∀ X, ‖h X‖ ≤ J) →
      (∀ X, h X ≠ 0 → ∀ x ∈ X, ∀ y ∈ X, torusDist x y ≤ R) →
      HasGappedUniqueGround (∑ X, h X) Δ →
      (∀ X, h X ≠ 0 → ∃ lift, IsShortLift X lift) → ∀ r : ℝ, R ≤ r → r ≤ R + 1 →
        ∃ n : ℤ, ∀ H ∈ ({spreadTwistedHamiltonian h, lineTwisted r h} : Set _),
          (∀ᶠ θ in nhds 0, Module.finrank ℂ (groundSpace (H θ)) = 1 ∧
            ContDiffAt ℝ ∞ (fun θ => (groundSpace (H θ)).starProjection) θ) ∧
          (hallConductance H).im = 0 ∧
          ‖2 * Real.pi * hallConductance H - (n : ℂ)‖ ≤ C / (L : ℝ) ^ k := by
  obtain ⟨W, hW, -, -, hmom, hF⟩ := exists_odd_filter_fourier_eq_neg_I_div (half_pos hΔ)
  obtain ⟨C₁, hC₁, hest⟩ := exists_isHallEstimate_torusSystem m R hJ hΔ hW hmom hF (k + 6)
  set L₀ : ℕ := 256 * (R + 1)
  set T₀ : ℝ := 2 * ((∫ t, |W t|) * (2 ^ L₀ ^ 2 * (2 * J * (L₀ ^ 2 * (R * m))))) ^ 2
  set T₁ : ℝ := 2 * ((∫ t, |W t|) * (2 ^ L₀ ^ 2 * (2 * J * (L₀ ^ 2 * m)))) ^ 2
  set K : ℝ := 4000 * (1 + 2 / Δ) ^ 2 * C₁ ^ 4 + 16 * Real.pi * C₁ ^ 2
  have hK : 0 ≤ K := by positivity
  have hT₀ : 0 ≤ T₀ := by positivity
  have hT₁ : 0 ≤ T₁ := by positivity
  refine ⟨K + 2 * Real.pi * (T₀ + T₁) * (L₀ : ℝ) ^ k,
    fun L _ h hh hJh hsupp hgap hex r hRr hrR => ?_⟩
  have : ∀ X, ∃ f, h X ≠ 0 → IsShortLift X f := fun X => by
    by_cases hX : h X = 0
    · exact ⟨fun _ _ => 0, fun hX' => absurd hX hX'⟩
    · exact (hex X hX).imp fun f hf _ => hf
  choose lift hlift using this
  have h0 : spreadTwistedHamiltonian h 0 = ∑ X, h X := spreadTwistedHamiltonian_zero h
  have h0' : lineTwisted r h 0 = ∑ X, h X := lineTwisted_zero h r
  obtain ⟨hnear, him, ψ, hψ, hσ⟩ := hallConductance_eq_expectation
    (contDiff_spreadTwistedHamiltonian h)
    (isSelfAdjoint_spreadTwistedHamiltonian h fun X => (hh X).1) hΔ (by rwa [h0]) hW hF
  obtain ⟨hnear', him', ψ', hψ', hσ'⟩ := hallConductance_eq_expectation
    (contDiff_lineTwisted h r) (isSelfAdjoint_lineTwisted r fun X => (hh X).1)
    hΔ (by rwa [h0']) hW hF
  simp only [h0] at hψ hσ
  simp only [h0', hψ.expectation_eq hΔ (h0' ▸ hψ')] at hσ'
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne L)
  suffices ∃ n : ℤ,
      ‖2 * Real.pi * hallConductance (spreadTwistedHamiltonian h) - (n : ℂ)‖ ≤
        (K + 2 * Real.pi * (T₀ + T₁) * (L₀ : ℝ) ^ k) / (L : ℝ) ^ k ∧
      ‖2 * Real.pi * hallConductance (lineTwisted r h) - (n : ℂ)‖ ≤
        (K + 2 * Real.pi * (T₀ + T₁) * (L₀ : ℝ) ^ k) / (L : ℝ) ^ k by
    obtain ⟨n, hn, hn'⟩ := this
    refine ⟨n, ?_⟩
    rintro H (rfl | rfl)
    exacts [⟨hnear, him, hn⟩, ⟨hnear', him', hn'⟩]
  by_cases hL : L₀ ≤ L
  · have hd := hest L hL h hh hJh ψ (groundEnergy (∑ X, h X))
      (by rwa [hamiltonian_torusSystem h hh hsupp])
    obtain ⟨n, hn⟩ := hd.exists_int_norm_currentPair_sub_le
      (LatticeDynamics.isCut_torusCut 1 1) (LatticeDynamics.isCut_torusCut 0 1)
      ((div_le_self (by linarith) (one_le_pow₀ hL1)).trans
        (le_mul_of_one_le_right (by linarith) (one_le_pow₀ hL1)))
    have hbound : 2000 * (1 + 2 / Δ) ^ 2 * (C₁ * (L : ℝ) ^ 2) ^ 3 *
          (C₁ / (L : ℝ) ^ (k + 6) + C₁ / (L : ℝ) ^ (k + 6)) +
          16 * Real.pi * L * (C₁ / (L : ℝ) ^ (k + 6)) * (C₁ * (L : ℝ) ^ 2) ≤
        (K + 2 * Real.pi * (T₀ + T₁) * (L₀ : ℝ) ^ k) / (L : ℝ) ^ k := by
      refine le_trans ?_ (div_le_div_of_nonneg_right (le_add_of_nonneg_right (by positivity))
        (by positivity))
      calc _ = (4000 * (1 + 2 / Δ) ^ 2 * C₁ ^ 4 + 16 * Real.pi * C₁ ^ 2 / (L : ℝ) ^ 3) /
              (L : ℝ) ^ k := by
            rw [pow_add]
            field_simp
            ring
        _ ≤ K / (L : ℝ) ^ k := by
            gcongr
            exact add_le_add le_rfl (div_le_self (by positivity) (one_le_pow₀ hL1))
    refine ⟨n, (norm_two_pi_hallConductance_sub_le hsupp hlift hW hσ (by omega) hd (1, 1) hn).trans
      hbound, ?_⟩
    rw [hallConductance_lineTwisted hsupp hσ' hh hRr hrR (by omega), ← mul_assoc]
    exact (hn.trans (le_add_of_nonneg_right (by positivity))).trans hbound
  · refine ⟨0, ?_, ?_⟩
    all_goals
      rw [Int.cast_zero, sub_zero, le_div_iff₀ (by positivity)]
      refine le_trans ?_ (le_add_of_nonneg_left hK)
      rw [norm_mul, norm_mul, RCLike.norm_ofNat, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos Real.pi_pos]
      gcongr
    · exact (norm_hallConductance_le hsupp hlift hW hσ hψ.norm_eq_one hJ hh hJh
        (le_of_not_ge hL)).trans (le_add_of_nonneg_right hT₁)
    · exact le_of_not_ge hL
    · exact (norm_hallConductance_lineTwisted_le hW hσ' hψ.norm_eq_one hJ hh hJh
        (le_of_not_ge hL)).trans (le_add_of_nonneg_left hT₀)
    · exact le_of_not_ge hL

end Quantum.HallTorus

namespace Quantum

open HallTorus

/-- **One integer for both ways of introducing the fluxes.** In the setting of
`Quantum.hallConductance_quantised`, the Hall conductance for fluxes spread uniformly over the torus
and the one for fluxes through one line in each direction are both within `C / L ^ k` of `n / (2π)`,
with the same integer `n`; in both cases the ground state projection is smooth of rank one near
zero flux.  The conductance for fluxes through lines is that of one pair of cuts by
`Quantum.HallTorus.hallConductance_lineTwisted`. -/
theorem exists_int_hallConductance_line (m R : ℕ) {J Δ : ℝ} (hJ : 0 < J) (hΔ : 0 < Δ) (k : ℕ) :
    ∃ C : ℝ, ∀ (L : ℕ) [NeZero L], 3 * R < L →
      ∀ h : Finset (Fin 2 → ZMod L) → Fermion.FockSpace (HallTorus.Mode L m) →L[ℂ]
          Fermion.FockSpace (HallTorus.Mode L m),
        (∀ X, HallTorus.IsChargeConservingTerm X (h X) ∧ ‖h X‖ ≤ J ∧ Fermion.IsEven (h X)) →
        (∀ X, h X ≠ 0 → ∀ x ∈ X, ∀ y ∈ X, torusDist x y ≤ R) →
        HasGappedUniqueGround (∑ X, h X) Δ →
          ∃ n : ℤ, ∀ H ∈ ({HallTorus.spreadTwistedHamiltonian h,
              fun θ => HallTorus.twistedHamiltonian R h (θ 0) 0 (θ 1) 0} : Set _),
            (∀ᶠ θ in nhds 0, Module.finrank ℂ (groundSpace (H θ)) = 1 ∧
              ContDiffAt ℝ ∞ (fun θ => (groundSpace (H θ)).starProjection) θ) ∧
            ‖hallConductance H - (n : ℂ) / (2 * Real.pi)‖ ≤ C / (L : ℝ) ^ k := by
  obtain ⟨C, hC⟩ := exists_hallConductance_bound m R hJ.le hΔ k
  refine ⟨C, fun L _ hL h hh hsupp hgap => ?_⟩
  obtain ⟨n, hn⟩ := hC L h (fun X => (hh X).1) (fun X => (hh X).2.1) hsupp hgap
    (fun X hX => exists_isShortLift hL (hsupp X hX)) R le_rfl (by linarith)
  refine ⟨n, fun H hH => ⟨(hn H hH).1, le_trans ?_ (hn H hH).2.2⟩⟩
  have h2π : (1 : ℝ) ≤ ‖(2 * Real.pi : ℂ)‖ := by
    rw [norm_mul, RCLike.norm_ofNat, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
    linarith [Real.two_le_pi]
  refine (le_mul_of_one_le_left (norm_nonneg _) h2π).trans (le_of_eq ?_)
  rw [← norm_mul, mul_sub, mul_div_cancel₀ _ (norm_pos_iff.1 (one_pos.trans_le h2π))]

/-- **Quantisation of the Hall conductance** (Hastings, Michalakis).

Route: the published proof uses quasi-adiabatic continuation around closed loops in flux space
with Lieb–Robinson bounds.  Departure: the charge transport index of Bachmann, Bols, De Roeck and
Fraas on localised currents, in finite volume and without a gap at other fluxes.  The Kubo formula
is `Quantum.hallConductance_eq_expectation`, with the filter function
`exists_odd_filter_fourier_eq_neg_I_div`; the conductance as an average over the pairs of cuts is
`Quantum.HallTorus.hallConductance_eq_sum_pairs`; the Lieb–Robinson bound is
`LatticeDynamics.IsCommutingNet.norm_commutator_heisenberg_le`, and the estimates of the local
currents and of their evolutions that it gives are
`LatticeDynamics.HallSystem.exists_norm_currentPiece_mul_le` and
`LatticeDynamics.HallSystem.norm_heisenberg_generator_sub_le`, collected in
`Quantum.HallTorus.exists_isHallEstimate_torusSystem`; the boundary unitaries almost fix the ground
vector by `LatticeDynamics.HallSystem.IsHallEstimate.norm_orthPart_edge_le`; the independence of
the cuts is `LatticeDynamics.HallSystem.IsHallEstimate.norm_torusCurrentPair_sub_le`; the integer is
`LatticeDynamics.HallSystem.IsHallEstimate.exists_int_norm_currentPair_sub_le`.  Tori of bounded
size are covered by `Quantum.HallTorus.norm_hallConductance_le`.  The same proof treats the fluxes
through one line in each direction that the paper uses, in
`Quantum.exists_int_hallConductance_line`. -/
theorem hallConductance_quantised_proved (m R : ℕ) (_hm : 1 ≤ m) (_hR : 1 ≤ R) (J Δ : ℝ)
    (hJ : 0 < J) (hΔ : 0 < Δ) (k : ℕ) :
    ∃ C : ℝ, ∀ (L : ℕ) [NeZero L], 3 * R < L →
      ∀ h : Finset (Fin 2 → ZMod L) → Fermion.FockSpace (HallTorus.Mode L m) →L[ℂ]
          Fermion.FockSpace (HallTorus.Mode L m),
        (∀ X, HallTorus.IsChargeConservingTerm X (h X) ∧ ‖h X‖ ≤ J ∧ Fermion.IsEven (h X)) →
        (∀ X, h X ≠ 0 → ∀ x ∈ X, ∀ y ∈ X, torusDist x y ≤ R) →
        HasGappedUniqueGround (∑ X, h X) Δ →
          let H := HallTorus.spreadTwistedHamiltonian h
          (∀ᶠ θ in nhds 0, Module.finrank ℂ (groundSpace (H θ)) = 1 ∧
            ContDiffAt ℝ ∞ (fun θ => (groundSpace (H θ)).starProjection) θ) ∧
          ∃ n : ℤ, ‖hallConductance H - (n : ℂ) / (2 * Real.pi)‖ ≤ C / (L : ℝ) ^ k := by
  obtain ⟨C, hC⟩ := exists_int_hallConductance_line m R hJ hΔ k
  refine ⟨C, fun L _ hL h hh hsupp hgap => ?_⟩
  obtain ⟨n, hn⟩ := hC L hL h hh hsupp hgap
  exact (hn _ (Or.inl rfl)).imp_right fun h => ⟨n, h⟩

/-- **One integer for both ways of introducing the fluxes**, with a real range. In the setting of
`Quantum.hallConductance_deviation_le`, the Hall conductance in units of `e²/h` is real and within
`C / L ^ k` of `n` both for fluxes spread uniformly over the torus and for fluxes through one line
in each direction, with the same integer `n`; in both cases the ground state projection is smooth of
rank one near zero flux. -/
theorem exists_int_hallConductance_line_real (m : ℕ) {R J Δ : ℝ} (hR : 1 ≤ R) (hJ : 0 < J)
    (hΔ : 0 < Δ) (k : ℕ) :
    ∃ C : ℝ, ∀ (L : ℕ) [NeZero L], 2 * R < L →
      ∀ h : Finset (Fin 2 → ZMod L) → Fermion.FockSpace (HallTorus.Mode L m) →L[ℂ]
          Fermion.FockSpace (HallTorus.Mode L m),
        (∀ Z, HallTorus.IsChargeConservingTerm Z (h Z) ∧ ‖h Z‖ ≤ J) →
        (∀ Z, h Z ≠ 0 → ∃ ι, HallTorus.IsShortLift Z ι ∧
          ∀ x ∈ Z, ∀ y ∈ Z, ∀ k, ((|ι x k - ι y k| : ℤ) : ℝ) ≤ R) →
        HasGappedUniqueGround (∑ Z, h Z) Δ →
          ∃ n : ℤ, ∀ H ∈ ({HallTorus.spreadTwistedHamiltonian h,
              fun θ => HallTorus.twistedHamiltonian R h (θ 0) 0 (θ 1) 0} : Set _),
            let σ := (2 * Real.pi : ℂ) * hallConductance H
            (∀ᶠ θ in nhds 0, Module.finrank ℂ (groundSpace (H θ)) = 1 ∧
              ContDiffAt ℝ ∞ (fun θ => (groundSpace (H θ)).starProjection) θ) ∧
            σ.im = 0 ∧ |σ.re - n| ≤ C / (L : ℝ) ^ k := by
  obtain ⟨C, hC⟩ := exists_hallConductance_bound m ⌊R⌋₊ hJ.le hΔ k
  refine ⟨C, fun L _ _ h hh hloc hgap => ?_⟩
  have hsupp : ∀ X, h X ≠ 0 → ∀ x ∈ X, ∀ y ∈ X, torusDist x y ≤ ⌊R⌋₊ := by
    intro X hX x hx y hy
    obtain ⟨ι, hι, hR⟩ := hloc X hX
    refine (LatticeDynamics.torusDist_le_iff x y _).2 fun j => Nat.le_floor ?_
    have h1 := hR x hx y hy j
    rw [hι.sub_eq hx hy j] at h1
    simpa [Nat.cast_natAbs] using h1
  obtain ⟨n, hn⟩ := hC L h (fun X => (hh X).1) (fun X => (hh X).2) hsupp hgap
    (fun X hX => (hloc X hX).imp fun _ hι => hι.1) R (Nat.floor_le (by linarith))
    (Nat.lt_floor_add_one R).le
  refine ⟨n, fun H hH => ?_⟩
  obtain ⟨h1, him, h2⟩ := hn H hH
  refine ⟨h1, by simp [him], le_trans (le_trans (le_of_eq ?_) (Complex.abs_re_le_norm _)) h2⟩
  simp

/-- **Superpolynomial bound on the deviation from an integer** (Hastings, Michalakis).

Route: the published proof moves the ground state along closed loops in flux space by
quasi-adiabatic continuation.  Departure: the charge transport index of localised currents, at zero
flux alone, as for the quantisation above.  Smoothness, reality and the integer all come from
`Quantum.HallTorus.exists_hallConductance_bound`: the Kubo formula, which also gives that the
conductance is real, is `Quantum.hallConductance_eq_expectation`; the Lieb–Robinson bound is
`LatticeDynamics.IsCommutingNet.norm_commutator_heisenberg_le`, and the estimates which follow from
it are collected in `Quantum.HallTorus.exists_isHallEstimate_torusSystem`; the integer is
`LatticeDynamics.HallSystem.IsHallEstimate.exists_int_norm_currentPair_sub_le`.  A real range is
replaced by its integer part in `Quantum.exists_int_hallConductance_line_real`. -/
theorem hallConductance_deviation_le_proved (m : ℕ) (_hm : 1 ≤ m) (R J Δ : ℝ) (hR : 1 ≤ R)
    (hJ : 0 < J) (hΔ : 0 < Δ) (k : ℕ) (_hk : 1 ≤ k) :
    ∃ C : ℝ, ∀ (L : ℕ) [NeZero L], 2 * R < L →
      ∀ h : Finset (Fin 2 → ZMod L) → Fermion.FockSpace (HallTorus.Mode L m) →L[ℂ]
          Fermion.FockSpace (HallTorus.Mode L m),
        (∀ Z, HallTorus.IsChargeConservingTerm Z (h Z) ∧ ‖h Z‖ ≤ J) →
        (∀ Z, h Z ≠ 0 → ∃ ι, HallTorus.IsShortLift Z ι ∧
          ∀ x ∈ Z, ∀ y ∈ Z, ∀ k, ((|ι x k - ι y k| : ℤ) : ℝ) ≤ R) →
        HasGappedUniqueGround (∑ Z, h Z) Δ →
          let H := HallTorus.spreadTwistedHamiltonian h
          let σ := (2 * Real.pi : ℂ) * hallConductance H
          (∀ᶠ θ in nhds 0, Module.finrank ℂ (groundSpace (H θ)) = 1 ∧
            ContDiffAt ℝ ∞ (fun θ => (groundSpace (H θ)).starProjection) θ) ∧
          σ.im = 0 ∧ ∃ n : ℤ, |σ.re - n| ≤ C / (L : ℝ) ^ k := by
  obtain ⟨C, hC⟩ := exists_int_hallConductance_line_real m hR hJ hΔ k
  refine ⟨C, fun L _ hL h hh hloc hgap => ?_⟩
  obtain ⟨n, hn⟩ := hC L hL h hh hloc hgap
  exact (hn _ (Or.inl rfl)).imp_right fun h => h.imp_right fun h => ⟨n, h⟩

end Quantum
