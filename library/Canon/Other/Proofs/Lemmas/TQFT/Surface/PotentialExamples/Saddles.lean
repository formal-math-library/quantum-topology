import Canon.Other.Proofs.Lemmas.TQFT.Surface.LogPotential
import Canon.Other.Proofs.Lemmas.TQFT.Surface.HoledDiscSymmetry

/-!
# Sums of logarithms with two saddles

When the slope of a sum of logarithms is a quotient whose numerator has two simple zeros, the
Morse functions it gives on discs with holes have two critical points, both saddles. Also, an
orientation-preserving diffeomorphism of one circle gives the identity morphism.
-/

open Set Filter CategoryTheory Canon.TQFT
open scoped Manifold Topology ContDiff

noncomputable section

namespace Canon.TQFT

/-- An orientation-preserving diffeomorphism of one circle gives the identity morphism. -/
theorem ofDiffeomorph_circlePower_one
    (φ : (circlePower 1).manifold.carrier ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ (circlePower 1).manifold.carrier) (hφ) :
    Bord.ofDiffeomorph φ hφ = 𝟙 (circlePower 1) := by
  refine (ofDiffeomorph_eq_of_connectedComponent (ψ := Diffeomorph.refl _ _ _) hφ
    (isOrientationPreserving_id _) fun x => ?_).trans (Bord.ofDiffeomorph_eq_id fun x => rfl)
  obtain ⟨i, z, hz⟩ := exists_circlePowerIncl (φ x)
  obtain ⟨j, w, hw⟩ := exists_circlePowerIncl x
  show connectedComponent (φ x) = connectedComponent x
  rw [← hz, ← hw, connectedComponent_circlePowerIncl, connectedComponent_circlePowerIncl,
    Subsingleton.elim i j]

end Canon.TQFT

namespace Canon.Manifold

variable {n p q : ℕ}

/-- A slope `N / Q` where `N` has two simple zeros gives Morse functions with two saddles, on
either side of a regular value and equal to an affine function of the sum of logarithms outside
zones about the boundary circles. -/
theorem exists_saddle_function {a : Fin n → ℂ} {w : Fin n → ℝ} (ha : Function.Injective a)
    (hw : ∀ i, w i ≠ 0) (htot : ∑ i, w i ≠ 0) {N Q N' : ℂ → ℂ} {z₁ z₂ : ℂ}
    (hslope : ∀ z ∉ range a, logSumSlope a w z = N z / Q z) (hQ : ∀ z ∉ range a, Q z ≠ 0)
    (hQd : Differentiable ℂ Q) (hN : ∀ z, HasDerivAt N (N' z) z)
    (hzero : ∀ z, N z = 0 ↔ z = z₁ ∨ z = z₂) (ha₁ : z₁ ∉ range a) (ha₂ : z₂ ∉ range a)
    (hN₁ : N' z₁ ≠ 0) (hN₂ : N' z₂ ≠ 0) {t₀ lo hi : ℝ} (h₁ : logSum a w z₁ < t₀)
    (h₂ : t₀ < logSum a w z₂) (hlo : lo < logSum a w z₁) (hhi : logSum a w z₂ < hi)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ r₁ > 0, ∀ D : HoledDisc n, D.centre = a → D.radius < r₁ → 1 / r₁ < D.outer →
      ∀ (c : Fin p → Option (Fin n)) (d : Fin q → Option (Fin n))
        (h : Function.Bijective (Sum.elim c d)),
        (∀ i, 0 < (c i).elim (-∑ k, w k) w) → (∀ j, (d j).elim (-∑ k, w k) w < 0) →
        ∃ (f : (D.bordism c d h).carrier → ℝ) (α β : ℝ), 0 < α ∧
          IsAdaptedMorseFunction (collarModel 1) f (D.bordism c d h).inBoundary
            (D.bordism c d h).outBoundary ∧
          α * t₀ + β ∈ Ioo (0 : ℝ) 1 ∧
          (∀ x, IsCriticalPoint (collarModel 1) f x → f x ≠ α * t₀ + β) ∧
          (∃ x₁ x₂, {x | IsCriticalPoint (collarModel 1) f x} = {x₁, x₂} ∧
            f x₁ < α * t₀ + β ∧ α * t₀ + β < f x₂) ∧
          (∀ x, IsCriticalPoint (collarModel 1) f x → ¬IsLocalMax f x ∧ ¬IsLocalMin f x) ∧
          ∀ x, f x = α * logSum a w ((D.domain (HoledDisc.boundary c d h)).val x) + β ∨
            ∃ e : Option (Fin n), (e.elim (1 < ε * ‖(D.domain (HoledDisc.boundary c d h)).val x‖)
              fun i ↦ ‖(D.domain (HoledDisc.boundary c d h)).val x - a i‖ < ε) ∧
              (0 < e.elim (-∑ k, w k) w ∧ f x < α * lo + β ∨
                e.elim (-∑ k, w k) w < 0 ∧ α * hi + β < f x) := by
  set P := logPotential a w ha hw htot
  have hcrit : ∀ z, P.IsCrit z ↔ z = z₁ ∨ z = z₂ := fun z ↦ by
    rw [isCrit_logPotential_iff]
    refine ⟨fun ⟨hz, h0⟩ ↦ ?_, fun h ↦ ?_⟩
    · rw [hslope z hz, div_eq_zero_iff] at h0
      exact (hzero z).1 (h0.resolve_right (hQ z hz))
    · have hz : z ∉ range a := by rcases h with rfl | rfl <;> assumption
      exact ⟨hz, by rw [hslope z hz, (hzero z).2 h, zero_div]⟩
  have hsaddle : ∀ z, P.IsCrit z →
      (∀ u, (∀ v, fderiv ℝ (fderiv ℝ (logSum a w)) z u v = 0) → u = 0) ∧
        ¬IsLocalMax (logSum a w) z ∧ ¬IsLocalMin (logSum a w) z := fun z hz ↦ by
    have hNz : N z = 0 := (hzero z).2 ((hcrit z).1 hz)
    obtain ⟨hza, h0⟩ := isCrit_logPotential_iff.1 hz
    have hG : HasDerivAt (logSumSlope a w) (N' z / Q z) z := by
      refine (((hN z).div (hQd z).hasDerivAt (hQ z hza)).congr_deriv ?_).congr_of_eventuallyEq ?_
      · rw [hNz]
        field_simp [hQ z hza]
        simp
      · exact eventually_of_mem ((finite_range a).isClosed.isOpen_compl.mem_nhds hza) hslope
    refine logSum_saddle hza h0 hG (div_ne_zero ?_ (hQ z hza))
    rcases (hcrit z).1 hz with rfl | rfl <;> assumption
  obtain ⟨r₁, hr₁, key⟩ := P.exists_two_point_function (p := p) (q := q) hcrit h₁ h₂ hlo hhi
    (fun z hz ↦ (hsaddle z hz).1) hε
  have hside : ∀ e, P.side e = e.elim (-∑ k, w k) w := fun e ↦ by cases e <;> rfl
  refine ⟨r₁, hr₁, fun D hD hr hR c d h hc hd ↦ ?_⟩
  obtain ⟨f, α, β, hα, hf, ht, hreg, htwo, hext, hzone⟩ := key D hD hr hR c d h
    (fun i ↦ (hside _).symm ▸ hc i) (fun j ↦ (hside _).symm ▸ hd j)
  refine ⟨f, α, β, hα, hf, ht, hreg, htwo, fun x hx ↦ ?_, fun x ↦ ?_⟩
  · obtain ⟨hP, hmax, hmin⟩ := hext x hx
    exact ⟨fun h' ↦ (hsaddle _ hP).2.1 (hmax h'), fun h' ↦ (hsaddle _ hP).2.2 (hmin h')⟩
  · have h := hzone x
    simp only [hside] at h
    exact h

end Canon.Manifold
