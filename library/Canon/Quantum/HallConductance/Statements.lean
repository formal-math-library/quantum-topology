import Canon.Quantum.FockSpace
import Canon.Quantum.HallConductance
import Canon.Quantum.LatticeDist
import Mathlib.Analysis.Calculus.ContDiff.Defs

/-!
# Quantisation of the Hall conductance

The theorem of Hastings and Michalakis: for interacting lattice fermions on a torus with a unique
gapped ground state at zero flux, the Hall conductance is within every inverse power of the linear
size of an integer multiple of `e² / h`, with no assumption at other fluxes.

The fluxes are spread uniformly over the torus. On a finite torus the conductance can differ from
the one for fluxes through one line in each direction, which the paper uses; that the latter is near
the same integer is a theorem of its own, proved beside these two.
-/

namespace Quantum

open scoped ContDiff

/-- **Quantisation of the Hall conductance** (Hastings, Michalakis). With the number of orbitals,
the range, the strength and the gap fixed, for every `k` there is `C` such that on every torus of
size `L > 3 R`, for a Hamiltonian of even charge-conserving terms of diameter at most `R` with a
gap `Δ` above a simple lowest level, the following holds for the Hamiltonian twisted by fluxes
spread uniformly over the torus. Its ground state projection is smooth of rank one near zero flux,
and its Hall conductance, in units with `e²/h = 1/(2π)`, is within `C / L ^ k` of `n / (2π)` for an
integer `n`.

Catalogue: qt-thm-w-hastingsmichalakis-quantisation-of-the-hall-cond

First proved or stated (we believe): Hastings, Michalakis (2009), Quantization of Hall Conductance For Interacting Electrons Without Averaging Assumptions; Hastings, Michalakis (2015), Quantization of Hall Conductance For Interacting Electrons on a Torus.
See more: hastings-michalakis-quantization-hall-conductance p.2 -/
theorem hallConductance_quantised (m R : ℕ) (hm : 1 ≤ m) (hR : 1 ≤ R) (J Δ : ℝ) (hJ : 0 < J)
    (hΔ : 0 < Δ) (k : ℕ) :
    ∃ C : ℝ, ∀ (L : ℕ) [NeZero L], 3 * R < L →
      ∀ h : Finset (Fin 2 → ZMod L) → Fermion.FockSpace (HallTorus.Mode L m) →L[ℂ]
          Fermion.FockSpace (HallTorus.Mode L m),
        (∀ X, HallTorus.IsChargeConservingTerm X (h X) ∧ ‖h X‖ ≤ J ∧ Fermion.IsEven (h X)) →
        (∀ X, h X ≠ 0 → ∀ x ∈ X, ∀ y ∈ X, torusDist x y ≤ R) →
        HasGappedUniqueGround (∑ X, h X) Δ →
          let H := HallTorus.spreadTwistedHamiltonian h
          (∀ᶠ θ in nhds 0, Module.finrank ℂ (groundSpace (H θ)) = 1 ∧
            ContDiffAt ℝ ∞ (fun θ => (groundSpace (H θ)).starProjection) θ) ∧
          ∃ n : ℤ, ‖hallConductance H - (n : ℂ) / (2 * Real.pi)‖ ≤ C / (L : ℝ) ^ k := sorry

/-- **Superpolynomial bound on the deviation from an integer** (Hastings, Michalakis). With the
number of orbitals, the real range `R ≥ 1`, the strength and the gap fixed, for every `k ≥ 1`
there is `C` such that on every torus of size `L > 2 R`, for a Hamiltonian of charge-conserving
terms at the sets of sites that lift to the plane with diameter at most `R`, with a one-dimensional
ground space and a gap `Δ` above it, the following holds for the Hamiltonian twisted by fluxes
spread uniformly over the torus. Its ground state projection is smooth of rank one near zero flux,
and its Hall conductance in units of `e²/h` is real and within `C / L ^ k` of an integer.

Catalogue: qt-thm-w-hastingsmichalakis-superpolynomial-bound-on-the

First proved or stated (we believe): Hastings, Michalakis (2009), Quantization of Hall Conductance For Interacting Electrons Without Averaging Assumptions; Hastings, Michalakis (2015), Quantization of Hall Conductance For Interacting Electrons on a Torus.
See more: hastings-michalakis-quantization-hall-conductance p.2 -/
theorem hallConductance_deviation_le (m : ℕ) (hm : 1 ≤ m) (R J Δ : ℝ) (hR : 1 ≤ R) (hJ : 0 < J)
    (hΔ : 0 < Δ) (k : ℕ) (hk : 1 ≤ k) :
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
          σ.im = 0 ∧ ∃ n : ℤ, |σ.re - n| ≤ C / (L : ℝ) ^ k := sorry

end Quantum
