/-
Statement: the Lieb–Robinson bound of the finite-volume spectral flow, with its growth in time.
-/
import Canon.Quantum.Lattice.Interaction
import Canon.Quantum.Lattice.QuasiLocal
import Canon.Quantum.Lattice.SpectralFlow

/-!
# The Lieb–Robinson bound of the spectral flow, standard form

The commutator of an evolved observable with a second one never exceeds the trivial bound; it is
bounded by pair sums of a stretched exponential times a factor growing exponentially in the
parameter, which starts from zero for disjoint supports.
-/

open Set
open Quantum.Lattice

namespace StandardForms.SpectralFlow

/-- Even weights of stretched exponential decay exist, and for each of them there are `C`, `c` and
`K` such that for every admissible family, every finite volume and any two sets in it the
commutator under the spectral flow is at most `2 ‖A‖ ‖B‖ min 1 (g s ∑ ∑ F)`, with `g s` equal to
`C (exp (K s) - 1)` for disjoint sets and `C exp (K s)` otherwise. For disjoint sets that bound is
at most a constant times `s` on `[0, 1]`, so it vanishes at `0` and grows at most linearly. The
spectral flow is the conjugation `a ↦ U* a U` by the solution of `U' = -i D U` with `U 0 = 1`.

Catalogue: qt-thm-w-std-quasi-locality-of-the-spectral-flow-liebrobinson -/
theorem norm_commutator_spectralFlow_le_min (ν : ℕ) (hν : 1 ≤ ν) (N : ℕ) (hN : 2 ≤ N) (R M γ : ℝ)
    (hR : 0 ≤ R) (hM : 0 < M) (hγ : 0 < γ) :
    (∃ w : ℝ → ℝ, Quantum.SpectralFlow.IsWeight γ w ∧ (∀ t, w (-t) = w t) ∧
      ∃ K₀ > 0, ∃ η > 0, ∀ t,
        |w t| ≤ K₀ * Real.exp (-η * |t| / Real.log (Real.exp 1 + |t|) ^ 2)) ∧
    ∀ w : ℝ → ℝ, Quantum.SpectralFlow.IsWeight γ w → (∀ t, w (-t) = w t) →
      (∃ K₀ > 0, ∃ η > 0, ∀ t,
        |w t| ≤ K₀ * Real.exp (-η * |t| / Real.log (Real.exp 1 + |t|) ^ 2)) →
    MeasureTheory.Integrable (Quantum.SpectralFlow.filter w) ∧
    ∃ C > 0, ∃ c > 0, ∃ K > 0, ∃ L : ℝ,
      ∀ Φ : ℝ → ∀ X : Finset (Fin ν → ℤ), VolumeOp (fun _ => N) X,
      (∀ s ∈ Icc (0 : ℝ) 1, ∀ X, IsSelfAdjoint (Φ s X)) →
      (∀ s ∈ Icc (0 : ℝ) 1, ∀ X : Finset (Fin ν → ℤ),
        (∃ x ∈ X, ∃ y ∈ X, R < ∑ i, |((x i - y i : ℤ) : ℝ)|) → Φ s X = 0) →
      (∀ X, ContDiffOn ℝ 1 (fun s => Φ s X) (Icc 0 1)) →
      (∀ s ∈ Icc (0 : ℝ) 1, ∀ X,
        ‖Φ s X‖ ≤ M ∧ ‖derivWithin (fun r => Φ r X) (Icc 0 1) s‖ ≤ M) →
    ∀ Λ : Finset (Fin ν → ℤ), ∀ D : ℝ → VolumeOp (fun _ => N) Λ,
      (∀ s, D s = Quantum.SpectralFlow.generator (Quantum.SpectralFlow.filter w)
        (volumeHamiltonian (Φ s) Λ)
        (volumeHamiltonian (fun X => derivWithin (fun r => Φ r X) (Icc 0 1) s) Λ)) →
      (∀ s ∈ Icc (0 : ℝ) 1, IsSelfAdjoint (D s)) ∧
      (∃ U, Quantum.SpectralFlow.IsPropagator D 0 U) ∧
      (∀ U V, Quantum.SpectralFlow.IsPropagator D 0 U → Quantum.SpectralFlow.IsPropagator D 0 V →
        EqOn U V (Icc 0 1)) ∧
      ∀ U, Quantum.SpectralFlow.IsPropagator D 0 U → ∀ s ∈ Icc (0 : ℝ) 1,
        U s ∈ unitary (VolumeOp (fun _ => N) Λ) ∧
        ∀ (X Y : Finset (Fin ν → ℤ)) (hX : X ⊆ Λ) (hY : Y ⊆ Λ)
          (A : VolumeOp (fun _ => N) X) (B : VolumeOp (fun _ => N) Y),
          ‖star (U s) * includeOp hX A * U s * includeOp hY B -
              includeOp hY B * (star (U s) * includeOp hX A * U s)‖ ≤
            2 * ‖A‖ * ‖B‖ * min 1
              ((if Disjoint X Y then C * (Real.exp (K * s) - 1) else C * Real.exp (K * s)) *
                ∑ x ∈ X, ∑ y ∈ Y, Real.exp (-c * (∑ i, |((x i - y i : ℤ) : ℝ)|) /
                  Real.log (Real.exp 1 + ∑ i, |((x i - y i : ℤ) : ℝ)|) ^ 2)) ∧
          (Disjoint X Y →
            2 * ‖A‖ * ‖B‖ * min 1 (C * (Real.exp (K * s) - 1) *
                ∑ x ∈ X, ∑ y ∈ Y, Real.exp (-c * (∑ i, |((x i - y i : ℤ) : ℝ)|) /
                  Real.log (Real.exp 1 + ∑ i, |((x i - y i : ℤ) : ℝ)|) ^ 2)) ≤
              L * s * (‖A‖ * ‖B‖ *
                ∑ x ∈ X, ∑ y ∈ Y, Real.exp (-c * (∑ i, |((x i - y i : ℤ) : ℝ)|) /
                  Real.log (Real.exp 1 + ∑ i, |((x i - y i : ℤ) : ℝ)|) ^ 2))) :=
  sorry

end StandardForms.SpectralFlow
