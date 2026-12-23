import Canon.Lemmas.LatticeDynamics.TorusGap
import Canon.Quantum.TorusTopologicalOrder.Statements

/-!
# Stability of topological order under quasi-local perturbations: proofs

The proofs of the two theorems of Bravyi, Hastings and Michalakis on commuting projector models on
tori, the case of projections of `LatticeDynamics.exists_uniformGap` and
`LatticeDynamics.exists_groundSplitting_le`.
-/

open LatticeDynamics

namespace Quantum

/-- **Uniform gap stability** (Bravyi, Hastings, Michalakis).

Route: the two steps of Bravyi, Hastings and Michalakis, a unitary to a block diagonal form and
relative boundedness of block diagonal perturbations. Their lemma that such perturbations are
relatively bounded, with its use of TQO-2, is
`LatticeDynamics.exists_compression_of_isTopologicallyOrdered` and
`LatticeDynamics.exists_relBound_decomposition`; their lemma on the spectrum under a relatively
bounded perturbation is `LatticeDynamics.spectral_bands_of_relBound`. Departures: the flow
equations, with their lemmas on linearised block diagonalisation, local decompositions of
commutators and resetting of exponents, are replaced by the quasi-adiabatic evolution along the
gapped segment, as Michalakis and Zwolak later did: its flow is
`LatticeDynamics.exists_segmentFlow`, its locality follows from Lieb–Robinson bounds
(`LatticeDynamics.isSpreading_propagator_of_isQuasiLocal`), the terms carried back commute with the
ground projection (`LatticeDynamics.commute_flowedTerm`,
`LatticeDynamics.exists_flow_decomposition_of_le`), and the gap along the segment is kept by
continuity of the eigenvalues (`LatticeDynamics.exists_bands_of_gap_bootstrap`). The relative bound
is one of quadratic forms in place of squares of operators. -/
theorem torusModel_uniformGapStability_proved (D d r : ℕ) (_hD : 1 ≤ D) (hd : 2 ≤ d) (_hr : 1 ≤ r)
    (α μ : ℝ) (hα : 0 < α) (hμ : 0 < μ) :
    ∃ ε₀ > (0 : ℝ), ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ (L : ℕ) [NeZero L], 2 ≤ L → L₀ ≤ L →
      ∀ Q : (Fin D → ZMod L) → EuclideanSpace ℂ ((Fin D → ZMod L) → Fin d) →L[ℂ]
          EuclideanSpace ℂ ((Fin D → ZMod L) → Fin d),
        ∀ Lstar : ℝ, (L : ℝ) ^ α ≤ Lstar → IsTopologicallyOrdered r Q Lstar (torusBall · r) →
        ∀ V : (Fin D → ZMod L) → ℕ → EuclideanSpace ℂ ((Fin D → ZMod L) → Fin d) →L[ℂ]
            EuclideanSpace ℂ ((Fin D → ZMod L) → Fin d),
          (∀ u, ∀ s ∈ Finset.Icc 1 L, IsSelfAdjoint (V u s) ∧
            support (V u s) ⊆ (torusBall u s : Set (Fin D → ZMod L)) ∧
            ‖V u s‖ ≤ Real.exp (-(μ * s))) →
          ∀ ε : ℝ, |ε| < ε₀ →
            let k := Module.finrank ℂ (localGroundSpace (torusBall · r) Q Finset.univ)
            let H := (∑ u, Q u) + (ε : ℂ) • ∑ u, ∑ s ∈ Finset.Icc 1 L, V u s
            k < Fintype.card ((Fin D → ZMod L) → Fin d) ∧
              ∀ i j : Fin (Fintype.card ((Fin D → ZMod L) → Fin d)),
                (i : ℕ) + 1 = k → (j : ℕ) = k →
                1 - C * |ε| ≤ energyLevel H j - energyLevel H i ∧
                  (|ε| ≤ 1 / (2 * C) → 1 / 2 ≤ energyLevel H j - energyLevel H i) := by
  obtain ⟨ε₀, hε₀, C, hC, L₀, h⟩ := exists_uniformGap D d r hd α μ 1 hα hμ
  exact ⟨ε₀, hε₀, C, hC, L₀, fun L _ hL hLL Q Lstar hLs hT => h L hL hLL Q Q Lstar hLs hT
    (fun u => ⟨rfl, le_rfl, norm_projection_le_one (hT.1.isStarProjection u),
      hT.1.support_subset u⟩) hT.1.commute⟩

/-- **Splitting below every power of the size** (Bravyi, Hastings, Michalakis).

Route: Kitaev states this without proof. The proof is that of Bravyi and Hastings, *A short proof of
stability of topological order under local perturbations*, put together in
`LatticeDynamics.exists_groundSplitting_le`. Their corollary of the two conditions on topological
order is `LatticeDynamics.exists_compression_of_isTopologicallyOrdered`. Their two lemmas on
Lieb–Robinson bounds are `LatticeDynamics.exists_heisenberg_spread` and
`LatticeDynamics.isSpreading_propagator_of_isQuasiLocal`. The exact quasi-adiabatic continuation,
with Lemma 7.1 of Bravyi, Hastings and Michalakis, is `LatticeDynamics.exists_segmentFlow`, and the
filter function of rapid decay that it averages with is `exists_odd_filter_fourier_eq_neg_I_div`;
the terms that it carries back preserve the ground space and stay local
(`LatticeDynamics.commute_flowedTerm`, `LatticeDynamics.isQuasiLocal_flowedTerm_sub`). The step to
locally block diagonal terms and their relative bound is
`LatticeDynamics.exists_relBound_decomposition`, the lemma on the spectrum under a relatively
bounded perturbation `LatticeDynamics.spectral_bands_of_relBound`, and the argument by continuity of
the gap `LatticeDynamics.exists_bands_of_gap_bootstrap`. Departures: the relative bound is one of
quadratic forms in place of squares of operators; the terms of radius beyond the size are added to
the last ball (`LatticeDynamics.exists_sum_range_eq_tsum`); the remainder is taken at an exponent
that beats the number of sites by the wanted power, and small sizes are covered by the Lipschitz
bound `LatticeDynamics.abs_eigenvalues_sub_le`. The flow equations of the longer proof by Bravyi,
Hastings and Michalakis are not used. -/
theorem torusModel_groundSplitting_le_proved (D d r : ℕ) (_hD : 1 ≤ D) (hd : 2 ≤ d) (_hr : 1 ≤ r)
    (μ α c : ℝ) (hμ : 0 < μ) (hα : 0 < α) (hα₁ : α ≤ 1) (hc : 0 < c) :
    ∃ ε₀ > (0 : ℝ), ∀ k : ℕ, ∃ C : ℝ, ∀ (L : ℕ) [NeZero L],
      ∀ Q : (Fin D → ZMod L) → EuclideanSpace ℂ ((Fin D → ZMod L) → Fin d) →L[ℂ]
          EuclideanSpace ℂ ((Fin D → ZMod L) → Fin d),
        ∀ Lstar : ℝ, c * (L : ℝ) ^ α ≤ Lstar →
        IsTopologicallyOrdered r Q (min Lstar ((L : ℝ) - 2 * r)) (torusBall · r) →
          let g := Module.finrank ℂ (localGroundSpace (torusBall · r) Q Finset.univ)
          groundSpace (∑ u, Q u) = localGroundSpace (torusBall · r) Q Finset.univ ∧
          (∀ i : Fin (Fintype.card ((Fin D → ZMod L) → Fin d)),
            (i : ℕ) = 0 → energyLevel (∑ u, Q u) i = 0) ∧
          ∀ V : (Fin D → ZMod L) → ℕ → EuclideanSpace ℂ ((Fin D → ZMod L) → Fin d) →L[ℂ]
              EuclideanSpace ℂ ((Fin D → ZMod L) → Fin d),
            (∀ u s, 1 ≤ s → IsSelfAdjoint (V u s) ∧
              support (V u s) ⊆ (torusBall u s : Set (Fin D → ZMod L)) ∧
              ‖V u s‖ ≤ Real.exp (-(μ * s))) →
            ∀ ε : ℝ, |ε| < ε₀ →
              let H := (∑ u, Q u) + (ε : ℂ) • ∑ u, ∑' s : ℕ, V u (s + 1)
              ∀ i j : Fin (Fintype.card ((Fin D → ZMod L) → Fin d)),
                (i : ℕ) = 0 → (j : ℕ) + 1 = g →
                energyLevel H j - energyLevel H i ≤ C / (L : ℝ) ^ k := by
  obtain ⟨ε₀, hε₀, h⟩ := exists_groundSplitting_le D d r hd μ α c 1 hμ hα hα₁ hc
  refine ⟨ε₀, hε₀, fun k => ?_⟩
  obtain ⟨C, hC⟩ := h k
  exact ⟨C, fun L _ Q Lstar hLs hT => hC L Q Q Lstar hLs hT
    (fun u => ⟨rfl, le_rfl, norm_projection_le_one (hT.1.isStarProjection u),
      hT.1.support_subset u⟩) hT.1.commute⟩

end Quantum
