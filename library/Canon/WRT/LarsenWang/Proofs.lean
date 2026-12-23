/-
Density of the absolute values of the SO(3) invariants at a prime index.
-/
import Canon.WRT.LarsenWang.Proofs.Connected
import Canon.WRT.LarsenWang.Proofs.Family
import Canon.WRT.LarsenWang.Statements

/-!
# Proof of the density of the absolute values of the SO(3) invariants

The manifolds are surgeries on stars of chains `[a, a⁻¹]` and of single components, on which the
sum over colours has one term.

## Main results

* `WRT.closure_norm_so3Invariant_proved`
-/

open scoped Manifold ContDiff

noncomputable section

namespace WRT

/-- **Density of the absolute values of the SO(3) invariants.**  The absolute values of a family
of surgeries on stars are the products `a β ^ (i + 1) ρ ^ n`, with `β > 1 > ρ > 0` multiplicatively
independent, and these are dense in `[0, ∞)`.

Route: direct. Larsen and Wang take a unitary matrix with a given entry, approximate it by quantum
representations of mapping classes (their Theorem 3), glue handlebodies and add copies of `S² × S¹`.
Departure: Theorem 3 is not used, nor are the value of a Heegaard gluing as an inner product, the
formula for connected sums and the positivity of the Hermitian forms. In their place surgery on
stars of chains is evaluated by Gauss sums (`WRT.SO3Star.exists_family_norm_value`), and the values
are dense (`WRT.SO3Star.Ici_zero_subset_closure`). That the factor of the framing is a phase is
`WRT.SO3Star.norm_bhmvKappa`, and the absolute value is an invariant by
`WRT.SO3Star.exists_unique_isPairValue_empty`. -/
theorem closure_norm_so3Invariant_proved {r : ℕ} (hr : r.Prime) (h5 : 5 ≤ r) {A : ℂˣ}
    (hA : IsPrimitiveRoot A (2 * r))
    (_hpos : ∀ (g : ℕ) (S : Type) [TopologicalSpace S] [T2Space S]
      [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) ∞ S]
      (Sg : Surface.ClosedOriented S g) (s : HeegaardSplitting Sg.orientation g),
      ∃ B, IsBHMVHermitianForm s r A B ∧ ∀ v, v ≠ 0 → 0 < (B v v).re) :
    (∀ (M : Type) [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
      [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
      (oM : Manifold.Orientation (𝓡 3) M),
      (∃ z, IsPairValue r A M oM ∅ z) ∧
        ∀ z z', IsPairValue r A M oM ∅ z → IsPairValue r A M oM ∅ z' → ‖z‖ = ‖z'‖) ∧
    ∀ c : ℝ, 0 < c →
      closure {x : ℝ | ∃ (M : Type) (_ : TopologicalSpace M) (_ : T2Space M) (_ : CompactSpace M)
        (_ : ConnectedSpace M) (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) M)
        (_ : IsManifold (𝓡 3) ∞ M) (oM : Manifold.Orientation (𝓡 3) M) (z : ℂ),
          IsPairValue r A M oM ∅ z ∧ x = c * ‖z‖} = Set.Ici 0 := by
  have := Fact.mk hr
  have hA' : IsPrimitiveRoot (A : ℂ) (2 * r) := IsPrimitiveRoot.coe_units_iff.2 hA
  refine ⟨fun M _ _ _ _ _ _ oM => ?_, fun c hc => subset_antisymm ?_ ?_⟩
  · obtain ⟨z, hz, huniq⟩ := SO3Star.exists_unique_isPairValue_empty (by omega) hA' oM
    exact ⟨⟨z, hz⟩, fun z z' h h' => by rw [huniq z h, huniq z' h']⟩
  · refine closure_minimal ?_ isClosed_Ici
    rintro x ⟨M, _, _, _, _, _, _, oM, z, -, rfl⟩
    exact mul_nonneg hc.le (norm_nonneg z)
  · obtain ⟨a, β, ρ, ha, hβ, hρ0, hρ, hind, hfam⟩ := SO3Star.exists_family_norm_value h5 hA'
    refine (SO3Star.Ici_zero_subset_closure (mul_pos hc ha) hβ hρ0 hρ hind).trans
      (closure_mono ?_)
    rintro x ⟨i, n, rfl⟩
    obtain ⟨M, _, _, _, _, _, _, oM, z, hz, hnorm⟩ := hfam i n
    exact ⟨M, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, oM, z, hz, by rw [hnorm]; ring⟩

end WRT
