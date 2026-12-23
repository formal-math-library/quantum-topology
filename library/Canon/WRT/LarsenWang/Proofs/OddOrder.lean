/-
The SO(3) quantum representation at a parameter of odd order acts by mapping cylinders.
-/
import Canon.Lemmas.WRT.SO3Representation
import Canon.WRT.LarsenWang.Proofs.MappingCylinder

/-!
# The `SO(3)` quantum representation at a parameter of odd order

If `A` has the order `2r` with `r` odd, then `-A` has the order `r`.  The spaces of a Heegaard
splitting at `A` and at `-A` are isomorphic so that the vectors of links correspond up to signs.
Under this isomorphism the `SO(3)` quantum representation at `-A` is the action by the operators of
mapping cylinders at `A`.

## Main results

* `WRT.exists_isSO3Representation_neg_iff_isBHMVRepresentation`: the action by mapping cylinders.
-/

noncomputable section

open FurtherNotions Skein
open scoped Manifold ContDiff

namespace WRT

/-- **The `SO(3)` representation at order `r` is the one by mapping cylinders.**  Let `r ≥ 3` be odd
and `A` a primitive `2r`-th root of unity.  An isomorphism of the spaces at `A` and `-A`, under which
the vectors of links correspond up to signs, takes the action by the operators of mapping cylinders
at `A` to the `SO(3)` representation at `-A`. -/
theorem exists_isSO3Representation_neg_iff_isBHMVRepresentation {S : Type} [TopologicalSpace S]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) ∞ S] [T2Space S]
    {o : Manifold.Orientation (𝓡 2) S} {g : ℕ} (s : HeegaardSplitting o g) {r : ℕ} (hr : Odd r)
    (h3 : 3 ≤ r) {A : ℂˣ} (hA : IsPrimitiveRoot A (2 * r)) :
    ∃ σ : BHMVSpace s ℂ A ≃ₗ[ℂ] BHMVSpace s ℂ (-A),
      (∀ L, ∃ u : ℤˣ, σ (BHMVSpace.ofLink s ℂ A L) =
        ((u : ℤ) : ℂ) • BHMVSpace.ofLink s ℂ (-A) L) ∧
      ∀ ρ' : Surface.Mod o (∅ : Set S) →* (BHMVSpace s ℂ (-A) ≃ₗ[ℂ] BHMVSpace s ℂ (-A)) ⧸
          Subgroup.center (BHMVSpace s ℂ (-A) ≃ₗ[ℂ] BHMVSpace s ℂ (-A)),
        IsSO3Representation s r (-A) ρ' ↔ ∃ ρ, IsBHMVRepresentation s r A ρ ∧
          ∀ φ (T : BHMVSpace s ℂ A ≃ₗ[ℂ] BHMVSpace s ℂ A),
            QuotientGroup.mk ((σ.symm.trans T).trans σ) = ρ' φ ↔ QuotientGroup.mk T = ρ φ := by
  obtain ⟨σ, hL, hσ⟩ := exists_linearEquiv_carriesColouredCurves_neg s A
  refine ⟨σ, hL, fun ρ' => ⟨fun h' => ?_, fun ⟨ρ, hρ, h⟩ => ?_⟩⟩
  · obtain ⟨ρ, hρ, -⟩ := QuantumAction.existsUnique_isBHMVRepresentation s h3 hr hA
    have h := (isSO3Representation_iff_isBHMVRepresentation s hr h3 hA).2 hρ
    refine ⟨ρ, hρ, fun φ T => ?_⟩
    obtain ⟨f, rfl⟩ := QuotientGroup.mk_surjective φ
    rw [h'.2.2.2, h.2.2.2, hσ]
  · have h' := (isSO3Representation_iff_isBHMVRepresentation s hr h3 hA).2 hρ
    refine ⟨hr, h3, by rw [neg_sq]; exact h'.2.2.1, fun f T => ?_⟩
    obtain ⟨T, rfl⟩ : ∃ T', (σ.symm.trans T').trans σ = T :=
      ⟨(σ.trans T).trans σ.symm, by ext; simp⟩
    rw [h, h'.2.2.2, hσ]

end WRT

end
