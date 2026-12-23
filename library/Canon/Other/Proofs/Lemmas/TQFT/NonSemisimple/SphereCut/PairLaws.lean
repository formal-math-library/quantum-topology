import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SphereSum.DoubledValue
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SphereSum.SelfPairValue
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.SphereCut.PairRow

/-!
# The values along the sphere of a pair

## Main results

* `Canon.SphereRow.exists_pair_laws`
-/

noncomputable section

namespace Canon.SphereRow

open UnrolledWeightModule ModifiedTraceConstruction ColouredTriple SlicedTangle
open Skein (RibbonPicture couponPicture radialPlace)
open CategoryTheory Set Metric

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- **The laws of the sphere of the pair.** For some colours of the two coupons and a nonzero
`u`, values multiply by `u` along sums of two triples at the sphere of the pair, and the triple with
the coupons has `η λ u` times the value of its self-sum. -/
theorem exists_pair_laws {r : ℕ} [r.AtLeastTwo] :
    ∃ (f : CouponColour (UnrolledWeightModule r) (pair r).ends [])
      (g : CouponColour (UnrolledWeightModule r) [] (pair r).ends) (u : ℂ), u ≠ 0 ∧
      (∀ {X Y₁ Y₂ : ColouredTriple r} {ψ₁ : E3 → Y₁.manifold.carrier}
      {ψ₂ : E3 → Y₂.manifold.carrier} {e₁ : Y₁.manifold.carrier → X.manifold.carrier}
      {e₂ : Y₂.manifold.carrier → X.manifold.carrier},
      X.IsSphereSum Y₁ Y₂ ψ₁ ψ₂ e₁ e₂ (pair r).ends (radialPlace (pair r).ends.length) →
      (RibbonPicture.ofGraph Y₁.graph).restrict (ψ₁ '' closedBall 0 4) =
        (couponPicture ⟨_, [], f⟩).map ψ₁ →
      (RibbonPicture.ofGraph Y₂.graph).restrict (ψ₂ '' closedBall 0 4) =
        (couponPicture ⟨[], _, g⟩).map ψ₂ →
      ∀ v v₁ v₂, X.IsExtendedCGPInvariant v → Y₁.IsExtendedCGPInvariant v₁ →
        Y₂.IsExtendedCGPInvariant v₂ → v₁ * v₂ = u * v) ∧
      ∀ {X Y : ColouredTriple r} {ψ₁ ψ₂ : E3 → Y.manifold.carrier}
      {e : Y.manifold.carrier → X.manifold.carrier},
      X.IsSelfSum Y ψ₁ ψ₂ e (pair r).ends (radialPlace (pair r).ends.length) →
      (RibbonPicture.ofGraph Y.graph).restrict (ψ₁ '' closedBall 0 4) =
        (couponPicture ⟨_, [], f⟩).map ψ₁ →
      (RibbonPicture.ofGraph Y.graph).restrict (ψ₂ '' closedBall 0 4) =
        (couponPicture ⟨[], _, g⟩).map ψ₂ →
      ∀ v w, X.IsExtendedCGPInvariant v → Y.IsExtendedCGPInvariant w →
        w = cgpEta r * cgpLambda r * u * v := by
  have ha : (0 : ℂ) ∈ typicalParameters r := (Or.inr ⟨0, by simp⟩)
  have hproj : CategoryTheory.Projective (highestWeightModule r 0) :=
    projective_of_iso_typical ha (CategoryTheory.Iso.refl _)
  have hS : rightIdealGeneratedBy (idealGenerator r) (endsObject id (pair r).ends) :=
    (isObjectIdeal_rightIdealGeneratedBy _).endsObject_mem
      ⟨_, List.mem_cons_self, haveI := hproj; generated_of_projective _⟩
  obtain ⟨f, g, -, htr, hsum⟩ := exists_mul_eq_modifiedDim_mul_pair ha
  refine ⟨f, g, _, modifiedDim_ne_zero ha, fun h h₁ h₂ => hsum h h₁ h₂, ?_⟩
  intro X Y ψ₁ ψ₂ e h h₁ h₂ v w hv hw
  rw [← htr hS]
  exact IsSelfSum.value_pair ha h h₁ h₂ hv hw hS

end Canon.SphereRow

end
