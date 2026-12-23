import Canon.Other.Proofs.Lemmas.TQFT.Bordism.Basic
import Canon.Other.Proofs.Lemmas.TQFT.LinkedBordism.Transport
import Canon.Other.Proofs.Lemmas.TQFT.LinkedBordism.Weights

/-!
# Gluing of linked bordisms is associative up to equivalence
-/

noncomputable section

open Set Filter Function
open scoped Manifold ContDiff Topology

namespace Canon.LinkedBordism

variable {S T U R : ExtendedSurface}

/-- Gluing linked bordisms is associative up to equivalence. -/
theorem comp_assoc (M : LinkedBordism S T) (N : LinkedBordism T U) (P : LinkedBordism U R) :
    ((M.comp N).comp P).IsEquivalent (M.comp (N.comp P)) := by
  let G₁ := M.bordism.gluing N.bordism
  let G₂ := N.bordism.gluing P.bordism
  let G := (M.bordism.comp N.bordism).gluing P.bordism
  let G' := M.bordism.gluing (N.bordism.comp P.bordism)
  have hA : Manifold.CollarGluing.AssocData G₁ G₂ G G' :=
    ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, N.bordism.disjoint_collars⟩
  let Φ : ((M.comp N).comp P).bordism.carrier ≃ₘ^∞⟮collarModel 2, collarModel 2⟯
      (M.comp (N.comp P)).bordism.carrier := hA.diffeomorph
  have hd : MDifferentiable (collarModel 2) (collarModel 2) Φ := Φ.mdifferentiable (by simp)
  refine isEquivalent_of_support_eq
    (WeightedBordism.weight_comp_assoc M.toWeightedBordism N.toWeightedBordism P.toWeightedBordism)
    Φ
    (hA.isOrientationPreserving_diffeomorph
      (a₁ := M.bordism.isOrientationPreserving_gluing₁ N.bordism)
      (a₂ := M.bordism.isOrientationReversing_gluing₂ N.bordism)
      (b₁ := N.bordism.isOrientationPreserving_gluing₁ P.bordism)
      (b₂ := N.bordism.isOrientationReversing_gluing₂ P.bordism)
      (d₁ := (M.bordism.comp N.bordism).isOrientationPreserving_gluing₁ P.bordism)
      (d₂ := (M.bordism.comp N.bordism).isOrientationReversing_gluing₂ P.bordism)
      (e₁ := M.bordism.isOrientationPreserving_gluing₁ (N.bordism.comp P.bordism))
      (e₂ := M.bordism.isOrientationReversing_gluing₂ (N.bordism.comp P.bordism)))
    (fun _ => Eventually.of_forall fun _ => rfl) (fun _ => Eventually.of_forall fun _ => rfl) ?_
  have hl : ∀ x, (collarModel 2).IsInteriorPoint x →
      MDifferentiableAt (collarModel 2) (collarModel 2)
        (Φ ∘ ((M.comp N).bordism.gluing P.bordism).inl) x := fun x hx =>
    (hd _).comp x ((isLocalDiffeomorphAt_inl _ _ hx).mdifferentiableAt (by simp))
  have hr : ∀ x, (collarModel 2).IsInteriorPoint x →
      MDifferentiableAt (collarModel 2) (collarModel 2)
        (M.bordism.gluing (N.bordism.comp P.bordism)).inr x := fun x hx =>
    (isLocalDiffeomorphAt_inr M.bordism _ hx).mdifferentiableAt (by simp)
  rw [image_support_comp (M.comp N) P fun x _ => hd x, image_support_comp M N hl,
    support_comp M (N.comp P), union_assoc]
  congr 1
  exact (image_support_comp N P hr).symm

end Canon.LinkedBordism

end
