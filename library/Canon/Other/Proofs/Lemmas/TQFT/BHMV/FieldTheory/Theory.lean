import Canon.Other.Proofs.Lemmas.TQFT.BHMV.FieldTheory.Tensor
import Canon.Other.Proofs.TQFT.Weighted.FieldTheory

/-!
# The field theory of the universal construction

An invariant of classes of closed linked bordisms that multiplies under gluing and side by side
placement, with finite spaces spanned on disjoint unions by side by side bordisms, gives a field
theory in which a bordism composes vectors.
-/

noncomputable section

open scoped Manifold ContDiff TensorProduct

namespace Canon.bhmvSpace

variable {θ : LinkedBordism ExtendedSurface.empty ExtendedSurface.empty → ℂ}
  (hθ : ∀ {W W' : LinkedBordism ExtendedSurface.empty ExtendedSurface.empty},
    W.IsEquivalent W' → θ W = θ W')
  (hmul : ∀ W V : LinkedBordism ExtendedSurface.empty ExtendedSurface.empty,
    θ (W.comp V) = θ W * θ V)
  (hone : θ (LinkedBordism.cylinder
    (Diffeomorph.refl (𝓡 2) ExtendedSurface.empty.surface.carrier ∞)
    (isOrientationPreserving_id ExtendedSurface.empty.surface.orientation)) = 1)
  (hfinite : ∀ S, Module.Finite ℂ (bhmvSpace θ S))
  (hspan : ∀ P Q : ExtendedSurface,
    Submodule.span ℂ (Set.range fun z :
        LinkedBordism ExtendedSurface.empty P × LinkedBordism ExtendedSurface.empty Q =>
      vector θ (z.1.join z.2)) = ⊤)

include hθ hmul hone hfinite hspan in
/-- The universal construction is a field theory in which a bordism composes vectors, closed
bordisms go to their invariant and products are bordisms side by side. -/
theorem exists_fieldTheory : ∃ F : LinkedFieldTheory ℂ (bhmvSpace θ),
    (∀ {S T} (M : LinkedBordism S T) (x : LinkedBordism ExtendedSurface.empty S),
      F.map M (vector θ x) = vector θ (x.comp M)) ∧
    (∀ W, F.unit (vector θ W) = θ W) ∧
    (∀ {S} (x : LinkedBordism ExtendedSurface.empty S),
      F.map x (F.unit.symm 1) = vector θ x) ∧
    (∀ {S S'} (x : LinkedBordism ExtendedSurface.empty S)
      (y : LinkedBordism ExtendedSurface.empty S'),
      F.tensor S S' (vector θ x ⊗ₜ vector θ y) = vector θ (x.join y)) := by
  let tens := tensorEquiv hθ hmul hspan
  have ht : ∀ {S S'} (x : LinkedBordism ExtendedSurface.empty S)
      (y : LinkedBordism ExtendedSurface.empty S'),
      tens S S' (vector θ x ⊗ₜ vector θ y) = vector θ (x.join y) :=
    fun x y => tensorEquiv_vector hθ hmul hspan x y
  refine ⟨{
    finite := hfinite
    map := map hθ
    map_congr := fun h => map_congr hθ h
    map_comp := map_comp hθ
    map_id := map_id hθ
    tensor := tens
    unit := unitEquiv hmul hone
    map_sum := fun M M' => ?_
    map_sumComm := fun S S' v w => ?_
    map_sumAssoc := fun S S' S'' u v w => ?_
    map_sumEmpty := fun S v w => ?_ }, fun M x => map_vector hθ M x,
    unitEquiv_vector hmul hone, fun x => ?_, fun x y => ht x y⟩
  · refine TensorProduct.ext (hom_ext fun x => hom_ext fun y => ?_)
    simp only [LinearMap.compr₂ₛₗ_apply, TensorProduct.mk_apply, LinearMap.comp_apply,
      LinearEquiv.coe_coe, TensorProduct.map_tmul, map_vector, ht]
    exact vector_congr hθ (x.join_comp_sum y M M')
  · induction v using induction_vector with
    | zero => simp
    | add a b ha hb => simp only [TensorProduct.add_tmul, TensorProduct.tmul_add, map_add, ha, hb]
    | smul c a ha => simp only [← TensorProduct.smul_tmul', TensorProduct.tmul_smul, map_smul, ha]
    | h x => induction w using induction_vector with
      | zero => simp
      | add a b ha hb => simp only [TensorProduct.add_tmul, TensorProduct.tmul_add, map_add, ha, hb]
      | smul c a ha => simp only [← TensorProduct.smul_tmul', TensorProduct.tmul_smul, map_smul, ha]
      | h y =>
        rw [ht, ht, map_vector]
        exact vector_congr hθ (x.join_comp_sumComm y)
  · induction u using induction_vector with
    | zero => simp
    | add a b ha hb => simp only [TensorProduct.add_tmul, map_add, ha, hb]
    | smul c a ha => simp only [← TensorProduct.smul_tmul', map_smul, ha]
    | h x => induction v using induction_vector with
      | zero => simp
      | add a b ha hb => simp only [TensorProduct.add_tmul, TensorProduct.tmul_add, map_add, ha, hb]
      | smul c a ha => simp only [← TensorProduct.smul_tmul', TensorProduct.tmul_smul, map_smul, ha]
      | h y => induction w using induction_vector with
        | zero => simp
        | add a b ha hb => simp only [TensorProduct.tmul_add, map_add, ha, hb]
        | smul c a ha => simp only [TensorProduct.tmul_smul, map_smul, ha]
        | h z =>
          rw [ht, ht, ht, ht, map_vector]
          exact vector_congr hθ (x.join_comp_sumAssoc y z)
  · induction v using induction_vector with
    | zero => simp
    | add a b ha hb => simp only [TensorProduct.add_tmul, map_add, smul_add, ha, hb]
    | smul c a ha => simp only [← TensorProduct.smul_tmul', map_smul, ha, smul_comm c]
    | h x =>
      have hw : w = unitEquiv hmul hone w • vector θ (LinkedBordism.cylinder
          (Diffeomorph.refl (𝓡 2) ExtendedSurface.empty.surface.carrier ∞)
          (isOrientationPreserving_id ExtendedSurface.empty.surface.orientation)) := by
        apply (unitEquiv hmul hone).injective
        rw [map_smul, unitEquiv_vector, hone, smul_eq_mul, mul_one]
      conv_lhs => rw [hw, TensorProduct.tmul_smul, map_smul, map_smul, ht, map_vector]
      exact congrArg _ (vector_congr hθ x.join_comp_sumEmpty)
  · show map hθ x ((unitEquiv hmul hone).symm 1) = _
    rw [unitEquiv_symm_one, map_vector]
    exact vector_congr hθ x.cylinder_refl_comp

end Canon.bhmvSpace

end
