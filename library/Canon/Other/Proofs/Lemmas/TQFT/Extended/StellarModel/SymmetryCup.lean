import Canon.Other.Proofs.Lemmas.Category.Bicategory.TwistedAdjunction
import Canon.Other.Proofs.Lemmas.TQFT.Extended.StellarModel.Morse
import Canon.Other.Proofs.Lemmas.TQFT.Extended.StellarModel.Symmetry

/-!
# The compatibility of the symmetry cells with the birth of a circle

When the trace does not see which of two paired elements was flipped, flipping both elbows
exchanges the two factors of a saddle, so the saddle moves past the braiding and the birth of a
circle does not see which of its elbows was twisted.
-/

universe u

namespace Canon.StellarStructure

open CategoryTheory Bicategory Alg2
open Canon.SymmetricMonoidalBicategoryData
open scoped TensorProduct

variable {k : Type u} [CommRing k] {A : Alg2 k} (S : StellarStructure A) (F : FrobeniusTriple k A)
  (hflip : ∀ n m, F.counit (unitPairing S.context (S.flipInv n) m) =
    F.counit (unitPairing S.context n (S.flip m)))
include hflip

set_option backward.isDefEq.respectTransparency false in
/-- Flipping the elbows exchanges the two factors of a saddle. -/
lemma map_saddleFactor_flip (n : space S.context.inv) (m : space S.context.hom) :
    TensorProduct.map (saddleFactor S.context n (S.flip m)) LinearMap.id F.copairing =
      Algebra.TensorProduct.comm k A A
        (TensorProduct.map (saddleFactor S.context (S.flipInv n) m) LinearMap.id F.copairing) := by
  obtain ⟨T, hT⟩ := TensorProduct.exists_finset F.copairing
  have key : ∀ a b : A, F.counit (saddleFactor S.context n (S.flip m) a * b) =
      F.counit (saddleFactor S.context (S.flipInv n) m b * a) := fun a b => by
    rw [saddleFactor_apply, saddleFactor_apply, ← unitPairing_ract, ← unitPairing_ract, hflip,
      flip_ract, flip_lact, ract_lact]
  simp only [hT, map_sum, TensorProduct.map_tmul, LinearMap.id_apply,
    Algebra.TensorProduct.comm_tmul]
  calc ∑ i ∈ T, saddleFactor S.context n (S.flip m) i.1 ⊗ₜ[k] i.2
      = ∑ i ∈ T, (∑ j ∈ T, F.counit (saddleFactor S.context n (S.flip m) i.1 * j.1) • j.2)
          ⊗ₜ[k] i.2 := Finset.sum_congr rfl fun i _ => by rw [F.sum_counit_mul_smul' hT]
    _ = ∑ j ∈ T, j.2 ⊗ₜ[k]
          ∑ i ∈ T, F.counit (saddleFactor S.context (S.flipInv n) m j.1 * i.1) • i.2 := by
        simp only [TensorProduct.sum_tmul, TensorProduct.tmul_sum, TensorProduct.smul_tmul]
        rw [Finset.sum_comm]
        simp only [key]
    _ = _ := Finset.sum_congr rfl fun j _ => by rw [F.sum_counit_mul_smul' hT]

variable (hF : F.IsSymmetric)

set_option maxHeartbeats 1600000 in
set_option backward.isDefEq.respectTransparency false in
/-- The saddle moves past the braiding through the flips of its two elbows. -/
lemma saddleHom_slide :
    S.evTwistIso.hom ▷ coevMor S.context ⊗≫
        braiding A A ◁ saddleHom S.context (F.isBicentralTensor hF) ≫ (ρ_ (braiding A A)).hom =
      evMor S.context ◁ S.coevTwistIso.hom ⊗≫
        saddleHom S.context (F.isBicentralTensor hF) ▷ braiding A A ≫ (λ_ (braiding A A)).hom := by
  refine hom₂_ext fun x => ?_
  induction x using cmk_induction with
  | zero => exact (map_zero _).trans (map_zero _).symm
  | add x y hx hy =>
    exact (map_add _ x y).trans ((congrArg₂ (· + ·) hx hy).trans (map_add _ x y).symm)
  | tmul n m =>
    obtain ⟨n, rfl⟩ := (coevElt S.context).surjective n
    obtain ⟨m, rfl⟩ := (evElt S.context).surjective m
    rw [app_bicategoricalComp, app_bicategoricalComp, app_comp, app_comp, app_whiskerRight_cmk,
      app_whiskerLeft_cmk, app_evTwistIso, app_coevTwistIso]
    refine (congrArg (fun w => app (ρ_ (braiding A A)).hom
      (app (braiding A A ◁ saddleHom S.context (F.isBicentralTensor hF)) w))
      (app_coherence_assoc _ _ _ (coevElt S.context n) (evElt S.context (S.flip m)) _)).trans ?_
    refine Eq.trans ?_ (congrArg (fun w => app (λ_ (braiding A A)).hom
      (app (saddleHom S.context (F.isBicentralTensor hF) ▷ braiding A A) w))
      (app_coherence_assoc' _ _ _ _ (coevElt S.context (S.flipInv n)) (evElt S.context m))).symm
    refine (congrArg (app (ρ_ (braiding A A)).hom) (app_whiskerLeft_cmk _ _ _ _ _)).trans ?_
    refine Eq.trans ?_ (congrArg (app (λ_ (braiding A A)).hom)
      (app_whiskerRight_cmk _ _ _ _ _)).symm
    refine (app_rightUnitor_hom_cmk _ _ _).trans (Eq.trans ?_ (app_leftUnitor_hom_cmk _ _ _).symm)
    refine (congrArg (fun w => lact (braiding A A) w (pt (braiding (B := Alg2 k) A A)))
      (saddleMap_cmk S.context F.copairing n (S.flip m))).trans ?_
    refine Eq.trans ?_ (congrArg (ract (braiding A A) (pt (braiding (B := Alg2 k) A A)))
      (saddleMap_cmk S.context F.copairing (S.flipInv n) m)).symm
    rw [S.map_saddleFactor_flip F hflip, ract_pt]
    rfl

variable (d : Bord2.ElbowCells A A (evMor S.context) (coevMor S.context) (evMor S.context)
  (coevMor S.context))

include hF in
/-- The cup does not see which elbow was twisted. -/
lemma symmetryCup_eq {z : A} (hz : sandwich F.copairing z = 1)
    (hz' : exchangeSandwich F.copairing z = 1)
    (hd : d.saddle.hom = saddleHom S.context (F.isBicentralTensor hF))
    (hc : d.cup = cupHom S.context z) :
    cupHom S.context z ≫ coevMor S.context ◁ S.evTwistIso.hom =
      cupHom S.context z ≫ S.coevTwistIso.hom ▷ evMor S.context ≫
        (α_ (coevMor S.context) (braiding A A) (evMor S.context)).hom := by
  rw [← hc]
  refine BicatTwist.unit_twist_of_slide d.saddle.hom d.cup _ _
    (cupSaddle_eq S.context (F.isBicentralTensor hF) d hd hc hz')
    (cupSaddleEv_eq S.context (F.isBicentralTensor hF) d hd hc hz) ?_
  rw [hd]
  exact S.saddleHom_slide F hflip hF

end Canon.StellarStructure
