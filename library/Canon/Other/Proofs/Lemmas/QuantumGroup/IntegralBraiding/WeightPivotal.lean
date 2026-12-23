import Canon.Other.Proofs.Category.Pivotal
import Canon.Other.Proofs.Lemmas.Category.Pivotal
import Canon.Other.Proofs.Lemmas.QuantumGroup.CartanBraiding

/-!
# The pivotal structures of weight representations

A character of the lattice that takes the value `q_i ^ 2` on each simple root acts on weight
representations by a grouplike operator that implements the square of the antipode. Followed by the
identification of a free module of finite rank with its double dual it is a pivotal structure.

## Main definitions

* `Canon.WeightRepresentation.pivotalOfCharacter`: the pivotal structure of such a character.
-/

open scoped TensorProduct
open CategoryTheory MonoidalCategory ExactPairing

noncomputable section

namespace Canon

universe u v w

variable {I : Type w} {D : CartanDatum I} {X : Type v} [AddCommGroup X] {R : RootDatum D X}
  {S : Type u} [CommRing S] {q : Sˣ}

/-- The evaluation of the tensor product of two pairings, with the associators written out. -/
theorem tensorPairing_evaluation {C : Type*} [Category* C] [MonoidalCategory C] {A A' B B' : C}
    [ExactPairing A A'] [ExactPairing B B'] :
    @ExactPairing.evaluation _ _ _ (A ⊗ B) (B' ⊗ A') ExactPairing.tensor =
      (α_ _ _ _).hom ≫ B' ◁ ((α_ _ _ _).inv ≫ ε_ A A' ▷ B ≫ (λ_ B).hom) ≫ ε_ B B' := by
  change (𝟙 _ ⊗≫ B' ◁ (ε_ A A' ▷ B) ⊗≫ ε_ B B') = _
  monoidal

namespace WeightRepresentation

variable {g : X → Sˣ}

/-- The weight scalar of a character of units is invertible. -/
def characterEquiv (V : WeightRepresentation R q) (g : X → Sˣ) : V.space ≃ₗ[S] V.space :=
  LinearEquiv.ofLinearMap (V.weightScalar fun μ => (g μ : S))
    (V.weightScalar fun μ => (((g μ)⁻¹ : Sˣ) : S))
    (V.ext_weight fun μ v hv => by simp [V.weightScalar_apply _ hv, smul_smul])
    (V.ext_weight fun μ v hv => by simp [V.weightScalar_apply _ hv, smul_smul])

/-- The character acts on a weight by its value. -/
lemma characterEquiv_apply (V : WeightRepresentation R q) (g : X → Sˣ) {μ : X} {v : V.space}
    (hv : v ∈ V.weightSpace μ) : V.characterEquiv g v = (g μ : S) • v :=
  V.weightScalar_apply _ hv

/-- A vector after a character, as a functional on the dual. -/
def bidualEquiv (V : WeightRepresentation R q) (g : X → Sˣ) :
    V.space ≃ₗ[S] V.dual.dual.space :=
  V.characterEquiv g ≪≫ₗ Module.evalEquiv S V.space

/-- The value of a vector, seen in the double dual, on a functional. -/
lemma bidualEquiv_apply (V : WeightRepresentation R q) (g : X → Sˣ) (v : V.space)
    (φ : Module.Dual S V.space) :
    DFunLike.coe (F := Module.Dual S (Module.Dual S V.space)) (V.bidualEquiv g v) φ =
      φ (V.characterEquiv g v) := rfl

/-- The map to the double dual preserves weights. -/
lemma bidualEquiv_mem (V : WeightRepresentation R q) (g : X → Sˣ) (μ : X) :
    ∀ v ∈ V.weightSpace μ, V.bidualEquiv g v ∈ V.dual.dual.weightSpace μ := fun v hv =>
  V.dual.mem_dualWeightSpace.2 fun ν hν φ hφ => by
    refine (V.bidualEquiv_apply g v φ).trans ?_
    rw [V.characterEquiv_apply g hv, map_smul,
      V.mem_dualWeightSpace.1 hφ μ (fun e => hν (by rw [e, neg_neg])) v hv, smul_zero]

/-- The isomorphism of a weight representation with its double dual given by a character with
value `q_i ^ 2` on the simple roots. -/
def bidualIso (hl : ∀ μ μ', g (μ + μ') = g μ * g μ')
    (hg : ∀ i, g (R.root i) = KValue R q i (R.root i)) (V : WeightRepresentation R q) :
    V ≅ V.dual.dual :=
  isoOfLinearEquiv (W := V.dual.dual) (V.bidualEquiv g) (V.bidualEquiv_mem g)
    (fun μ w hw => by
      set v := (V.bidualEquiv g).symm w with hv
      suffices h : V.weightProj μ v = v by rw [← h]; exact V.weightProj_mem μ v
      refine (V.bidualEquiv g).injective ?_
      rw [hv, LinearEquiv.apply_symm_apply, ← hv]
      conv_rhs => rw [← V.dual.dual.weightProj_self hw]
      rw [show w = V.bidualEquiv g v by rw [hv, LinearEquiv.apply_symm_apply]]
      refine LinearMap.congr_fun (f := (V.bidualEquiv g).toLinearMap ∘ₗ V.weightProj μ)
        (g := V.dual.dual.weightProj μ ∘ₗ (V.bidualEquiv g).toLinearMap)
        (V.ext_weight fun ν z hz => ?_) v
      rcases eq_or_ne ν μ with rfl | hν
      · simp [V.weightProj_self hz,
          V.dual.dual.weightProj_self (V.bidualEquiv_mem g ν z hz)]
      · simp [V.weightProj_ne hν hz,
          V.dual.dual.weightProj_ne hν (V.bidualEquiv_mem g ν z hz)])
    (fun i v => by
      refine LinearMap.congr_fun (f := (V.bidualEquiv g).toLinearMap ∘ₗ V.E i)
        (g := V.dual.dual.E i ∘ₗ (V.bidualEquiv g).toLinearMap)
        (V.ext_weight fun μ z hz => LinearMap.ext fun φ => ?_) v
      change φ (V.characterEquiv g (V.E i z)) =
        DFunLike.coe (F := Module.Dual S (Module.Dual S V.space)) (V.bidualEquiv g z)
          (-(V.dualE i (V.dual.Kinv i φ)))
      rw [V.characterEquiv_apply g (V.E_mem i μ z hz), bidualEquiv_apply,
        V.characterEquiv_apply g hz, V.dual_Kinv]
      have e : g (μ + R.root i) = g μ * (KValue R q i μ)⁻¹ * KValue R q i (μ + R.root i) := by
        rw [hl, hg, KValue_add, mul_assoc, inv_mul_cancel_left]
      rw [e]
      simp only [dualE, LinearMap.neg_apply, LinearMap.dualMap_apply, Module.End.mul_apply,
        map_neg, map_smul, V.Kinv_apply i hz, V.K_apply i (V.E_mem i μ z hz), smul_eq_mul,
        Units.val_mul]
      ring)
    (fun i v => by
      refine LinearMap.congr_fun (f := (V.bidualEquiv g).toLinearMap ∘ₗ V.F i)
        (g := V.dual.dual.F i ∘ₗ (V.bidualEquiv g).toLinearMap)
        (V.ext_weight fun μ z hz => LinearMap.ext fun φ => ?_) v
      change φ (V.characterEquiv g (V.F i z)) =
        DFunLike.coe (F := Module.Dual S (Module.Dual S V.space)) (V.bidualEquiv g z)
          (-(V.dual.K i (V.dualF i φ)))
      have e : g (μ - R.root i) = g μ * (KValue R q i μ)⁻¹ * KValue R q i (μ - R.root i) := by
        have hμ : g μ = g (μ - R.root i) * KValue R q i (R.root i) := by
          rw [← hg, ← hl, sub_add_cancel]
        rw [hμ, sub_eq_add_neg μ, KValue_add, KValue_neg, ← mul_assoc, inv_mul_cancel_right,
          mul_inv_cancel_right]
      rw [V.characterEquiv_apply g (V.F_mem i μ z hz), bidualEquiv_apply,
        V.characterEquiv_apply g hz, V.dual_K]
      rw [e]
      simp only [dualF, LinearMap.neg_apply, LinearMap.dualMap_apply, Module.End.mul_apply,
        map_neg, map_smul, V.Kinv_apply i hz, V.K_apply i (V.F_mem i μ z hz), smul_eq_mul,
        Units.val_mul]
      ring)

/-- On a vector of weight `μ` the isomorphism is `g μ` times evaluation. -/
lemma bidualIso_apply (hl : ∀ μ μ', g (μ + μ') = g μ * g μ')
    (hg : ∀ i, g (R.root i) = KValue R q i (R.root i)) (V : WeightRepresentation R q) {μ : X}
    {v : V.space} (hv : v ∈ V.weightSpace μ) (φ : Module.Dual S V.space) :
    DFunLike.coe (F := Module.Dual S (Module.Dual S V.space))
      ((bidualIso hl hg V).hom.toLinearMap v) φ = (g μ : S) * φ v := by
  show φ (V.characterEquiv g v) = _
  rw [V.characterEquiv_apply g hv, map_smul, smul_eq_mul]

variable (R q) in
/-- The pivotal structure of a character of the lattice with value `q_i ^ 2` on the simple
roots. -/
@[implicit_reducible]
def pivotalOfCharacter (hl : ∀ μ μ', g (μ + μ') = g μ * g μ')
    (hg : ∀ i, g (R.root i) = KValue R q i (R.root i)) :
    PivotalCategory (WeightRepresentation R q) where
  pivotalIso := bidualIso hl hg
  pivotalIso_naturality {V W} f := hom_ext (V.ext_weight fun μ v hv => by
    refine LinearMap.ext fun (φ : Module.Dual S W.space) => ?_
    change DFunLike.coe (F := Module.Dual S (Module.Dual S W.space))
        ((bidualIso hl hg W).hom.toLinearMap (f.toLinearMap v)) φ =
      DFunLike.coe (F := Module.Dual S (Module.Dual S W.space))
        ((fᘁ)ᘁ.toLinearMap ((bidualIso hl hg V).hom.toLinearMap v)) φ
    rw [bidualIso_apply hl hg W (f.map_mem μ v hv), rightAdjointMate_apply]
    refine (?_ : _ = _).trans (bidualIso_apply hl hg V hv _).symm
    rw [rightAdjointMate_apply])
  pivotalIso_tensor V W := by
    rw [← Iso.eq_comp_inv]
    apply hom_rightDual_ext (X := (V ⊗ W)ᘁ)
    simp only [doubleDualTensorIso, rightDualMapIso, Iso.trans_inv, Iso.symm_inv,
      comp_whiskerRight, Category.assoc, rightAdjointMate_comp_evaluation]
    rw [← whisker_exchange_assoc, ← whisker_exchange_assoc,
      rightDualTensorIso_inv_comp_evaluation]
    refine hom_ext (TensorProduct.ext (V.ext_tensor W fun μ ν v hv w hw =>
      LinearMap.ext fun φ => ?_))
    change DFunLike.coe (F := Module.Dual S (Module.Dual S (V.space ⊗[S] W.space)))
        ((bidualIso hl hg (V ⊗ W)).hom.toLinearMap (v ⊗ₜ[S] w)) φ =
      (ε_ ((Wᘁ : WeightRepresentation R q) ⊗ (Vᘁ : WeightRepresentation R q))
        (((Vᘁ)ᘁ : WeightRepresentation R q) ⊗ ((Wᘁ)ᘁ : WeightRepresentation R q))).toLinearMap
        (((bidualIso hl hg V).hom.toLinearMap v ⊗ₜ[S] (bidualIso hl hg W).hom.toLinearMap w) ⊗ₜ[S]
          (rightDualTensorIso V W).hom.toLinearMap φ)
    rw [bidualIso_apply hl hg (V ⊗ W) (V.tmul_mem_tensorWeightSpace W hv hw) φ]
    refine ((congrArg ((g (μ + ν) : S) * ·) (congrArg
      (fun m : ((V ⊗ W)ᘁ : WeightRepresentation R q) ⊗ (V ⊗ W) ⟶
        𝟙_ (WeightRepresentation R q) => m.toLinearMap (φ ⊗ₜ[S] (v ⊗ₜ[S] w)))
      (rightDualTensorIso_hom_comp_evaluation V W)).symm).trans ?_)
    rw [tensorPairing_evaluation, tensorPairing_evaluation]
    change (g (μ + ν) : S) *
        ((α_ (Wᘁ : WeightRepresentation R q) (Vᘁ : WeightRepresentation R q) (V ⊗ W)).hom ≫
          (Wᘁ : WeightRepresentation R q) ◁ ((α_ _ _ _).inv ≫
            ε_ V (Vᘁ : WeightRepresentation R q) ▷ W ≫ (λ_ W).hom) ≫
          ε_ W (Wᘁ : WeightRepresentation R q)).toLinearMap
            ((rightDualTensorIso V W).hom.toLinearMap φ ⊗ₜ[S] (v ⊗ₜ[S] w)) = _
    generalize (rightDualTensorIso V W).hom.toLinearMap φ = t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul b a =>
      change (g (μ + ν) : S) * DFunLike.coe (F := Module.Dual S W.space) b
          ((DFunLike.coe (F := Module.Dual S V.space) a v) • w) =
        DFunLike.coe (F := Module.Dual S (Module.Dual S V.space))
          ((bidualIso hl hg V).hom.toLinearMap v)
          ((DFunLike.coe (F := Module.Dual S (Module.Dual S W.space))
            ((bidualIso hl hg W).hom.toLinearMap w) b) • a)
      rw [map_smul, map_smul, bidualIso_apply hl hg V hv, bidualIso_apply hl hg W hw, hl,
        Units.val_mul, smul_eq_mul, smul_eq_mul]
      ring
    | add t₁ t₂ h₁ h₂ =>
      rw [TensorProduct.add_tmul, TensorProduct.tmul_add, map_add, map_add, mul_add, h₁, h₂]

end WeightRepresentation

end Canon

end
