import Canon.Other.Proofs.Lemmas.StateSum.DouglasReutter

/-!
# The action of a state as a contraction of the networks

The action of the canonical associated state is the contraction of the product of the networks
over the trace pairings between the two mapping spaces of each tetrahedron, computed in any
bases, and so is unchanged by isomorphisms of the labels; and the state sum of Crane, Yetter and
Kauffman is the weighted sum of these contractions.
-/

open CategoryTheory MonoidalCategory Module

namespace Canon.StateSum

universe w v u t i

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [BraidedCategory C] [RibbonCategory C] [IsFiniteSemisimpleSpherical k C] {ι : Type i}
  {J : ι → C} {V : Type t} [DecidableEq V] [Fintype V] {M : OrientedCombinatorialFourManifold V}
  (Γ : M.Simplex 2 → ι)

/-- The action of a state in bases of the maps from `acd ⊗ abc` to `bcd ⊗ abd`. -/
theorem tenJAction_eq_sum_networkValue {κ : M.Simplex 3 → Type*} [∀ τ, Fintype (κ τ)]
    [∀ τ, DecidableEq (κ τ)] [Fintype (∀ τ, κ τ)] (b : ∀ τ, Basis (κ τ) k (UpSpace J Γ τ)) :
    tenJAction k J M Γ =
      ∑ j : ∀ τ, κ τ, ∏ μ, networkValue k J Γ (fun τ => b τ (j τ))
        (fun τ => pairingDualBasis (homTracePairing k _ _)
          (homTracePairing_flip_bijective k _ _) (b τ) (j τ)) μ := by
  classical
  let e := fun τ : M.Simplex 3 => Linear.homCongr k
    (Iso.refl (J (Γ (τ.triangle 0 2 3 (by decide))) ⊗ J (Γ (τ.triangle 0 1 2 (by decide)))))
    (β_ (J (Γ (τ.triangle 0 1 3 (by decide)))) (J (Γ (τ.triangle 1 2 3 (by decide))))).symm
  rw [tenJAction, show (fun (x : ∀ τ, PosAssociatorSpace J M Γ τ)
      (y : ∀ τ, NegAssociatorSpace J M Γ τ) => ∏ μ, tenJValue k J M Γ x y μ) =
      fun x y => tenJMultilinear k Γ x y from rfl,
    pairingContraction_eq_sum _ _ (tenJMultilinear k Γ) fun τ => (b τ).map (e τ)]
  refine Finset.sum_congr (by ext; simp) fun j _ => ?_
  refine Finset.prod_congr rfl fun μ _ => ?_
  rw [tenJValue_eq_networkValue]
  congr 1
  · funext τ
    simp [crossedUp, e, Linear.homCongr_apply]
  · funext τ
    rw [crossedDown, ← cancel_epi (β_ _ _).hom, Iso.hom_inv_id_assoc]
    refine (eq_pairingDualBasis (homTracePairing k _ _) (homTracePairing_flip_bijective k _ _)
      ((b τ).map (e τ)) (j τ) _ fun i => ?_).symm
    refine Eq.trans ?_ (pairing_pairingDualBasis (homTracePairing k _ _)
      (homTracePairing_flip_bijective k _ _) (b τ) i (j τ))
    change endScalar k (catTrace _) = endScalar k (catTrace _)
    simp [e, Linear.homCongr_apply]

/-- States with isomorphic labels have the same action. -/
theorem tenJAction_congr {ι' : Type*} {J' : ι' → C} {Γ' : M.Simplex 2 → ι'}
    (φ : ∀ σ, J (Γ σ) ≅ J' (Γ' σ)) : tenJAction k J' M Γ' = tenJAction k J M Γ := by
  classical
  let E : ∀ τ, UpSpace J Γ τ ≃ₗ[k] UpSpace J' Γ' τ := fun τ =>
    Linear.homCongr k (φ (τ.triangle 0 2 3 (by decide)) ⊗ᵢ φ (τ.triangle 0 1 2 (by decide)))
      (φ (τ.triangle 1 2 3 (by decide)) ⊗ᵢ φ (τ.triangle 0 1 3 (by decide)))
  let b := fun τ => Module.finBasis k (UpSpace J Γ τ)
  rw [tenJAction_eq_sum_networkValue Γ b,
    tenJAction_eq_sum_networkValue Γ' fun τ => (b τ).map (E τ)]
  refine Finset.sum_congr rfl fun j _ => Finset.prod_congr rfl fun μ _ => ?_
  have hx : (fun τ => (b τ).map (E τ) (j τ)) = fun τ =>
      Iso.homCongr (φ _ ⊗ᵢ φ _) (φ _ ⊗ᵢ φ _) (b τ (j τ)) :=
    funext fun τ => by simp [E, Linear.homCongr_apply, Iso.homCongr_apply]
  have hy : (fun τ => pairingDualBasis (homTracePairing k _ _)
      (homTracePairing_flip_bijective k _ _) ((b τ).map (E τ)) (j τ)) = fun τ =>
      Iso.homCongr (φ _ ⊗ᵢ φ _) (φ _ ⊗ᵢ φ _) (pairingDualBasis (homTracePairing k _ _)
        (homTracePairing_flip_bijective k _ _) (b τ) (j τ)) := by
    funext τ
    refine (eq_pairingDualBasis _ _ _ _ _ fun i => ?_).symm
    rw [← pairing_pairingDualBasis (homTracePairing k _ _)
      (homTracePairing_flip_bijective k _ _) (b τ) i (j τ)]
    have h : (b τ).map (E τ) i = Iso.homCongr (φ _ ⊗ᵢ φ _) (φ _ ⊗ᵢ φ _) (b τ i) := by
      simp [E, Linear.homCongr_apply, Iso.homCongr_apply]
    change endScalar k (catTrace (_ ≫ _)) = endScalar k (catTrace (_ ≫ _))
    rw [h, ← Iso.homCongr_comp, scalar_catTrace_homCongr]
  erw [hx, hy]
  unfold networkValue
  split_ifs
  · exact fifteenJPos_congr (φ _) (φ _) (φ _) (φ _) (φ _) (φ _) (φ _) (φ _) (φ _) (φ _) _ _ _ _ _
  · exact fifteenJNeg_congr (φ _) (φ _) (φ _) (φ _) (φ _) (φ _) (φ _) (φ _) (φ _) (φ _) _ _ _ _ _

variable [Fintype ι] [DecidableEq ι]

/-- The state sum as a weighted sum over the labels of the triangles of the actions. -/
theorem craneYetterSum_eq_sum_tenJAction (hJ : IsCompleteSimpleFamily k J) (B : VertexBases k J)
    [Fintype (M.Simplex 2 → ι)] :
    craneYetterSum k J M B =
      ∑ f : M.Simplex 2 → ι,
        familyDimension k J ^ ((Fintype.card V : ℤ) - Fintype.card (M.Simplex 1)) *
          (∏ σ, qdim k (J (f σ))) * tenJAction k J M f := by
  classical
  let e : (Σ f : M.Simplex 2 → ι, ∀ τ : M.Simplex 3,
      ThroughIndex k J (f (τ.triangle 0 2 3 (by decide))) (f (τ.triangle 0 1 2 (by decide)))
        (f (τ.triangle 1 2 3 (by decide))) (f (τ.triangle 0 1 3 (by decide)))) ≃
      CSBColouring k J M :=
    { toFun := fun x => ⟨x.1, fun τ => (x.2 τ).1, fun τ => (x.2 τ).2.2, fun τ => (x.2 τ).2.1⟩
      invFun := fun l => ⟨l.face, fun τ => ⟨l.tet τ, l.neg τ, l.pos τ⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [craneYetterSum, ← e.sum_comp, Fintype.sum_sigma]
  refine Finset.sum_congr (by ext; simp) fun f _ => ?_
  rw [tenJAction_eq_sum f hJ B, Finset.mul_sum]
  refine Finset.sum_congr (by ext; simp) fun p _ => ?_
  rw [colouringWeight, card_simplex_zero]
  simp only [e, Equiv.coe_fn_mk]
  ring

end Canon.StateSum
