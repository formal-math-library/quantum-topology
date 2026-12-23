import Canon.Other.Proofs.Lemmas.StateSum.DouglasReutter

/-!
# The state sum of Crane, Yetter and Kauffman over bases of the maps of the tetrahedra

The two colours and the label of a tetrahedron run together over a basis of the maps from
`acd ⊗ abc` to `bcd ⊗ abd` and its dual under the trace pairing, the dimension of the label
being absorbed. So the state sum is a sum over the labels of the triangles of the networks on
arbitrary dual bases of these maps.

## Main results

* `Canon.StateSum.craneYetterSum_eq_sum_networkValue`
-/

open CategoryTheory MonoidalCategory Module

namespace Canon.StateSum

universe w v u t i j

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [BraidedCategory C] [RibbonCategory C] [IsFiniteSemisimpleSpherical k C] {ι : Type i}
  {J : ι → C} {V : Type t} [DecidableEq V] [Fintype V] {M : OrientedCombinatorialFourManifold V}
  (f : M.Simplex 2 → ι)

variable (k J) in
/-- The product of the networks as a multilinear map of the maps of the tetrahedra. -/
noncomputable def networkMultilinear :
    MultilinearMap k (UpSpace J f) (MultilinearMap k (DownSpace J f) k) where
  toFun U :=
    { toFun := fun D => ∏ ξ, networkValue k J f U D ξ
      map_update_add' := fun D s => (prod_networkValue_linear U D s).2.map_add
      map_update_smul' := fun D s => (prod_networkValue_linear U D s).2.map_smul }
  map_update_add' U s a b := MultilinearMap.ext fun D =>
    (prod_networkValue_linear U D s).1.map_add a b
  map_update_smul' U s c a := MultilinearMap.ext fun D =>
    (prod_networkValue_linear U D s).1.map_smul c a

variable [Fintype ι] [DecidableEq ι]

/-- The maps of a tetrahedron through the labels: the second colour followed by the dual vector of
the first. -/
noncomputable def upBasis (hJ : IsCompleteSimpleFamily k J) (B : VertexBases k J)
    (τ : M.Simplex 3) :
    Basis (ThroughIndex k J (f (τ.triangle 0 2 3 (by decide))) (f (τ.triangle 0 1 2 (by decide)))
      (f (τ.triangle 1 2 3 (by decide))) (f (τ.triangle 0 1 3 (by decide)))) k (UpSpace J f τ) :=
  (throughBasis hJ B _ _ _ _).map (Linear.homCongr k (Iso.refl _) (β_ _ _))

/-- The dual of a map through a label: the first colour followed by the splitting of the second. -/
theorem pairingDualBasis_upBasis (hJ : IsCompleteSimpleFamily k J) (B : VertexBases k J)
    (τ : M.Simplex 3)
    (q : ThroughIndex k J (f (τ.triangle 0 2 3 (by decide))) (f (τ.triangle 0 1 2 (by decide)))
      (f (τ.triangle 1 2 3 (by decide))) (f (τ.triangle 0 1 3 (by decide)))) :
    pairingDualBasis (homTracePairing k _ _) (homTracePairing_flip_bijective k _ _)
        (upBasis f hJ B τ) q =
      B _ _ q.1 q.2.2 ≫ splitting k J B _ _ q.1 q.2.1 := by
  symm
  refine eq_pairingDualBasis _ _ _ _ _ fun p => ?_
  rw [← pairing_pairingDualBasis (homTracePairing k _ _) (homTracePairing_flip_bijective k _ _)
    (throughBasis hJ B _ _ _ _) p q, pairingDualBasis_throughBasis']
  simp only [upBasis, Basis.map_apply, Linear.homCongr_apply, Iso.refl_inv, Category.id_comp]
  change endScalar k (catTrace _) = endScalar k (catTrace _)
  rw [Category.assoc]

/-- The state sum is the sum over the labels of the triangles of the networks, summed over any
bases of the maps of the tetrahedra against their duals. -/
theorem craneYetterSum_eq_sum_networkValue (hJ : IsCompleteSimpleFamily k J)
    (B : VertexBases k J) [Fintype (M.Simplex 2 → ι)]
    {κ : (M.Simplex 2 → ι) → M.Simplex 3 → Type j} [∀ f τ, Fintype (κ f τ)]
    [∀ f τ, DecidableEq (κ f τ)] [∀ f, Fintype (∀ τ, κ f τ)]
    (b : ∀ f τ, Basis (κ f τ) k (UpSpace J f τ)) :
    craneYetterSum k J M B = ∑ f : M.Simplex 2 → ι,
      familyDimension k J ^ ((Fintype.card (M.Simplex 0) : ℤ) - Fintype.card (M.Simplex 1)) *
        (∏ σ, qdim k (J (f σ))) * ∑ p : ∀ τ, κ f τ, ∏ ξ, networkValue k J f
          (fun τ => b f τ (p τ)) (fun τ => pairingDualBasis (homTracePairing k _ _)
            (homTracePairing_flip_bijective k _ _) (b f τ) (p τ)) ξ := by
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
  have hb := (pairingContraction_eq_sum (fun τ => homTracePairing k _ _)
    (fun τ => homTracePairing_flip_bijective k _ _) (networkMultilinear k J f) (b f)).symm.trans
    (pairingContraction_eq_sum (fun τ => homTracePairing k _ _)
      (fun τ => homTracePairing_flip_bijective k _ _) (networkMultilinear k J f)
      (upBasis f hJ B))
  rw [show (∑ p : ∀ τ, κ f τ, ∏ ξ, networkValue k J f (fun τ => b f τ (p τ))
      (fun τ => pairingDualBasis (homTracePairing k _ _) (homTracePairing_flip_bijective k _ _)
        (b f τ) (p τ)) ξ) = _ from Eq.trans (Finset.sum_congr (by ext; simp) fun _ _ => rfl) hb,
    Finset.mul_sum]
  refine Finset.sum_congr (by ext; simp) fun p _ => ?_
  set l : CSBColouring k J M :=
    ⟨f, fun τ => (p τ).1, fun τ => (p τ).2.2, fun τ => (p τ).2.1⟩
  have hy : (fun τ => pairingDualBasis _ (homTracePairing_flip_bijective k _ _)
      (upBasis f hJ B τ) (p τ)) = fun τ => downMap B l τ :=
    funext fun τ => pairingDualBasis_upBasis f hJ B τ (p τ)
  have hx : (fun τ => upBasis f hJ B τ (p τ)) =
      fun τ => (qdim k (J (l.tet τ)))⁻¹ • upMap B l τ := funext fun τ => by
    rw [upBasis, Basis.map_apply, throughBasis_apply', upMap, splitting, Linear.comp_smul,
      smul_smul, inv_mul_cancel₀ (qdim_family_ne_zero hJ _), one_smul]
    simp [Linear.homCongr_apply, l]
  erw [hy, hx]
  rw [MultilinearMap.map_smul_univ (networkMultilinear k J f), smul_apply, smul_eq_mul]
  change colouringWeight B l = _
  rw [colouringWeight]
  simp only [mul_assoc]
  rfl

end Canon.StateSum
