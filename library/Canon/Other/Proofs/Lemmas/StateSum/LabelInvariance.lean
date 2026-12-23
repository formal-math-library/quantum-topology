import Canon.Other.Proofs.Lemmas.Category.Pivotal
import Canon.Other.Proofs.Lemmas.StateSum.Multilinear
import Canon.Other.Proofs.Lemmas.StateSum.SimpleFamily

/-!
# Invariance of the state sum under isomorphisms of the labels

The simplicial invariant only depends on the isomorphism classes of the labels (Proposition 3.3 of
Barrett and Westbury), and hence the state sum does not depend on the chosen simple objects.
-/

open CategoryTheory MonoidalCategory

namespace Canon.StateSum

universe w v u t i

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [RightRigidCategory C] [PivotalCategory C]

section Tetrahedron

variable {a b c d e f a' b' c' d' e' f' : C} (φa : a ≅ a') (φb : b ≅ b') (φc : c ≅ c')
  (φd : d ≅ d') (φe : e ≅ e') (φf : f ≅ f')

/-- The functional of a positive tetrahedron is natural in its six labels. -/
theorem tetrahedronPos_congr [MonoidalPreadditive C] [MonoidalLinear k C]
    [IsFiniteSemisimpleSpherical k C] (β : triangleSpace d f b) (δ : triangleSpace c b a)
    (α : dualTriangleSpace d e c) (γ : dualTriangleSpace e f a) :
    tetrahedronPos k (φf.inv ≫ β ≫ (φd.hom ⊗ₘ φb.hom)) (φb.inv ≫ δ ≫ (φc.hom ⊗ₘ φa.hom))
      ((φd.inv ⊗ₘ φc.inv) ≫ α ≫ φe.hom) ((φe.inv ⊗ₘ φa.inv) ≫ γ ≫ φf.hom) =
    tetrahedronPos k β δ α γ := by
  unfold tetrahedronPos
  have h : (φf.inv ≫ β ≫ (φd.hom ⊗ₘ φb.hom)) ≫ d' ◁ (φb.inv ≫ δ ≫ (φc.hom ⊗ₘ φa.hom)) ≫
      (α_ d' c' a').inv ≫ ((φd.inv ⊗ₘ φc.inv) ≫ α ≫ φe.hom) ▷ a' ≫
      (φe.inv ⊗ₘ φa.inv) ≫ γ ≫ φf.hom =
      φf.inv ≫ (β ≫ d ◁ δ ≫ (α_ d c a).inv ≫ α ▷ a ≫ γ) ≫ φf.hom := by
    simp only [← id_tensorHom, ← tensorHom_id, Category.assoc, tensorHom_comp_tensorHom_assoc,
      Category.comp_id, Category.id_comp, Iso.hom_inv_id_assoc]
    rw [show (φd.hom ⊗ₘ δ ≫ (φc.hom ⊗ₘ φa.hom)) =
      (𝟙 d ⊗ₘ δ) ≫ (φd.hom ⊗ₘ (φc.hom ⊗ₘ φa.hom)) by
        rw [tensorHom_comp_tensorHom, Category.id_comp]]
    rw [Category.assoc, associator_inv_naturality_assoc, tensorHom_comp_tensorHom_assoc,
      tensorHom_comp_tensorHom_assoc]
    simp
  rw [h, catTrace_comp_comm]
  simp

/-- The functional of a negative tetrahedron is natural in its six labels. -/
theorem tetrahedronNeg_congr [MonoidalPreadditive C] [MonoidalLinear k C]
    [IsFiniteSemisimpleSpherical k C] (α : triangleSpace d e c) (γ : triangleSpace e f a)
    (β : dualTriangleSpace d f b) (δ : dualTriangleSpace c b a) :
    tetrahedronNeg k (φe.inv ≫ α ≫ (φd.hom ⊗ₘ φc.hom)) (φf.inv ≫ γ ≫ (φe.hom ⊗ₘ φa.hom))
      ((φd.inv ⊗ₘ φb.inv) ≫ β ≫ φf.hom) ((φc.inv ⊗ₘ φa.inv) ≫ δ ≫ φb.hom) =
    tetrahedronNeg k α γ β δ := by
  unfold tetrahedronNeg
  have h : (φf.inv ≫ γ ≫ (φe.hom ⊗ₘ φa.hom)) ≫ (φe.inv ≫ α ≫ (φd.hom ⊗ₘ φc.hom)) ▷ a' ≫
      (α_ d' c' a').hom ≫ d' ◁ ((φc.inv ⊗ₘ φa.inv) ≫ δ ≫ φb.hom) ≫
      (φd.inv ⊗ₘ φb.inv) ≫ β ≫ φf.hom =
      φf.inv ≫ (γ ≫ α ▷ a ≫ (α_ d c a).hom ≫ d ◁ δ ≫ β) ≫ φf.hom := by
    simp only [← id_tensorHom, ← tensorHom_id, Category.assoc, tensorHom_comp_tensorHom_assoc,
      Category.comp_id, Category.id_comp, Iso.hom_inv_id_assoc]
    rw [show (α ≫ (φd.hom ⊗ₘ φc.hom) ⊗ₘ φa.hom) =
      (α ⊗ₘ 𝟙 a) ≫ ((φd.hom ⊗ₘ φc.hom) ⊗ₘ φa.hom) by
        rw [tensorHom_comp_tensorHom, Category.id_comp]]
    rw [Category.assoc, associator_naturality_assoc, tensorHom_comp_tensorHom_assoc,
      tensorHom_comp_tensorHom_assoc]
    simp
  rw [h, catTrace_comp_comm]
  simp

end Tetrahedron

section Invariant

variable [MonoidalPreadditive C] [MonoidalLinear k C] [IsFiniteSemisimpleSpherical k C]
  {V : Type t} [DecidableEq V] [Fintype V] (M : OrientedSingularManifold V)

/-- Replacing the labels by isomorphic ones does not change the simplicial invariant. -/
theorem simplicialInvariant_congr {l l' : M.Simplex 1 → C} (φ : ∀ e, l e ≅ l' e) :
    simplicialInvariant k M l = simplicialInvariant k M l' := by
  classical
  let E : ∀ s, faceSpace M l s ≃ₗ[k] faceSpace M l' s := fun s =>
    Linear.homCongr k (φ (s.edge 0 2 (by decide)))
      (tensorIso (φ (s.edge 1 2 (by decide))) (φ (s.edge 0 1 (by decide))))
  rw [simplicialInvariant_eq_sum k M l fun s => Module.finBasis k (faceSpace M l s),
    simplicialInvariant_eq_sum k M l' fun s => (Module.finBasis k (faceSpace M l s)).map (E s)]
  refine Finset.sum_congr rfl fun j _ => Finset.prod_congr rfl fun τ _ => ?_
  set x := fun s => Module.finBasis k (faceSpace M l s) (j s)
  set y := fun s => pairingDualBasis
    (homTracePairing k (l (s.edge 0 2 (by decide)))
      (l (s.edge 1 2 (by decide)) ⊗ l (s.edge 0 1 (by decide))))
    (homTracePairing_flip_bijective k _ _) (Module.finBasis k (faceSpace M l s)) (j s)
  have hy : (fun s => pairingDualBasis
      (homTracePairing k (l' (s.edge 0 2 (by decide)))
        (l' (s.edge 1 2 (by decide)) ⊗ l' (s.edge 0 1 (by decide))))
      (homTracePairing_flip_bijective k _ _) ((Module.finBasis k (faceSpace M l s)).map (E s))
      (j s)) = fun s => ((φ (s.edge 1 2 (by decide))).inv ⊗ₘ (φ (s.edge 0 1 (by decide))).inv) ≫
        y s ≫ (φ (s.edge 0 2 (by decide))).hom := by
    funext s
    refine (eq_pairingDualBasis _ _ _ _ _ fun i => ?_).symm
    rw [← pairing_pairingDualBasis _ (homTracePairing_flip_bijective k _ _)
      (Module.finBasis k (faceSpace M l s)) i (j s)]
    refine congrArg (endScalar k) ?_
    have h : ((Module.finBasis k (faceSpace M l s)).map (E s) i) ≫
        ((φ (s.edge 1 2 (by decide))).inv ⊗ₘ (φ (s.edge 0 1 (by decide))).inv) ≫
          y s ≫ (φ (s.edge 0 2 (by decide))).hom =
        (φ (s.edge 0 2 (by decide))).inv ≫ (Module.finBasis k (faceSpace M l s) i ≫ y s) ≫
          (φ (s.edge 0 2 (by decide))).hom := by
      simp [E, Module.Basis.map_apply, Linear.homCongr_apply]
    rw [h, catTrace_comp_comm]
    simp [y]
  have hx : (fun s => (Module.finBasis k (faceSpace M l s)).map (E s) (j s)) = fun s =>
      (φ (s.edge 0 2 (by decide))).inv ≫ x s ≫
        ((φ (s.edge 1 2 (by decide))).hom ⊗ₘ (φ (s.edge 0 1 (by decide))).hom) := funext fun s => by
    simp [E, x, Module.Basis.map_apply, Linear.homCongr_apply]
  rw [hx, hy]
  unfold tetrahedronValue
  rcases Int.units_eq_one_or (M.sign τ) with h | h <;> rw [h]
  · rw [if_pos rfl, if_pos rfl]
    exact (tetrahedronPos_congr (φ _) (φ _) (φ _) (φ _) (φ _) (φ _) _ _ _ _).symm
  · rw [if_neg (by decide), if_neg (by decide)]
    exact (tetrahedronNeg_congr (φ _) (φ _) (φ _) (φ _) (φ _) (φ _) _ _ _ _).symm

/-- The state sum does not depend on the choice of representatives of the simple objects. -/
theorem stateSum_eq_of_iso {ι : Type i} [Fintype ι] [DecidableEq ι] {ι' : Type i} [Fintype ι']
    [DecidableEq ι'] {J : ι → C} {J' : ι' → C} (hJ : IsCompleteSimpleFamily k J)
    (hJ' : IsCompleteSimpleFamily k J') (e : ι ≃ ι') (φ : ∀ a, J a ≅ J' (e a)) :
    stateSum k M J hJ = stateSum k M J' hJ' := by
  classical
  have hq : ∀ a, qdim k (J a) = qdim k (J' (e a)) := fun a => by
    rw [qdim, qdim, catDim_congr (φ a)]
  have hd : categoryDimension k J hJ = categoryDimension k J' hJ' :=
    Fintype.sum_equiv e _ _ fun a => by rw [hq]
  rw [stateSum, stateSum, hd]
  refine congrArg _ (Fintype.sum_equiv (Equiv.piCongrRight fun _ => e) _ _ fun j => ?_)
  simp only [Equiv.piCongrRight_apply, Pi.map_apply, ← hq]
  rw [simplicialInvariant_congr M fun s => φ (j s)]

/-- Any two complete families of simple objects give the same state sum. -/
theorem stateSum_eq_of_isCompleteSimpleFamily {ι : Type i} [Fintype ι] [DecidableEq ι]
    {ι' : Type i} [Fintype ι'] [DecidableEq ι'] {J : ι → C} {J' : ι' → C}
    (hJ : IsCompleteSimpleFamily k J) (hJ' : IsCompleteSimpleFamily k J') :
    stateSum k M J hJ = stateSum k M J' hJ' := by
  obtain ⟨e, he⟩ := hJ.exists_equiv hJ'
  exact stateSum_eq_of_iso M hJ hJ' e fun a => (he a).some

end Invariant

end Canon.StateSum
