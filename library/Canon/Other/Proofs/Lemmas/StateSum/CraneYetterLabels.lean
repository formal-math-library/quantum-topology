import Canon.Other.Proofs.Lemmas.StateSum.CraneYetterBasis
import Canon.Other.Proofs.Lemmas.StateSum.SimpleFamily
import Mathlib.CategoryTheory.HomCongr

/-!
# The state sum of Crane, Yetter and Kauffman and isomorphisms of the labels

The networks are natural in their labels, so the state sum does not depend on the chosen
representatives of the simple objects.
-/

open CategoryTheory MonoidalCategory Module

namespace Canon

namespace StateSum

universe w v u t i

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [BraidedCategory C] [RibbonCategory C] [IsFiniteSemisimpleSpherical k C]

section Naturality

variable {a b c a' b' c' X Y X' Y' : C}

omit [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C] [BraidedCategory C]
  [RibbonCategory C] [IsFiniteSemisimpleSpherical k C] [Preadditive C] [Linear k C] in
theorem whiskerLeft_homCongr (φ : a ≅ a') (e : X ≅ X') (e' : Y ≅ Y') (g : X ⟶ Y) :
    a' ◁ Iso.homCongr e e' g = Iso.homCongr (φ ⊗ᵢ e) (φ ⊗ᵢ e') (a ◁ g) := by
  simp [Iso.homCongr_apply, ← id_tensorHom, tensorHom_comp_tensorHom]

omit [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C] [BraidedCategory C]
  [RibbonCategory C] [IsFiniteSemisimpleSpherical k C] [Preadditive C] [Linear k C] in
theorem whiskerRight_homCongr (φ : a ≅ a') (e : X ≅ X') (e' : Y ≅ Y') (g : X ⟶ Y) :
    Iso.homCongr e e' g ▷ a' = Iso.homCongr (e ⊗ᵢ φ) (e' ⊗ᵢ φ) (g ▷ a) := by
  simp [Iso.homCongr_apply, ← tensorHom_id, tensorHom_comp_tensorHom]

omit [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C] [BraidedCategory C]
  [RibbonCategory C] [IsFiniteSemisimpleSpherical k C] [Preadditive C] [Linear k C] in
theorem associator_homCongr (φ : a ≅ a') (ψ : b ≅ b') (χ : c ≅ c') :
    (α_ a' b' c').hom =
        Iso.homCongr ((φ ⊗ᵢ ψ) ⊗ᵢ χ) (φ ⊗ᵢ (ψ ⊗ᵢ χ)) (α_ a b c).hom ∧
      (α_ a' b' c').inv =
        Iso.homCongr (φ ⊗ᵢ (ψ ⊗ᵢ χ)) ((φ ⊗ᵢ ψ) ⊗ᵢ χ) (α_ a b c).inv := by
  constructor
  · simp [Iso.homCongr_apply]
  · simp [Iso.homCongr_apply]

omit [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C] [RibbonCategory C]
  [IsFiniteSemisimpleSpherical k C] [Preadditive C] [Linear k C] in
theorem braiding_homCongr (φ : a ≅ a') (ψ : b ≅ b') :
    (β_ a' b').hom = Iso.homCongr (φ ⊗ᵢ ψ) (ψ ⊗ᵢ φ) (β_ a b).hom ∧
      (β_ a' b').inv = Iso.homCongr (ψ ⊗ᵢ φ) (φ ⊗ᵢ ψ) (β_ a b).inv := by
  have h : (β_ a' b').hom = Iso.homCongr (φ ⊗ᵢ ψ) (ψ ⊗ᵢ φ) (β_ a b).hom := by
    simp [Iso.homCongr_apply]
  refine ⟨h, (cancel_epi (β_ a' b').hom).1 ?_⟩
  conv_rhs => rw [h, ← Iso.homCongr_comp, Iso.hom_inv_id]
  simp [Iso.homCongr_apply]

theorem scalar_catTrace_homCongr (e : X ≅ X') (f : X ⟶ X) :
    endScalar k (catTrace (Iso.homCongr e e f)) = endScalar k (catTrace f) := by
  rw [Iso.homCongr_apply, catTrace_comp_comm, Category.assoc, e.hom_inv_id, Category.comp_id]

end Naturality

section Network

variable {a012 a013 a014 a023 a024 a034 a123 a124 a134 a234 : C}
  {b012 b013 b014 b023 b024 b034 b123 b124 b134 b234 : C}
  (φ012 : a012 ≅ b012) (φ013 : a013 ≅ b013) (φ014 : a014 ≅ b014) (φ023 : a023 ≅ b023)
  (φ024 : a024 ≅ b024) (φ034 : a034 ≅ b034) (φ123 : a123 ≅ b123) (φ124 : a124 ≅ b124)
  (φ134 : a134 ≅ b134) (φ234 : a234 ≅ b234)

/-- The positive network is natural in its labels. -/
theorem fifteenJPos_congr (g0123 : a023 ⊗ a012 ⟶ a123 ⊗ a013)
    (g0134 : a034 ⊗ a013 ⟶ a134 ⊗ a014) (g1234 : a134 ⊗ a123 ⟶ a234 ⊗ a124)
    (f0124 : a124 ⊗ a014 ⟶ a024 ⊗ a012) (f0234 : a234 ⊗ a024 ⟶ a034 ⊗ a023) :
    fifteenJPos k (Iso.homCongr (φ023 ⊗ᵢ φ012) (φ123 ⊗ᵢ φ013) g0123)
      (Iso.homCongr (φ034 ⊗ᵢ φ013) (φ134 ⊗ᵢ φ014) g0134)
      (Iso.homCongr (φ134 ⊗ᵢ φ123) (φ234 ⊗ᵢ φ124) g1234)
      (Iso.homCongr (φ124 ⊗ᵢ φ014) (φ024 ⊗ᵢ φ012) f0124)
      (Iso.homCongr (φ234 ⊗ᵢ φ024) (φ034 ⊗ᵢ φ023) f0234) =
    fifteenJPos k g0123 g0134 g1234 f0124 f0234 := by
  unfold fifteenJPos
  rw [whiskerLeft_homCongr φ034, (associator_homCongr φ034 φ123 φ013).2,
    (braiding_homCongr φ034 φ123).1, whiskerRight_homCongr φ013,
    (associator_homCongr φ123 φ034 φ013).1, whiskerLeft_homCongr φ123,
    (associator_homCongr φ123 φ134 φ014).2, (braiding_homCongr φ134 φ123).2,
    whiskerRight_homCongr φ014, whiskerRight_homCongr φ014,
    (associator_homCongr φ234 φ124 φ014).1, whiskerLeft_homCongr φ234,
    (associator_homCongr φ234 φ024 φ012).2, whiskerRight_homCongr φ012,
    (associator_homCongr φ034 φ023 φ012).1]
  simp only [← Iso.homCongr_comp]
  exact scalar_catTrace_homCongr _ _

/-- The negative network is natural in its labels. -/
theorem fifteenJNeg_congr (g0234 : a034 ⊗ a023 ⟶ a234 ⊗ a024)
    (g0124 : a024 ⊗ a012 ⟶ a124 ⊗ a014) (f1234 : a234 ⊗ a124 ⟶ a134 ⊗ a123)
    (f0134 : a134 ⊗ a014 ⟶ a034 ⊗ a013) (f0123 : a123 ⊗ a013 ⟶ a023 ⊗ a012) :
    fifteenJNeg k (Iso.homCongr (φ034 ⊗ᵢ φ023) (φ234 ⊗ᵢ φ024) g0234)
      (Iso.homCongr (φ024 ⊗ᵢ φ012) (φ124 ⊗ᵢ φ014) g0124)
      (Iso.homCongr (φ234 ⊗ᵢ φ124) (φ134 ⊗ᵢ φ123) f1234)
      (Iso.homCongr (φ134 ⊗ᵢ φ014) (φ034 ⊗ᵢ φ013) f0134)
      (Iso.homCongr (φ123 ⊗ᵢ φ013) (φ023 ⊗ᵢ φ012) f0123) =
    fifteenJNeg k g0234 g0124 f1234 f0134 f0123 := by
  unfold fifteenJNeg
  rw [(associator_homCongr φ034 φ023 φ012).2, whiskerRight_homCongr φ012,
    (associator_homCongr φ234 φ024 φ012).1, whiskerLeft_homCongr φ234,
    (associator_homCongr φ234 φ124 φ014).2, whiskerRight_homCongr φ014,
    (braiding_homCongr φ134 φ123).1, whiskerRight_homCongr φ014,
    (associator_homCongr φ123 φ134 φ014).1, whiskerLeft_homCongr φ123,
    (associator_homCongr φ123 φ034 φ013).2, (braiding_homCongr φ034 φ123).2,
    whiskerRight_homCongr φ013, (associator_homCongr φ034 φ123 φ013).1,
    whiskerLeft_homCongr φ034]
  simp only [← Iso.homCongr_comp]
  exact scalar_catTrace_homCongr _ _

end Network

variable {ι : Type i} {ι' : Type i} {J : ι → C} {J' : ι' → C} {V : Type t} [DecidableEq V]
  [Fintype V] {M : OrientedCombinatorialFourManifold V} (e : ι ≃ ι') (φ : ∀ a, J a ≅ J' (e a))

include φ in
/-- Isomorphic labels give the same contraction of networks. -/
theorem networkContraction_congr (f : M.Simplex 2 → ι)
    (s : M.Simplex 3 → ι) :
    networkContraction k J' (fun σ => e (f σ)) (fun τ => e (s τ)) =
      networkContraction k J f s := by
  classical
  let E : ∀ p, ColourSpace J f s p ≃ₗ[k]
      ColourSpace J' (fun σ => e (f σ)) (fun τ => e (s τ)) p := fun p =>
    Linear.homCongr k (φ (firstFace f p) ⊗ᵢ φ (secondFace f p)) (φ (s p.1))
  let b := fun p => Module.finBasis k (ColourSpace J f s p)
  rw [networkContraction, networkContraction]
  rw [show (totalNetwork k (fun σ => e (f σ)) (fun τ => e (s τ)) :
      (∀ p, ColourSpace J' (fun σ => e (f σ)) (fun τ => e (s τ)) p) →
        (∀ p, CocolourSpace J' (fun σ => e (f σ)) (fun τ => e (s τ)) p) → k) =
      fun x y => totalNetworkMultilinear k _ _ x y from rfl,
    pairingContraction_eq_sum (κ := fun p => Fin (finrank k (ColourSpace J f s p))) _ _
      (totalNetworkMultilinear k _ _) fun p => (b p).map (E p)]
  rw [show (totalNetwork k f s : (∀ p, ColourSpace J f s p) → (∀ p, CocolourSpace J f s p) → k) =
      fun x y => totalNetworkMultilinear k f s x y from rfl,
    pairingContraction_eq_sum (κ := fun p => Fin (finrank k (ColourSpace J f s p))) _ _
      (totalNetworkMultilinear k f s) b]
  refine Finset.sum_congr rfl fun j _ => ?_
  set x := fun p => b p (j p)
  set y := fun p => pairingDualBasis
    (homTracePairing k (J (firstFace f p) ⊗ J (secondFace f p)) (J (s p.1)))
    (homTracePairing_flip_bijective k _ _) (b p) (j p)
  have hx : (fun p => (b p).map (E p) (j p)) = fun p =>
      Iso.homCongr (φ (firstFace f p) ⊗ᵢ φ (secondFace f p)) (φ (s p.1)) (x p) :=
    funext fun p => by simp [E, x, Linear.homCongr_apply]
  have hy : (fun p => pairingDualBasis
      (homTracePairing k (J' (e (firstFace f p)) ⊗ J' (e (secondFace f p))) (J' (e (s p.1))))
      (homTracePairing_flip_bijective k _ _) ((b p).map (E p)) (j p)) = fun p =>
      Iso.homCongr (φ (s p.1)) (φ (firstFace f p) ⊗ᵢ φ (secondFace f p)) (y p) := by
    funext p
    refine (eq_pairingDualBasis _ _ _ _ _ fun i => ?_).symm
    rw [← pairing_pairingDualBasis
      (homTracePairing k (J (firstFace f p) ⊗ J (secondFace f p)) (J (s p.1)))
      (homTracePairing_flip_bijective k _ _) (b p) i (j p)]
    have h : (b p).map (E p) i =
        Iso.homCongr (φ (firstFace f p) ⊗ᵢ φ (secondFace f p)) (φ (s p.1)) (b p i) := by
      simp [E, Linear.homCongr_apply]
    change endScalar k (catTrace (_ ≫ _)) = endScalar k (catTrace (_ ≫ _))
    rw [h, ← Iso.homCongr_comp, scalar_catTrace_homCongr]
  change totalNetwork k _ _ (fun p => (b p).map (E p) (j p)) _ = totalNetwork k f s x y
  erw [hx, hy]
  have hup : ∀ τ, upOf k (J := J') (f := fun σ => e (f σ)) (t := fun τ => e (s τ))
      (fun p => Iso.homCongr (φ (firstFace f p) ⊗ᵢ φ (secondFace f p)) (φ (s p.1)) (x p))
      (fun p => Iso.homCongr (φ (s p.1)) (φ (firstFace f p) ⊗ᵢ φ (secondFace f p)) (y p)) τ =
      Iso.homCongr (φ _ ⊗ᵢ φ _) (φ _ ⊗ᵢ φ _) (upOf k x y τ) := fun τ => by
    simp [upOf, qdim, catDim_congr (φ (s τ)), Iso.homCongr_apply]
    rfl
  have hdown : ∀ τ, downOf k (J := J') (f := fun σ => e (f σ)) (t := fun τ => e (s τ))
      (fun p => Iso.homCongr (φ (firstFace f p) ⊗ᵢ φ (secondFace f p)) (φ (s p.1)) (x p))
      (fun p => Iso.homCongr (φ (s p.1)) (φ (firstFace f p) ⊗ᵢ φ (secondFace f p)) (y p)) τ =
      Iso.homCongr (φ _ ⊗ᵢ φ _) (φ _ ⊗ᵢ φ _) (downOf k x y τ) := fun τ => by
    simp [downOf, qdim, catDim_congr (φ (s τ)), Iso.homCongr_apply]
    rfl
  refine Finset.prod_congr rfl fun ξ _ => ?_
  unfold networkValue
  rcases Int.units_eq_one_or (M.sign ξ) with h | h
  · rw [if_pos h, if_pos h, hup, hup, hup, hdown, hdown]
    exact fifteenJPos_congr (φ _) (φ _) (φ _) (φ _) (φ _) (φ _) (φ _) (φ _) (φ _) (φ _) _ _ _ _ _
  · rw [if_neg (by rw [h]; decide), if_neg (by rw [h]; decide), hup, hup, hdown, hdown, hdown]
    exact fifteenJNeg_congr (φ _) (φ _) (φ _) (φ _) (φ _) (φ _) (φ _) (φ _) (φ _) (φ _) _ _ _ _ _

include φ in
/-- The state sum does not depend on the chosen simple objects. -/
theorem craneYetterSum_eq_of_iso [Fintype ι] [Fintype ι']
    (B : VertexBases k J) (B' : VertexBases k J') :
    craneYetterSum k J M B = craneYetterSum k J' M B' := by
  classical
  rw [craneYetterSum_eq_contraction B, craneYetterSum_eq_contraction B']
  have hq : ∀ a, qdim k (J a) = qdim k (J' (e a)) := fun a => by
    rw [qdim, qdim, catDim_congr (φ a)]
  have hd : familyDimension k J = familyDimension k J' :=
    Fintype.sum_equiv e _ _ fun a => by rw [hq]
  refine Fintype.sum_equiv (Equiv.piCongrRight fun _ => e) _ _ fun f =>
    Fintype.sum_equiv (Equiv.piCongrRight fun _ => e) _ _ fun s => ?_
  change _ = familyDimension k J' ^ _ * (∏ σ, qdim k (J' (e (f σ)))) *
    (∏ τ, (qdim k (J' (e (s τ))))⁻¹) * networkContraction k J' (fun σ => e (f σ)) (fun τ => e (s τ))
  rw [networkContraction_congr e φ f s]
  simp only [← hq, ← hd]

/-- Any two complete families of simple objects give the same state sum, in any bases. -/
theorem craneYetterSum_eq_of_isCompleteSimpleFamily [Fintype ι] [DecidableEq ι] [Fintype ι']
    [DecidableEq ι'] (hJ : IsCompleteSimpleFamily k J)
    (hJ' : IsCompleteSimpleFamily k J') (B : VertexBases k J) (B' : VertexBases k J') :
    craneYetterSum k J M B = craneYetterSum k J' M B' := by
  obtain ⟨e, he⟩ := hJ.exists_equiv hJ'
  exact craneYetterSum_eq_of_iso e (fun a => (he a).some) B B'

end StateSum

end Canon
