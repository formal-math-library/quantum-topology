import Canon.Other.Proofs.Lemmas.Category.Modular.Integrality
import Canon.Other.Proofs.Lemmas.StateSum.CraneYetterBasis
import Canon.Other.Proofs.Lemmas.StateSum.CraneYetterLabels
import Canon.Other.Proofs.Lemmas.StateSum.Splitting
import Canon.Other.Proofs.QuantumInvariant.StateSum.DouglasReutter

/-!
# The Douglas–Reutter and the Crane–Yetter state sums of a ribbon category agree

Composed with a crossing on every tetrahedron, the 10j symbols are the networks of Crane, Yetter
and Kauffman; and the copairing of a tetrahedron, expanded through the simple objects, is the sum
over the labels of the tetrahedron of the pairs of colours, divided by the dimension of the label.
-/

open CategoryTheory MonoidalCategory Module

namespace Canon.StateSum

universe w v u t i

section
variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]

/-- A strand crossing two strands is slid through their crossing. -/
theorem braiding_slide (X Y Z : C) :
    (β_ (X ⊗ Y) Z).hom ≫ Z ◁ (β_ X Y).hom ≫ (α_ Z Y X).inv ≫ (β_ Y Z).inv ▷ X =
      (α_ X Y Z).hom ≫ (β_ X (Y ⊗ Z)).hom := by
  have h : X ◁ (β_ Y Z).hom ≫ (β_ X (Z ⊗ Y)).hom = (β_ X (Y ⊗ Z)).hom ≫ (β_ Y Z).hom ▷ X :=
    BraidedCategory.braiding_naturality_right _ _
  rw [← cancel_mono ((β_ Y Z).hom ▷ X)]
  simp only [Category.assoc, inv_hom_whiskerRight, Category.comp_id]
  rw [← h, BraidedCategory.braiding_tensor_left_hom, BraidedCategory.braiding_tensor_right_hom]
  simp

/-- Two strands crossing a third are turned into one strand crossing two. -/
theorem braiding_flip (X Y Z : C) :
    (β_ X (Y ⊗ Z)).hom ≫ (β_ Y Z).hom ▷ X ≫ (α_ Z Y X).hom ≫ Z ◁ (β_ X Y).inv =
      (α_ X Y Z).inv ≫ (β_ (X ⊗ Y) Z).hom := by
  rw [← BraidedCategory.braiding_naturality_right_assoc, BraidedCategory.braiding_tensor_left_hom,
    BraidedCategory.braiding_tensor_right_hom]
  simp

/-- The inverse of `braiding_slide`. -/
theorem braiding_slide_inv (X Y Z : C) :
    (β_ Y Z).hom ▷ X ≫ (α_ Z Y X).hom ≫ Z ◁ (β_ X Y).inv ≫ (β_ (X ⊗ Y) Z).inv =
      (β_ X (Y ⊗ Z)).inv ≫ (α_ X Y Z).inv := by
  have h : β_ (X ⊗ Y) Z ≪≫ whiskerLeftIso Z (β_ X Y) ≪≫ (α_ Z Y X).symm ≪≫
      whiskerRightIso (β_ Y Z).symm X = α_ X Y Z ≪≫ β_ X (Y ⊗ Z) :=
    Iso.ext (by simpa using braiding_slide X Y Z)
  simpa using congrArg Iso.inv h

/-- The inverse of `braiding_flip`. -/
theorem braiding_flip_inv (X Y Z : C) :
    Z ◁ (β_ X Y).hom ≫ (α_ Z Y X).inv ≫ (β_ Y Z).inv ▷ X ≫ (β_ X (Y ⊗ Z)).inv =
      (β_ (X ⊗ Y) Z).inv ≫ (α_ X Y Z).hom := by
  have h : β_ X (Y ⊗ Z) ≪≫ whiskerRightIso (β_ Y Z) X ≪≫ α_ Z Y X ≪≫
      whiskerLeftIso Z (β_ X Y).symm = (α_ X Y Z).symm ≪≫ β_ (X ⊗ Y) Z :=
    Iso.ext (by simpa using braiding_flip X Y Z)
  simpa using congrArg Iso.inv h
end

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [BraidedCategory C] [RibbonCategory C] [IsFiniteSemisimpleSpherical k C]
  {a012 a013 a014 a023 a024 a034 a123 a124 a134 a234 : C}

/-- The positive 10j symbol is the positive network on the vectors followed by crossings. -/
theorem tenJPos_eq_fifteenJPos (p0123 : a023 ⊗ a012 ⟶ a013 ⊗ a123)
    (p0134 : a034 ⊗ a013 ⟶ a014 ⊗ a134) (p1234 : a134 ⊗ a123 ⟶ a124 ⊗ a234)
    (m0124 : a014 ⊗ a124 ⟶ a024 ⊗ a012) (m0234 : a024 ⊗ a234 ⟶ a034 ⊗ a023) :
    tenJPos k p0123 p0134 p1234 m0124 m0234 =
      fifteenJPos k (p0123 ≫ (β_ a013 a123).hom) (p0134 ≫ (β_ a014 a134).hom)
        (p1234 ≫ (β_ a124 a234).hom) ((β_ a014 a124).inv ≫ m0124)
        ((β_ a024 a234).inv ≫ m0234) := by
  unfold tenJPos fifteenJPos
  congr 2
  symm
  have e₁ : a034 ◁ (β_ a013 a123).hom ≫ (α_ a034 a123 a013).inv ≫
      (β_ a034 a123).hom ▷ a013 ≫ (α_ a123 a034 a013).hom =
      (α_ a034 a013 a123).inv ≫ (β_ (a034 ⊗ a013) a123).hom := by
    simp [BraidedCategory.braiding_tensor_left_hom]
  have e₄ : (β_ (a024 ⊗ a012) a234).hom ≫ (α_ a234 a024 a012).inv ≫
      (β_ a024 a234).inv ▷ a012 =
      (α_ a024 a012 a234).hom ≫ a024 ◁ (β_ a012 a234).hom ≫ (α_ a024 a234 a012).inv := by
    simp [BraidedCategory.braiding_tensor_left_hom]
  simp only [MonoidalCategory.whiskerLeft_comp, comp_whiskerRight, Category.assoc]
  rw [reassoc_of% e₁, ← BraidedCategory.braiding_naturality_left_assoc,
    reassoc_of% (braiding_slide a014 a134 a123), ← BraidedCategory.braiding_naturality_right_assoc,
    reassoc_of% (braiding_flip a014 a124 a234), ← BraidedCategory.braiding_naturality_left_assoc,
    reassoc_of% e₄]

/-- The negative 10j symbol is the negative network on the vectors followed by crossings. -/
theorem tenJNeg_eq_fifteenJNeg (q0234 : a034 ⊗ a023 ⟶ a024 ⊗ a234)
    (q0124 : a024 ⊗ a012 ⟶ a014 ⊗ a124) (n1234 : a124 ⊗ a234 ⟶ a134 ⊗ a123)
    (n0134 : a014 ⊗ a134 ⟶ a034 ⊗ a013) (n0123 : a013 ⊗ a123 ⟶ a023 ⊗ a012) :
    tenJNeg k q0234 q0124 n1234 n0134 n0123 =
      fifteenJNeg k (q0234 ≫ (β_ a024 a234).hom) (q0124 ≫ (β_ a014 a124).hom)
        ((β_ a124 a234).inv ≫ n1234) ((β_ a014 a134).inv ≫ n0134)
        ((β_ a013 a123).inv ≫ n0123) := by
  unfold tenJNeg fifteenJNeg
  congr 2
  symm
  have e₄ : (β_ a024 a234).hom ▷ a012 ≫ (α_ a234 a024 a012).hom ≫
      (β_ (a024 ⊗ a012) a234).inv =
      (α_ a024 a234 a012).hom ≫ a024 ◁ (β_ a012 a234).inv ≫ (α_ a024 a012 a234).inv := by
    simp [BraidedCategory.braiding_tensor_left_inv]
  have e₁ : (α_ a123 a034 a013).inv ≫ (β_ a034 a123).inv ▷ a013 ≫ (α_ a034 a123 a013).hom ≫
      a034 ◁ (β_ a013 a123).inv = (β_ (a034 ⊗ a013) a123).inv ≫ (α_ a034 a013 a123).hom := by
    simp [BraidedCategory.braiding_tensor_left_inv]
  simp only [MonoidalCategory.whiskerLeft_comp, comp_whiskerRight, Category.assoc]
  rw [reassoc_of% e₁, BraidedCategory.braiding_inv_naturality_right_assoc,
    reassoc_of% (braiding_slide_inv a014 a134 a123),
    BraidedCategory.braiding_inv_naturality_left_assoc,
    reassoc_of% (braiding_flip_inv a014 a124 a234),
    BraidedCategory.braiding_inv_naturality_right_assoc, reassoc_of% e₄]

variable {ι : Type i} {J : ι → C}

section Bases

variable [Fintype ι] [DecidableEq ι]

/-- A member of a complete family has non-zero dimension. -/
theorem qdim_family_ne_zero (hJ : IsCompleteSimpleFamily k J) (j : ι) : qdim k (J j) ≠ 0 := by
  intro h
  have := hJ.hasScalarEnd j
  refine hJ.id_ne_zero j (IsFiniteSemisimpleSpherical.nondegenerate k (𝟙 (J j)) fun g => ?_)
  rw [Category.comp_id, ← endScalar_smul_id (k := k) g, catTrace_smul, catTrace_id,
    ← endScalar_smul_id (k := k) (catDim (J j))]
  rw [qdim] at h
  rw [h, zero_smul, smul_zero]

variable (k J)

/-- The indices of the morphisms factored through the simple objects. -/
abbrev ThroughIndex (a b c d : ι) : Type i :=
  Σ j : ι, Fin (finrank k (J a ⊗ J b ⟶ J j)) × Fin (finrank k (J c ⊗ J d ⟶ J j))

variable {k J}

/-- The basis of `a ⊗ b ⟶ d ⊗ c` made of a basis vector into a simple object, a covector dual to
one of `c ⊗ d` out of it and a crossing. -/
noncomputable def throughBasis (hJ : IsCompleteSimpleFamily k J) (B : VertexBases k J)
    (a b c d : ι) : Basis (ThroughIndex k J a b c d) k (J a ⊗ J b ⟶ J d ⊗ J c) :=
  ((DFinsupp.basis fun j => (B a b j).tensorProduct
        (pairingDualBasis (homTracePairing k (J c ⊗ J d) (J j))
          (homTracePairing_flip_bijective k _ _) (B c d j))).map
      (LinearEquiv.ofBijective _ (hJ.composition_bijective (J a ⊗ J b) (J c ⊗ J d)))).map
    (Linear.homCongr k (Iso.refl (J a ⊗ J b)) (β_ (J d) (J c)).symm)

omit [Fintype ι] in
/-- A vector of the basis through the simple objects. -/
theorem throughBasis_apply (hJ : IsCompleteSimpleFamily k J) (B : VertexBases k J) (a b c d j : ι)
    (n : Fin (finrank k (J a ⊗ J b ⟶ J j))) (m : Fin (finrank k (J c ⊗ J d ⟶ J j))) :
    throughBasis hJ B a b c d ⟨j, n, m⟩ =
      (B a b j n ≫ pairingDualBasis (homTracePairing k (J c ⊗ J d) (J j))
        (homTracePairing_flip_bijective k _ _) (B c d j) m) ≫ (β_ (J d) (J c)).inv := by
  simp only [throughBasis, Basis.map_apply, Linear.homCongr_apply, Iso.refl_inv, Category.id_comp,
    Iso.symm_hom, LinearEquiv.ofBijective_apply]
  congr 1
  rw [show (DFinsupp.basis fun j => (B a b j).tensorProduct (pairingDualBasis
      (homTracePairing k (J c ⊗ J d) (J j)) (homTracePairing_flip_bijective k _ _) (B c d j)))
      ⟨j, (n, m)⟩ = DirectSum.lof k ι
        (fun i => TensorProduct k (J a ⊗ J b ⟶ J i) (J i ⟶ J c ⊗ J d)) j
        ((B a b j).tensorProduct (pairingDualBasis (homTracePairing k (J c ⊗ J d) (J j))
          (homTracePairing_flip_bijective k _ _) (B c d j)) (n, m)) by
    simp [DirectSum.lof, DFinsupp.basis]; rfl]
  erw [DirectSum.toModule_lof]
  rw [Basis.tensorProduct_apply]
  rfl

/-- The basis vector dual to one through a simple object: the crossing, the second colour and the
splitting of the first. -/
theorem pairingDualBasis_throughBasis (hJ : IsCompleteSimpleFamily k J) (B : VertexBases k J)
    (a b c d j : ι)
    (n : Fin (finrank k (J a ⊗ J b ⟶ J j))) (m : Fin (finrank k (J c ⊗ J d ⟶ J j))) :
    pairingDualBasis (homTracePairing k (J a ⊗ J b) (J d ⊗ J c))
        (homTracePairing_flip_bijective k _ _) (throughBasis hJ B a b c d) ⟨j, n, m⟩ =
      (β_ (J d) (J c)).hom ≫ B c d j m ≫ splitting k J B a b j n := by
  symm
  refine eq_pairingDualBasis _ _ _ _ _ fun i => ?_
  obtain ⟨j', n', m'⟩ := i
  rw [throughBasis_apply]
  change endScalar k (catTrace _) = _
  set g := pairingDualBasis (homTracePairing k (J c ⊗ J d) (J j'))
    (homTracePairing_flip_bijective k _ _) (B c d j') m' with hg
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  rw [← Category.assoc g]
  rcases eq_or_ne j' j with rfl | hne
  · have := hJ.hasScalarEnd j'
    have hm : endScalar k (g ≫ B c d j' m) * qdim k (J j') = if m = m' then 1 else 0 := by
      rw [← pairing_pairingDualBasis (homTracePairing k (J c ⊗ J d) (J j'))
        (homTracePairing_flip_bijective k _ _) (B c d j') m m', ← hg]
      change _ = endScalar k (catTrace _)
      rw [catTrace_comp_comm]
      conv_rhs => rw [← endScalar_smul_id (k := k) (g ≫ B c d j' m), catTrace_smul, endScalar_smul,
        catTrace_id]
      rfl
    have hn : endScalar k (catTrace (B a b j' n' ≫ pairingDualBasis
        (homTracePairing k (J a ⊗ J b) (J j')) (homTracePairing_flip_bijective k _ _)
        (B a b j') n)) = if n' = n then 1 else 0 :=
      pairing_pairingDualBasis (homTracePairing k (J a ⊗ J b) (J j'))
        (homTracePairing_flip_bijective k _ _) (B a b j') n' n
    rw [← endScalar_smul_id (k := k) (g ≫ B c d j' m), Linear.smul_comp, Category.id_comp,
      splitting, smul_smul, hm, Linear.comp_smul, catTrace_smul, endScalar_smul, hn]
    by_cases h₁ : n' = n <;> by_cases h₂ : m = m' <;> simp [h₁, h₂, Ne.symm]
  · rw [hJ.hom_eq_zero hne (g ≫ B c d j m), Limits.zero_comp, Limits.comp_zero]
    rw [if_neg fun h => hne (congrArg Sigma.fst h)]
    rw [← zero_smul k (𝟙 (J a ⊗ J b)), scalar_catTrace_smul, zero_mul]

omit [Fintype ι] in
/-- A vector of the basis through the simple objects, by its index. -/
theorem throughBasis_apply' (hJ : IsCompleteSimpleFamily k J) (B : VertexBases k J)
    (a b c d : ι) (q : ThroughIndex k J a b c d) :
    throughBasis hJ B a b c d q =
      (B a b q.1 q.2.1 ≫ pairingDualBasis (homTracePairing k (J c ⊗ J d) (J q.1))
        (homTracePairing_flip_bijective k _ _) (B c d q.1) q.2.2) ≫ (β_ (J d) (J c)).inv := by
  obtain ⟨j, n, m⟩ := q
  exact throughBasis_apply hJ B a b c d j n m

/-- The dual of a vector through the simple objects, by its index. -/
theorem pairingDualBasis_throughBasis' (hJ : IsCompleteSimpleFamily k J) (B : VertexBases k J)
    (a b c d : ι) (q : ThroughIndex k J a b c d) :
    pairingDualBasis (homTracePairing k (J a ⊗ J b) (J d ⊗ J c))
        (homTracePairing_flip_bijective k _ _) (throughBasis hJ B a b c d) q =
      (β_ (J d) (J c)).hom ≫ B c d q.1 q.2.2 ≫ splitting k J B a b q.1 q.2.1 := by
  obtain ⟨j, n, m⟩ := q
  exact pairingDualBasis_throughBasis hJ B a b c d j n m

end Bases

variable {V : Type t} [DecidableEq V] [Fintype V] {M : OrientedCombinatorialFourManifold V}
  (Γ : M.Simplex 2 → ι)

/-- Associator vectors followed by crossings. -/
noncomputable def crossedUp (x : ∀ τ, PosAssociatorSpace J M Γ τ) (τ : M.Simplex 3) :
    UpSpace J Γ τ :=
  x τ ≫ (β_ _ _).hom

/-- Associator vectors of the other direction preceded by crossings. -/
noncomputable def crossedDown (y : ∀ τ, NegAssociatorSpace J M Γ τ) (τ : M.Simplex 3) :
    DownSpace J Γ τ :=
  (β_ _ _).inv ≫ y τ

/-- A 10j symbol is the network on the crossed vectors. -/
theorem tenJValue_eq_networkValue (x : ∀ τ, PosAssociatorSpace J M Γ τ)
    (y : ∀ τ, NegAssociatorSpace J M Γ τ) (μ : M.Simplex 4) :
    tenJValue k J M Γ x y μ = networkValue k J Γ (crossedUp Γ x) (crossedDown Γ y) μ := by
  unfold tenJValue networkValue
  split_ifs
  · exact tenJPos_eq_fifteenJPos _ _ _ _ _
  · exact tenJNeg_eq_fifteenJNeg _ _ _ _ _

theorem isLinearMap_prod_tenJValue_pos [DecidableEq (M.Simplex 3)]
    (x : ∀ τ, PosAssociatorSpace J M Γ τ) (y : ∀ τ, NegAssociatorSpace J M Γ τ)
    (τ : M.Simplex 3) :
    IsLinearMap k fun a => ∏ μ, tenJValue k J M Γ (Function.update x τ a) y μ := by
  have h := (prod_networkValue_linear (k := k) (crossedUp Γ x) (crossedDown Γ y) τ).1
  have e : ∀ a, ∏ μ, tenJValue k J M Γ (Function.update x τ a) y μ =
      ∏ μ, networkValue k J Γ (Function.update (crossedUp Γ x) τ (a ≫ (β_ _ _).hom))
        (crossedDown Γ y) μ := fun a => Finset.prod_congr rfl fun μ _ => by
    rw [tenJValue_eq_networkValue]
    congr 1
    exact funext fun σ => by
      rcases eq_or_ne σ τ with rfl | hne
      · simp [crossedUp]
      · simp [crossedUp, hne]
  exact ⟨fun a b => by rw [e, e, e, Preadditive.add_comp]; exact h.map_add _ _,
    fun c a => by rw [e, e, Linear.smul_comp]; exact h.map_smul _ _⟩

theorem isLinearMap_prod_tenJValue_neg [DecidableEq (M.Simplex 3)]
    (x : ∀ τ, PosAssociatorSpace J M Γ τ) (y : ∀ τ, NegAssociatorSpace J M Γ τ)
    (τ : M.Simplex 3) :
    IsLinearMap k fun a => ∏ μ, tenJValue k J M Γ x (Function.update y τ a) μ := by
  have h := (prod_networkValue_linear (k := k) (crossedUp Γ x) (crossedDown Γ y) τ).2
  have e : ∀ a, ∏ μ, tenJValue k J M Γ x (Function.update y τ a) μ =
      ∏ μ, networkValue k J Γ (crossedUp Γ x)
        (Function.update (crossedDown Γ y) τ ((β_ _ _).inv ≫ a)) μ := fun a =>
    Finset.prod_congr rfl fun μ _ => by
      rw [tenJValue_eq_networkValue]
      congr 1
      exact funext fun σ => by
        rcases eq_or_ne σ τ with rfl | hne
        · simp [crossedDown]
        · simp [crossedDown, hne]
  exact ⟨fun a b => by rw [e, e, e, Preadditive.comp_add]; exact h.map_add _ _,
    fun c a => by rw [e, e, Linear.comp_smul]; exact h.map_smul _ _⟩

variable (k) in
/-- The product of the 10j symbols as a multilinear map. -/
noncomputable def tenJMultilinear :
    MultilinearMap k (PosAssociatorSpace J M Γ)
      (MultilinearMap k (NegAssociatorSpace J M Γ) k) where
  toFun x :=
    { toFun := fun y => ∏ μ, tenJValue k J M Γ x y μ
      map_update_add' := fun y s => (isLinearMap_prod_tenJValue_neg Γ x y s).map_add
      map_update_smul' := fun y s => (isLinearMap_prod_tenJValue_neg Γ x y s).map_smul }
  map_update_add' x s a b := MultilinearMap.ext fun y =>
    (isLinearMap_prod_tenJValue_pos Γ x y s).map_add a b
  map_update_smul' x s c a := MultilinearMap.ext fun y =>
    (isLinearMap_prod_tenJValue_pos Γ x y s).map_smul c a

variable [Fintype ι] [DecidableEq ι]

/-- The action of a state is the sum over the colourings with its labels on the triangles of the
inverse dimensions of the tetrahedra times the networks. -/
theorem tenJAction_eq_sum (hJ : IsCompleteSimpleFamily k J) (B : VertexBases k J)
    [DecidableEq (M.Simplex 3)] :
    tenJAction k J M Γ =
      ∑ p : ∀ τ : M.Simplex 3, ThroughIndex k J (Γ (τ.triangle 0 2 3 (by decide)))
          (Γ (τ.triangle 0 1 2 (by decide))) (Γ (τ.triangle 1 2 3 (by decide)))
          (Γ (τ.triangle 0 1 3 (by decide))),
        (∏ τ, (qdim k (J (p τ).1))⁻¹) * ∏ μ, fourSimplexValue B
          ⟨Γ, fun τ => (p τ).1, fun τ => (p τ).2.2, fun τ => (p τ).2.1⟩ μ := by
  rw [tenJAction, show (fun (x : ∀ τ, PosAssociatorSpace J M Γ τ)
      (y : ∀ τ, NegAssociatorSpace J M Γ τ) => ∏ μ, tenJValue k J M Γ x y μ) =
      fun x y => tenJMultilinear k Γ x y from rfl,
    pairingContraction_eq_sum (κ := fun τ : M.Simplex 3 =>
        ThroughIndex k J (Γ (τ.triangle 0 2 3 (by decide)))
          (Γ (τ.triangle 0 1 2 (by decide))) (Γ (τ.triangle 1 2 3 (by decide)))
          (Γ (τ.triangle 0 1 3 (by decide)))) _ _ (tenJMultilinear k Γ)
      fun τ => throughBasis hJ B _ _ _ _]
  refine Finset.sum_congr (by ext; simp) fun p _ => ?_
  set l : CSBColouring k J M :=
    ⟨Γ, fun τ => (p τ).1, fun τ => (p τ).2.2, fun τ => (p τ).2.1⟩
  have hy : (fun τ => pairingDualBasis _ (homTracePairing_flip_bijective k _ _)
      (throughBasis hJ B _ _ _ _) (p τ)) = fun τ => (β_ _ _).hom ≫ downMap B l τ :=
    funext fun τ => (pairingDualBasis_throughBasis' hJ B _ _ _ _ (p τ)).trans rfl
  have hx : (fun τ => throughBasis hJ B _ _ _ _ (p τ)) =
      fun τ => (qdim k (J (l.tet τ)))⁻¹ • (upMap B l τ ≫ (β_ _ _).inv) :=
    funext fun τ => by
      rw [throughBasis_apply', upMap, splitting, Linear.comp_smul, Linear.smul_comp, smul_smul,
        inv_mul_cancel₀ (qdim_family_ne_zero hJ _), one_smul]
  erw [hy, hx]
  rw [MultilinearMap.map_smul_univ (tenJMultilinear k Γ), smul_apply, smul_eq_mul]
  congr 1
  refine Finset.prod_congr rfl fun μ _ => ?_
  rw [tenJValue_eq_networkValue]
  congr 1 <;> funext τ <;> simp [crossedUp, crossedDown]

open Classical in
/-- In a complete family of simple objects with non-zero sum of squared dimensions the two state
sums agree. -/
theorem douglasReutterSum_eq_craneYetterSum (hJ : IsCompleteSimpleFamily k J)
    (hN : familyDimension k J ≠ 0) (B : VertexBases k J) :
    douglasReutterSum k J M = craneYetterSum k J M B := by
  let e : (Σ f : M.Simplex 2 → ι, ∀ τ : M.Simplex 3,
      ThroughIndex k J (f (τ.triangle 0 2 3 (by decide))) (f (τ.triangle 0 1 2 (by decide)))
        (f (τ.triangle 1 2 3 (by decide))) (f (τ.triangle 0 1 3 (by decide)))) ≃
      CSBColouring k J M :=
    { toFun := fun x => ⟨x.1, fun τ => (x.2 τ).1, fun τ => (x.2 τ).2.2, fun τ => (x.2 τ).2.1⟩
      invFun := fun l => ⟨l.face, fun τ => ⟨l.tet τ, l.neg τ, l.pos τ⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [craneYetterSum, ← e.sum_comp, Fintype.sum_sigma, douglasReutterSum, Fintype.sum_unique]
  simp only [stateFactor]
  refine Finset.sum_congr (by ext; simp) fun f _ => ?_
  rw [tenJAction_eq_sum f hJ B, Finset.mul_sum]
  refine Finset.sum_congr (by ext; simp) fun p _ => ?_
  rw [colouringWeight]
  simp only [show Fintype.card Unit = 1 from rfl, Nat.cast_one, mul_one]
  simp only [show ∀ A : Unit, qdim k (C := C)
      (letI := deloopingTwoCategory C; (𝟙 A : A ⟶ A)) = 1 from fun _ => qdim_tensorUnit]
  rw [Finset.prod_const, Finset.prod_const, Finset.card_univ, Finset.card_univ,
    inv_inv, one_mul, inv_pow,
    zpow_sub₀ hN, zpow_natCast, zpow_natCast]
  simp only [e, Equiv.coe_fn_mk]
  ring

end Canon.StateSum
