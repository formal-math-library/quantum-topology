/-
The canonical pivotal structure of graded vector spaces.
-/
import Canon.Lemmas.TensorCat.VecG.Rigid
import Canon.Lemmas.TensorCat.PivotalOfDuals

/-!
# The pivotal structure of `Vec_G^ω`

The category `TensorCat.VecG k ω` of graded vector spaces with associator twisted by a
3-cocycle `ω` is rigid: the dual `X*` of an object has the same basis with inverse degrees.
This file gives it its canonical pivotal structure, for every group, every commutative ring
of scalars and every 3-cocycle.

Besides the chosen duality of `X` with `X*`, whose coevaluation `𝟙 ⟶ X ⊗ X*` is the sum of
the diagonal basis vectors, there is a duality on the other side whose evaluation
`X ⊗ X* ⟶ 𝟙` is the pairing of the basis of `X` with the dual basis, without any scalar
(`TensorCat.VecG.pivotalPairing`).  Every morphism slides through these evaluations as its
transpose, and the evaluation of `X ⊗ Y` is the tensor product of those of `Y` and `X`; so the
isomorphisms `X ≅ X**` that compare the two right duals `X` and `X**` of `X*` are natural and
monoidal.

## Main definitions

* `TensorCat.VecG.pivotalCategory ω`: the pivotal structure on `VecG k ω`, an instance.

Its traces are the traces of matrices and every `δ_g` has dimension `1`; this and the
comparison with the twist of a braided `Vec_G^(ω,c)` are in
`Canon.Lemmas.TensorCat.VecG.Pivotal`.
-/

universe u v

open CategoryTheory MonoidalCategory

namespace CategoryTheory

/-- A morphism out of a right dual `B'` of `B` is determined by its composite with the
coevaluation `𝟙 ⟶ B ⊗ B'`. -/
theorem eq_of_coevaluation_comp_whiskerLeft_eq {C : Type*} [Category C] [MonoidalCategory C]
    {A B B' : C} [ExactPairing B B'] {g g' : B' ⟶ A}
    (h : η_ B B' ≫ B ◁ g = η_ B B' ≫ B ◁ g') : g = g' := by
  have key : ∀ t : B' ⟶ A,
      t = 𝟙 _ ⊗≫ B' ◁ (η_ B B' ≫ B ◁ t) ⊗≫ ε_ B B' ▷ A ⊗≫ 𝟙 _ := by
    intro t
    symm
    calc
      _ = 𝟙 _ ⊗≫ B' ◁ η_ B B' ⊗≫ ((B' ⊗ B) ◁ t ≫ ε_ B B' ▷ A) ⊗≫ 𝟙 _ := by monoidal
      _ = 𝟙 _ ⊗≫ B' ◁ η_ B B' ⊗≫ (ε_ B B' ▷ B' ≫ 𝟙_ C ◁ t) ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]
      _ = 𝟙 _ ⊗≫ (B' ◁ η_ B B' ⊗≫ ε_ B B' ▷ B') ⊗≫ t := by monoidal
      _ = t := by
        rw [ExactPairing.coevaluation_evaluation'']; monoidal
  rw [key g, key g', h]

end CategoryTheory

namespace TensorCat

namespace VecG

variable {k : Type u} [CommRing k] {G : Type v} [Group G]
  {ω : groupCohomology.mulCocycles₃ G kˣ}

/-! ### Entries of whiskered composites -/

section Entries

variable {W X Y Z : VecG k ω}

/-- Entries of a composite with a morphism whiskered on the right. -/
theorem mat_comp_whiskerRight (h : W ⟶ X ⊗ Z) (f : X ⟶ Y) (w : W.ι) (q : Y.ι × Z.ι) :
    mat (h ≫ f ▷ Z) w q = ∑ x, mat h w (x, q.2) * mat f x q.1 := by
  rw [mat_comp_apply]
  change ∑ p : X.ι × Z.ι, _ = _
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_eq_single q.2]
  · rw [mat_whiskerRight, if_pos rfl]
  · intro z _ hz
    rw [mat_whiskerRight, if_neg hz, mul_zero]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- Entries of a composite with a morphism whiskered on the left. -/
theorem mat_comp_whiskerLeft (h : W ⟶ Z ⊗ X) (f : X ⟶ Y) (w : W.ι) (q : Z.ι × Y.ι) :
    mat (h ≫ Z ◁ f) w q = ∑ x, mat h w (q.1, x) * mat f x q.2 := by
  rw [mat_comp_apply]
  change ∑ p : Z.ι × X.ι, _ = _
  rw [Fintype.sum_prod_type, Finset.sum_eq_single q.1]
  · refine Finset.sum_congr rfl fun x _ => ?_
    rw [mat_whiskerLeft, if_pos rfl]
  · intro z _ hz
    refine Finset.sum_eq_zero fun x _ => ?_
    rw [mat_whiskerLeft, if_neg hz, mul_zero]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- Entries of a morphism whiskered on the right followed by another morphism. -/
theorem mat_whiskerRight_comp (f : X ⟶ Y) (h : Y ⊗ Z ⟶ W) (p : X.ι × Z.ι) (w : W.ι) :
    mat (f ▷ Z ≫ h) p w = ∑ y, mat f p.1 y * mat h (y, p.2) w := by
  rw [mat_comp_apply]
  change ∑ q : Y.ι × Z.ι, _ = _
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.sum_eq_single p.2]
  · rw [mat_whiskerRight, if_pos rfl]
  · intro z _ hz
    rw [mat_whiskerRight, if_neg (Ne.symm hz), zero_mul]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- Entries of a morphism whiskered on the left followed by another morphism. -/
theorem mat_whiskerLeft_comp (f : X ⟶ Y) (h : Z ⊗ Y ⟶ W) (p : Z.ι × X.ι) (w : W.ι) :
    mat (Z ◁ f ≫ h) p w = ∑ y, mat f p.2 y * mat h (p.1, y) w := by
  rw [mat_comp_apply]
  change ∑ q : Z.ι × Y.ι, _ = _
  rw [Fintype.sum_prod_type, Finset.sum_eq_single p.1]
  · refine Finset.sum_congr rfl fun y _ => ?_
    rw [mat_whiskerLeft, if_pos rfl]
  · intro z _ hz
    refine Finset.sum_eq_zero fun y _ => ?_
    rw [mat_whiskerLeft, if_neg (Ne.symm hz), zero_mul]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- Entries of a composite with a monomial morphism whiskered on the right. -/
theorem mat_comp_mono_whiskerRight (h : W ⟶ X ⊗ Z) (e : X.ι ≃ Y.ι)
    (he : Obj.DegPreserving X Y e) (s : X.ι → k) (w : W.ι) (q : Y.ι × Z.ι) :
    mat (h ≫ mono e he s ▷ Z) w q = mat h w (e.symm q.1, q.2) * s (e.symm q.1) := by
  rw [mat_comp_whiskerRight, Finset.sum_eq_single (e.symm q.1)]
  · rw [mat_mono_apply, if_pos (Equiv.apply_symm_apply e q.1)]
  · intro x _ hx
    have : e x ≠ q.1 := fun h' => hx (by rw [← h', Equiv.symm_apply_apply])
    rw [mat_mono_apply, if_neg this, mul_zero]
  · intro h'
    exact absurd (Finset.mem_univ _) h'

/-- Entries of a monomial morphism whiskered on the left followed by another morphism. -/
theorem mat_whiskerLeft_mono_comp (e : X.ι ≃ Y.ι) (he : Obj.DegPreserving X Y e) (s : X.ι → k)
    (h : Z ⊗ Y ⟶ W) (p : Z.ι × X.ι) (w : W.ι) :
    mat (Z ◁ mono e he s ≫ h) p w = s p.2 * mat h (p.1, e p.2) w := by
  rw [mat_whiskerLeft_comp, Finset.sum_eq_single (e p.2)]
  · rw [mat_mono_apply, if_pos rfl]
  · intro y _ hy
    rw [mat_mono_apply, if_neg (Ne.symm hy), zero_mul]
  · intro h'
    exact absurd (Finset.mem_univ _) h'

/-- Entries of a composite with an inverse associator whiskered on the right. -/
theorem mat_comp_associator_inv_whiskerRight {V : VecG k ω} (h : W ⟶ (X ⊗ Y ⊗ Z) ⊗ V)
    (w : W.ι) (q : ((X.ι × Y.ι) × Z.ι) × V.ι) :
    mat (h ≫ (α_ X Y Z).inv ▷ V) w q =
      mat h w ((q.1.1.1, q.1.1.2, q.1.2), q.2) *
        (((ω.1 (X.deg q.1.1.1) (Y.deg q.1.1.2) (Z.deg q.1.2))⁻¹ : kˣ) : k) := by
  rw [associator_inv_eq, mat_comp_mono_whiskerRight]
  rfl

/-- Entries of a composite with an inverse right unitor whiskered on the right. -/
theorem mat_comp_rightUnitor_inv_whiskerRight {V : VecG k ω} (h : W ⟶ X ⊗ V) (w : W.ι)
    (q : (X.ι × PUnit) × V.ι) :
    mat (h ≫ (ρ_ X).inv ▷ V) w q =
      mat h w (q.1.1, q.2) * (((ω.1 (X.deg q.1.1) 1 1)⁻¹ : kˣ) : k) := by
  rw [rightUnitor_inv_eq, mat_comp_mono_whiskerRight]
  rfl

/-- Entries of an inverse associator whiskered on the left followed by another morphism. -/
theorem mat_whiskerLeft_associator_inv_comp {V : VecG k ω} (h : V ⊗ (X ⊗ Y) ⊗ Z ⟶ W)
    (p : V.ι × X.ι × Y.ι × Z.ι) (w : W.ι) :
    mat (V ◁ (α_ X Y Z).inv ≫ h) p w =
      (((ω.1 (X.deg p.2.1) (Y.deg p.2.2.1) (Z.deg p.2.2.2))⁻¹ : kˣ) : k) *
        mat h (p.1, (p.2.1, p.2.2.1), p.2.2.2) w := by
  rw [associator_inv_eq, mat_whiskerLeft_mono_comp]
  rfl

/-- Entries of a left unitor whiskered on the left followed by another morphism. -/
theorem mat_whiskerLeft_leftUnitor_hom_comp {V : VecG k ω} (h : V ⊗ X ⟶ W)
    (p : V.ι × PUnit × X.ι) (w : W.ι) :
    mat (V ◁ (λ_ X).hom ≫ h) p w =
      (((ω.1 1 1 (X.deg p.2.2))⁻¹ : kˣ) : k) * mat h (p.1, p.2.2) w := by
  rw [leftUnitor_hom_eq, mat_whiskerLeft_mono_comp]
  rfl

end Entries

/-! ### The left duality with the plain evaluation -/

/-- The coevaluation `𝟙 ⟶ X* ⊗ X` of the pivotal duality: the sum of the diagonal basis
vectors, scaled by `evLScalar ω g` on the basis vectors of degree `g`. -/
def pivotalCoev (X : VecG k ω) : 𝟙_ (VecG k ω) ⟶ dual X ⊗ X :=
  ofMat (Matrix.of fun (_ : PUnit) (p : X.ι × X.ι) =>
    if p.1 = p.2 then (evLScalar ω (X.deg p.1) : k) else 0) (by
    intro u p h
    simp only [Matrix.of_apply]
    rw [if_neg]
    intro hp
    apply h
    rw [unit_deg, tensor_deg, hp, inv_mul_cancel])

/-- The evaluation `X ⊗ X* ⟶ 𝟙` of the pivotal duality: the diagonal pairing, without any
scalar. -/
def pivotalEv (X : VecG k ω) : X ⊗ dual X ⟶ 𝟙_ (VecG k ω) :=
  ofMat (Matrix.of fun (p : X.ι × X.ι) (_ : PUnit) => if p.1 = p.2 then 1 else 0) (by
    intro p u h
    simp only [Matrix.of_apply]
    rw [if_neg]
    intro hp
    apply h
    rw [unit_deg, tensor_deg, hp, mul_inv_cancel])

/-- The entries of the coevaluation of the pivotal duality. -/
theorem mat_pivotalCoev (X : VecG k ω) (u : PUnit) (p : X.ι × X.ι) :
    mat (pivotalCoev X) u p = if p.1 = p.2 then (evLScalar ω (X.deg p.1) : k) else 0 := rfl

/-- The entries of the evaluation of the pivotal duality. -/
theorem mat_pivotalEv (X : VecG k ω) (p : X.ι × X.ι) (u : PUnit) :
    mat (pivotalEv X) p u = if p.1 = p.2 then 1 else 0 := rfl

/-- The first zigzag identity of the pivotal duality. -/
theorem pivotalEv_pivotalCoev (X : VecG k ω) :
    pivotalCoev X ▷ dual X ≫ (α_ (dual X) X (dual X)).hom ≫ dual X ◁ pivotalEv X =
      (λ_ (dual X)).hom ≫ (ρ_ (dual X)).inv := by
  apply hom_ext
  rintro ⟨⟨⟩, i⟩ ⟨j, ⟨⟩⟩
  rw [mat_leftUnitor_hom_comp, mat_rightUnitor_inv, mat_comp_apply]
  change ∑ x : (X.ι × X.ι) × X.ι, _ = _
  rw [Finset.sum_eq_single ((i, i), i)]
  · rw [mat_whiskerRight, mat_associator_hom_comp, mat_whiskerLeft, mat_pivotalCoev,
      mat_pivotalEv]
    have h := congrArg Units.val (mul_evLScalar (ω := ω) (X.deg i))
    simp only [Units.val_mul] at h
    by_cases hij : i = j
    · subst hij
      simpa [mul_comm] using h
    · simp [hij]
  · rintro ⟨⟨a, b⟩, c⟩ _ hne
    rw [mat_whiskerRight, mat_associator_hom_comp, mat_whiskerLeft, mat_pivotalCoev,
      mat_pivotalEv]
    by_cases h1 : i = c
    · subst h1
      by_cases h2 : a = b
      · subst h2
        by_cases h3 : a = i
        · subst h3
          exact absurd rfl hne
        · simp [h3]
      · simp [h2]
    · simp [h1]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- The second zigzag identity of the pivotal duality. -/
theorem pivotalCoev_pivotalEv (X : VecG k ω) :
    X ◁ pivotalCoev X ≫ (α_ X (dual X) X).inv ≫ pivotalEv X ▷ X =
      (ρ_ X).hom ≫ (λ_ X).inv := by
  apply hom_ext
  rintro ⟨i, ⟨⟩⟩ ⟨⟨⟩, j⟩
  rw [mat_rightUnitor_hom_comp, mat_leftUnitor_inv, mat_comp_apply]
  change ∑ x : X.ι × X.ι × X.ι, _ = _
  rw [Finset.sum_eq_single (i, (i, i))]
  · rw [mat_whiskerLeft, mat_associator_inv_comp, mat_whiskerRight, mat_pivotalCoev,
      mat_pivotalEv]
    have h := congrArg Units.val (inv_mul_evLScalar (ω := ω) (X.deg i))
    simp only [Units.val_mul] at h
    by_cases hij : i = j
    · subst hij
      simpa [mul_comm] using h
    · simp [hij]
  · rintro ⟨a, b, c⟩ _ hne
    rw [mat_whiskerLeft, mat_associator_inv_comp, mat_whiskerRight, mat_pivotalCoev,
      mat_pivotalEv]
    by_cases h1 : i = a
    · subst h1
      by_cases h2 : b = c
      · subst h2
        by_cases h3 : i = b
        · subst h3
          exact absurd rfl hne
        · simp [h3]
      · simp [h2]
    · simp [h1]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- The pivotal duality between `X*` and `X`. -/
@[reducible] def pivotalPairing (X : VecG k ω) : ExactPairing (Xᘁ : VecG k ω) X where
  coevaluation' := pivotalCoev X
  evaluation' := pivotalEv X
  coevaluation_evaluation' := pivotalCoev_pivotalEv X
  evaluation_coevaluation' := pivotalEv_pivotalCoev X

/-! ### Mates -/

/-- The transpose of a morphism, as a morphism between the duals. -/
def transposeHom {X Y : VecG k ω} (f : X ⟶ Y) : dual Y ⟶ dual X :=
  ofMat (Matrix.of fun (j : Y.ι) (i : X.ι) => mat f i j) (by
    intro j i h
    simp only [Matrix.of_apply]
    refine mat_eq_zero f fun h' => h ?_
    change (Y.deg j)⁻¹ = (X.deg i)⁻¹
    rw [h'])

/-- The entries of the transpose. -/
theorem mat_transposeHom {X Y : VecG k ω} (f : X ⟶ Y) (j : Y.ι) (i : X.ι) :
    mat (transposeHom f) j i = mat f i j := rfl

/-- The mate of a morphism is its transpose. -/
theorem rightAdjointMate_eq_transposeHom {X Y : VecG k ω} (f : X ⟶ Y) :
    fᘁ = transposeHom f := by
  refine PivotalCategoryB.eq_of_whiskerRight_comp_evaluation_eq (B := X) (B' := (Xᘁ : VecG k ω))
    ?_
  rw [rightAdjointMate_comp_evaluation]
  apply hom_ext
  rintro ⟨j, i⟩ ⟨⟩
  rw [mat_whiskerLeft_comp, mat_whiskerRight_comp]
  simp only [mat_rightEv, mat_transposeHom, mul_ite, mul_zero, Finset.sum_ite_eq,
    Finset.sum_ite_eq', Finset.mem_univ, if_true]
  by_cases h : X.deg i = Y.deg j
  · rw [h]
  · rw [mat_eq_zero f h, zero_mul, zero_mul]

/-- Morphisms slide through the plain evaluations as their mates. -/
theorem whiskerRight_comp_pivotalEv {X Y : VecG k ω} (f : X ⟶ Y) :
    f ▷ (Yᘁ : VecG k ω) ≫ pivotalEv Y = X ◁ fᘁ ≫ pivotalEv X := by
  rw [rightAdjointMate_eq_transposeHom]
  apply hom_ext
  rintro ⟨i, j⟩ ⟨⟩
  rw [mat_whiskerLeft_comp, mat_whiskerRight_comp]
  simp only [mat_pivotalEv, mat_transposeHom, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
    Finset.sum_ite_eq', Finset.mem_univ, if_true]

/-! ### Duals of tensor products -/

/-- The exchange of the two factors preserves degrees from `Y* ⊗ X*` to `(X ⊗ Y)*`. -/
theorem degPreserving_dualTensor (X Y : VecG k ω) :
    Obj.DegPreserving (dual Y ⊗ dual X) (dual (X ⊗ Y)) (Equiv.prodComm Y.ι X.ι) := fun p => by
  change (X.deg p.2 * Y.deg p.1)⁻¹ = (Y.deg p.1)⁻¹ * (X.deg p.2)⁻¹
  rw [mul_inv_rev]

/-- The scalar of the comparison `Y* ⊗ X* ⟶ (X ⊗ Y)*` on a pair of basis vectors of degrees
`h⁻¹` and `g⁻¹`. -/
def dualTensorScalar (ω : groupCohomology.mulCocycles₃ G kˣ) (g h : G) : kˣ :=
  ω.1 g 1 1 * ω.1 g h h⁻¹ * (ω.1 (g * h) h⁻¹ g⁻¹)⁻¹

/-- The cocycle identity behind the compatibility of the plain evaluations with the tensor
product: the cocycle equation at `(g, h, h⁻¹, g⁻¹)`. -/
theorem dualTensorScalar_eq (g h : G) :
    dualTensorScalar ω g h =
      ω.1 g h (h⁻¹ * g⁻¹) * (ω.1 h h⁻¹ g⁻¹)⁻¹ * (ω.1 1 1 g⁻¹)⁻¹ := by
  have h1 := groupCohomology.mem_mulCocycles₃.1 ω.2 g h h⁻¹ g⁻¹
  have h2 := groupCohomology.IsMulCocycle₃B.map_one_mid ω.2 g g⁻¹
  rw [mul_inv_cancel] at h1
  unfold dualTensorScalar
  apply Additive.ofMul.injective
  have h1 := congrArg Additive.ofMul h1
  have h2 := congrArg Additive.ofMul h2
  simp only [ofMul_mul, ofMul_inv] at h1 h2 ⊢
  linear_combination (norm := abel) -h1 - h2

/-- The comparison `Y* ⊗ X* ⟶ (X ⊗ Y)*`: the exchange of the two factors, scaled by
`dualTensorScalar`. -/
def dualTensorInv (X Y : VecG k ω) : dual Y ⊗ dual X ⟶ dual (X ⊗ Y) :=
  mono (Equiv.prodComm Y.ι X.ι) (degPreserving_dualTensor X Y)
    (fun p : Y.ι × X.ι => (dualTensorScalar ω (X.deg p.2) (Y.deg p.1) : k))

/-- The coevaluation of the tensor product of the dualities of `X` and `Y`, written with
associators and unitors. -/
theorem tensor_coevaluation_eq (X Y : VecG k ω) :
    η_ (X ⊗ Y) ((Yᘁ : VecG k ω) ⊗ (Xᘁ : VecG k ω)) =
      (((η_ X (Xᘁ : VecG k ω) ≫ (ρ_ X).inv ▷ (Xᘁ : VecG k ω)) ≫
        (X ◁ η_ Y (Yᘁ : VecG k ω)) ▷ (Xᘁ : VecG k ω)) ≫
        (α_ X Y (Yᘁ : VecG k ω)).inv ▷ (Xᘁ : VecG k ω)) ≫
        (α_ (X ⊗ Y) (Yᘁ : VecG k ω) (Xᘁ : VecG k ω)).hom := by
  rw [ExactPairing.tensor_coevaluation]
  monoidal

/-- The entries of the coevaluation of `X` with the coevaluation of `Y` inserted in the
middle. -/
theorem mat_coevaluation_insert (X Y : VecG k ω) (u : PUnit)
    (q : (X.ι × Y.ι × Y.ι) × X.ι) :
    mat ((η_ X (Xᘁ : VecG k ω) ≫ (ρ_ X).inv ▷ (Xᘁ : VecG k ω)) ≫
        (X ◁ η_ Y (Yᘁ : VecG k ω)) ▷ (Xᘁ : VecG k ω)) u q =
      if q.1.1 = q.2 ∧ q.1.2.1 = q.1.2.2 then (((ω.1 (X.deg q.1.1) 1 1)⁻¹ : kˣ) : k)
      else 0 := by
  obtain ⟨⟨x, y, y'⟩, x'⟩ := q
  rw [mat_comp_whiskerRight]
  change ∑ a : X.ι × PUnit, _ = _
  rw [Finset.sum_eq_single (x, PUnit.unit)]
  · rw [mat_comp_rightUnitor_inv_whiskerRight, mat_whiskerLeft, mat_rightCoev, mat_rightCoev]
    dsimp only
    by_cases h1 : x = x'
    · by_cases h2 : y = y'
      · rw [if_pos h1, if_pos rfl, if_pos h2, if_pos ⟨h1, h2⟩, one_mul, mul_one]
      · rw [if_pos rfl, if_neg h2, mul_zero, if_neg (fun h => h2 h.2)]
    · rw [if_neg h1, zero_mul, zero_mul, if_neg (fun h => h1 h.1)]
  · rintro ⟨a, ⟨⟩⟩ _ ha
    rw [mat_whiskerLeft, if_neg (fun h : a = x => ha (by rw [h])), mul_zero]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- The entries of the coevaluation of the tensor product of the dualities of `X` and `Y`. -/
theorem mat_tensor_coevaluation (X Y : VecG k ω) (u : PUnit)
    (q : (X.ι × Y.ι) × (Y.ι × X.ι)) :
    mat (η_ (X ⊗ Y) ((Yᘁ : VecG k ω) ⊗ (Xᘁ : VecG k ω))) u q =
      if q.1.1 = q.2.2 ∧ q.1.2 = q.2.1 then
        (((dualTensorScalar ω (X.deg q.1.1) (Y.deg q.1.2))⁻¹ : kˣ) : k)
      else 0 := by
  obtain ⟨⟨x, y⟩, ⟨y', x'⟩⟩ := q
  rw [tensor_coevaluation_eq, mat_comp_associator_hom, mat_comp_associator_inv_whiskerRight,
    mat_coevaluation_insert]
  dsimp only
  by_cases h : x = x' ∧ y = y'
  · obtain ⟨rfl, rfl⟩ := h
    rw [if_pos ⟨rfl, rfl⟩, if_pos ⟨rfl, rfl⟩, ← Units.val_mul, ← Units.val_mul]
    refine congrArg Units.val ?_
    change (ω.1 (X.deg x) 1 1)⁻¹ * (ω.1 (X.deg x) (Y.deg y) (Y.deg y)⁻¹)⁻¹ *
      ω.1 (X.deg x * Y.deg y) (Y.deg y)⁻¹ (X.deg x)⁻¹ = _
    unfold dualTensorScalar
    rw [mul_inv_rev, mul_inv_rev, inv_inv]
    ac_rfl
  · rw [if_neg h, if_neg h, zero_mul, zero_mul]

/-- The comparison carries the coevaluation of the tensor product of the dualities of `X` and
`Y` to the coevaluation of the duality of `X ⊗ Y`. -/
theorem tensor_coevaluation_comp_dualTensorInv (X Y : VecG k ω) :
    η_ (X ⊗ Y) ((Yᘁ : VecG k ω) ⊗ (Xᘁ : VecG k ω)) ≫ (X ⊗ Y) ◁ dualTensorInv X Y =
      η_ (X ⊗ Y) ((X ⊗ Y)ᘁ : VecG k ω) := by
  apply hom_ext
  rintro ⟨⟩ ⟨⟨x, y⟩, ⟨x', y'⟩⟩
  rw [dualTensorInv, whiskerLeft_mono, mat_comp_mono]
  change mat (η_ (X ⊗ Y) ((Yᘁ : VecG k ω) ⊗ (Xᘁ : VecG k ω))) PUnit.unit ((x, y), (y', x')) *
      (dualTensorScalar ω (X.deg x') (Y.deg y') : k) =
    mat (η_ (X ⊗ Y) ((X ⊗ Y)ᘁ : VecG k ω)) PUnit.unit ((x, y), (x', y'))
  rw [mat_tensor_coevaluation, mat_rightCoev]
  dsimp only
  by_cases h : x = x' ∧ y = y'
  · obtain ⟨rfl, rfl⟩ := h
    rw [if_pos ⟨rfl, rfl⟩, if_pos rfl, ← Units.val_mul, inv_mul_cancel, Units.val_one]
  · rw [if_neg h, zero_mul, if_neg (fun h' => h (Prod.ext_iff.mp h'))]

/-- The comparison of the dual of a tensor product with the tensor product of the duals is
the exchange of the two factors scaled by `dualTensorScalar`. -/
theorem rightDualTensorIso_inv_eq (X Y : VecG k ω) :
    (rightDualTensorIso X Y).inv = dualTensorInv X Y := by
  refine eq_of_coevaluation_comp_whiskerLeft_eq (B := X ⊗ Y)
    (B' := (Yᘁ : VecG k ω) ⊗ (Xᘁ : VecG k ω)) ?_
  rw [tensor_coevaluation_comp_dualTensorInv]
  exact PivotalCategoryB.coevaluation_comp_whiskerLeft_rightDualIso_inv _ _

/-- The evaluation of the tensor product of the pivotal dualities of `Y` and `X`, written with
associators and unitors. -/
theorem tensor_pivotalEv_eq (X Y : VecG k ω) :
    @ExactPairing.evaluation _ _ _ ((Yᘁ : VecG k ω) ⊗ (Xᘁ : VecG k ω)) (X ⊗ Y)
        (@ExactPairing.tensor _ _ _ (Yᘁ : VecG k ω) (Xᘁ : VecG k ω) Y X (pivotalPairing Y)
          (pivotalPairing X)) =
      (α_ X Y ((Yᘁ : VecG k ω) ⊗ (Xᘁ : VecG k ω))).hom ≫
        X ◁ (α_ Y (Yᘁ : VecG k ω) (Xᘁ : VecG k ω)).inv ≫
        X ◁ (pivotalEv Y ▷ (Xᘁ : VecG k ω)) ≫ X ◁ (λ_ (Xᘁ : VecG k ω)).hom ≫ pivotalEv X := by
  change 𝟙 _ ⊗≫ X ◁ (pivotalEv Y ▷ (Xᘁ : VecG k ω)) ⊗≫ pivotalEv X = _
  monoidal

/-- The entries of the plain evaluation of `Y` followed by the plain evaluation of `X`. -/
theorem mat_contract_pivotalEv (X Y : VecG k ω) (p : X.ι × (Y.ι × Y.ι) × X.ι) (u : PUnit) :
    mat (X ◁ (pivotalEv Y ▷ (Xᘁ : VecG k ω)) ≫ X ◁ (λ_ (Xᘁ : VecG k ω)).hom ≫ pivotalEv X)
        p u =
      if p.1 = p.2.2 ∧ p.2.1.1 = p.2.1.2 then (((ω.1 1 1 (X.deg p.1)⁻¹)⁻¹ : kˣ) : k)
      else 0 := by
  obtain ⟨x, ⟨y, y'⟩, x'⟩ := p
  rw [mat_whiskerLeft_comp]
  change ∑ z : PUnit × X.ι, _ = _
  rw [Finset.sum_eq_single (PUnit.unit, x')]
  · rw [mat_whiskerRight, mat_pivotalEv, mat_whiskerLeft_leftUnitor_hom_comp, mat_pivotalEv]
    dsimp only
    by_cases h1 : x = x'
    · subst h1
      by_cases h2 : y = y'
      · rw [if_pos rfl, if_pos h2, if_pos rfl, if_pos ⟨rfl, h2⟩, one_mul, mul_one]
        rfl
      · rw [if_pos rfl, if_neg h2, zero_mul, if_neg (fun h => h2 h.2)]
    · rw [if_neg h1, mul_zero, mul_zero, if_neg (fun h => h1 h.1)]
  · rintro ⟨⟨⟩, a⟩ _ ha
    rw [mat_whiskerRight, if_neg (fun h : x' = a => ha (by rw [h])), zero_mul]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- The entries of the evaluation of the tensor product of the pivotal dualities of `Y` and
`X`. -/
theorem mat_tensor_pivotalEv (X Y : VecG k ω) (p : (X.ι × Y.ι) × (Y.ι × X.ι)) (u : PUnit) :
    mat (@ExactPairing.evaluation _ _ _ ((Yᘁ : VecG k ω) ⊗ (Xᘁ : VecG k ω)) (X ⊗ Y)
        (@ExactPairing.tensor _ _ _ (Yᘁ : VecG k ω) (Xᘁ : VecG k ω) Y X (pivotalPairing Y)
          (pivotalPairing X))) p u =
      if p.1.1 = p.2.2 ∧ p.1.2 = p.2.1 then
        (dualTensorScalar ω (X.deg p.1.1) (Y.deg p.1.2) : k)
      else 0 := by
  obtain ⟨⟨x, y⟩, ⟨y', x'⟩⟩ := p
  rw [tensor_pivotalEv_eq, mat_associator_hom_comp, mat_whiskerLeft_associator_inv_comp,
    mat_contract_pivotalEv]
  dsimp only
  by_cases h : x = x' ∧ y = y'
  · obtain ⟨rfl, rfl⟩ := h
    rw [if_pos ⟨rfl, rfl⟩, if_pos ⟨rfl, rfl⟩, ← Units.val_mul, ← Units.val_mul]
    refine congrArg Units.val ?_
    rw [dualTensorScalar_eq, mul_assoc]
    rfl
  · rw [if_neg h, if_neg h, mul_zero, mul_zero]

/-- The plain evaluation of a tensor product is the tensor product of the plain evaluations,
under the comparison of the duals. -/
theorem whiskerLeft_rightDualTensorIso_inv_comp_pivotalEv (X Y : VecG k ω) :
    (X ⊗ Y) ◁ (rightDualTensorIso X Y).inv ≫ pivotalEv (X ⊗ Y) =
      @ExactPairing.evaluation _ _ _ ((Yᘁ : VecG k ω) ⊗ (Xᘁ : VecG k ω)) (X ⊗ Y)
        (@ExactPairing.tensor _ _ _ (Yᘁ : VecG k ω) (Xᘁ : VecG k ω) Y X (pivotalPairing Y)
          (pivotalPairing X)) := by
  rw [rightDualTensorIso_inv_eq]
  apply hom_ext
  rintro ⟨⟨x, y⟩, ⟨y', x'⟩⟩ ⟨⟩
  rw [mat_tensor_pivotalEv, dualTensorInv, mat_whiskerLeft_mono_comp, mat_pivotalEv]
  change (dualTensorScalar ω (X.deg x') (Y.deg y') : k) *
      (if (x, y) = (x', y') then 1 else 0) =
    if x = x' ∧ y = y' then (dualTensorScalar ω (X.deg x) (Y.deg y) : k) else 0
  by_cases h : x = x' ∧ y = y'
  · obtain ⟨rfl, rfl⟩ := h
    rw [if_pos rfl, if_pos ⟨rfl, rfl⟩, mul_one]
  · rw [if_neg h, if_neg (fun h' => h (Prod.ext_iff.mp h')), mul_zero]

end VecG

/-- The canonical pivotal structure of the category `Vec_G^ω` of `G`-graded vector spaces with
associator twisted by a 3-cocycle `ω`.  The double dual `X**` of an object `X` has the basis
of `X`, with the same degrees, and the pivotal isomorphism `X ≅ X**` is the one whose
composite with the evaluation `X** ⊗ X* ⟶ 𝟙` is the pairing `X ⊗ X* ⟶ 𝟙` of the basis of `X`
with the dual basis, without any scalar.  When `ω = 1` its matrix is the identity matrix: it
is the canonical isomorphism of a vector space with its double dual.  For every `ω` both
traces of an endomorphism are the trace of its matrix, so that every `δ_g` has dimension `1`
on both sides.

Convention: matrix model `VecG` over a commutative ring, duals of its rigid structure; the source has `ω = 1`, where the isomorphism is the identity matrix; for a general 3-cocycle the entry at a basis vector of degree `g` is the inverse of the evaluation scalar of `X*` at `g⁻¹`, so each `δ_g` has dimension 1.

See more: egno-tensor-categories p.91 -/
instance VecG.pivotalCategory {k : Type u} [CommRing k] {G : Type v} [Group G]
    (ω : groupCohomology.mulCocycles₃ G kˣ) : PivotalCategoryB (VecG k ω) :=
  PivotalCategoryB.ofLeftDualPairings VecG.pivotalPairing
    (fun f => VecG.whiskerRight_comp_pivotalEv f)
    VecG.whiskerLeft_rightDualTensorIso_inv_comp_pivotalEv

end TensorCat
