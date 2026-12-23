/-
Tests for the signed braiding of graded vector spaces.
-/
import Canon.Lemmas.Published5.TensorNonzero
import Canon.Published5.SignedBraiding

/-!
# Tests for the signed braiding of graded vector spaces

* the value on the tensor product of two homogeneous elements (`signedBraiding_tmul`);
* for odd levels the signed braiding is Mathlib's braiding of graded objects
  (`signedBraiding_eq_braiding`); for even levels it is minus this braiding on the tensor product of
  two elements of odd degrees (`signedBraiding_tmul_of_odd`), so it is another map
  (`signedBraiding_ne_braiding`);
* the signed braidings of a level make the monoidal category of graded vector spaces a symmetric
  monoidal category (`symmetricCategory`).
-/

namespace Published5.SignedBraiding

noncomputable section

open CategoryTheory GradedObject.Monoidal

open scoped MonoidalCategory TensorProduct

universe u

variable {K : Type u} [Field K] (r : ℕ) (V W U : GradedObject ℤ (ModuleCat.{u} K))

/-- The restriction of the signed braiding to the summand of two homogeneous parts. -/
theorem ι_signedBraiding (k l j : ℤ) (h : k + l = j) :
    ιTensorObj V W k l j h ≫ signedBraiding r V W j = ((r - 1 : ℤ) * k * l).negOnePow •
      ((β_ (V k) (W l)).hom ≫ ιTensorObj W V l k j (by rw [add_comm, h])) :=
  ι_tensorObjDesc _ _ _ _

/-- The restriction of Mathlib's braiding to the summand of two homogeneous parts. -/
theorem ι_braiding (k l j : ℤ) (h : k + l = j) : ιTensorObj V W k l j h ≫ (braiding V W).hom j =
    (β_ (V k) (W l)).hom ≫ ιTensorObj W V l k j (by rw [add_comm, h]) :=
  ι_tensorObjDesc (X₁ := V) (X₂ := W) (fun k l h => (β_ (V k) (W l)).hom ≫
    ιTensorObj W V l k j (by rw [add_comm, h])) k l h

/-- The value of the signed braiding on the tensor product of two homogeneous elements. -/
theorem signedBraiding_tmul (k l j : ℤ) (h : k + l = j) (x : V k) (y : W l) :
    (signedBraiding r V W j).hom ((ιTensorObj V W k l j h).hom (x ⊗ₜ y)) =
      ((r - 1 : ℤ) * k * l).negOnePow •
        (ιTensorObj W V l k j (by rw [add_comm, h])).hom (y ⊗ₜ x) :=
  congrArg (fun f => f.hom (x ⊗ₜ[K] y)) (ι_signedBraiding r V W k l j h)

/-- For odd levels the signed braiding is Mathlib's braiding of graded objects. -/
theorem signedBraiding_eq_braiding (hr : Odd r) : signedBraiding r V W = (β_ V W).hom := by
  funext j
  refine tensorObj_ext (X₁ := V) (X₂ := W) _ _ fun k l h => ?_
  have hs : ((r - 1 : ℤ) * k * l).negOnePow = 1 := Int.negOnePow_even _ (by
    obtain ⟨n, rfl⟩ := hr
    exact ⟨n * k * l, by push_cast; ring⟩)
  rw [ι_signedBraiding, hs, one_smul]
  exact (ι_braiding V W k l j h).symm

/-- For even levels two elements of odd degrees are exchanged with a sign. -/
theorem signedBraiding_tmul_of_odd (hr : Even r) {k l : ℤ} (hk : Odd k) (hl : Odd l) (j : ℤ)
    (h : k + l = j) (x : V k) (y : W l) :
    (signedBraiding r V W j).hom ((ιTensorObj V W k l j h).hom (x ⊗ₜ y)) =
      -(ιTensorObj W V l k j (by rw [add_comm, h])).hom (y ⊗ₜ x) := by
  have hr' : Odd (r - 1 : ℤ) := ((Int.even_coe_nat r).2 hr).sub_odd odd_one
  rw [signedBraiding_tmul, Int.negOnePow_odd _ ((hr'.mul hk).mul hl), Units.neg_smul, one_smul]

/-- For even levels the signed braiding is not Mathlib's braiding: they differ on the graded vector
space with the field in every degree, unless the characteristic is `2`. -/
theorem signedBraiding_ne_braiding (hr : Even r) (h2 : (2 : K) ≠ 0) :
    signedBraiding r (fun _ => ModuleCat.of K K) (fun _ => ModuleCat.of K K) ≠ (β_ _ _).hom := by
  intro h
  let V : GradedObject ℤ (ModuleCat.{u} K) := fun _ => ModuleCat.of K K
  have h₁ : (ιTensorObj V V 1 1 2 rfl).hom ((1 : K) ⊗ₜ[K] (1 : K)) =
      -(ιTensorObj V V 1 1 2 rfl).hom ((1 : K) ⊗ₜ[K] (1 : K)) :=
    (congrArg (fun f => f.hom ((1 : K) ⊗ₜ[K] (1 : K))) (ι_braiding V V 1 1 2 rfl)).symm.trans
      ((congrArg (fun f => (f 2).hom ((ιTensorObj V V 1 1 2 rfl).hom ((1 : K) ⊗ₜ[K] (1 : K))))
        h.symm).trans (signedBraiding_tmul_of_odd r V V hr odd_one odd_one 2 rfl _ _))
  have h₂ : (2 : K) • (ιTensorObj V V 1 1 2 rfl).hom ((1 : K) ⊗ₜ[K] (1 : K)) = 0 := by
    rw [two_smul]
    exact add_eq_zero_iff_eq_neg.2 h₁
  exact ιTensorObj_tmul_ne_zero V V 1 1 2 rfl one_ne_zero one_ne_zero
    ((smul_eq_zero.1 h₂).resolve_left h2)

/-- The signed braiding is a symmetry. -/
theorem signedBraiding_comp_signedBraiding :
    signedBraiding r V W ≫ signedBraiding r W V = 𝟙 (V ⊗ W) := by
  funext j
  refine tensorObj_ext (X₁ := V) (X₂ := W) _ _ fun k l h => ?_
  have h₁ : ιTensorObj V W k l j h ≫ signedBraiding r V W j ≫ signedBraiding r W V j =
      ιTensorObj V W k l j h := by
    rw [← Category.assoc, ι_signedBraiding, Linear.units_smul_comp, Category.assoc,
      ι_signedBraiding, Linear.comp_units_smul, smul_smul, ← Int.negOnePow_add,
      mul_right_comm _ l k, Int.negOnePow_even _ ⟨_, rfl⟩, one_smul,
      SymmetricCategory.symmetry_assoc]
  exact h₁.trans (Category.comp_id _).symm

/-- The signed braiding is natural. -/
theorem tensorHom_comp_signedBraiding {V W} {V' W' : GradedObject ℤ (ModuleCat.{u} K)} (f : V ⟶ V')
    (g : W ⟶ W') : (f ⊗ₘ g) ≫ signedBraiding r V' W' = signedBraiding r V W ≫ (g ⊗ₘ f) := by
  funext j
  refine tensorObj_ext (X₁ := V) (X₂ := W) _ _ fun k l h => ?_
  have h₁ : ιTensorObj V W k l j h ≫ tensorHom f g j ≫ signedBraiding r V' W' j =
      ιTensorObj V W k l j h ≫ signedBraiding r V W j ≫ tensorHom g f j := by
    rw [← Category.assoc, ι_tensorHom, Category.assoc, ι_signedBraiding,
      ← Category.assoc _ _ (tensorHom g f j), ι_signedBraiding, Linear.units_smul_comp,
      Linear.comp_units_smul, Category.assoc, ι_tensorHom,
      BraidedCategory.braiding_naturality_assoc]
  exact h₁

section Hexagon

/-- The signed braiding is a multiple of Mathlib's braiding on every summand. -/
theorem ι_signedBraiding_eq_smul (k l j : ℤ) (h : k + l = j) :
    ιTensorObj V W k l j h ≫ signedBraiding r V W j = ((r - 1 : ℤ) * k * l).negOnePow •
      (ιTensorObj V W k l j h ≫ (braiding V W).hom j) := by
  rw [ι_signedBraiding, ι_braiding]

/-- A sign can be taken out of a tensor product of maps. -/
theorem units_smul_whiskerRight {X Y : ModuleCat.{u} K} (a : ℤˣ) (f : X ⟶ Y)
    (Z : ModuleCat.{u} K) : (a • f) ▷ Z = a • f ▷ Z := by
  obtain rfl | rfl := Int.units_eq_one_or a
  · simp
  · simp only [Units.neg_smul, one_smul]
    exact ((MonoidalCategory.tensoringRight (ModuleCat.{u} K)).obj Z).map_neg

/-- A sign can be taken out of a tensor product of maps. -/
theorem whiskerLeft_units_smul {X Y : ModuleCat.{u} K} (a : ℤˣ) (f : X ⟶ Y)
    (Z : ModuleCat.{u} K) : Z ◁ (a • f) = a • Z ◁ f := by
  obtain rfl | rfl := Int.units_eq_one_or a
  · simp
  · simp only [Units.neg_smul, one_smul]
    exact ((MonoidalCategory.tensoringLeft (ModuleCat.{u} K)).obj Z).map_neg

/-- The exchange of the first of three factors with the other two. -/
theorem ι₃'_associator_signedBraiding (k l m j : ℤ) (h : k + l + m = j) :
    ιTensorObj₃' V W U k l m j h ≫ (associator V W U).hom j ≫ signedBraiding r V (W ⊗ U) j =
      ((r - 1 : ℤ) * k * (l + m)).negOnePow • (ιTensorObj₃' V W U k l m j h ≫
        (associator V W U).hom j ≫ (braiding V (W ⊗ U)).hom j) := by
  rw [ιTensorObj₃'_associator_hom_assoc, ιTensorObj₃'_associator_hom_assoc,
    ιTensorObj₃_eq V W U k l m j h _ rfl, Category.assoc, Category.assoc]
  have h₁ : ιTensorObj V (tensorObj W U) k (l + m) j (by rw [← h, add_assoc]) ≫
      signedBraiding r V (W ⊗ U) j = _ :=
    ι_signedBraiding_eq_smul r V (W ⊗ U) k (l + m) j (by rw [← h, add_assoc])
  rw [h₁, Linear.comp_units_smul, Linear.comp_units_smul]
  rfl

/-- The exchange of the first two of three factors. -/
theorem ι₃'_whiskerRight_signedBraiding (k l m j : ℤ) (h : k + l + m = j) :
    ιTensorObj₃' V W U k l m j h ≫ whiskerRight (signedBraiding r V W) U j =
      ((r - 1 : ℤ) * k * l).negOnePow • (ιTensorObj₃' V W U k l m j h ≫
        whiskerRight (braiding V W).hom U j) := by
  have h₁ := congrArg (· ▷ U m) (ι_signedBraiding_eq_smul r V W k l (k + l) rfl)
  rw [units_smul_whiskerRight, MonoidalCategory.comp_whiskerRight,
    MonoidalCategory.comp_whiskerRight] at h₁
  rw [ιTensorObj₃'_eq V W U k l m j h _ rfl, Category.assoc, ι_tensorHom, Category.assoc,
    ι_tensorHom, GradedObject.categoryOfGradedObjects_id, MonoidalCategory.tensorHom_id,
    MonoidalCategory.tensorHom_id, ← Category.assoc, ← Category.assoc, ← Linear.units_smul_comp]
  exact congrArg (· ≫ _) h₁

/-- The exchange of the last two of three factors. -/
theorem ι₃_whiskerLeft_signedBraiding (k l m j : ℤ) (h : k + l + m = j) :
    ιTensorObj₃ V W U k l m j h ≫ whiskerLeft V (signedBraiding r W U) j =
      ((r - 1 : ℤ) * l * m).negOnePow • (ιTensorObj₃ V W U k l m j h ≫
        whiskerLeft V (braiding W U).hom j) := by
  have h₁ := congrArg (V k ◁ ·) (ι_signedBraiding_eq_smul r W U l m (l + m) rfl)
  rw [whiskerLeft_units_smul, MonoidalCategory.whiskerLeft_comp,
    MonoidalCategory.whiskerLeft_comp] at h₁
  rw [ιTensorObj₃_eq V W U k l m j h _ rfl, Category.assoc, ι_tensorHom, Category.assoc,
    ι_tensorHom, GradedObject.categoryOfGradedObjects_id, MonoidalCategory.id_tensorHom,
    MonoidalCategory.id_tensorHom, ← Category.assoc, ← Category.assoc, ← Linear.units_smul_comp]
  exact congrArg (· ≫ _) h₁

/-- Mathlib's exchange of the first two of three factors. -/
theorem ι₃'_whiskerRight_braiding (k l m j : ℤ) (h : k + l + m = j) :
    ιTensorObj₃' V W U k l m j h ≫ whiskerRight (braiding V W).hom U j =
      (β_ (V k) (W l)).hom ▷ U m ≫ ιTensorObj₃' W V U l k m j (by rw [add_comm l k, h]) := by
  have h₁ := congrArg (· ▷ U m) (ι_braiding V W k l (k + l) rfl)
  rw [MonoidalCategory.comp_whiskerRight, MonoidalCategory.comp_whiskerRight] at h₁
  rw [ιTensorObj₃'_eq V W U k l m j h _ rfl, Category.assoc, ι_tensorHom,
    GradedObject.categoryOfGradedObjects_id, MonoidalCategory.tensorHom_id,
    ιTensorObj₃'_eq W V U l k m j _ (k + l) (add_comm l k), ← Category.assoc, ← Category.assoc]
  exact congrArg (· ≫ _) h₁

/-- The hexagon identity of the signed braiding. -/
theorem hexagon_signedBraiding :
    (α_ V W U).hom ≫ signedBraiding r V (W ⊗ U) ≫ (α_ W U V).hom =
      signedBraiding r V W ▷ U ≫ (α_ W V U).hom ≫ W ◁ signedBraiding r V U := by
  funext j
  refine tensorObj₃'_ext (X₁ := V) (X₂ := W) (X₃ := U) _ _ fun k l m h => ?_
  have h₁ : ιTensorObj₃' V W U k l m j h ≫ (associator V W U).hom j ≫
      (braiding V (W ⊗ U)).hom j ≫ (associator W U V).hom j =
        ιTensorObj₃' V W U k l m j h ≫ whiskerRight (braiding V W).hom U j ≫
          (associator W V U).hom j ≫ whiskerLeft W (braiding V U).hom j :=
    congrArg (ιTensorObj₃' V W U k l m j h ≫ ·) (congrFun (hexagon_forward V W U) j)
  have h₂ : ιTensorObj₃' V W U k l m j h ≫ (associator V W U).hom j ≫
      signedBraiding r V (W ⊗ U) j ≫ (associator W U V).hom j =
        ((r - 1 : ℤ) * k * (l + m)).negOnePow • (ιTensorObj₃' V W U k l m j h ≫
          (associator V W U).hom j ≫ (braiding V (W ⊗ U)).hom j ≫ (associator W U V).hom j) := by
    have h := congrArg (· ≫ (associator W U V).hom j)
      (ι₃'_associator_signedBraiding r V W U k l m j h)
    rw [Linear.units_smul_comp] at h
    simpa only [Category.assoc] using h
  have h₃ : ιTensorObj₃' V W U k l m j h ≫ whiskerRight (signedBraiding r V W) U j ≫
      (associator W V U).hom j ≫ whiskerLeft W (signedBraiding r V U) j =
        (((r - 1 : ℤ) * k * l).negOnePow * ((r - 1 : ℤ) * k * m).negOnePow) •
          (ιTensorObj₃' V W U k l m j h ≫ whiskerRight (braiding V W).hom U j ≫
            (associator W V U).hom j ≫ whiskerLeft W (braiding V U).hom j) := by
    rw [← Category.assoc, ι₃'_whiskerRight_signedBraiding, ι₃'_whiskerRight_braiding,
      ← Category.assoc (ιTensorObj₃' V W U k l m j h), ι₃'_whiskerRight_braiding,
      Linear.units_smul_comp, Category.assoc, ιTensorObj₃'_associator_hom_assoc,
      ι₃_whiskerLeft_signedBraiding, Linear.comp_units_smul, Linear.comp_units_smul, smul_smul,
      Category.assoc, ιTensorObj₃'_associator_hom_assoc]
  refine h₂.trans (Eq.trans ?_ h₃.symm)
  rw [h₁, ← Int.negOnePow_add, mul_add]

end Hexagon

/-- The signed braiding as an isomorphism. -/
def iso : V ⊗ W ≅ W ⊗ V where
  hom := signedBraiding r V W
  inv := signedBraiding r W V
  hom_inv_id := signedBraiding_comp_signedBraiding r V W
  inv_hom_id := signedBraiding_comp_signedBraiding r W V

variable (K) in
/-- The signed braidings of a level make the monoidal category of graded vector spaces a symmetric
monoidal category. -/
abbrev symmetricCategory : SymmetricCategory (GradedObject ℤ (ModuleCat.{u} K)) where
  braiding V W := iso r V W
  braiding_naturality_right V _ _ f := by
    rw [← MonoidalCategory.id_tensorHom, ← MonoidalCategory.tensorHom_id]
    exact tensorHom_comp_signedBraiding r (𝟙 V) f
  braiding_naturality_left f W := by
    rw [← MonoidalCategory.id_tensorHom, ← MonoidalCategory.tensorHom_id]
    exact tensorHom_comp_signedBraiding r f (𝟙 W)
  hexagon_forward V W U := hexagon_signedBraiding r V W U
  hexagon_reverse V W U := by
    let e₁ : (U ⊗ V) ⊗ W ≅ V ⊗ (W ⊗ U) := α_ U V W ≪≫ iso r U (V ⊗ W) ≪≫ α_ V W U
    let e₂ : (U ⊗ V) ⊗ W ≅ V ⊗ (W ⊗ U) :=
      MonoidalCategory.whiskerRightIso (iso r U V) W ≪≫ α_ V U W ≪≫
        MonoidalCategory.whiskerLeftIso V (iso r U W)
    have h : e₁ = e₂ := Iso.ext (hexagon_signedBraiding r U V W)
    have h' := congrArg Iso.inv h
    simpa [e₁, e₂, iso] using h'
  symmetry V W := signedBraiding_comp_signedBraiding r V W

end

end Published5.SignedBraiding
