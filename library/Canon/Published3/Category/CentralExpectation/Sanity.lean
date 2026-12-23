/-
Tests for the conditional expectation onto the morphisms of the Drinfeld centre.
-/
import Canon.Published3.Category.CentralExpectation
import Canon.Lemmas.Center.LaxHalfBraiding
import Canon.Lemmas.Links3.Category.CentralAverage
import Canon.Lemmas.TensorCat.VecG.CharacterHalfBraiding
import Canon.Lemmas.TensorCat.VecG.SemisimpleSpherical
import Mathlib.LinearAlgebra.Projection
import Mathlib.RingTheory.IntegralDomain

/-!
# The conditional expectation onto the Drinfeld centre, tested

* The operator is the weighted sum of loops that is drawn in the source.
* In a semisimple spherical category of non-zero dimension it is a projection onto the morphisms of
  the Drinfeld centre, and it commutes with composition by these morphisms on either side.  It does
  not depend on the choice of the simple objects.
* Example: the unit object of the category of vector spaces graded by a finite group, with the
  half-braidings given by two characters.  Between equal characters every morphism is kept, between
  different ones every morphism is sent to zero.
-/

noncomputable section

namespace Published3.CentralExpectationSanity

open CategoryTheory MonoidalCategory
open TensorCat TensorCat.DrinfeldCenter

universe w v u

section General

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [PivotalCategoryB C] {ι : Type*} [Fintype ι] {S : ι → C}

omit [Preadditive C] [MonoidalPreadditive C] [RightRigidCategory C] in
/-- A cap on two strands slides through a strand of the Drinfeld centre. -/
theorem halfBraiding_cap (Y : TensorCat.DrinfeldCenter C) {W W' : C} (e : W ⊗ W' ⟶ 𝟙_ C) :
    (halfBraiding Y W).inv ▷ W' ≫ (α_ _ _ _).hom ≫ (forget C).obj Y ◁ e ≫ (ρ_ _).hom =
      (α_ _ _ _).hom ≫ W ◁ (halfBraiding Y W').hom ≫ (α_ _ _ _).inv ≫ e ▷ (forget C).obj Y ≫
        (λ_ _).hom := by
  have h1 : (halfBraiding Y (𝟙_ C)).hom = (ρ_ _).hom ≫ (λ_ _).inv :=
    HalfBraiding.β_unit_hom (Sigma.snd (show Center C from Y))
  have h := halfBraiding_naturality Y e =≫ (λ_ _).hom
  rw [h1, halfBraiding_tensor] at h
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id] at h
  rw [h]
  simp

/-- **The picture of the source.** In the `i`-th summand the coevaluation of `S i` is created to the
right of `X`, the strand `S i` crosses `X` by the half-braiding `e_X(S i)`, the morphism `t` is
applied, the dual strand crosses `Y` by the half-braiding `e_Y((S i)*)`, and the loop is closed by
the pivotal evaluation `S i ⊗ (S i)* ⟶ 𝟙`. -/
theorem centralExpectation_eq_sum (X Y : TensorCat.DrinfeldCenter C)
    (t : (forget C).obj X ⟶ (forget C).obj Y) :
    centralExpectation k S X Y t = (∑ᶠ i, PivotalCategoryB.scalarDim k (S i) ^ 2)⁻¹ •
      ∑ i, PivotalCategoryB.scalarDim k (S i) •
        ((ρ_ _).inv ≫ (forget C).obj X ◁ η_ (S i) (S i)ᘁ ≫ (α_ _ _ _).inv ≫
          (halfBraiding X (S i)).hom ▷ (S i)ᘁ ≫ (S i ◁ t) ▷ (S i)ᘁ ≫ (α_ _ _ _).hom ≫
          S i ◁ (halfBraiding Y (S i)ᘁ).hom ≫ (α_ _ _ _).inv ≫
          ((PivotalCategoryB.pivotalIso (S i)).hom ▷ (S i)ᘁ ≫
            ε_ (S i)ᘁ (((S i)ᘁ : C)ᘁ : C)) ▷ (forget C).obj Y ≫ (λ_ _).hom) := by
  refine congrArg _ (Finset.sum_congr rfl fun i _ => congrArg _ ?_)
  dsimp only [CenterAveraging.conj, Pivotal.rightPartialTrace]
  rw [PivotalCategoryB.leftDualPairing_evaluation, comp_whiskerRight, comp_whiskerRight]
  simp only [Category.assoc]
  rw [halfBraiding_cap]

/-- The operator fixes the morphisms of the Drinfeld centre of a spherical category of non-zero
dimension. -/
theorem centralExpectation_forget_map [IsSpherical C] (h1 : IsSimpleObject k (𝟙_ C))
    (hdim : PivotalCategoryB.categoryDim k S ≠ 0) {X Y : TensorCat.DrinfeldCenter C} (φ : X ⟶ Y) :
    centralExpectation k S X Y ((forget C).map φ) = (forget C).map φ := by
  refine (congrArg ((PivotalCategoryB.categoryDim k S)⁻¹ • ·)
    (average_map_of_isSpherical h1 S φ)).trans ?_
  rw [smul_smul, inv_mul_cancel₀ hdim, one_smul]

/-- **Lemma 3.10 of the source, first part.**  In a semisimple spherical category of non-zero
dimension with finitely many simple objects the operator is a projection onto the morphisms of the
Drinfeld centre. -/
theorem isProj_centralExpectation [IsSpherical C] (hS : IsSplittingFamily k S)
    (h1 : IsSimpleObject k (𝟙_ C)) (hdim : PivotalCategoryB.categoryDim k S ≠ 0)
    (X Y : TensorCat.DrinfeldCenter C) :
    LinearMap.IsProj (LinearMap.range ((forget C).mapLinearMap k (X := X) (Y := Y)))
      (centralExpectation k S X Y) where
  map_mem t := ⟨(PivotalCategoryB.categoryDim k S)⁻¹ •
    homMk _ (average_comm_of_isSplittingFamily hS h1 X Y t), rfl⟩
  map_id := by
    rintro _ ⟨φ, rfl⟩
    exact centralExpectation_forget_map h1 hdim φ

/-- **Lemma 3.10 of the source, second part.**  The operators commute with composition by morphisms
of the Drinfeld centre on either side: `E(c ∘ b ∘ a) = c ∘ E(b) ∘ a`. -/
theorem centralExpectation_comp {X Y Z T : TensorCat.DrinfeldCenter C} (a : X ⟶ Y)
    (b : (forget C).obj Y ⟶ (forget C).obj Z) (c : Z ⟶ T) :
    centralExpectation k S X T ((forget C).map a ≫ b ≫ (forget C).map c) =
      (forget C).map a ≫ centralExpectation k S Y Z b ≫ (forget C).map c := by
  let _ := fun i => PivotalCategoryB.leftDualPairing (S i)
  dsimp only [centralExpectation, LinearMap.coe_mk, AddHom.coe_mk]
  rw [CenterAveraging.average_comp, Linear.smul_comp, Linear.comp_smul]

/-- The operator does not depend on the choice of one simple object from each isomorphism class. -/
theorem centralExpectation_eq_of_isSplittingFamily {ι' : Type*} [Fintype ι'] {S' : ι' → C}
    (hS : IsSplittingFamily k S) (hS' : IsSplittingFamily k S') (X Y : TensorCat.DrinfeldCenter C) :
    centralExpectation k S X Y = centralExpectation k S' X Y := by
  obtain ⟨e, he⟩ := exists_equiv_of_complete hS.isSimpleObject hS.2.1 (fun X hX => hS.exists_iso hX)
    hS'.isSimpleObject hS'.2.1 (fun X hX => hS'.exists_iso hX)
  let _ := fun i => PivotalCategoryB.leftDualPairing (S i)
  let _ := fun i => PivotalCategoryB.leftDualPairing (S' i)
  refine LinearMap.ext fun t => ?_
  change (PivotalCategoryB.categoryDim k S)⁻¹ • (∑ i, PivotalCategoryB.scalarDim k (S i) •
      Pivotal.rightPartialTrace (S i) (S i)ᘁ (CenterAveraging.conj X Y t (S i))) =
    (PivotalCategoryB.categoryDim k S')⁻¹ • ∑ i, PivotalCategoryB.scalarDim k (S' i) •
      Pivotal.rightPartialTrace (S' i) (S' i)ᘁ (CenterAveraging.conj X Y t (S' i))
  refine congrArg₂ (fun (a : k) b => a⁻¹ • b) (PivotalCategoryB.categoryDim_eq_of_equiv e he)
    (Fintype.sum_equiv e _ _ fun i => ?_)
  obtain ⟨f⟩ := he i
  have h := Pivotal.rightPartialTrace_cyclic (S i) (S i)ᘁ (S' (e i)) (S' (e i))ᘁ f.hom
    (PivotalCategoryB.matesAgree f.hom)
    (CenterAveraging.conj X Y t (S' (e i)) ≫ (forget C).obj Y ◁ f.inv)
  rw [← Category.assoc, CenterAveraging.conj_natural, Category.assoc, Category.assoc,
    ← MonoidalCategory.whiskerLeft_comp, ← MonoidalCategory.whiskerLeft_comp, Iso.hom_inv_id,
    Iso.inv_hom_id, MonoidalCategory.whiskerLeft_id, MonoidalCategory.whiskerLeft_id,
    Category.comp_id, Category.comp_id] at h
  exact congrArg₂ (fun (a : k) b => a • b) (PivotalCategoryB.scalarDim_eq_of_iso k f) h

/-- A morphism that commutes with the half-braidings at the simple objects `S i` up to scalars `c i`
is multiplied by the mean of these scalars, with the weights `dᵢ²`. -/
theorem centralExpectation_eq_smul [IsSpherical C] (h1 : IsSimpleObject k (𝟙_ C))
    {X Y : TensorCat.DrinfeldCenter C} {t : (forget C).obj X ⟶ (forget C).obj Y} {c : ι → k}
    (hc : ∀ i, (halfBraiding X (S i)).hom ≫ S i ◁ t = c i • (t ▷ S i ≫ (halfBraiding Y (S i)).hom)) :
    centralExpectation k S X Y t = ((∑ i, PivotalCategoryB.scalarDim k (S i) ^ 2)⁻¹ *
      ∑ i, PivotalCategoryB.scalarDim k (S i) ^ 2 * c i) • t := by
  let _ := fun i => PivotalCategoryB.leftDualPairing (S i)
  have hd : ∀ i, Pivotal.rightTrace (S i) (S i)ᘁ (𝟙 (S i)) =
      PivotalCategoryB.scalarDim k (S i) • 𝟙 (𝟙_ C) := fun i => by
    rw [← PivotalCategoryB.rightTrace_eq, ← IsSpherical.leftTrace_eq_rightTrace]
    exact (endScalar_smul_id_eq h1 (PivotalCategoryB.dim (S i))).symm
  have hconj : ∀ i, CenterAveraging.conj X Y t (S i) = (c i • t) ▷ S i ≫ 𝟙 _ := fun i => by
    dsimp only [CenterAveraging.conj]
    rw [← Category.assoc, Iso.comp_inv_eq, hc]
    simp
  rw [← smul_smul, Finset.sum_smul, ← finsum_eq_sum_of_fintype]
  refine congrArg _ (Finset.sum_congr rfl fun i _ => ?_)
  dsimp only
  rw [hconj, Pivotal.rightPartialTrace_comp_left, Pivotal.rightPartialTrace_id, hd,
    MonoidalLinear.whiskerLeft_smul, MonoidalCategory.whiskerLeft_id, Linear.smul_comp,
    Linear.smul_comp, Linear.comp_smul, Linear.comp_smul, Category.id_comp, Iso.inv_hom_id,
    Category.comp_id, smul_smul, smul_smul]
  congr 1
  ring

end General

section Example

variable {k : Type u} [Field k] {G : Type v} [Group G] [Fintype G]
  {ω : groupCohomology.mulCocycles₃ G kˣ}

/-- Between the unit objects with the half-braidings of two characters `χ` and `ψ` of a finite group
`G`, the operator is multiplication by the mean of `χ g / ψ g`. -/
theorem centralExpectation_character {χ ψ : G →* kˣ} {a b : HalfBraiding (𝟙_ (VecG k ω))}
    (ha : ∀ g, (a.β (VecG.single k ω g)).hom =
      ((χ g : kˣ) : k) • ((λ_ (VecG.single k ω g)).hom ≫ (ρ_ (VecG.single k ω g)).inv))
    (hb : ∀ g, (b.β (VecG.single k ω g)).hom =
      ((ψ g : kˣ) : k) • ((λ_ (VecG.single k ω g)).hom ≫ (ρ_ (VecG.single k ω g)).inv))
    (t : 𝟙_ (VecG k ω) ⟶ 𝟙_ (VecG k ω)) :
    centralExpectation k (fun g : G => VecG.single k ω g) (DrinfeldCenter.mk _ a)
      (DrinfeldCenter.mk _ b) t = ((Fintype.card G : k)⁻¹ * ∑ g, ((χ g / ψ g : kˣ) : k)) • t := by
  have h1 : IsSimpleObject k (𝟙_ (VecG k ω)) := IsFusion.unit_end
  have hd : ∀ g, PivotalCategoryB.scalarDim k (VecG.single k ω g) = 1 := fun g => by
    unfold PivotalCategoryB.scalarDim
    rw [VecG.dim_single]
    simpa using endScalar_smul_id k h1.id_ne_zero (1 : k)
  have hc : ∀ g, (a.β (VecG.single k ω g)).hom ≫ VecG.single k ω g ◁ t =
      ((χ g / ψ g : kˣ) : k) • (t ▷ VecG.single k ω g ≫ (b.β (VecG.single k ω g)).hom) := fun g => by
    obtain ⟨c, rfl⟩ := h1.exists_smul_id_eq t
    have := (ψ g).ne_zero
    simp only [ha, hb, MonoidalLinear.whiskerLeft_smul, MonoidalCategory.whiskerLeft_id,
      MonoidalLinear.smul_whiskerRight, MonoidalCategory.id_whiskerRight, Linear.smul_comp,
      Linear.comp_smul, Category.comp_id, Category.id_comp, smul_smul, Units.val_div_eq_div_val]
    congr 1
    field_simp
  have h := centralExpectation_eq_smul (k := k) (S := fun g : G => VecG.single k ω g) h1
    (X := DrinfeldCenter.mk _ a) (Y := DrinfeldCenter.mk _ b) (t := t) hc
  refine h.trans (congrArg (· • t) ?_)
  simp [hd]

/-- The identity of the unit object does not commute with the half-braidings of two different
characters, and between them it is sent to zero. -/
theorem exists_centralExpectation_id_eq_zero {χ ψ : G →* kˣ} (h : χ ≠ ψ) :
    ∃ a b : HalfBraiding (𝟙_ (VecG k ω)), centralExpectation k (fun g : G => VecG.single k ω g)
      (DrinfeldCenter.mk _ a) (DrinfeldCenter.mk _ b) (𝟙 (𝟙_ (VecG k ω))) = 0 := by
  obtain ⟨a, ha⟩ := VecG.exists_halfBraiding_unit (ω := ω) χ
  obtain ⟨b, hb⟩ := VecG.exists_halfBraiding_unit (ω := ω) ψ
  refine ⟨a, b, (centralExpectation_character ha hb _).trans ?_⟩
  have hs : ∑ g, ((χ g / ψ g : kˣ) : k) = 0 :=
    sum_hom_units_eq_zero ((Units.coeHom k).comp (χ / ψ)) fun h' => h <| div_eq_one.mp <|
      MonoidHom.ext fun g => Units.ext (DFunLike.congr_fun h' g)
  rw [hs, mul_zero]
  exact zero_smul _ _

end Example

end Published3.CentralExpectationSanity

end
