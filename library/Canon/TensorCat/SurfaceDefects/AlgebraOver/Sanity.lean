import Canon.Lemmas.DefectTQFT.AlgebraOver.Induced
import Canon.Lemmas.DefectTQFT.AlgebraOver.Pair
import Canon.Lemmas.DefectTQFT.BimodulesOverPair.ToricModels
import Canon.Lemmas.DefectTQFT.Walls.OppositeLabel
import Canon.Lemmas.TensorCat.AlgebraOverModels
import Canon.Lemmas.TensorCat.SquareZeroAlgebra
import Canon.Lemmas.TensorCat.UnitBimoduleWalls
import Canon.Published3.Frobenius.ModuleObject
import Canon.TensorCat.SurfaceDefects.AlgebraOver

/-!
# Tests for Frobenius algebras over pairs

* An algebra over a pair is one with two central morphisms into it; the coproduct is then
  compatible with both actions, and the opposite algebra lies over the pair in the other order.
* `A ⊗ B` with `A` over `B` lies over `(A, B)`; in the toric code the product with the other
  crossing does not.  Over two units one gets back Frobenius algebras, in the category of modules
  those of `FrobeniusAlgebra`.
* A left or right module carries exactly one compatible action of each algebra, and a bimodule is
  one over the pair exactly when these agree, for algebras with or without Frobenius structure.
* The rational polynomials in two variables up to first order carry no Frobenius structure.  They
  are a bimodule over themselves and the unit, but no longer when the variables are exchanged in the
  right action.
* A commutative Frobenius algebra lies over two copies of itself.  The unit lies over an algebra
  and the unit through each character, with invertible bimodules only between equal characters.
  The matrices, acting by multiplication, do not lie over themselves.
-/

namespace TensorCat.AlgebraOverSanity

open CategoryTheory MonoidalCategory MonObj ComonObj AlgebraOverModels DefectTQFT Walls

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]

/-- A commutative Frobenius algebra lies over two copies of itself. -/
def selfOver (A : C) [FrobeniusObj A] [IsCommMonObj A] : FrobeniusAlgebraOver A A where
  obj := A
  frobenius := inferInstance
  bimodule := BimoduleStructure.self A
  actLeft_mul := by
    simp [BimoduleStructure.self, MonObj.mul_assoc]
  actLeft_mul_braiding := by
    change μ[A] ▷ A ≫ μ[A] = _
    simp only [BimoduleStructure.self, ← MonObj.mul_assoc]
    rw [← comp_whiskerRight_assoc, IsCommMonObj.mul_comm]
  actRight_mul := MonObj.mul_assoc A
  actRight_mul_braiding := by
    change μ[A] ▷ A ≫ μ[A] = _
    have h : (β_ A A).inv ≫ μ[A] = μ[A] := by
      rw [Iso.inv_comp_eq, IsCommMonObj.mul_comm]
    simp only [BimoduleStructure.self, h]
    exact MonObj.mul_assoc A

/-- The unit lies over an algebra and the unit through a character. -/
def lineOver {A : C} [MonObj A] (f : A ⟶ 𝟙_ C) [IsMonHom f] :
    FrobeniusAlgebraOver A (𝟙_ C) where
  obj := 𝟙_ C
  frobenius := FrobeniusObj.instTensorUnit
  bimodule := lineBimodule f
  actLeft_mul := by simp [lineBimodule, MonObj.mul_def, unitors_equal]
  actLeft_mul_braiding := by
    simp [lineBimodule, MonObj.mul_def, unitors_equal, unitors_inv_equal]
  actRight_mul := by simp [lineBimodule, MonObj.mul_def, unitors_equal]
  actRight_mul_braiding := by
    simp [lineBimodule, MonObj.mul_def, unitors_equal]

/-- The algebra structure of the underlying object is the given one. -/
theorem lineOver_frobenius {A : C} [MonObj A] (f : A ⟶ 𝟙_ C) [IsMonHom f] :
    (inferInstance : FrobeniusObj (lineOver f).obj) = FrobeniusObj.instTensorUnit :=
  rfl

/-- The image of `A` is central with `A` over. -/
theorem leftElement_central {A B : C} [MonObj A] [MonObj B] (F : FrobeniusAlgebraOver A B) :
    (β_ A F.obj).hom ≫ F.obj ◁ leftElement F ≫ μ[F.obj] = leftElement F ▷ F.obj ≫ μ[F.obj] :=
  (braiding_leftElement_mul F).trans (leftElement_mul F).symm

/-- The image of `B` is central with `B` under. -/
theorem rightElement_central {A B : C} [MonObj A] [MonObj B] (F : FrobeniusAlgebraOver A B) :
    (β_ F.obj B).hom ≫ rightElement F ▷ F.obj ≫ μ[F.obj] = F.obj ◁ rightElement F ≫ μ[F.obj] :=
  (braiding_rightElement_mul F).trans (mul_rightElement F).symm

/-- Every algebra over a pair is a bimodule over it. -/
theorem self_isBimoduleOver {A B : C} [MonObj A] [MonObj B] (F : FrobeniusAlgebraOver A B) :
    FrobeniusAlgebraOver.IsBimoduleOver F F (BimoduleStructure.self F.obj) :=
  ⟨(leftElement_central F).symm, (rightElement_central F).symm⟩

/-- A bimodule over the pair with an inverse exists between the units of two characters only if
the characters are equal. -/
theorem eq_of_inverse_bimodules {A : C} [MonObj A] (f g : A ⟶ 𝟙_ C) [IsMonHom f] [IsMonHom g]
    {X Y : C} (P : BimoduleStructure (lineOver f).obj (lineOver g).obj X)
    (Q : BimoduleStructure (lineOver g).obj (lineOver f).obj Y)
    (hP : (lineOver f).IsBimoduleOver (lineOver g) P) (π : X ⊗ Y ⟶ (lineOver f).obj)
    (hπ : P.IsTensorOver Q (BimoduleStructure.self (lineOver f).obj) π) : f = g := by
  have hl : P.actLeft = (λ_ X).hom := by
    have := P.one_actLeft
    change 𝟙 (𝟙_ C) ▷ X ≫ P.actLeft = _ at this
    exact (Category.id_comp _).symm.trans ((congrArg (· ≫ _) (id_whiskerRight _ _).symm).trans this)
  have hr : P.actRight = (ρ_ X).hom := by
    have := P.actRight_one
    change X ◁ 𝟙 (𝟙_ C) ≫ P.actRight = _ at this
    exact (Category.id_comp _).symm.trans
      ((congrArg (· ≫ _) (MonoidalCategory.whiskerLeft_id _ _).symm).trans this)
  have hl' : Q.actLeft = (λ_ Y).hom := by
    have := Q.one_actLeft
    change 𝟙 (𝟙_ C) ▷ Y ≫ Q.actLeft = _ at this
    exact (Category.id_comp _).symm.trans ((congrArg (· ≫ _) (id_whiskerRight _ _).symm).trans this)
  have h : ((ρ_ A).inv ≫ A ◁ 𝟙 (𝟙_ C) ≫ f ▷ 𝟙_ C ≫ (λ_ (𝟙_ C)).hom) ▷ X ≫ P.actLeft =
      (β_ A X).hom ≫
        X ◁ ((ρ_ A).inv ≫ A ◁ 𝟙 (𝟙_ C) ≫ g ▷ 𝟙_ C ≫ (λ_ (𝟙_ C)).hom) ≫ P.actRight :=
    hP.1
  rw [hl, hr] at h
  simp [unitors_equal] at h
  rw [← BraidedCategory.braiding_naturality_left_assoc, braiding_tensorUnit_left] at h
  simp at h
  obtain ⟨hc⟩ := hπ.isCoequalizer
  have hq : P.actRight ▷ Y ≫ 𝟙 (X ⊗ Y) = ((α_ X (𝟙_ C) Y).hom ≫ X ◁ Q.actLeft) ≫ 𝟙 _ := by
    simp [hr, hl', lineOver]
  have hid : Limits.IsColimit (Limits.Cofork.ofπ (𝟙 (X ⊗ Y)) hq) :=
    Limits.Cofork.IsColimit.mk _ (fun s => s.π) (fun s => Category.id_comp _)
      fun s m hm => (Category.id_comp m).symm.trans hm
  let e : 𝟙_ C ≅ X ⊗ Y := hc.coconePointUniqueUpToIso hid
  have h1 : f ▷ X ≫ (λ_ X).hom = g ▷ X ≫ (λ_ X).hom := by
    simpa [← unitors_equal] using h
  have h2 : f ▷ X = g ▷ X := (cancel_mono (λ_ X).hom).1 h1
  have h3 : f ▷ (X ⊗ Y) = g ▷ (X ⊗ Y) := by
    rw [whiskerRight_tensor, whiskerRight_tensor, h2]
  have h4 : f ▷ 𝟙_ C = g ▷ 𝟙_ C := by
    have e1 : ∀ t : A ⟶ 𝟙_ C, t ▷ 𝟙_ C = A ◁ e.hom ≫ t ▷ (X ⊗ Y) ≫ 𝟙_ C ◁ e.inv := fun t => by
      rw [← whisker_exchange, ← MonoidalCategory.whiskerLeft_comp_assoc]
      simp
    rw [e1 f, e1 g, h3]
  simpa using h4

/-- The unit lies over the unit and an algebra through a character. -/
def rightLineOver {B : C} [MonObj B] (g : B ⟶ 𝟙_ C) [IsMonHom g] :
    FrobeniusAlgebraOver (𝟙_ C) B :=
  letI := FrobeniusObj.instTensorUnit (C := C)
  haveI : IsMonHom (𝟙 (𝟙_ C)) := IsMonHom.mk
  overOfElements (𝟙_ C) (𝟙 _) g
    (by simp [unitors_equal, unitors_inv_equal])
    (by simp [MonObj.mul_def, braiding_tensorUnit_left, unitors_equal, unitors_inv_equal])

/-- If the unit is a bimodule over the pair between two such lines, the characters are equal. -/
theorem eq_of_unit_right {B : C} [MonObj B] (f g : B ⟶ 𝟙_ C) [IsMonHom f] [IsMonHom g]
    (h : (rightLineOver f).IsBimoduleOver (rightLineOver g) (BimoduleStructure.self (𝟙_ C))) :
    f = g := by
  have h2 : 𝟙_ C ◁ ((λ_ B).inv ≫ 𝟙 (𝟙_ C) ▷ B ≫ 𝟙_ C ◁ g ≫ (λ_ (𝟙_ C)).hom) ≫
      (λ_ (𝟙_ C)).hom = (β_ (𝟙_ C) B).hom ≫
      ((λ_ B).inv ≫ 𝟙 (𝟙_ C) ▷ B ≫ 𝟙_ C ◁ f ≫ (λ_ (𝟙_ C)).hom) ▷ 𝟙_ C ≫ (λ_ (𝟙_ C)).hom :=
    h.2
  simp [unitors_equal, unitors_inv_equal, braiding_tensorUnit_left] at h2
  exact h2.symm

section Pairs

attribute [local instance] pairsMon

/-- The unit is no bimodule over the pair between the lines of the two coordinates. -/
theorem coordinates_unit_not_isBimoduleOver :
    ¬ (lineOver (coordinate 0)).IsBimoduleOver (lineOver (coordinate 1))
      (BimoduleStructure.self (𝟙_ _)) := fun h =>
  coordinate_ne (eq_of_inverse_bimodules _ _ _ (BimoduleStructure.self (𝟙_ _)) h _
    unit_isTensorOver)

/-- Nor between their lines with the pairs on the right. -/
theorem coordinates_unit_not_isBimoduleOver_right :
    ¬ (rightLineOver (coordinate 0)).IsBimoduleOver (rightLineOver (coordinate 1))
      (BimoduleStructure.self (𝟙_ _)) :=
  fun h => coordinate_ne (eq_of_unit_right _ _ h)

end Pairs

section Matrices

attribute [local instance] FGModuleCat.matrixFrobenius

/-- The matrices do not lie over themselves and the unit by multiplication on the left. -/
theorem matrices_not_over_left :
    ¬ ∃ F : FrobeniusAlgebraOver matricesObj (𝟙_ (FGModuleCat.{0} ℚ)),
      ∃ _ : F.obj = matricesObj,
        HEq F.frobenius FGModuleCat.matrixFrobenius ∧ HEq F.bimodule (leftSelf matricesObj) := by
  intro H
  obtain ⟨F, h, hF, hP⟩ := H
  obtain ⟨X, P, hm, hb, _, _⟩ := F
  cases h
  cases eq_of_heq hF
  cases eq_of_heq hP
  have e := congrArg (fun t => t.hom.hom
    ((Matrix.single 0 1 1 ⊗ₜ[ℚ] Matrix.single 1 0 1) ⊗ₜ[ℚ] (1 : Matrix (Fin 2) (Fin 2) ℚ))) hb
  change (Matrix.single 0 1 1 * Matrix.single 1 0 1 * 1 : Matrix (Fin 2) (Fin 2) ℚ) =
    Matrix.single 1 0 1 * (Matrix.single 0 1 1 * 1) at e
  have := congrFun (congrFun e 0) 0
  simp [Matrix.mul_apply, Matrix.single_apply] at this

/-- Nor over the unit and themselves by multiplication on the right. -/
theorem matrices_not_over_right :
    ¬ ∃ F : FrobeniusAlgebraOver (𝟙_ (FGModuleCat.{0} ℚ)) matricesObj,
      ∃ _ : F.obj = matricesObj,
        HEq F.frobenius FGModuleCat.matrixFrobenius ∧ HEq F.bimodule (rightSelf matricesObj) := by
  intro H
  obtain ⟨F, h, hF, hP⟩ := H
  obtain ⟨X, P, _, _, hm, hb⟩ := F
  cases h
  cases eq_of_heq hF
  cases eq_of_heq hP
  have e := congrArg (fun t => t.hom.hom
    (((1 : Matrix (Fin 2) (Fin 2) ℚ) ⊗ₜ[ℚ] Matrix.single 0 1 1) ⊗ₜ[ℚ] Matrix.single 1 0 1)) hb
  change ((1 : Matrix (Fin 2) (Fin 2) ℚ) * Matrix.single 0 1 1) * Matrix.single 1 0 1 =
    1 * (Matrix.single 1 0 1 * Matrix.single 0 1 1) at e
  have := congrFun (congrFun e 0) 0
  simp [Matrix.mul_apply, Matrix.single_apply] at this

/-- The matrices over two units keep their product: `E₀₁ E₁₀ = E₀₀`. -/
theorem matrices_product :
    ∃ (F : FrobeniusAlgebraOver (𝟙_ (FGModuleCat.{0} ℚ)) (𝟙_ (FGModuleCat.{0} ℚ)))
      (h : F.obj = matricesObj), HEq F.frobenius FGModuleCat.matrixFrobenius ∧
        ((eqToHom h.symm ⊗ₘ eqToHom h.symm) ≫ μ[F.obj] ≫ eqToHom h).hom.hom
          (Matrix.single 0 1 1 ⊗ₜ[ℚ] Matrix.single 1 0 1) = Matrix.single 0 0 1 := by
  refine ⟨UnitBimoduleWalls.over matricesObj, rfl, HEq.rfl, ?_⟩
  change (Matrix.single 0 1 1 * Matrix.single 1 0 1 : Matrix (Fin 2) (Fin 2) ℚ) = _
  simp

end Matrices

section Algebras

variable {A B F G X : C} [MonObj A] [MonObj B] [MonObj F] [MonObj G]

/-- Between two algebras over the pair, given by central morphisms, a bimodule is one over the pair
exactly when one pair of actions of `A` and `B` satisfies all the identities with both algebras at
once. -/
theorem central_isBimoduleOver_iff_identities {a : A ⟶ F} {b : B ⟶ F} {a' : A ⟶ G} {b' : B ⟶ G}
    [IsMonHom a] [IsMonHom b] [IsMonHom a'] [IsMonHom b']
    (ha : (β_ A F).hom ≫ F ◁ a ≫ μ[F] = a ▷ F ≫ μ[F])
    (hb : (β_ F B).hom ≫ b ▷ F ≫ μ[F] = F ◁ b ≫ μ[F])
    (ha' : (β_ A G).hom ≫ G ◁ a' ≫ μ[G] = a' ▷ G ≫ μ[G])
    (hb' : (β_ G B).hom ≫ b' ▷ G ≫ μ[G] = G ◁ b' ≫ μ[G]) (P : BimoduleStructure F G X) :
    IsBimoduleOverPair (centralBimodule a b) (centralBimodule a' b') P ↔
      ∃ (f : A ⊗ X ⟶ X) (g : X ⊗ B ⟶ X),
      (A ◁ P.actLeft ≫ f = (α_ A F X).inv ≫ (a ▷ F ≫ μ[F]) ▷ X ≫ P.actLeft ∧
        (a ▷ F ≫ μ[F]) ▷ X ≫ P.actLeft =
          (β_ A F).hom ▷ X ≫ (α_ F A X).hom ≫ F ◁ f ≫ P.actLeft) ∧
      (P.actLeft ▷ B ≫ g = (α_ F X B).hom ≫ F ◁ g ≫ P.actLeft ∧
        P.actLeft ▷ B ≫ g = (α_ F X B).hom ≫ F ◁ (β_ X B).hom ≫
          (α_ F B X).inv ≫ (F ◁ b ≫ μ[F]) ▷ X ≫ P.actLeft) ∧
      (A ◁ P.actRight ≫ f = (α_ A X G).inv ≫ f ▷ G ≫ P.actRight ∧
        A ◁ P.actRight ≫ f = (α_ A X G).inv ≫ (β_ A X).hom ▷ G ≫
          (α_ X A G).hom ≫ X ◁ (a' ▷ G ≫ μ[G]) ≫ P.actRight) ∧
      P.actRight ▷ B ≫ g = (α_ X G B).hom ≫ X ◁ (G ◁ b' ≫ μ[G]) ≫ P.actRight ∧
        X ◁ (G ◁ b' ≫ μ[G]) ≫ P.actRight =
          X ◁ (β_ G B).hom ≫ (α_ X B G).inv ≫ g ▷ G ≫ P.actRight := by
  constructor
  · rintro ⟨h1, h2⟩
    simp only [centralBimodule, centralLeft_one, centralRight_one] at h1 h2
    change inducedLeftA P.actLeft a = inducedRightA P.actRight a' at h1
    change inducedRightB P.actRight b' = inducedLeftB P.actLeft b at h2
    refine ⟨_, _, inducedLeftA_compat _ P.mul_actLeft _ ha,
      inducedLeftB_compat _ P.mul_actLeft _ hb, ?_⟩
    rw [h1, ← h2]
    exact ⟨inducedRightA_compat _ P.actRight_mul _ ha', inducedRightB_compat _ P.actRight_mul _ hb'⟩
  · rintro ⟨f, g, hfl, hgl, hfr, hgr⟩
    constructor
    · simp only [centralBimodule, centralLeft_one]
      exact (inducedLeftA_unique _ P.one_actLeft _ f hfl.1).symm.trans
        (inducedRightA_unique _ P.actRight_one _ f (hfr.1.symm.trans hfr.2))
    · simp only [centralBimodule, centralRight_one]
      exact (inducedRightB_unique _ P.actRight_one _ g hgr.1).symm.trans
        (inducedLeftB_unique _ P.one_actLeft _ g (hgl.1.symm.trans hgl.2))

/-- Over two units every bimodule between two algebras is one over the pair. -/
theorem isBimoduleOver_of_units (f : BimoduleStructure (𝟙_ C) (𝟙_ C) F)
    (g : BimoduleStructure (𝟙_ C) (𝟙_ C) G) (P : BimoduleStructure F G X) :
    IsBimoduleOverPair f g P := by
  constructor
  · rw [UnitBimoduleWalls.bimodule_actLeft f, UnitBimoduleWalls.bimodule_actLeft g]
    simp [P.one_actLeft, P.actRight_one]
  · rw [UnitBimoduleWalls.bimodule_actRight f, UnitBimoduleWalls.bimodule_actRight g]
    simp [P.one_actLeft, P.actRight_one]

/-- A commutative algebra acts on itself from both sides as a bimodule over the pair of itself and
the unit only if the action from the right is not twisted. -/
theorem twisted_isBimoduleOver_iff [IsCommMonObj A] (s : A ⟶ A) [IsMonHom s] :
    IsBimoduleOverPair (leftSelf A) (leftSelf A) (centralBimodule (𝟙 A) s) ↔ s = 𝟙 A := by
  have h1 : (ρ_ A).inv ≫ A ◁ η[A] ≫ μ[A] = 𝟙 A := by simp
  constructor
  · rintro ⟨h, -⟩
    simp only [leftSelf, centralBimodule, h1, id_whiskerRight, Category.id_comp,
      MonoidalCategory.whiskerLeft_id] at h
    have h2 := congrArg (fun t => (ρ_ A).inv ≫ A ◁ η[A] ≫ t) h
    simp only [h1] at h2
    rw [BraidedCategory.braiding_naturality_right_assoc, braiding_tensorUnit_right,
      ← whisker_exchange_assoc, MonObj.one_mul] at h2
    simpa using h2.symm
  · rintro rfl
    constructor
    · simp [leftSelf, centralBimodule]
    · simp [leftSelf, centralBimodule]

end Algebras

section SquareZero

open SquareZeroAlgebra

attribute [local instance] SquareZeroAlgebra.mon

/-- The rational polynomials in two variables up to first order carry no Frobenius structure. They
are a bimodule over the pair of two units, and over that of themselves and the unit unless the
variables are exchanged in the action from the right. -/
theorem squareZero_isBimoduleOver :
    (¬ ∃ h : FrobeniusObj SquareZeroAlgebra.obj, h.toMonObj = SquareZeroAlgebra.mon) ∧
      IsBimoduleOverPair (TensorFunctorModels.unitBimodule SquareZeroAlgebra.obj)
        (TensorFunctorModels.unitBimodule SquareZeroAlgebra.obj)
        (BimoduleStructure.self SquareZeroAlgebra.obj) ∧
      IsBimoduleOverPair (leftSelf SquareZeroAlgebra.obj) (leftSelf SquareZeroAlgebra.obj)
        (centralBimodule (𝟙 _) (𝟙 _)) ∧
      ¬ IsBimoduleOverPair (leftSelf SquareZeroAlgebra.obj) (leftSelf SquareZeroAlgebra.obj)
        (centralBimodule (𝟙 _) swap) :=
  ⟨not_frobenius, isBimoduleOver_of_units _ _ _, (twisted_isBimoduleOver_iff _).2 rfl,
    fun h => swap_ne ((twisted_isBimoduleOver_iff _).1 h)⟩

end SquareZero

section Characterization

variable {A B : C} [MonObj A] [MonObj B]

/-- The image of `A` is an algebra map. -/
theorem isMonHom_leftElement (F : FrobeniusAlgebraOver A B) : IsMonHom (leftElement F) :=
  ⟨one_leftElement F, by rw [tensorHom_def', Category.assoc, mul_leftElement]⟩

/-- The image of `B` is an algebra map. -/
theorem isMonHom_rightElement (F : FrobeniusAlgebraOver A B) : IsMonHom (rightElement F) :=
  ⟨one_rightElement F, by rw [MonoidalCategory.tensorHom_def, Category.assoc, mul_rightElement_eq]⟩

/-- A Frobenius algebra and actions lie over the pair exactly when the actions multiply by two
central morphisms of algebras, `A` over and `B` under. -/
theorem exists_iff_central (X : C) [FrobeniusObj X] (P : BimoduleStructure A B X) :
    (∃ F : FrobeniusAlgebraOver A B, ∃ _ : F.obj = X,
        HEq F.frobenius ‹FrobeniusObj X› ∧ HEq F.bimodule P) ↔
      ∃ (a : A ⟶ X) (b : B ⟶ X) (_ : IsMonHom a) (_ : IsMonHom b),
        (β_ A X).hom ≫ X ◁ a ≫ μ[X] = a ▷ X ≫ μ[X] ∧
          (β_ X B).hom ≫ b ▷ X ≫ μ[X] = X ◁ b ≫ μ[X] ∧ P = centralBimodule a b := by
  constructor
  · rintro ⟨F, rfl, hF, hP⟩
    cases eq_of_heq hF
    cases eq_of_heq hP
    have := isMonHom_leftElement F
    have := isMonHom_rightElement F
    have ext : ∀ P Q : BimoduleStructure A B F.obj,
        P.actLeft = Q.actLeft → P.actRight = Q.actRight → P = Q := by
      rintro ⟨⟩ ⟨⟩ rfl rfl
      rfl
    exact ⟨leftElement F, rightElement F, inferInstance, inferInstance, leftElement_central F,
      rightElement_central F, ext _ _ (leftElement_mul F).symm (mul_rightElement F).symm⟩
  · rintro ⟨a, b, _, _, ha, hb, rfl⟩
    exact ⟨overOfElements X a b ha.symm hb.symm, rfl, HEq.rfl, HEq.rfl⟩

variable (F : FrobeniusAlgebraOver A B)

/-- The actions are compatible with the coproduct in the four ways of the definition. -/
theorem comul_compatible :
    F.bimodule.actLeft ≫ Δ[F.obj] =
        A ◁ Δ[F.obj] ≫ (α_ A F.obj F.obj).inv ≫ F.bimodule.actLeft ▷ F.obj ∧
      F.bimodule.actLeft ≫ Δ[F.obj] = A ◁ Δ[F.obj] ≫ (α_ A F.obj F.obj).inv ≫
          (β_ A F.obj).hom ▷ F.obj ≫ (α_ F.obj A F.obj).hom ≫ F.obj ◁ F.bimodule.actLeft ∧
      F.bimodule.actRight ≫ Δ[F.obj] =
        Δ[F.obj] ▷ B ≫ (α_ F.obj F.obj B).hom ≫ F.obj ◁ F.bimodule.actRight ∧
      F.bimodule.actRight ≫ Δ[F.obj] = Δ[F.obj] ▷ B ≫ (α_ F.obj F.obj B).hom ≫
          F.obj ◁ (β_ F.obj B).hom ≫ (α_ F.obj B F.obj).inv ≫ F.bimodule.actRight ▷ F.obj :=
  ⟨actLeft_comul_fst F, actLeft_comul_snd F, actRight_comul_snd F, actRight_comul_fst F⟩

/-- The opposite algebra lies over the pair in the other order. -/
theorem exists_opposite [IsCommMonObj A] [IsCommMonObj B] :
    ∃ G : FrobeniusAlgebraOver B A, G.obj = F.obj ∧
      HEq G.frobenius.one η[F.obj] ∧ HEq G.frobenius.counit ε[F.obj] ∧
      HEq G.frobenius.mul ((β_ F.obj F.obj).hom ≫ μ[F.obj]) ∧
      HEq G.frobenius.comul (Δ[F.obj] ≫ (β_ F.obj F.obj).inv) ∧
      HEq G.bimodule.actLeft ((β_ B F.obj).hom ≫ F.bimodule.actRight) ∧
      HEq G.bimodule.actRight ((β_ F.obj A).hom ≫ F.bimodule.actLeft) :=
  ⟨oppositeOver F, rfl, HEq.rfl, HEq.rfl, HEq.rfl, HEq.rfl,
    heq_of_eq
      ((BraidedCategory.braiding_naturality_left_assoc (rightElement F) F.obj μ[F.obj]).trans
      (congrArg (_ ≫ ·) (mul_rightElement F))),
    heq_of_eq
      ((BraidedCategory.braiding_naturality_right_assoc F.obj (leftElement F) μ[F.obj]).trans
      (congrArg (_ ≫ ·) (leftElement_mul F)))⟩

variable {F} {X : C}

/-- On a left module `A` and `B` act in exactly one compatible way. -/
theorem leftModule_induced (l : F.obj ⊗ X ⟶ X) (hl₁ : η[F.obj] ▷ X ≫ l = (λ_ X).hom)
    (hl₂ : μ[F.obj] ▷ X ≫ l = (α_ F.obj F.obj X).hom ≫ F.obj ◁ l ≫ l) :
    (∃! f : A ⊗ X ⟶ X, A ◁ l ≫ f = (α_ A F.obj X).inv ≫ F.bimodule.actLeft ▷ X ≫ l ∧
        F.bimodule.actLeft ▷ X ≫ l =
          (β_ A F.obj).hom ▷ X ≫ (α_ F.obj A X).hom ≫ F.obj ◁ f ≫ l) ∧
      (∃! f : X ⊗ B ⟶ X, l ▷ B ≫ f = (α_ F.obj X B).hom ≫ F.obj ◁ f ≫ l ∧
        l ▷ B ≫ f = (α_ F.obj X B).hom ≫ F.obj ◁ (β_ X B).hom ≫ (α_ F.obj B X).inv ≫
          F.bimodule.actRight ▷ X ≫ l) ∧
      ∃ Q : BimoduleStructure A B X, Q.actLeft = inducedLeftA l (leftElement F) ∧
        Q.actRight = inducedLeftB l (rightElement F) := by
  rw [← leftElement_mul, ← mul_rightElement]
  exact ⟨⟨_, inducedLeftA_compat l hl₂ _ (leftElement_central F),
      fun f hf => inducedLeftA_unique l hl₁ _ f hf.1⟩,
    ⟨_, inducedLeftB_compat l hl₂ _ (rightElement_central F),
      fun f hf => inducedLeftB_unique l hl₁ _ f (hf.1.symm.trans hf.2)⟩,
    @exists_leftModule_bimodule _ _ _ _ _ _ _ _ _ _ _ l hl₁ hl₂ _ _ (isMonHom_leftElement F)
      (isMonHom_rightElement F) (rightElement_central F)⟩

/-- On a right module `A` and `B` act in exactly one compatible way. -/
theorem rightModule_induced (r : X ⊗ F.obj ⟶ X) (hr₁ : X ◁ η[F.obj] ≫ r = (ρ_ X).hom)
    (hr₂ : X ◁ μ[F.obj] ≫ r = (α_ X F.obj F.obj).inv ≫ r ▷ F.obj ≫ r) :
    (∃! f : A ⊗ X ⟶ X, A ◁ r ≫ f = (α_ A X F.obj).inv ≫ f ▷ F.obj ≫ r ∧
        A ◁ r ≫ f = (α_ A X F.obj).inv ≫ (β_ A X).hom ▷ F.obj ≫ (α_ X A F.obj).hom ≫
          X ◁ F.bimodule.actLeft ≫ r) ∧
      (∃! f : X ⊗ B ⟶ X,
        r ▷ B ≫ f = (α_ X F.obj B).hom ≫ X ◁ F.bimodule.actRight ≫ r ∧
        X ◁ F.bimodule.actRight ≫ r =
          X ◁ (β_ F.obj B).hom ≫ (α_ X B F.obj).inv ≫ f ▷ F.obj ≫ r) ∧
      ∃ Q : BimoduleStructure A B X, Q.actLeft = inducedRightA r (leftElement F) ∧
        Q.actRight = inducedRightB r (rightElement F) := by
  rw [← leftElement_mul, ← mul_rightElement]
  exact ⟨⟨_, inducedRightA_compat r hr₂ _ (leftElement_central F),
      fun f hf => inducedRightA_unique r hr₁ _ f (hf.1.symm.trans hf.2)⟩,
    ⟨_, inducedRightB_compat r hr₂ _ (rightElement_central F),
      fun f hf => inducedRightB_unique r hr₁ _ f hf.1⟩,
    @exists_rightModule_bimodule _ _ _ _ _ _ _ _ _ _ _ r hr₁ hr₂ _ _ (isMonHom_leftElement F)
      (isMonHom_rightElement F) (leftElement_central F)⟩

/-- A bimodule is one over the pair exactly when one pair of actions of `A` and `B` satisfies all
the identities with both algebras at once. -/
theorem isBimoduleOver_iff_identities {F G : FrobeniusAlgebraOver A B} {X : C}
    (P : BimoduleStructure F.obj G.obj X) :
    F.IsBimoduleOver G P ↔ ∃ (f : A ⊗ X ⟶ X) (g : X ⊗ B ⟶ X),
      (A ◁ P.actLeft ≫ f = (α_ A F.obj X).inv ≫ F.bimodule.actLeft ▷ X ≫ P.actLeft ∧
        F.bimodule.actLeft ▷ X ≫ P.actLeft =
          (β_ A F.obj).hom ▷ X ≫ (α_ F.obj A X).hom ≫ F.obj ◁ f ≫ P.actLeft) ∧
      (P.actLeft ▷ B ≫ g = (α_ F.obj X B).hom ≫ F.obj ◁ g ≫ P.actLeft ∧
        P.actLeft ▷ B ≫ g = (α_ F.obj X B).hom ≫ F.obj ◁ (β_ X B).hom ≫
          (α_ F.obj B X).inv ≫ F.bimodule.actRight ▷ X ≫ P.actLeft) ∧
      (A ◁ P.actRight ≫ f = (α_ A X G.obj).inv ≫ f ▷ G.obj ≫ P.actRight ∧
        A ◁ P.actRight ≫ f = (α_ A X G.obj).inv ≫ (β_ A X).hom ▷ G.obj ≫
          (α_ X A G.obj).hom ≫ X ◁ G.bimodule.actLeft ≫ P.actRight) ∧
      P.actRight ▷ B ≫ g = (α_ X G.obj B).hom ≫ X ◁ G.bimodule.actRight ≫ P.actRight ∧
        X ◁ G.bimodule.actRight ≫ P.actRight =
          X ◁ (β_ G.obj B).hom ≫ (α_ X B G.obj).inv ≫ g ▷ G.obj ≫ P.actRight := by
  have := isMonHom_leftElement F
  have := isMonHom_rightElement F
  have := isMonHom_leftElement G
  have := isMonHom_rightElement G
  have h := central_isBimoduleOver_iff_identities (leftElement_central F) (rightElement_central F)
    (leftElement_central G) (rightElement_central G) P
  simp only [IsBimoduleOverPair, centralBimodule, leftElement_mul, mul_rightElement] at h
  exact h

end Characterization

section Units

/-- Over two units every Frobenius algebra lies in exactly one way, by the unitors. -/
theorem over_units (X : C) [FrobeniusObj X] :
    (∃ F : FrobeniusAlgebraOver (𝟙_ C) (𝟙_ C), F.obj = X ∧ HEq F.frobenius ‹FrobeniusObj X›) ∧
      ∀ F : FrobeniusAlgebraOver (𝟙_ C) (𝟙_ C),
        F.bimodule.actLeft = (λ_ F.obj).hom ∧ F.bimodule.actRight = (ρ_ F.obj).hom :=
  ⟨⟨UnitBimoduleWalls.over X, rfl, HEq.rfl⟩, fun F =>
    ⟨UnitBimoduleWalls.bimodule_actLeft F.bimodule, UnitBimoduleWalls.bimodule_actRight F.bimodule⟩⟩

/-- Over two units every bimodule is one over the pair. -/
theorem units_isBimoduleOver (F G : FrobeniusAlgebraOver (𝟙_ C) (𝟙_ C)) {X : C}
    (P : BimoduleStructure F.obj G.obj X) : F.IsBimoduleOver G P :=
  UnitBimoduleWalls.isBimoduleOver F G P

/-- In the category of `k`-modules exactly the Frobenius algebras over the ring `k` lie over two
units: the algebras with a coalgebra structure that satisfy the Frobenius law. -/
theorem frobeniusAlgebra_iff_over_units (k A : Type u) [CommRing k] [Ring A] [Algebra k A]
    [Coalgebra k A] :
    FrobeniusAlgebra k A ↔
      ∃ (F : FrobeniusAlgebraOver (𝟙_ (ModuleCat.{u} k)) (𝟙_ (ModuleCat.{u} k)))
        (_ : F.obj = ModuleCat.of k A),
        HEq F.frobenius.toMonObj (ModuleCat.monObjOfAlgebra k A) ∧
          HEq F.frobenius.toComonObj (ModuleCat.comonObjOfCoalgebra k A) := by
  constructor
  · intro _
    let := Published3.FrobeniusAlgebra.toFrobeniusObj k A
    exact ⟨UnitBimoduleWalls.over (ModuleCat.of k A), rfl, HEq.rfl, HEq.rfl⟩
  · rintro ⟨⟨X, P, _, _, _, _⟩, h, hm, hc⟩
    rename_i hF _ _ _ _
    cases h
    obtain ⟨h1, h2⟩ := hF
    cases eq_of_heq hm
    cases eq_of_heq hc
    exact ⟨ModuleCat.hom_ext_iff.1 h2, ModuleCat.hom_ext_iff.1 h1⟩

end Units

section Tensor

variable (A B : C) [FrobeniusObj A] [FrobeniusObj B] [IsCommMonObj A] [IsCommMonObj B]

/-- `A ⊗ B`, with `A` over `B`, lies over `(A, B)` by multiplication from outside. -/
theorem exists_tensor :
    ∃ (F : FrobeniusAlgebraOver A B) (_ : F.obj = A ⊗ B),
      HEq F.frobenius (pairFrobenius A B) ∧
        HEq F.bimodule.actLeft ((α_ A A B).inv ≫ μ[A] ▷ B) ∧
        HEq F.bimodule.actRight ((α_ A B B).hom ≫ A ◁ μ[B]) :=
  letI := pairFrobenius A B
  ⟨@overOfElements C _ _ _ A B _ _ (A ⊗ B) (pairFrobenius A B) (pairLeft A B) (pairRight A B)
      (isMonHom_pairLeft A B) (isMonHom_pairRight A B) (pairLeft_central A B).symm
      (pairRight_central A B).symm, rfl, HEq.rfl, heq_of_eq (pairLeft_mul A B),
    heq_of_eq (mul_pairRight A B)⟩

omit [IsCommMonObj B] in
/-- The product with the other crossing lies over `(A, B)` only if they centralize each other. -/
theorem double_braiding_of_other_tensor_over
    (hex : ∃ (F : FrobeniusAlgebraOver A B) (_ : F.obj = A ⊗ B),
      HEq F.frobenius (tensorFrobenius A B) ∧
        HEq F.bimodule.actLeft ((α_ A A B).inv ≫ μ[A] ▷ B)) :
    (β_ A B).hom ≫ (β_ B A).hom = 𝟙 (A ⊗ B) := by
  obtain ⟨⟨X, P, h₁, h₂, h₃, h₄⟩, h, hF, hl⟩ := hex
  subst h
  cases eq_of_heq hF
  cases P
  cases eq_of_heq hl
  refine double_braiding_of_pairLeft_central' A B ?_
  let G : FrobeniusAlgebraOver A B :=
    @FrobeniusAlgebraOver.mk _ _ _ _ A B _ _ _
      (tensorFrobenius A B) _ h₁ h₂ h₃ h₄
  have hu : leftElement G = pairLeft A B := by
    change (ρ_ A).inv ≫ A ◁ (pairFrobenius A B).one ≫
      (α_ A A B).inv ≫ μ[A] ▷ B = _
    rw [← pairLeft_mul]
    exact @centralLeft_one _ _ _ _ _ (pairMon A B) _
  have hc := leftElement_central G
  rw [hu] at hc
  exact hc

end Tensor

section Toric

open TensorCat.ToricRep

/-- `𝟙 ⊕ e` as a Frobenius algebra. -/
noncomputable local instance chargeFrobenius : FrobeniusObj chargeAlg :=
  permFrobenius _

/-- `𝟙 ⊕ m` as a Frobenius algebra. -/
noncomputable local instance fluxFrobenius : FrobeniusObj fluxAlg :=
  permFrobenius _

/-- In the toric code the product with `𝟙 ⊕ e` over `𝟙 ⊕ m` lies over them. -/
theorem toric_tensor_over :
    ∃ (F : FrobeniusAlgebraOver chargeAlg fluxAlg) (_ : F.obj = chargeAlg ⊗ fluxAlg),
      HEq F.frobenius (pairFrobenius chargeAlg fluxAlg) ∧
        HEq F.bimodule.actLeft ((α_ chargeAlg chargeAlg fluxAlg).inv ≫ μ[chargeAlg] ▷ fluxAlg) ∧
        HEq F.bimodule.actRight ((α_ chargeAlg fluxAlg fluxAlg).hom ≫ chargeAlg ◁ μ[fluxAlg]) :=
  exists_tensor chargeAlg fluxAlg

/-- That product is a bimodule over the pair over itself. -/
theorem toric_self_isBimoduleOver :
    ∃ (F : FrobeniusAlgebraOver chargeAlg fluxAlg) (_ : F.obj = chargeAlg ⊗ fluxAlg),
      HEq F.frobenius (pairFrobenius chargeAlg fluxAlg) ∧
        HEq F.bimodule.actLeft ((α_ chargeAlg chargeAlg fluxAlg).inv ≫ μ[chargeAlg] ▷ fluxAlg) ∧
        F.IsBimoduleOver F (BimoduleStructure.self F.obj) :=
  let ⟨F, h, hF, hl, _⟩ := toric_tensor_over
  ⟨F, h, hF, hl, self_isBimoduleOver F⟩

/-- The product with the other crossing does not lie over them. -/
theorem toric_other_tensor_not_over :
    ¬ ∃ (F : FrobeniusAlgebraOver chargeAlg fluxAlg) (_ : F.obj = chargeAlg ⊗ fluxAlg),
      HEq F.frobenius (tensorFrobenius chargeAlg fluxAlg) ∧
        HEq F.bimodule.actLeft
          ((α_ chargeAlg chargeAlg fluxAlg).inv ≫ μ[chargeAlg] ▷ fluxAlg) := by
  exact fun h => double_braiding_charge_flux_ne
    (double_braiding_of_other_tensor_over chargeAlg fluxAlg h)

end Toric

end TensorCat.AlgebraOverSanity
