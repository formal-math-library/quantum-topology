import Canon.Published3.TensorCat.Boson.Sanity
import Canon.Published3.TensorCat.BosonAlgebra

/-!
# Tests for the algebra of a boson

The unit is `𝟙` and two elements of `z` are multiplied by the chosen isomorphism `z ⊗ z ≅ 𝟙`. The
algebra depends on this isomorphism only up to squares. As in the theorem of Kirillov and Ostrik,
there is no other commutative algebra on `𝟙 ⊕ z` in which the product on `z` is an isomorphism, the
algebra is rigid, and its twist is the identity. The boson `e` of the toric code has such an
algebra.
-/

namespace Published3.BosonAlgebra.Sanity

open CategoryTheory MonoidalCategory Limits

open scoped MonObj

section Algebra

variable {C : Type*} [Category* C] [MonoidalCategory C] [Preadditive C] [HasBinaryBiproducts C]
  [MonoidalPreadditive C] [BraidedCategory C]

/-- Value. The unit and the multiplication of the algebra of a boson. -/
theorem bosonAlgebra_one_mul {z : C} (hz : (β_ z z).hom = 𝟙 (z ⊗ z)) (e : z ⊗ z ≅ 𝟙_ C) :
    η[(bosonAlgebra hz e).X] = biprod.inl ∧ μ[(bosonAlgebra hz e).X] = bosonMul e :=
  ⟨rfl, rfl⟩

/-- Property. Two isomorphisms `z ⊗ z ≅ 𝟙` whose ratio is a square give isomorphic algebras. -/
theorem bosonAlgebra_iso {k : Type*} [Field k] [Linear k C] [MonoidalLinear k C] {z : C}
    (hz : (β_ z z).hom = 𝟙 (z ⊗ z)) (e e' : z ⊗ z ≅ 𝟙_ C) {s : k} (hs : s ≠ 0)
    (h : e.hom = s ^ 2 • e'.hom) :
    Nonempty (bosonAlgebra hz e ≅ bosonAlgebra hz e') := by
  let φ : 𝟙_ C ⊞ z ≅ 𝟙_ C ⊞ z :=
    { hom := biprod.map (𝟙 _) (s • 𝟙 _)
      inv := biprod.map (𝟙 _) (s⁻¹ • 𝟙 _)
      hom_inv_id := by ext <;> simp [hs]
      inv_hom_id := by ext <;> simp [hs] }
  have hl : biprod.inl ≫ φ.hom = biprod.inl := by simp [φ]
  have hr : biprod.inr ≫ φ.hom = s • biprod.inr := by simp [φ]
  have h₁ : ∀ {U V U' V' : C} (f : U ⟶ V) (g : U' ⟶ V'), (s • f) ⊗ₘ g = s • (f ⊗ₘ g) :=
    fun f g => by simp [MonoidalCategory.tensorHom_def]
  have h₂ : ∀ {U V U' V' : C} (f : U ⟶ V) (g : U' ⟶ V'), f ⊗ₘ (s • g) = s • (f ⊗ₘ g) :=
    fun f g => by simp [MonoidalCategory.tensorHom_def]
  have hm : bosonMul e ≫ φ.hom = (φ.hom ⊗ₘ φ.hom) ≫ bosonMul e' := by
    refine tensor_biprod_ext ?_ ?_ ?_ ?_ <;> rw [tensorHom_comp_tensorHom_assoc]
    · rw [hl, inl_inl_bosonMul, inl_inl_bosonMul_assoc, hl]
    · rw [hl, hr, inl_inr_bosonMul_assoc, hr, h₂, Linear.smul_comp, inl_inr_bosonMul,
        Linear.comp_smul]
    · rw [hl, hr, inr_inl_bosonMul_assoc, hr, h₁, Linear.smul_comp, inr_inl_bosonMul,
        Linear.comp_smul]
    · rw [hr, inr_inr_bosonMul_assoc, hl, h, h₁, h₂, smul_smul, Linear.smul_comp,
        Linear.smul_comp, inr_inr_bosonMul, sq]
  exact ⟨CommMon.mkIso φ hl hm⟩

/-- Property (Kirillov and Ostrik). A commutative algebra on `𝟙 ⊕ z` with the unit `𝟙`, in which two
elements of `z` are multiplied by an isomorphism `e`, exists only if the braiding of `z` with itself
is the identity, and it is the algebra of `e`. -/
theorem nonempty_iso_bosonAlgebra {z : C} (e : z ⊗ z ≅ 𝟙_ C) [MonObj (𝟙_ C ⊞ z)]
    [IsCommMonObj (𝟙_ C ⊞ z)] (h₁ : η[𝟙_ C ⊞ z] = biprod.inl)
    (h₂ : (biprod.inr ⊗ₘ biprod.inr) ≫ μ[𝟙_ C ⊞ z] = e.hom ≫ biprod.inl) :
    ∃ hz : (β_ z z).hom = 𝟙 (z ⊗ z), Nonempty (CommMon.mk (𝟙_ C ⊞ z) ≅ bosonAlgebra hz e) := by
  have hm : μ[𝟙_ C ⊞ z] = bosonMul e :=
    Boson.Sanity.eq_bosonMul e _ (h₁ ▸ MonObj.one_mul _) (h₁ ▸ MonObj.mul_one _) h₂
  have hz : (β_ z z).hom = 𝟙 (z ⊗ z) := by
    have h := congrArg ((biprod.inr ⊗ₘ biprod.inr) ≫ ·) (IsCommMonObj.mul_comm (𝟙_ C ⊞ z))
    simp only [BraidedCategory.braiding_naturality_assoc, h₂] at h
    rwa [← Category.assoc, cancel_mono, ← Category.id_comp e.hom, ← Category.assoc, cancel_mono,
      Category.comp_id] at h
  refine ⟨hz, ⟨CommMon.mkIso (Iso.refl _) ((Category.comp_id _).trans h₁) ?_⟩⟩
  exact (Category.comp_id _).trans (hm.trans
    ((congrArg (· ≫ bosonMul e) (id_tensorHom_id _ _)).trans (Category.id_comp _)).symm)

/-- Property (Kirillov and Ostrik). The algebra is rigid: the product followed by the projection to
the unit object is the evaluation of a duality of the algebra with itself. -/
theorem exists_exactPairing {z : C} (hz : (β_ z z).hom = 𝟙 (z ⊗ z)) (e : z ⊗ z ≅ 𝟙_ C) :
    ∃ p : ExactPairing (𝟙_ C ⊞ z) (𝟙_ C ⊞ z), p.evaluation' = bosonMul e ≫ biprod.fst := by
  have hA := assoc_of_braiding hz e
  have hA' : e.hom ▷ z = (α_ z z z).hom ≫ z ◁ e.hom ≫ (ρ_ z).hom ≫ (λ_ z).inv := by
    rw [← reassoc_of% hA, Iso.hom_inv_id, Category.comp_id]
  have hA'' : e.hom ▷ z ≫ (λ_ z).hom ≫ (ρ_ z).inv = (α_ z z z).hom ≫ z ◁ e.hom := by
    rw [reassoc_of% hA, Iso.hom_inv_id, Category.comp_id]
  have h₁ : (biprod.inl ⊗ₘ biprod.inl) ≫ bosonMul e ≫ biprod.fst = (λ_ (𝟙_ C)).hom := by
    rw [inl_inl_bosonMul_assoc, biprod.inl_fst, Category.comp_id]
  have h₂ : (biprod.inl ⊗ₘ biprod.inr) ≫ bosonMul e ≫ biprod.fst = 0 := by
    rw [inl_inr_bosonMul_assoc, biprod.inr_fst, comp_zero]
  have h₃ : (biprod.inr ⊗ₘ biprod.inl) ≫ bosonMul e ≫ biprod.fst = 0 := by
    rw [inr_inl_bosonMul_assoc, biprod.inr_fst, comp_zero]
  have h₄ : (biprod.inr ⊗ₘ biprod.inr) ≫ bosonMul e ≫ biprod.fst = e.hom := by
    rw [inr_inr_bosonMul_assoc, biprod.inl_fst, Category.comp_id]
  have k₁ : ∀ {P Q R : C} (f : P ⟶ 𝟙_ C ⊞ z) (t : 𝟙_ C ⟶ Q ⊗ R) (i : Q ⟶ 𝟙_ C ⊞ z)
      (j : R ⟶ 𝟙_ C ⊞ z), f ▷ 𝟙_ C ≫ (𝟙_ C ⊞ z) ◁ (t ≫ (i ⊗ₘ j)) ≫ (α_ _ _ _).inv ≫
        (bosonMul e ≫ biprod.fst) ▷ (𝟙_ C ⊞ z) =
      P ◁ t ≫ (α_ P Q R).inv ≫ (((f ⊗ₘ i) ≫ bosonMul e ≫ biprod.fst) ⊗ₘ j) := by
    intro P Q R f t i j
    rw [← tensorHom_def_assoc, ← Category.id_comp f, ← tensorHom_comp_tensorHom, Category.assoc,
      associator_inv_naturality_assoc, ← tensorHom_id, tensorHom_comp_tensorHom, Category.comp_id,
      id_tensorHom, Category.id_comp]
  have k₂ : ∀ {P Q R : C} (f : P ⟶ 𝟙_ C ⊞ z) (t : 𝟙_ C ⟶ Q ⊗ R) (i : Q ⟶ 𝟙_ C ⊞ z)
      (j : R ⟶ 𝟙_ C ⊞ z), 𝟙_ C ◁ f ≫ (t ≫ (i ⊗ₘ j)) ▷ (𝟙_ C ⊞ z) ≫ (α_ _ _ _).hom ≫
        (𝟙_ C ⊞ z) ◁ (bosonMul e ≫ biprod.fst) =
      t ▷ P ≫ (α_ Q R P).hom ≫ (i ⊗ₘ ((j ⊗ₘ f) ≫ bosonMul e ≫ biprod.fst)) := by
    intro P Q R f t i j
    rw [← tensorHom_def'_assoc, ← Category.id_comp f, ← tensorHom_comp_tensorHom, Category.assoc,
      associator_naturality_assoc, ← id_tensorHom, tensorHom_comp_tensorHom, Category.comp_id,
      tensorHom_id, Category.id_comp]
  refine ⟨{ coevaluation' := (λ_ (𝟙_ C)).inv ≫ (biprod.inl ⊗ₘ biprod.inl) +
              e.inv ≫ (biprod.inr ⊗ₘ biprod.inr)
            evaluation' := bosonMul e ≫ biprod.fst
            coevaluation_evaluation' := ?_
            evaluation_coevaluation' := ?_ }, rfl⟩
  · rw [MonoidalPreadditive.whiskerLeft_add, Preadditive.add_comp]
    refine whiskerRight_biprod_ext ?_ ?_ <;> rw [Preadditive.comp_add, k₁, k₁]
    · rw [h₁, h₂, MonoidalPreadditive.zero_tensor, comp_zero, comp_zero, add_zero]
      monoidal
    · rw [h₃, h₄, MonoidalPreadditive.zero_tensor, comp_zero, comp_zero, zero_add,
        MonoidalCategory.tensorHom_def, hA', Category.assoc, Iso.inv_hom_id_assoc, Category.assoc,
        ← MonoidalCategory.whiskerLeft_comp_assoc, e.inv_hom_id]
      monoidal
  · rw [MonoidalPreadditive.add_whiskerRight, Preadditive.add_comp]
    refine whiskerLeft_biprod_ext ?_ ?_ <;> rw [Preadditive.comp_add, k₂, k₂]
    · rw [h₁, h₃, MonoidalPreadditive.tensor_zero, comp_zero, comp_zero, add_zero]
      monoidal
    · rw [h₂, h₄, MonoidalPreadditive.tensor_zero, comp_zero, comp_zero, zero_add,
        MonoidalCategory.tensorHom_def', ← reassoc_of% hA'', ← comp_whiskerRight_assoc,
        e.inv_hom_id]
      monoidal

/-- Property (Kirillov and Ostrik). The twist of the algebra of a boson is the identity. -/
theorem twist_eq_id {θ : 𝟭 C ≅ 𝟭 C} {z : C} (h : IsBoson θ z) (hz : (β_ z z).hom = 𝟙 (z ⊗ z))
    (e : z ⊗ z ≅ 𝟙_ C) : θ.hom.app (bosonAlgebra hz e).X = 𝟙 _ := by
  have key : ∀ {X : C} (f : X ⟶ 𝟙_ C ⊞ z), θ.hom.app X = 𝟙 X → f ≫ θ.hom.app _ = f ≫ 𝟙 _ :=
    fun f hf => (θ.hom.naturality f).trans ((congrArg (· ≫ f) hf).trans
      ((Category.id_comp f).trans (Category.comp_id f).symm))
  exact biprod.hom_ext' _ _ (key _ (TensorCat.IsTwist.app_unit h.isTwist)) (key _ h.twist_eq)

/-- Value. For the rational vector space `ℚ` and its isomorphism `ℚ ⊗ ℚ ≅ ℚ`, the second summand of
the algebra `ℚ ⊕ ℚ` squares to the first. -/
theorem rat_mul_self (h : (β_ (𝟙_ (ModuleCat.{0} ℚ)) (𝟙_ (ModuleCat.{0} ℚ))).hom = 𝟙 _) :
    (biprod.inr ⊗ₘ biprod.inr) ≫ μ[(bosonAlgebra h (λ_ (𝟙_ (ModuleCat.{0} ℚ)))).X] =
      (λ_ (𝟙_ (ModuleCat.{0} ℚ))).hom ≫ biprod.inl :=
  inr_inr_bosonMul _

end Algebra

section ToricCode

open groupCohomology TensorCat

/-- Example. In the toric code there is a commutative algebra on the sum of the unit object and the
boson `e`, whose unit is the first summand. -/
theorem toricCode_algebra :
    ∃ (A : CommMon ToricCode.1) (j : VecG.single ℂ (mulAbelianCocycles₃.toCocycle ToricCode.cocycle)
      (Multiplicative.ofAdd (0, 1)) ⟶ A.X), Nonempty (IsColimit (BinaryCofan.mk η[A.X] j)) := by
  have : HasFiniteBiproducts ToricCode.1 := VecG.instHasFiniteBiproducts
  have : HasBinaryBiproducts ToricCode.1 := hasBinaryBiproducts_of_finite_biproducts _
  have : MonoidalPreadditive ToricCode.1 := inferInstanceAs (MonoidalPreadditive (VecG ℂ _))
  have key : ∀ z : ToricCode.1, Nonempty (z ⊗ z ≅ 𝟙_ _) → (β_ z z).hom = 𝟙 (z ⊗ z) →
      ∃ (A : CommMon ToricCode.1) (j : z ⟶ A.X),
        Nonempty (IsColimit (BinaryCofan.mk η[A.X] j)) := fun z ⟨e⟩ hz =>
    ⟨bosonAlgebra hz e, biprod.inr, ⟨BinaryBiproduct.isColimit _ _⟩⟩
  refine key _ ((Boson.Sanity.toricCode_bosons (0, 1)).2 (by decide)).nonempty_iso
    ((VecG.braiding_single_self ToricCode.cocycle _).trans ?_)
  rw [ToricCodeSanity.toricCode_cocycle_self, if_neg (by decide), one_smul]
  rfl

end ToricCode

end Published3.BosonAlgebra.Sanity
