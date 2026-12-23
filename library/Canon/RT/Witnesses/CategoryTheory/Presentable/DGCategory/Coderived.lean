import Canon.CategoryTheory.Presentable.DGCategory.Coderived
import Mathlib.Algebra.MonoidAlgebra.Grading

open CategoryTheory Limits MonoidalCategory

universe u

namespace RT.Witnesses.CategoryTheory.Presentable.DGCategory.Coderived

section Graded

variable {k : Type u} [CommRing k] {R : Type u} [Ring R] [Algebra k R]
  (𝒜 : ℤ → Submodule k R)

/-- The complex `n ↦ 𝒜 n` with zero differential. -/
noncomputable def gradedComplex : CochainComplex (ModuleCat.{u} k) ℤ where
  X n := ModuleCat.of k (𝒜 n)
  d _ _ := 0

@[simp]
lemma gradedComplex_d (i j : ℤ) : (gradedComplex 𝒜).d i j = 0 := rfl

variable [SetLike.GradedMonoid 𝒜]

/-- The multiplication `𝒜 i × 𝒜 j → 𝒜 n`, `i + j = n`. -/
def mulBil (i j n : ℤ) (h : i + j = n) : 𝒜 i →ₗ[k] 𝒜 j →ₗ[k] 𝒜 n :=
  LinearMap.mk₂ k (fun a b => ⟨a * b, h ▸ SetLike.mul_mem_graded a.2 b.2⟩)
    (fun _ _ _ => Subtype.ext (add_mul _ _ _)) (fun _ _ _ => Subtype.ext (smul_mul_assoc _ _ _))
    (fun _ _ _ => Subtype.ext (mul_add _ _ _)) (fun _ _ _ => Subtype.ext (mul_smul_comm _ _ _))

@[simp]
lemma mulBil_apply (i j n : ℤ) (h : i + j = n) (a : 𝒜 i) (b : 𝒜 j) :
    (mulBil 𝒜 i j n h a b : R) = a * b := rfl

omit [SetLike.GradedMonoid 𝒜] in
lemma tensor_d_eq_zero (i j : ℤ) :
    (HomologicalComplex.mapBifunctor (gradedComplex 𝒜) (gradedComplex 𝒜)
      (curriedTensor (ModuleCat.{u} k)) (ComplexShape.up ℤ)).d i j = 0 := by
  apply HomologicalComplex.mapBifunctor.hom_ext
  intro i₁ i₂ h
  rw [comp_zero, HomologicalComplex.mapBifunctor.d_eq, Preadditive.comp_add,
    HomologicalComplex.mapBifunctor.ι_D₁, HomologicalComplex.mapBifunctor.ι_D₂]
  rw [HomologicalComplex.mapBifunctor.d₁_eq' _ _ _ _ (rfl : (ComplexShape.up ℤ).Rel i₁ (i₁ + 1)),
    HomologicalComplex.mapBifunctor.d₂_eq' _ _ _ _ _ (rfl : (ComplexShape.up ℤ).Rel i₂ (i₂ + 1))]
  simp [gradedComplex_d]

/-- The multiplication of the dg-algebra. -/
noncomputable def mulHom : gradedComplex 𝒜 ⊗ gradedComplex 𝒜 ⟶ gradedComplex 𝒜 where
  f n := HomologicalComplex.mapBifunctorDesc (fun i j h =>
    ModuleCat.ofHom (TensorProduct.lift (mulBil 𝒜 i j n h)))
  comm' i j _ := by
    erw [tensor_d_eq_zero, zero_comp]
    rfl

/-- The unit `k → 𝒜 0`, `r ↦ r • 1`. -/
def unitMap : k →ₗ[k] 𝒜 0 := LinearMap.toSpanSingleton k _ ⟨1, SetLike.GradedOne.one_mem⟩

lemma unitMap_one : unitMap 𝒜 1 = ⟨1, SetLike.GradedOne.one_mem⟩ := by
  simp [unitMap]

/-- The unit of the dg-algebra. -/
noncomputable def oneHom : 𝟙_ (CochainComplex (ModuleCat.{u} k) ℤ) ⟶ gradedComplex 𝒜 :=
  HomologicalComplex.mkHomFromSingle (ModuleCat.ofHom (unitMap 𝒜)) (fun _ _ => comp_zero)

@[reassoc]
lemma ι_mulHom (i j n : ℤ) (h : i + j = n) :
    HomologicalComplex.ιMapBifunctor (gradedComplex 𝒜) (gradedComplex 𝒜)
      (curriedTensor (ModuleCat.{u} k)) (ComplexShape.up ℤ) i j n h ≫
      (mulHom 𝒜).f n = ModuleCat.ofHom (TensorProduct.lift (mulBil 𝒜 i j n h)) := by
  dsimp only [mulHom]
  exact HomologicalComplex.ι_mapBifunctorDesc _ _ _ _

lemma oneHom_f_zero : (oneHom 𝒜).f 0 =
    (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 (𝟙_ (ModuleCat.{u} k))).hom ≫
      ModuleCat.ofHom (unitMap 𝒜) :=
  HomologicalComplex.mkHomFromSingle_f _ _

omit [SetLike.GradedMonoid 𝒜] in
lemma curriedTensor_map_app' {X Y : ModuleCat.{u} k} (g : X ⟶ Y) (Z : ModuleCat.{u} k) :
    ((curriedTensor (ModuleCat.{u} k)).map g).app Z = g ▷ Z := rfl

lemma one_mul_aux : oneHom 𝒜 ▷ gradedComplex 𝒜 ≫ mulHom 𝒜 = (λ_ (gradedComplex 𝒜)).hom := by
  rw [← cancel_epi (λ_ (gradedComplex 𝒜)).inv, Iso.inv_hom_id]
  ext n : 1
  rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f]
  change (HomologicalComplex.leftUnitor' _).inv n ≫ _ = _
  rw [HomologicalComplex.leftUnitor'_inv]
  simp only [Category.assoc]
  erw [HomologicalComplex.ι_mapBifunctorMap_assoc]
  rw [ι_mulHom, oneHom_f_zero]
  ext x
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_id, LinearMap.id_apply,
    HomologicalComplex.id_f, curriedTensor_obj_map, MonoidalCategory.whiskerLeft_id]
  have he : (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0
      (𝟙_ (ModuleCat.{u} k))).hom.hom ((HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0
      (𝟙_ (ModuleCat.{u} k))).inv.hom 1) = (1 : k) := by
    rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp, Iso.inv_hom_id]; rfl
  change TensorProduct.lift (mulBil 𝒜 0 n n (zero_add n)) (unitMap 𝒜
    ((HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 (𝟙_ (ModuleCat.{u} k))).hom.hom
      ((HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0
        (𝟙_ (ModuleCat.{u} k))).inv.hom 1)) ⊗ₜ x) = x
  rw [he]
  apply Subtype.ext
  erw [TensorProduct.lift.tmul]
  rw [unitMap_one]
  exact one_mul (x.1 : R)

lemma mul_one_aux : gradedComplex 𝒜 ◁ oneHom 𝒜 ≫ mulHom 𝒜 = (ρ_ (gradedComplex 𝒜)).hom := by
  rw [← cancel_epi (ρ_ (gradedComplex 𝒜)).inv, Iso.inv_hom_id]
  ext n : 1
  rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f]
  change (HomologicalComplex.rightUnitor' _).inv n ≫ _ = _
  rw [HomologicalComplex.rightUnitor'_inv]
  simp only [Category.assoc]
  erw [HomologicalComplex.ι_mapBifunctorMap_assoc]
  rw [ι_mulHom, oneHom_f_zero]
  ext x
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_id, LinearMap.id_apply,
    HomologicalComplex.id_f, curriedTensor_map_app', MonoidalCategory.id_whiskerRight]
  have he : (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0
      (𝟙_ (ModuleCat.{u} k))).hom.hom ((HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0
      (𝟙_ (ModuleCat.{u} k))).inv.hom 1) = (1 : k) := by
    rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp, Iso.inv_hom_id]; rfl
  change TensorProduct.lift (mulBil 𝒜 n 0 n (add_zero n)) (x ⊗ₜ unitMap 𝒜
    ((HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 (𝟙_ (ModuleCat.{u} k))).hom.hom
      ((HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0
        (𝟙_ (ModuleCat.{u} k))).inv.hom 1))) = x
  rw [he]
  apply Subtype.ext
  erw [TensorProduct.lift.tmul]
  rw [unitMap_one]
  exact mul_one (x.1 : R)

omit [SetLike.GradedMonoid 𝒜] in
lemma assoc_hom_f (n : ℤ) :
    (α_ (gradedComplex 𝒜) (gradedComplex 𝒜) (gradedComplex 𝒜)).hom.f n =
    (HomologicalComplex.mapBifunctorAssociatorX (curriedAssociatorNatIso (ModuleCat.{u} k))
      (gradedComplex 𝒜) (gradedComplex 𝒜) (gradedComplex 𝒜) (ComplexShape.up ℤ)
      (ComplexShape.up ℤ) (ComplexShape.up ℤ) n).hom := rfl

lemma mul_assoc_aux : mulHom 𝒜 ▷ gradedComplex 𝒜 ≫ mulHom 𝒜 =
    (α_ _ _ _).hom ≫ gradedComplex 𝒜 ◁ mulHom 𝒜 ≫ mulHom 𝒜 := by
  ext n : 1
  rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f, HomologicalComplex.comp_f]
  apply HomologicalComplex.mapBifunctor₁₂.hom_ext
  intro i₁ i₂ i₃ h
  rw [assoc_hom_f, HomologicalComplex.ι_mapBifunctorAssociatorX_hom_assoc]
  have e₁ := HomologicalComplex.mapBifunctor₁₂.ι_eq (curriedTensor (ModuleCat.{u} k))
    (curriedTensor (ModuleCat.{u} k)) (gradedComplex 𝒜) (gradedComplex 𝒜) (gradedComplex 𝒜)
    (ComplexShape.up ℤ) (ComplexShape.up ℤ) i₁ i₂ i₃ (i₁ + i₂) n rfl h
  have e₂ := HomologicalComplex.mapBifunctor₂₃.ι_eq (curriedTensor (ModuleCat.{u} k))
    (curriedTensor (ModuleCat.{u} k)) (gradedComplex 𝒜) (gradedComplex 𝒜) (gradedComplex 𝒜)
    (ComplexShape.up ℤ) (ComplexShape.up ℤ) (ComplexShape.up ℤ) i₁ i₂ i₃ (i₂ + i₃) n rfl
    (by rw [← h]; exact (add_assoc i₁ i₂ i₃).symm)
  erw [e₁, e₂]
  simp only [Category.assoc]
  erw [HomologicalComplex.ι_mapBifunctorMap_assoc]
  erw [Category.assoc, HomologicalComplex.ι_mapBifunctorMap_assoc]
  erw [ι_mulHom, ι_mulHom]
  apply ModuleCat.MonoidalCategory.tensor_ext₃'
  intro x y z
  have h' : i₁ + (i₂ + i₃) = n := by rw [← h]; exact (add_assoc i₁ i₂ i₃).symm
  have hxy := congrArg (fun φ => φ.hom (x ⊗ₜ y)) (ι_mulHom 𝒜 i₁ i₂ (i₁ + i₂) rfl)
  have hyz := congrArg (fun φ => φ.hom (y ⊗ₜ z)) (ι_mulHom 𝒜 i₂ i₃ (i₂ + i₃) rfl)
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at hxy hyz
  change TensorProduct.lift (mulBil 𝒜 (i₁ + i₂) i₃ n h) (((mulHom 𝒜).f (i₁ + i₂)).hom
      ((HomologicalComplex.ιMapBifunctor (gradedComplex 𝒜) (gradedComplex 𝒜)
        (curriedTensor (ModuleCat.{u} k)) (ComplexShape.up ℤ) i₁ i₂ (i₁ + i₂) rfl).hom
          (x ⊗ₜ y)) ⊗ₜ z) =
    TensorProduct.lift (mulBil 𝒜 i₁ (i₂ + i₃) n h') (x ⊗ₜ ((mulHom 𝒜).f (i₂ + i₃)).hom
      ((HomologicalComplex.ιMapBifunctor (gradedComplex 𝒜) (gradedComplex 𝒜)
        (curriedTensor (ModuleCat.{u} k)) (ComplexShape.up ℤ) i₂ i₃ (i₂ + i₃) rfl).hom
          (y ⊗ₜ z)))
  rw [hxy, hyz]
  apply Subtype.ext
  erw [TensorProduct.lift.tmul, TensorProduct.lift.tmul, TensorProduct.lift.tmul,
    TensorProduct.lift.tmul]
  exact mul_assoc (x.1 : R) y.1 z.1

/-- The graded algebra `⨁ 𝒜 n` as a dg-algebra (monoid in cochain complexes), `d = 0`. -/
noncomputable instance monObj : MonObj (gradedComplex 𝒜) where
  one := oneHom 𝒜
  mul := mulHom 𝒜
  one_mul := one_mul_aux 𝒜
  mul_one := mul_one_aux 𝒜
  mul_assoc := mul_assoc_aux 𝒜

@[simp]
lemma mulComp_coe (i j n : ℤ) (h : i + j = n) (a : (gradedComplex 𝒜).X i)
    (b : (gradedComplex 𝒜).X j) :
    @Subtype.val R (· ∈ 𝒜 n) (DGAlgebra.mulComp (gradedComplex 𝒜) i j n h a b) =
      @Subtype.val R (· ∈ 𝒜 i) a * @Subtype.val R (· ∈ 𝒜 j) b := by
  have := congrArg (fun φ => ((φ.hom (a ⊗ₜ b) : 𝒜 n) : R)) (ι_mulHom 𝒜 i j n h)
  exact this

@[simp]
lemma one_coe : @Subtype.val R (· ∈ 𝒜 0) (DGAlgebra.one (gradedComplex 𝒜)) = 1 := by
  have he : (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0
      (𝟙_ (ModuleCat.{u} k))).hom.hom ((HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0
      (𝟙_ (ModuleCat.{u} k))).inv.hom 1) = (1 : k) := by
    rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp, Iso.inv_hom_id]; rfl
  change @Subtype.val R (· ∈ 𝒜 0) (((oneHom 𝒜).f 0).hom _) = _
  erw [oneHom_f_zero]
  change ((unitMap 𝒜 ((HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0
      (𝟙_ (ModuleCat.{u} k))).hom.hom ((HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0
      (𝟙_ (ModuleCat.{u} k))).inv.hom 1)) : 𝒜 0) : R) = 1
  rw [he, unitMap_one]

lemma mulComp_eq (i j n : ℤ) (h : i + j = n) (a : 𝒜 i) (b : 𝒜 j) :
    @Eq (𝒜 n) (DGAlgebra.mulComp (gradedComplex 𝒜) i j n h a b) (mulBil 𝒜 i j n h a b) :=
  Subtype.ext (mulComp_coe 𝒜 i j n h a b)

lemma one_eq : @Eq (𝒜 0) (DGAlgebra.one (gradedComplex 𝒜)) ⟨1, SetLike.GradedOne.one_mem⟩ :=
  Subtype.ext (one_coe 𝒜)

end Graded

section Curved

variable {k : Type u} [CommRing k] {R : Type u} [CommRing R] [Algebra k R]
  (𝒜 : ℤ → Submodule k R) [SetLike.GradedMonoid 𝒜]

/-- A graded-commutative (here: commutative, concentrated in any degrees) graded algebra with a
degree-`2` element `c` is a curved dg-algebra `(⨁ 𝒜 n, c)` (`d = 0`, so `dc = 0`). -/
noncomputable def curvedOf (c : 𝒜 2) : CurvedDGAlgebra (gradedComplex 𝒜) where
  curvature := c
  d_curvature := rfl
  curvature_comm n a := (mulComp_eq 𝒜 2 n (2 + n) rfl c a).trans
    ((Subtype.ext (mul_comm (c : R) (@Subtype.val R (· ∈ 𝒜 n) a))).trans
      (mulComp_eq 𝒜 n 2 (2 + n) (add_comm n 2) a c).symm)

/-- The identification `𝒜 i ≃ 𝒜 j` for `i = j`. -/
def castL {i j : ℤ} (h : i = j) : 𝒜 i →ₗ[k] 𝒜 j :=
  (LinearEquiv.ofEq _ _ (congrArg 𝒜 h)).toLinearMap

omit [SetLike.GradedMonoid 𝒜] in
@[simp]
lemma castL_apply {i j : ℤ} (h : i = j) (x : 𝒜 i) : (castL 𝒜 h x : R) = x := rfl

/-- The action on `⨁ 𝒜 n ⊕ (⨁ 𝒜 n)[-1]`: `a(x, y) = (ax, (-1)ⁱay)`. -/
def koszulAct (i j n : ℤ) (h : i + j = n) :
    𝒜 i →ₗ[k] (𝒜 j × 𝒜 (j - 1)) →ₗ[k] (𝒜 n × 𝒜 (n - 1)) :=
  LinearMap.mk₂ k (fun a p => (mulBil 𝒜 i j n h a p.1,
      (i.negOnePow : ℤ) • mulBil 𝒜 i (j - 1) (n - 1) (by omega) a p.2))
    (fun _ _ _ => Prod.ext (by simp) (by simp))
    (fun _ _ _ => Prod.ext (by simp) (by simp; exact smul_comm _ _ _))
    (fun _ _ _ => Prod.ext (by simp) (by simp))
    (fun _ _ _ => Prod.ext (by simp) (by simp; exact smul_comm _ _ _))

/-- The differential `d(x, y) = (cy, x)` of the curved module `⨁ 𝒜 n ⊕ (⨁ 𝒜 n)[-1]`. -/
def koszulD (c : 𝒜 2) (n : ℤ) : (𝒜 n × 𝒜 (n - 1)) →ₗ[k] (𝒜 (n + 1) × 𝒜 (n + 1 - 1)) :=
  (mulBil 𝒜 2 (n - 1) (n + 1) (by omega) c ∘ₗ LinearMap.snd k _ _).prod
    (castL 𝒜 (by omega) ∘ₗ LinearMap.fst k _ _)

@[simp]
lemma koszulAct_fst (i j n : ℤ) (h : i + j = n) (a : 𝒜 i) (p : 𝒜 j × 𝒜 (j - 1)) :
    ((koszulAct 𝒜 i j n h a p).1 : R) = a * p.1 := rfl

@[simp]
lemma koszulAct_snd (i j n : ℤ) (h : i + j = n) (a : 𝒜 i) (p : 𝒜 j × 𝒜 (j - 1)) :
    ((koszulAct 𝒜 i j n h a p).2 : R) = (i.negOnePow : ℤ) • ((a : R) * p.2) := rfl

@[simp]
lemma koszulD_fst (c : 𝒜 2) (n : ℤ) (p : 𝒜 n × 𝒜 (n - 1)) :
    ((koszulD 𝒜 c n p).1 : R) = c * p.2 := rfl

@[simp]
lemma koszulD_snd (c : 𝒜 2) (n : ℤ) (p : 𝒜 n × 𝒜 (n - 1)) :
    ((koszulD 𝒜 c n p).2 : R) = p.1 := rfl

lemma koszulAct_assoc (i j l ij jl n : ℤ) (h₁ : i + j = ij) (h₂ : j + l = jl) (h₃ : ij + l = n)
    (h₄ : i + jl = n) (a : 𝒜 i) (b : 𝒜 j) (p : 𝒜 l × 𝒜 (l - 1)) :
    koszulAct 𝒜 ij l n h₃ (mulBil 𝒜 i j ij h₁ a b) p =
      koszulAct 𝒜 i jl n h₄ a (koszulAct 𝒜 j l jl h₂ b p) := by
  subst h₁
  refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
  · simp [mul_assoc]
  · simp only [koszulAct_snd, mulBil_apply, Int.negOnePow_add,
      Units.val_mul, mul_smul, mul_smul_comm, mul_assoc]

lemma koszulAct_one (j : ℤ) (p : 𝒜 j × 𝒜 (j - 1)) :
    koszulAct 𝒜 0 j j (zero_add j) ⟨1, SetLike.GradedOne.one_mem⟩ p = p :=
  Prod.ext (Subtype.ext (by simp)) (Subtype.ext (by simp))

lemma koszulD_act (c : 𝒜 2) (i j n : ℤ) (h : i + j = n) (a : 𝒜 i) (p : 𝒜 j × 𝒜 (j - 1)) :
    koszulD 𝒜 c n (koszulAct 𝒜 i j n h a p) =
      koszulAct 𝒜 (i + 1) j (n + 1) (by omega) 0 p +
        (i.negOnePow : ℤ) • koszulAct 𝒜 i (j + 1) (n + 1) (by omega) a (koszulD 𝒜 c j p) := by
  refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
  · simp only [koszulD_fst, koszulAct_snd, Prod.smul_fst, Submodule.coe_smul_of_tower,
      koszulAct_fst, map_zero, LinearMap.zero_apply, zero_add]
    rw [mul_smul_comm, mul_left_comm]
  · simp only [koszulD_snd, koszulAct_fst, Prod.smul_snd, Submodule.coe_smul_of_tower,
      koszulAct_snd, map_zero, LinearMap.zero_apply, zero_add, smul_smul, ← Units.val_mul,
      Int.units_mul_self, Units.val_one, one_smul]

lemma koszulD_d (c : 𝒜 2) (n : ℤ) (p : 𝒜 n × 𝒜 (n - 1)) :
    koszulD 𝒜 c (n + 1) (koszulD 𝒜 c n p) = koszulAct 𝒜 2 n (n + 1 + 1) (by omega) c p := by
  refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
  · simp
  · simp [Int.negOnePow_even 2 even_two, -Int.coe_negOnePow]

/-- The curved module `M = A ⊕ A[-1]` over `(A, c)`, `a(x, y) = (ax, (-1)ⁱay)`,
`d(x, y) = (cy, x)`, so `d² = c`: the rank-two free curved module (the matrix factorisation
`c = c · 1 = 1 · c` of the curvature). -/
noncomputable def koszulModule (c : 𝒜 2) : (curvedOf 𝒜 c).CurvedModule where
  X n := ModuleCat.of k (𝒜 n × 𝒜 (n - 1))
  act := koszulAct 𝒜
  act_assoc i j l ij jl n h₁ h₂ h₃ h₄ a b p :=
    (congrArg (fun x => koszulAct 𝒜 ij l n h₃ x p) (mulComp_eq 𝒜 i j ij h₁ a b)).trans
      (koszulAct_assoc 𝒜 i j l ij jl n h₁ h₂ h₃ h₄ a b p)
  act_one j p := (congrArg (fun x => koszulAct 𝒜 0 j j (zero_add j) x p) (one_eq 𝒜)).trans
    (koszulAct_one 𝒜 j p)
  d := koszulD 𝒜 c
  d_act i j n h a p := koszulD_act 𝒜 c i j n h a p
  d_d n p := by
    change _ = koszulAct 𝒜 2 n (n + 1 + 1) (by omega) c p
    exact koszulD_d 𝒜 c n p

end Curved

section ConeMap

variable {k : Type u} [CommRing k] {A : CochainComplex (ModuleCat.{u} k) ℤ} [MonObj A]
  {C : CurvedDGAlgebra A}

/-- The closed map `N ⟶ cone φ`, `y ↦ (y, 0)`, for `φ = 𝟙 M` (the second map of the triangle
`M → M → cone (𝟙 M)`). -/
def coneInl (M : C.CurvedModule) : CurvedDGAlgebra.ClosedHom M (CurvedDGAlgebra.cone (𝟙 M)) where
  f n := LinearMap.inl k _ _
  f_act i j n h a m := Prod.ext rfl (by
    change (0 : M.X (n + 1)) = (i.negOnePow : ℤ) • M.act i (j + 1) (n + 1) (by omega) a 0
    rw [map_zero, smul_zero])
  f_d n m := Prod.ext (by
      change M.d n m = M.d n m + (𝟙 M : M ⟶ M).f (n + 1) 0
      rw [map_zero, add_zero])
    (by
      change (0 : M.X (n + 1 + 1)) = -M.d (n + 1) 0
      rw [map_zero, neg_zero])

end ConeMap

section Concrete

/-- Twice the degree: `tᵐ` sits in cohomological degree `2m`. -/
def twice : ℕ →+ ℤ := AddMonoidHom.mk' (fun m => 2 * (m : ℤ)) (fun a b => by push_cast; ring)

/-- The grading of `ℚ[t]` (as `AddMonoidAlgebra ℚ ℕ`) with `|t| = 2`. -/
abbrev polyGrading : ℤ → Submodule ℚ (AddMonoidAlgebra ℚ ℕ) :=
  AddMonoidAlgebra.gradeBy ℚ twice

/-- The generator `t ∈ ℚ[t]²`. -/
noncomputable def tDeg2 : polyGrading 2 :=
  ⟨AddMonoidAlgebra.single 1 1, AddMonoidAlgebra.single_mem_gradeBy (R := ℚ) twice 1 (1 : ℚ)⟩

/-- The curved dg-algebra `(ℚ[t], t)`: `ℚ[t]` with `|t| = 2` and `d = 0` (a monoid in
`CochainComplex (ModuleCat ℚ) ℤ`), curvature the generator `t ∈ A²`. -/
noncomputable def curvedPoly : CurvedDGAlgebra (gradedComplex polyGrading) :=
  curvedOf polyGrading tDeg2

/-- The curvature of `(ℚ[t], t)` is nonzero: the curved dg-algebra is not a dg-algebra. -/
theorem curvedPoly_curvature_ne_zero :
    @Subtype.val _ (· ∈ polyGrading 2) curvedPoly.curvature ≠ 0 := by
  change AddMonoidAlgebra.single 1 (1 : ℚ) ≠ 0
  simp

/-- The curved module `ℚ[t] ⊕ ℚ[t][-1]` over `(ℚ[t], t)`, `d(x, y) = (ty, x)`, `d² = t`. -/
noncomputable def koszulPoly : curvedPoly.CurvedModule :=
  koszulModule polyGrading tDeg2

/-- The closed map `M ⟶ cone (𝟙 M)`, `y ↦ (y, 0)`, for `M = ℚ[t] ⊕ ℚ[t][-1]` over `(ℚ[t], t)`. -/
noncomputable def coneInlPoly :
    CurvedDGAlgebra.ClosedHom koszulPoly (CurvedDGAlgebra.cone (𝟙 koszulPoly)) :=
  coneInl koszulPoly

/-- Evaluation at `t = 0` (the constant coefficient) `ℚ[t] → ℚ`, a ring map. -/
noncomputable def evalZero : AddMonoidAlgebra ℚ ℕ →+* ℚ :=
  Polynomial.constantCoeff.comp (Polynomial.toFinsuppIso ℚ).symm.toRingHom

lemma evalZero_eq (a : AddMonoidAlgebra ℚ ℕ) : evalZero a = a.coeff 0 := rfl

/-- A homogeneous element of nonzero degree vanishes at `t = 0`. -/
lemma evalZero_of_mem {i : ℤ} (hi : i ≠ 0) (a : polyGrading i) :
    evalZero (a : AddMonoidAlgebra ℚ ℕ) = 0 := by
  rw [evalZero_eq]
  by_contra h
  have := (AddMonoidAlgebra.mem_gradeBy_iff _ _ _ _).1 a.2 (Finsupp.mem_support_iff.2 h)
  exact hi (by simpa [twice] using this.symm)

/-- The pieces of `ℚ[t]/(t)` concentrated in degree `0`: `ℚ` in degree `0`, `0` elsewhere. -/
def residueSub (n : ℤ) : Submodule ℚ ℚ := if n = 0 then ⊤ else ⊥

lemma residueSub_eq_zero {n : ℤ} (hn : n ≠ 0) (x : residueSub n) : (x : ℚ) = 0 := by
  have := x.2
  simpa [residueSub, hn] using this

lemma residue_mem (i j n : ℤ) (h : i + j = n) (a : polyGrading i) (x : residueSub j) :
    evalZero (a : AddMonoidAlgebra ℚ ℕ) * x ∈ residueSub n := by
  by_cases hn : n = 0
  · simp [residueSub, hn]
  by_cases hj : j = 0
  · rw [evalZero_of_mem (by omega) a, zero_mul]; exact zero_mem _
  · rw [residueSub_eq_zero hj x, mul_zero]; exact zero_mem _

/-- The action of `ℚ[t]` on `ℚ[t]/(t)`: `a · x = a(0) x`. -/
noncomputable def residueAct (i j n : ℤ) (h : i + j = n) :
    polyGrading i →ₗ[ℚ] residueSub j →ₗ[ℚ] residueSub n :=
  LinearMap.mk₂ ℚ (fun a x => ⟨evalZero (a : AddMonoidAlgebra ℚ ℕ) * x, residue_mem i j n h a x⟩)
    (fun _ _ _ => Subtype.ext (by simp [add_mul]))
    (fun _ _ _ => Subtype.ext (by simp [map_rat_smul, mul_assoc]))
    (fun _ _ _ => Subtype.ext (by simp [mul_add]))
    (fun _ _ _ => Subtype.ext (by simp [mul_left_comm]))

@[simp]
lemma residueAct_coe (i j n : ℤ) (h : i + j = n) (a : polyGrading i) (x : residueSub j) :
    (residueAct i j n h a x : ℚ) = evalZero (a : AddMonoidAlgebra ℚ ℕ) * x := rfl

/-- The curved module `N = ℚ[t]/(t) = ℚ` in degree `0` over `(ℚ[t], t)`: `t` acts by `0` and
`d = 0`, so `d² = 0 = t · x`. -/
noncomputable def residuePoly : curvedPoly.CurvedModule where
  X n := ModuleCat.of ℚ (residueSub n)
  act := residueAct
  act_assoc i j l ij jl n h₁ h₂ h₃ h₄ a b m := Subtype.ext (by
    change evalZero (@Subtype.val _ (· ∈ polyGrading ij)
      (DGAlgebra.mulComp (gradedComplex polyGrading) i j ij h₁ a b)) * (m : ℚ) = _
    rw [mulComp_coe, map_mul, mul_assoc]
    rfl)
  act_one j m := Subtype.ext (by
    change evalZero (@Subtype.val _ (· ∈ polyGrading 0)
      (DGAlgebra.one (gradedComplex polyGrading))) * (m : ℚ) = _
    rw [one_coe, map_one, one_mul])
  d _ := 0
  d_act i j n h a m := by
    change (0 : residueSub (n + 1)) = residueAct (i + 1) j (n + 1) _ 0 m +
      (i.negOnePow : ℤ) • residueAct i (j + 1) (n + 1) _ a 0
    rw [map_zero, map_zero, LinearMap.zero_apply, smul_zero, add_zero]
  d_d n m := Subtype.ext (by
    change (0 : ℚ) = evalZero (@Subtype.val _ (· ∈ polyGrading 2) tDeg2) * (m : ℚ)
    rw [evalZero_of_mem (by decide) tDeg2, zero_mul])

/-- The zero closed map `N ⟶ N` of `N = ℚ[t]/(t)`. -/
noncomputable def zeroResiduePoly : residuePoly ⟶ residuePoly :=
  (CurvedDGAlgebra.ClosedHom.mk (fun _ => 0) (fun _ _ _ _ _ _ => by
      simp only [LinearMap.zero_apply, map_zero])
    (fun _ _ => by simp only [LinearMap.zero_apply, map_zero]) :
    CurvedDGAlgebra.ClosedHom residuePoly residuePoly)

/-- `N = ℚ[t]/(t)` is not contractible: as `d = 0`, a homotopy `𝟙 ∼ 0` would give `x = 0` for
every `x ∈ N⁰ = ℚ`. -/
theorem residuePoly_not_contractible :
    ¬ CurvedDGAlgebra.Homotopic (𝟙 residuePoly) zeroResiduePoly := by
  rintro ⟨h, -, hd⟩
  have := congrArg Subtype.val (hd (-1) ⟨1, by simp [residueSub]⟩)
  change (1 : ℚ) - 0 = ((0 : residueSub (-1 + 1)) : ℚ) +
    (@Subtype.val ℚ (· ∈ residueSub (-1 + 1)) (h (-1 + 1) 0)) at this
  rw [map_zero] at this
  norm_num at this
  exact one_ne_zero (this.trans rfl)

/-- The cone triangle `N → N → N ⊕ N[1] → N[1]` of the zero map of `N = ℚ[t]/(t)` over
`(ℚ[t], t)`, in `Ho(A-mod_c)`: the maps are `0`, the inclusion and the projection. Its vertex
`N` is not contractible (`residuePoly_not_contractible`). -/
noncomputable def coneTriangleResidue : CurvedDGAlgebra.HoTriangle curvedPoly :=
  CurvedDGAlgebra.coneTriangle zeroResiduePoly

/-- The first vertex of `coneTriangleResidue` is the non-contractible module `N = ℚ[t]/(t)`. -/
theorem coneTriangleResidue_obj₁ : coneTriangleResidue.obj₁ =
    (CurvedDGAlgebra.homotopyEquivalences curvedPoly).Q.obj residuePoly := rfl

end Concrete

end RT.Witnesses.CategoryTheory.Presentable.DGCategory.Coderived
