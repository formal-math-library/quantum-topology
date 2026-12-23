import Canon.CategoryTheory.Monoidal.DavydovYetter
import Canon.CategoryTheory.Monoidal.DavydovYetter.Sanity
import Mathlib.Algebra.Group.Units.Equiv
import Mathlib.CategoryTheory.Monoidal.Discrete
import Mathlib.LinearAlgebra.Matrix.ConjTranspose

noncomputable section

namespace QT.Witnesses.CategoryTheory.Monoidal.DavydovYetter

open _root_.CategoryTheory MonoidalCategory

/-- `g ↦ g⁻¹` on the discrete monoidal category of the abelian group `ℤ`, as an equivalence. -/
def invEquivalence : Discrete (Multiplicative ℤ) ≌ Discrete (Multiplicative ℤ) where
  functor := Discrete.monoidalFunctor (MulEquiv.inv (Multiplicative ℤ)).toMonoidHom
  inverse := Discrete.monoidalFunctor (MulEquiv.inv (Multiplicative ℤ)).toMonoidHom
  unitIso := Discrete.natIso fun X => eqToIso (by ext; simp [Discrete.monoidalFunctor])
  counitIso := Discrete.natIso fun X => eqToIso (by ext; simp [Discrete.monoidalFunctor])
  functor_unitIso_comp _ := Subsingleton.elim _ _

instance : invEquivalence.functor.Monoidal := Discrete.monoidalFunctorMonoidal _

instance : invEquivalence.inverse.Monoidal := Discrete.monoidalFunctorMonoidal _

/-- The inversion functor is bijective on objects. -/
theorem invEquivalence_bijective_obj : Function.Bijective invEquivalence.functor.obj := by
  refine ⟨fun a b h => ?_, fun b => ⟨⟨b.as⁻¹⟩, ?_⟩⟩
  · have := congrArg Discrete.as h
    ext; simpa [invEquivalence, Discrete.monoidalFunctor] using this
  · ext; simp [invEquivalence, Discrete.monoidalFunctor]

/-- The monoidal isomorphism `g ↦ g⁻¹` of `Discrete (Multiplicative ℤ)` (the skeleton of the
pointed category of `ℤ`-graded lines): a monoidal equivalence whose functor is an isomorphism of
categories (full, faithful, bijective on objects). -/
def invMonoidalIsomorphism :
    MonoidalIsomorphism (Discrete (Multiplicative ℤ)) (Discrete (Multiplicative ℤ)) where
  toEquivalence := invEquivalence
  isMonoidal := ⟨Subsingleton.elim _ _, fun _ _ => Subsingleton.elim _ _⟩
  isIso := ⟨inferInstance, inferInstance, invEquivalence_bijective_obj⟩

/-- The inversion isomorphism is not the identity on objects. -/
theorem invMonoidalIsomorphism_obj_ne :
    invMonoidalIsomorphism.toEquivalence.functor.obj ⟨Multiplicative.ofAdd 1⟩ ≠
      ⟨Multiplicative.ofAdd 1⟩ := by
  intro h
  have := congrArg (fun X => Multiplicative.toAdd X.as) h
  simp [invMonoidalIsomorphism, invEquivalence, Discrete.monoidalFunctor] at this

/-- Finite-dimensional complex vector spaces with a chosen orthonormal basis, labelled by `ι`. -/
structure FMat where
  /-- The basis labels. -/
  ι : Type
  [fintype : Fintype ι]
  [decEq : DecidableEq ι]

attribute [instance] FMat.fintype FMat.decEq

namespace FMat

instance : Category FMat where
  Hom X Y := Matrix X.ι Y.ι ℂ
  id X := (1 : Matrix X.ι X.ι ℂ)
  comp {X Y Z} f g := (show Matrix X.ι Y.ι ℂ from f) * (show Matrix Y.ι Z.ι ℂ from g)
  id_comp := Matrix.one_mul
  comp_id := Matrix.mul_one
  assoc := Matrix.mul_assoc

@[ext]
theorem hom_ext {X Y : FMat} {f g : X ⟶ Y} (h : ∀ i j, f i j = g i j) : f = g :=
  Matrix.ext h

theorem comp_apply {X Y Z : FMat} (f : X ⟶ Y) (g : Y ⟶ Z) (i : X.ι) (k : Z.ι) :
    (f ≫ g) i k = ∑ j, f i j * g j k :=
  Matrix.mul_apply

theorem id_apply (X : FMat) (i j : X.ι) : (𝟙 X : X ⟶ X) i j = if i = j then 1 else 0 :=
  Matrix.one_apply

instance (X Y : FMat) : AddCommGroup (X ⟶ Y) :=
  inferInstanceAs (AddCommGroup (Matrix X.ι Y.ι ℂ))

instance (X Y : FMat) : Module ℂ (X ⟶ Y) :=
  inferInstanceAs (Module ℂ (Matrix X.ι Y.ι ℂ))

@[simp] theorem add_apply {X Y : FMat} (f g : X ⟶ Y) (i j) : (f + g) i j = f i j + g i j := rfl
@[simp] theorem zero_apply {X Y : FMat} (i j) : (0 : X ⟶ Y) i j = 0 := rfl
@[simp] theorem smul_apply {X Y : FMat} (c : ℂ) (f : X ⟶ Y) (i j) : (c • f) i j = c * f i j :=
  rfl

instance : Preadditive FMat where
  add_comp _ _ _ f f' g := by
    ext i k; simp only [comp_apply, add_apply, add_mul, Finset.sum_add_distrib]
  comp_add _ _ _ f g g' := by
    ext i k; simp only [comp_apply, add_apply, mul_add, Finset.sum_add_distrib]

instance : Linear ℂ FMat where
  smul_comp _ _ _ c f g := by
    ext i k; simp only [comp_apply, smul_apply, mul_assoc, Finset.mul_sum]
  comp_smul _ _ _ f c g := by
    ext i k; simp only [comp_apply, smul_apply, mul_left_comm, Finset.mul_sum]

/-- The tensor product: labels are pairs. -/
abbrev tensorObj (X Y : FMat) : FMat := ⟨X.ι × Y.ι⟩

/-- The unit: one label. -/
abbrev unitObj : FMat := ⟨PUnit.{1}⟩

variable {X Y Z X' Y' Z' : FMat}

/-- The Kronecker product of matrices. -/
def kron (f : X ⟶ Y) (g : X' ⟶ Y') : tensorObj X X' ⟶ tensorObj Y Y' :=
  fun p q => f p.1 q.1 * g p.2 q.2

@[simp] theorem kron_apply (f : X ⟶ Y) (g : X' ⟶ Y') (p : X.ι × X'.ι) (q : Y.ι × Y'.ι) :
    kron f g p q = f p.1 q.1 * g p.2 q.2 := rfl

/-- The matrix of a map of labels (a permutation matrix when the map is bijective). -/
def perm (e : X.ι → Y.ι) : X ⟶ Y := fun a b => if e a = b then 1 else 0

theorem perm_comp_apply (e : X.ι → Y.ι) (f : Y ⟶ Z) (a : X.ι) (c : Z.ι) :
    (perm e ≫ f) a c = f (e a) c := by
  rw [comp_apply]
  simp [perm]

theorem comp_perm_apply (f : X ⟶ Y) (e : Y.ι → Z.ι) (e' : Z.ι → Y.ι)
    (h₁ : ∀ y, e' (e y) = y) (h₂ : ∀ z, e (e' z) = z) (a : X.ι) (c : Z.ι) :
    (f ≫ perm e) a c = f a (e' c) := by
  rw [comp_apply]
  have h : ∀ b, (e b = c) ↔ (b = e' c) := fun b =>
    ⟨fun h => h ▸ (h₁ b).symm, fun h => h ▸ h₂ c⟩
  simp only [perm, mul_ite, mul_one, mul_zero, h, Finset.sum_ite_eq', Finset.mem_univ, if_true]

theorem perm_comp (e : X.ι → Y.ι) (e' : Y.ι → Z.ι) :
    perm e ≫ perm e' = perm (e' ∘ e) := by
  ext a c
  rw [perm_comp_apply]
  rfl

theorem perm_id (X : FMat) : perm (id : X.ι → X.ι) = 𝟙 X := by
  ext a b
  rw [id_apply]
  rfl

theorem kron_comp_kron (f : X ⟶ Y) (g : X' ⟶ Y') (f' : Y ⟶ Z) (g' : Y' ⟶ Z') :
    kron f g ≫ kron f' g' = kron (f ≫ f') (g ≫ g') := by
  ext p q
  rw [comp_apply, kron_apply, comp_apply, comp_apply, Fintype.sum_prod_type, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
  simp only [kron_apply]
  ring

theorem kron_id (X Y : FMat) : kron (𝟙 X) (𝟙 Y) = 𝟙 (tensorObj X Y) := by
  ext ⟨a, b⟩ ⟨c, d⟩
  simp only [kron_apply, id_apply, Prod.mk.injEq]
  split_ifs <;> simp_all

theorem kron_perm (e : X.ι → Y.ι) (e' : X'.ι → Y'.ι) :
    kron (perm e) (perm e') = perm (Prod.map e e') := by
  ext ⟨a, b⟩ ⟨c, d⟩
  simp only [kron_apply, perm, Prod.map, Prod.mk.injEq]
  split_ifs <;> simp_all

/-- The isomorphism given by a bijection of labels. -/
def permIso (e : X.ι → Y.ι) (e' : Y.ι → X.ι) (h₁ : ∀ x, e' (e x) = x)
    (h₂ : ∀ y, e (e' y) = y) : X ≅ Y where
  hom := perm e
  inv := perm e'
  hom_inv_id := by
    rw [perm_comp, ← perm_id]
    exact congrArg perm (funext h₁)
  inv_hom_id := by
    rw [perm_comp, ← perm_id]
    exact congrArg perm (funext h₂)

/-- The associativity map of labels. -/
abbrev assocFun (X Y Z : FMat) : (X.ι × Y.ι) × Z.ι → X.ι × (Y.ι × Z.ι) :=
  fun p => (p.1.1, (p.1.2, p.2))

/-- Its inverse. -/
abbrev assocInvFun (X Y Z : FMat) : X.ι × (Y.ι × Z.ι) → (X.ι × Y.ι) × Z.ι :=
  fun p => ((p.1, p.2.1), p.2.2)

instance : MonoidalCategoryStruct FMat where
  tensorObj := tensorObj
  whiskerLeft X _ _ g := kron (𝟙 X) g
  whiskerRight f Y := kron f (𝟙 Y)
  tensorHom f g := kron f g
  tensorUnit := unitObj
  associator X Y Z := permIso (assocFun X Y Z) (assocInvFun X Y Z) (fun _ => rfl) (fun _ => rfl)
  leftUnitor _ := permIso (fun p => p.2) (fun a => (PUnit.unit, a)) (fun _ => rfl) (fun _ => rfl)
  rightUnitor _ := permIso (fun p => p.1) (fun a => (a, PUnit.unit)) (fun _ => rfl)
    (fun _ => rfl)

theorem whiskerLeft_def (X : FMat) (g : Y ⟶ Z) : X ◁ g = kron (𝟙 X) g := rfl
theorem whiskerRight_def (f : Y ⟶ Z) (X : FMat) : f ▷ X = kron f (𝟙 X) := rfl
theorem tensorHom_def' (f : X ⟶ Y) (g : X' ⟶ Y') : f ⊗ₘ g = kron f g := rfl
theorem associator_hom (X Y Z : FMat) : (α_ X Y Z).hom = perm (assocFun X Y Z) := rfl
theorem leftUnitor_hom (X : FMat) :
    (λ_ X).hom = perm (fun p : PUnit.{1} × X.ι => p.2) := rfl
theorem rightUnitor_hom (X : FMat) :
    (ρ_ X).hom = perm (fun p : X.ι × PUnit.{1} => p.1) := rfl

instance : MonoidalCategory FMat where
  tensorHom_def f g := by
    rw [tensorHom_def', whiskerRight_def, whiskerLeft_def, kron_comp_kron, Category.comp_id,
      Category.id_comp]
  id_tensorHom_id X Y := kron_id X Y
  tensorHom_comp_tensorHom f₁ f₂ g₁ g₂ := kron_comp_kron f₁ f₂ g₁ g₂
  whiskerLeft_id X Y := kron_id X Y
  id_whiskerRight X Y := kron_id X Y
  associator_naturality {X₁ X₂ X₃ Y₁ Y₂ Y₃} f₁ f₂ f₃ := by
    ext ⟨⟨a, b⟩, c⟩ ⟨x, y, z⟩
    rw [associator_hom, associator_hom, comp_perm_apply _ _ (assocInvFun Y₁ Y₂ Y₃)
      (fun _ => rfl) (fun _ => rfl), perm_comp_apply]
    exact mul_assoc (f₁ a x) (f₂ b y) (f₃ c z)
  leftUnitor_naturality {X Y} f := by
    ext ⟨⟨⟩, a⟩ b
    rw [leftUnitor_hom, leftUnitor_hom, comp_perm_apply _ _ (fun b => (PUnit.unit, b))
      (fun _ => rfl) (fun _ => rfl), perm_comp_apply]
    show (𝟙 (𝟙_ FMat) : _ ⟶ _) PUnit.unit PUnit.unit * f a b = f a b
    simp [id_apply]
  rightUnitor_naturality {X Y} f := by
    ext ⟨a, ⟨⟩⟩ b
    rw [rightUnitor_hom, rightUnitor_hom, comp_perm_apply _ _ (fun b => (b, PUnit.unit))
      (fun _ => rfl) (fun _ => rfl), perm_comp_apply]
    show f a b * (𝟙 (𝟙_ FMat) : _ ⟶ _) PUnit.unit PUnit.unit = f a b
    simp [id_apply]
  pentagon W X Y Z := by
    simp only [whiskerLeft_def, whiskerRight_def, associator_hom, ← perm_id, kron_perm,
      perm_comp]
    rfl
  triangle X Y := by
    simp only [whiskerLeft_def, whiskerRight_def, associator_hom, leftUnitor_hom,
      rightUnitor_hom, ← perm_id, kron_perm, perm_comp]
    rfl

instance : MonoidalPreadditive FMat where
  whiskerLeft_zero := by intros; ext; simp [whiskerLeft_def]
  zero_whiskerRight := by intros; ext; simp [whiskerRight_def]
  whiskerLeft_add := by intros; ext; simp [whiskerLeft_def, mul_add]
  add_whiskerRight := by intros; ext; simp [whiskerRight_def, add_mul]

instance : MonoidalLinear ℂ FMat where
  whiskerLeft_smul := by intros; ext; simp [whiskerLeft_def]; ring
  smul_whiskerRight := by intros; ext; simp [whiskerRight_def]; ring

end FMat

/-- `ℤ/2`-graded finite-dimensional complex vector spaces with a chosen homogeneous orthonormal
basis: a finite label type with a degree in `ℤ/2` for each label. -/
structure GMat where
  /-- The basis labels. -/
  ι : Type
  [fintype : Fintype ι]
  [decEq : DecidableEq ι]
  /-- The degree of each basis vector. -/
  deg : ι → ZMod 2

attribute [instance] GMat.fintype GMat.decEq

namespace GMat

/-- The underlying ungraded space. -/
abbrev toFMat (X : GMat) : FMat := ⟨X.ι⟩

/-- The degree-preserving matrices `X ⟶ Y`. -/
def homSubmodule (X Y : GMat) : Submodule ℂ (Matrix X.ι Y.ι ℂ) where
  carrier := {f | ∀ a b, X.deg a ≠ Y.deg b → f a b = 0}
  add_mem' {f g} hf hg a b h := by
    rw [Matrix.add_apply, hf a b h, hg a b h, add_zero]
  zero_mem' _ _ _ := rfl
  smul_mem' c f hf a b h := by
    rw [Matrix.smul_apply, hf a b h, smul_zero]

theorem mul_mem {X Y Z : GMat} {f : Matrix X.ι Y.ι ℂ} {g : Matrix Y.ι Z.ι ℂ}
    (hf : f ∈ homSubmodule X Y) (hg : g ∈ homSubmodule Y Z) : f * g ∈ homSubmodule X Z :=
  fun a c h => Finset.sum_eq_zero fun b _ => by
    show f a b * g b c = 0
    by_cases hab : X.deg a = Y.deg b
    · rw [hg b c fun e => h (hab.trans e), mul_zero]
    · rw [hf a b hab, zero_mul]

theorem one_mem (X : GMat) : (1 : Matrix X.ι X.ι ℂ) ∈ homSubmodule X X :=
  fun _ _ h => Matrix.one_apply_ne fun e => h (congrArg X.deg e)

instance : Category GMat where
  Hom X Y := homSubmodule X Y
  id X := ⟨1, one_mem X⟩
  comp f g := ⟨f.1 * g.1, mul_mem f.2 g.2⟩
  id_comp f := Subtype.ext (Matrix.one_mul f.1)
  comp_id f := Subtype.ext (Matrix.mul_one f.1)
  assoc f g h := Subtype.ext (Matrix.mul_assoc f.1 g.1 h.1)

@[ext]
theorem hom_ext {X Y : GMat} {f g : X ⟶ Y} (h : ∀ a b, f.1 a b = g.1 a b) : f = g :=
  Subtype.ext (Matrix.ext h)

theorem comp_val {X Y Z : GMat} (f : X ⟶ Y) (g : Y ⟶ Z) : (f ≫ g).1 = f.1 * g.1 := rfl

theorem id_val (X : GMat) : (𝟙 X : X ⟶ X).1 = 1 := rfl

instance (X Y : GMat) : AddCommGroup (X ⟶ Y) :=
  inferInstanceAs (AddCommGroup (homSubmodule X Y))

instance (X Y : GMat) : Module ℂ (X ⟶ Y) :=
  inferInstanceAs (Module ℂ (homSubmodule X Y))

theorem add_val {X Y : GMat} (f g : X ⟶ Y) : (f + g).1 = f.1 + g.1 := rfl
theorem sub_val {X Y : GMat} (f g : X ⟶ Y) : (f - g).1 = f.1 - g.1 := rfl
theorem zero_val {X Y : GMat} : (0 : X ⟶ Y).1 = 0 := rfl
theorem smul_val {X Y : GMat} (c : ℂ) (f : X ⟶ Y) : (c • f).1 = c • f.1 := rfl

instance : Preadditive GMat where
  add_comp _ _ _ f f' g := Subtype.ext (by
    show (f.1 + f'.1) * g.1 = f.1 * g.1 + f'.1 * g.1
    exact Matrix.add_mul f.1 f'.1 g.1)
  comp_add _ _ _ f g g' := Subtype.ext (by
    show f.1 * (g.1 + g'.1) = f.1 * g.1 + f.1 * g'.1
    exact Matrix.mul_add f.1 g.1 g'.1)

instance : Linear ℂ GMat where
  smul_comp _ _ _ c f g := Subtype.ext (by
    show (c • f.1) * g.1 = c • (f.1 * g.1)
    exact Matrix.smul_mul c f.1 g.1)
  comp_smul _ _ _ f c g := Subtype.ext (by
    show f.1 * (c • g.1) = c • (f.1 * g.1)
    exact Matrix.mul_smul f.1 c g.1)

/-- Forgetting the grading: `Vec_{ℤ/2} ⥤ Vec`. -/
def forget : GMat ⥤ FMat where
  obj X := X.toFMat
  map f := f.1
  map_id _ := rfl
  map_comp _ _ := rfl

instance : forget.Faithful where
  map_injective h := Subtype.ext h

/-- The tensor product: labels are pairs, degrees add. -/
abbrev tensorObj (X Y : GMat) : GMat := ⟨X.ι × Y.ι, fun q => X.deg q.1 + Y.deg q.2⟩

/-- The unit: one label, in degree `0`. -/
abbrev unitObj : GMat := ⟨PUnit.{1}, fun _ => 0⟩

variable {X Y Z X' Y' : GMat}

/-- The Kronecker product of degree-preserving matrices. -/
def kron (f : X ⟶ Y) (g : X' ⟶ Y') : tensorObj X X' ⟶ tensorObj Y Y' :=
  ⟨FMat.kron (X := X.toFMat) (Y := Y.toFMat) (X' := X'.toFMat) (Y' := Y'.toFMat) f.1 g.1,
    fun p q h => by
      by_cases h1 : X.deg p.1 = Y.deg q.1
      · have h2 : X'.deg p.2 ≠ Y'.deg q.2 := fun h2 => h (by
          show X.deg p.1 + X'.deg p.2 = Y.deg q.1 + Y'.deg q.2
          rw [h1, h2])
        rw [FMat.kron_apply, g.2 _ _ h2, mul_zero]
      · rw [FMat.kron_apply, f.2 _ _ h1, zero_mul]⟩

theorem kron_val (f : X ⟶ Y) (g : X' ⟶ Y') (p : X.ι × X'.ι) (q : Y.ι × Y'.ι) :
    (kron f g).1 p q = f.1 p.1 q.1 * g.1 p.2 q.2 := rfl

/-- The permutation matrix of a degree-preserving map of labels. -/
def perm (e : X.ι → Y.ι) (he : ∀ a, Y.deg (e a) = X.deg a) : X ⟶ Y :=
  ⟨FMat.perm (X := X.toFMat) (Y := Y.toFMat) e, fun a b h =>
    if_neg fun hb => h (by subst hb; exact (he a).symm)⟩

/-- The isomorphism given by a degree-preserving bijection of labels. -/
def permIso (e : X.ι → Y.ι) (e' : Y.ι → X.ι) (h₁ : ∀ x, e' (e x) = x)
    (h₂ : ∀ y, e (e' y) = y) (he : ∀ a, Y.deg (e a) = X.deg a)
    (he' : ∀ b, X.deg (e' b) = Y.deg b) : X ≅ Y where
  hom := perm e he
  inv := perm e' he'
  hom_inv_id :=
    forget.map_injective (FMat.permIso (X := X.toFMat) (Y := Y.toFMat) e e' h₁ h₂).hom_inv_id
  inv_hom_id :=
    forget.map_injective (FMat.permIso (X := X.toFMat) (Y := Y.toFMat) e e' h₁ h₂).inv_hom_id

instance : MonoidalCategoryStruct GMat where
  tensorObj := tensorObj
  whiskerLeft X _ _ g := kron (𝟙 X) g
  whiskerRight f Y := kron f (𝟙 Y)
  tensorHom f g := kron f g
  tensorUnit := unitObj
  associator X Y Z := permIso (FMat.assocFun X.toFMat Y.toFMat Z.toFMat)
    (FMat.assocInvFun X.toFMat Y.toFMat Z.toFMat) (fun _ => rfl) (fun _ => rfl)
    (fun _ => (add_assoc _ _ _).symm) (fun _ => add_assoc _ _ _)
  leftUnitor _ := permIso (fun p => p.2) (fun a => (PUnit.unit, a)) (fun _ => rfl)
    (fun _ => rfl) (fun _ => (zero_add _).symm) (fun _ => zero_add _)
  rightUnitor _ := permIso (fun p => p.1) (fun a => (a, PUnit.unit)) (fun _ => rfl)
    (fun _ => rfl) (fun _ => (add_zero _).symm) (fun _ => add_zero _)

/-- Each law is the law of `FMat`, read through the faithful forgetful functor. -/
instance : MonoidalCategory GMat where
  tensorHom_def f g := forget.map_injective
    (MonoidalCategory.tensorHom_def (C := FMat) (forget.map f) (forget.map g))
  id_tensorHom_id X Y := forget.map_injective
    (MonoidalCategory.id_tensorHom_id (C := FMat) X.toFMat Y.toFMat)
  tensorHom_comp_tensorHom f₁ f₂ g₁ g₂ := forget.map_injective
    (MonoidalCategory.tensorHom_comp_tensorHom (C := FMat) (forget.map f₁) (forget.map f₂)
      (forget.map g₁) (forget.map g₂))
  whiskerLeft_id X Y := forget.map_injective
    (MonoidalCategory.whiskerLeft_id (C := FMat) X.toFMat Y.toFMat)
  id_whiskerRight X Y := forget.map_injective
    (MonoidalCategory.id_whiskerRight (C := FMat) X.toFMat Y.toFMat)
  associator_naturality f₁ f₂ f₃ := forget.map_injective
    (MonoidalCategory.associator_naturality (C := FMat) (forget.map f₁) (forget.map f₂)
      (forget.map f₃))
  leftUnitor_naturality f := forget.map_injective
    (MonoidalCategory.leftUnitor_naturality (C := FMat) (forget.map f))
  rightUnitor_naturality f := forget.map_injective
    (MonoidalCategory.rightUnitor_naturality (C := FMat) (forget.map f))
  pentagon W X Y Z := forget.map_injective
    (MonoidalCategory.pentagon (C := FMat) W.toFMat X.toFMat Y.toFMat Z.toFMat)
  triangle X Y := forget.map_injective
    (MonoidalCategory.triangle (C := FMat) X.toFMat Y.toFMat)

theorem whiskerLeft_val (X : GMat) (g : Y ⟶ Z) (p q) :
    (X ◁ g).1 p q = (if p.1 = q.1 then 1 else 0) * g.1 p.2 q.2 := rfl

theorem whiskerRight_val (f : Y ⟶ Z) (X : GMat) (p q) :
    (f ▷ X).1 p q = f.1 p.1 q.1 * (if p.2 = q.2 then 1 else 0) := rfl

instance : MonoidalPreadditive GMat where
  whiskerLeft_zero := by
    intros; ext; simp only [whiskerLeft_val, zero_val, Matrix.zero_apply, mul_zero]
  zero_whiskerRight := by
    intros; ext; simp only [whiskerRight_val, zero_val, Matrix.zero_apply, zero_mul]
  whiskerLeft_add := by
    intros; ext; simp only [whiskerLeft_val, add_val, Matrix.add_apply, mul_add]
  add_whiskerRight := by
    intros; ext; simp only [whiskerRight_val, add_val, Matrix.add_apply, add_mul]

/-- The dagger of `Hilb` in a homogeneous orthonormal basis: the conjugate transpose. -/
instance : DaggerCategory GMat where
  dagger {X Y} f := ⟨f.1.conjTranspose, fun b a h => by
    rw [Matrix.conjTranspose_apply, f.2 a b (Ne.symm h), star_zero]⟩
  dagger_id _ := Subtype.ext Matrix.conjTranspose_one
  dagger_comp f g := Subtype.ext (Matrix.conjTranspose_mul f.1 g.1)
  dagger_dagger f := Subtype.ext (Matrix.conjTranspose_conjTranspose f.1)

theorem dagger_val {X Y : GMat} (f : X ⟶ Y) : (f†).1 = f.1.conjTranspose := rfl

/-- The simple object of degree `g`: one basis vector in degree `g`. -/
abbrev simple (g : ZMod 2) : GMat := ⟨PUnit.{1}, fun _ => g⟩

end GMat

open GMat

/-- The grading projection `h_X` of `Vec_{ℤ/2}`: the diagonal matrix with entry `1` on basis
vectors of degree `1` and `0` on those of degree `0`, a natural endomorphism of `𝟭`. -/
def gradingEnd : 𝟭 GMat ⟶ 𝟭 GMat where
  app X := ⟨Matrix.diagonal fun i => if X.deg i = 1 then 1 else 0, fun a b h => by
    rw [Matrix.diagonal_apply_ne]
    rintro rfl
    exact h rfl⟩
  naturality X Y f := by
    ext a b
    show (f.1 * Matrix.diagonal (fun i => if Y.deg i = 1 then (1 : ℂ) else 0)) a b =
      (Matrix.diagonal (fun i => if X.deg i = 1 then (1 : ℂ) else 0) * f.1) a b
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
    by_cases hab : X.deg a = Y.deg b
    · rw [hab, mul_comm]
    · rw [f.2 a b hab, zero_mul, mul_zero]

/-- Kitaev's example 2 (p. 72) for `M = ℤ/2`, linearised: the first-order basis change
`ψ_{xy} ↦ (1 + t u(x, y)) ψ_{xy}` with `u(x, y) = [x + y = 1]` of the standard theory of
`Vec_{ℤ/2}` (`F = α`, `α = ρ⁻¹`, `β = λ⁻¹`); its `F`-direction is the coboundary of `u`,
`f(x, y, z) = u(y, z) - u(x, y)` on homogeneous vectors, nonzero on `(1, 0, 0)`. -/
def gradingDeformation : MonoidalCategory.InfinitesimalDeformation (C := GMat) :=
  MonoidalCategory.DavydovYetterSanity.endDeformation gradingEnd

/-- The grading deformation of `Vec_{ℤ/2}` is permissible for the standard moves
`F = α`, `α = ρ⁻¹`, `β = λ⁻¹`. -/
theorem gradingDeformation_isPermissible :
    gradingDeformation.IsPermissible (fun x y z => α_ x y z) (fun x => (ρ_ x).inv)
      (fun x => (λ_ x).inv) :=
  MonoidalCategory.DavydovYetterSanity.endDeformation_isPermissible gradingEnd

/-- Non-degeneracy: the `F`-direction of the grading deformation is nonzero on the simples
`(1, 0, 0)`, where it is `-α`. -/
theorem gradingDeformation_f_ne_zero :
    gradingDeformation.f (simple 1) (simple 0) (simple 0) ≠ 0 := by
  intro h
  have := congrArg (fun f => f.1 ((PUnit.unit, PUnit.unit), PUnit.unit)
    (PUnit.unit, (PUnit.unit, PUnit.unit))) h
  simp only [gradingDeformation, MonoidalCategory.DavydovYetterSanity.endDeformation_f,
    sub_val, zero_val, comp_val, Matrix.sub_apply, Matrix.zero_apply] at this
  simp only [Matrix.mul_apply, whiskerLeft_val, whiskerRight_val] at this
  simp [gradingEnd, MonoidalCategory.DavydovYetterSanity.hc, Matrix.diagonal, FMat.perm,
    MonoidalCategoryStruct.associator, GMat.permIso, GMat.perm,
    MonoidalCategoryStruct.tensorObj] at this

/-- The grading involution `s_X = (-1)^deg`, diagonal. -/
def signMat (X : GMat) : X ⟶ X :=
  ⟨Matrix.diagonal fun i => if X.deg i = 1 then -1 else 1, fun a b h => by
    rw [Matrix.diagonal_apply_ne]
    rintro rfl
    exact h rfl⟩

theorem signMat_nat {X Y : GMat} (f : X ⟶ Y) : f ≫ signMat Y = signMat X ≫ f := by
  ext a b
  show (f.1 * Matrix.diagonal (fun i => if Y.deg i = 1 then (-1 : ℂ) else 1)) a b =
    (Matrix.diagonal (fun i => if X.deg i = 1 then (-1 : ℂ) else 1) * f.1) a b
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
  by_cases hab : X.deg a = Y.deg b
  · rw [hab, mul_comm]
  · rw [f.2 a b hab, zero_mul, mul_zero]

theorem signMat_mul_self (X : GMat) : signMat X ≫ signMat X = 𝟙 X := by
  ext a b
  show (Matrix.diagonal (fun i => if X.deg i = 1 then (-1 : ℂ) else 1) *
    Matrix.diagonal (fun i => if X.deg i = 1 then (-1 : ℂ) else 1)) a b = (1 : Matrix _ _ ℂ) a b
  rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 2
  ext i
  split_ifs <;> norm_num

theorem signMat_dagger (X : GMat) : (signMat X)† = signMat X := by
  ext a b
  show (Matrix.diagonal (fun i => if X.deg i = 1 then (-1 : ℂ) else 1)).conjTranspose a b = _
  rw [Matrix.diagonal_conjTranspose]
  congr 2
  ext i
  split_ifs with h <;> simp [h]

theorem whiskerRight_dagger {X Y : GMat} (f : X ⟶ Y) (Z : GMat) : (f ▷ Z)† = f† ▷ Z := by
  ext p q
  simp only [dagger_val, Matrix.conjTranspose_apply, whiskerRight_val, star_mul']
  rcases eq_or_ne p.2 q.2 with h | h
  · rw [if_pos h.symm, if_pos h, star_one]
  · rw [if_neg (Ne.symm h), if_neg h, star_zero]

/-- Kitaev's basis change `Γ_{ab} = u(a, b) = (-1)^a` (Eq. (185) with `u(a, b) = (-1)^a`),
`Γ_{xy} = s_x ▷ y`: a unitary natural automorphism of `⊗` that is not a scalar. -/
def signGauge : tensor GMat ≅ tensor GMat :=
  NatIso.ofComponents
    (fun p => { hom := signMat p.1 ▷ p.2, inv := signMat p.1 ▷ p.2
                hom_inv_id := by
                  rw [← comp_whiskerRight, signMat_mul_self, id_whiskerRight]; rfl
                inv_hom_id := by
                  rw [← comp_whiskerRight, signMat_mul_self, id_whiskerRight]; rfl })
    (fun {p q} f => by
      dsimp
      rw [MonoidalCategory.tensorHom_def, Category.assoc, whisker_exchange,
        ← comp_whiskerRight_assoc, signMat_nat, comp_whiskerRight_assoc,
        ← MonoidalCategory.tensorHom_def])

theorem signGauge_hom_app (x y : GMat) : signGauge.hom.app (x, y) = signMat x ▷ y := rfl

theorem signGauge_unitary (x y : GMat) : IsUnitary (signGauge.hom.app (x, y)) := by
  rw [signGauge_hom_app]
  constructor <;>
  · rw [whiskerRight_dagger, signMat_dagger, ← comp_whiskerRight, signMat_mul_self,
      id_whiskerRight]; rfl

/-- The `Γ`-transformed moves `F' = (-1)^x F` of the standard theory of `Vec_{ℤ/2}`. -/
abbrev signF : ∀ x y z : GMat, (x ⊗ y) ⊗ z ≅ x ⊗ (y ⊗ z) :=
  MonoidalCategory.DavydovYetterSanity.gaugeTransformF (fun x y z => α_ x y z) signGauge

/-- Kitaev's gauge transformation (§E.6.1, Eqs. (239)-(240); example 2 on p. 72, Eq. (185)) on
`Vec_{ℤ/2}` with the non-scalar unitary basis change `Γ_{ab} = (-1)^a` and `γ = 1`: a gauge
equivalence from the transformed theory `(F', α', β') = ((-1)^x F, α Γ⁻¹, β Γ⁻¹)` to the standard
group-like theory `(α, ρ⁻¹, λ⁻¹)`; `F' ≠ F` (`signF_ne`). -/
theorem signGaugeEquivalence :
    Nonempty (MonoidalCategory.FusionGaugeEquivalence (fun x y z => α_ x y z)
      (fun x => (ρ_ x).inv) (fun x => (λ_ x).inv) signF
      (fun x => (ρ_ x).inv ≫ signGauge.inv.app (x, 𝟙_ GMat))
      (fun x => (λ_ x).inv ≫ signGauge.inv.app (𝟙_ GMat, x))) :=
  MonoidalCategory.DavydovYetterSanity.fusionGaugeEquivalence_gaugeTransform _ _ _ signGauge
    signGauge_unitary

/-- Kitaev's group-like fusion theory on `M = ℤ/2` (example 2, §E.1.3, p. 72) realised on
`Vec_{ℤ/2}`, with the gauge equivalence of §E.6.1, Eqs. (239)-(240), given by the non-scalar
unitary basis change `Γ_{ab} = (-1)^a` (Eq. (185)) and `γ = 1`: from the transformed theory
`(F', α', β') = ((-1)^x F, α Γ⁻¹, β Γ⁻¹)` to the standard theory `(α, ρ⁻¹, λ⁻¹)`; `F' ≠ F`
(`signF_ne`), so `Γ` is not the identity. -/
def signGaugeFusionEquivalence :
    MonoidalCategory.FusionGaugeEquivalence (fun x y z => α_ x y z)
      (fun x => (ρ_ x).inv) (fun x => (λ_ x).inv) signF
      (fun x => (ρ_ x).inv ≫ signGauge.inv.app (x, 𝟙_ GMat))
      (fun x => (λ_ x).inv ≫ signGauge.inv.app (𝟙_ GMat, x)) where
  Γ := signGauge
  γ := 1
  unitary := signGauge_unitary
  norm_γ := by simp
  assoc x y z _ ψ := by
    simp only [signF, MonoidalCategory.DavydovYetterSanity.gaugeTransformF, Iso.trans_hom,
      Iso.symm_hom, Iso.app_hom, Iso.app_inv, whiskerRightIso_hom, whiskerLeftIso_inv,
      Category.assoc]
    rw [Iso.inv_hom_id_app_assoc]
    simp only [← MonoidalCategory.whiskerLeft_comp]
    rw [show signGauge.inv.app (y, z) ≫ signGauge.hom.app (y, z) = 𝟙 _ from
      Iso.inv_hom_id_app signGauge (y, z)]
    simp
  rightUnit x := by simp
  leftUnit x := by simp

/-- Non-degeneracy: the transformed theory differs from the standard one on the simples
`(1, 0, 0)`, where `F' = -F`. -/
theorem signF_ne : (signF (simple 1) (simple 0) (simple 0)).hom ≠ (α_ _ _ _).hom := by
  intro h
  have := congrArg (fun f => f.1 ((PUnit.unit, PUnit.unit), PUnit.unit)
    (PUnit.unit, (PUnit.unit, PUnit.unit))) h
  simp only [MonoidalCategory.DavydovYetterSanity.gaugeTransformF, Iso.trans_hom, Iso.symm_hom,
    Iso.app_hom, Iso.app_inv, whiskerRightIso_hom, whiskerLeftIso_inv, comp_val] at this
  simp only [Matrix.mul_apply, whiskerLeft_val, whiskerRight_val] at this
  simp [signGauge, signMat, Matrix.diagonal, FMat.perm, whiskerRight_val,
    MonoidalCategoryStruct.associator, GMat.permIso, GMat.perm,
    MonoidalCategoryStruct.tensorObj] at this
  norm_num at this

/-- The sign bicharacter `(a, b) ↦ (-1)^{a b}` of `ℤ/2`. -/
def signBichar (a b : ZMod 2) : ℂ := if a = 1 ∧ b = 1 then -1 else 1

/-- Every element of `ℤ/2` is `0` or `1`. -/
theorem zmod_two_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by revert a; decide

/-- `(-1)^{ab}` is additive in its first argument. -/
theorem signBichar_add_left (a b c : ZMod 2) :
    signBichar (a + b) c = signBichar a c * signBichar b c := by
  have h : (0 : ZMod 2) ≠ 1 := by decide
  have h' : (1 : ZMod 2) + 1 = 0 := by decide
  rcases zmod_two_cases a with rfl | rfl <;> rcases zmod_two_cases b with rfl | rfl <;>
    rcases zmod_two_cases c with rfl | rfl <;> simp [signBichar, h, h']

/-- `(-1)^{ab}` is additive in its second argument. -/
theorem signBichar_add_right (a b c : ZMod 2) :
    signBichar a (b + c) = signBichar a b * signBichar a c := by
  have h : (0 : ZMod 2) ≠ 1 := by decide
  have h' : (1 : ZMod 2) + 1 = 0 := by decide
  rcases zmod_two_cases a with rfl | rfl <;> rcases zmod_two_cases b with rfl | rfl <;>
    rcases zmod_two_cases c with rfl | rfl <;> simp [signBichar, h, h']

theorem signBichar_zero_left (a : ZMod 2) : signBichar 0 a = 1 := by simp [signBichar]

theorem signBichar_zero_right (a : ZMod 2) : signBichar a 0 = 1 := by simp [signBichar]

theorem signBichar_mul_self (a b : ZMod 2) : signBichar a b * signBichar a b = 1 := by
  unfold signBichar; split_ifs <;> norm_num

/-- The diagonal endomorphism of a graded space with entries `d`. -/
def diagHom (X : GMat) (d : X.ι → ℂ) : X ⟶ X :=
  ⟨Matrix.diagonal d, fun a b h => by
    rw [Matrix.diagonal_apply_ne]
    rintro rfl
    exact h rfl⟩

theorem diagHom_comp_diagHom (X : GMat) (d e : X.ι → ℂ) :
    diagHom X d ≫ diagHom X e = diagHom X (d * e) :=
  Subtype.ext (Matrix.diagonal_mul_diagonal d e)

theorem diagHom_one (X : GMat) : diagHom X 1 = 𝟙 X :=
  Subtype.ext Matrix.diagonal_one

/-- A diagonal matrix commutes past `f` when its entries agree along the support of `f`. -/
theorem diagHom_comp_eq {X Y : GMat} (d : X.ι → ℂ) (e : Y.ι → ℂ) (f : X ⟶ Y)
    (h : ∀ a b, f.1 a b ≠ 0 → d a = e b) : diagHom X d ≫ f = f ≫ diagHom Y e := by
  ext a b
  show (Matrix.diagonal d * f.1) a b = (f.1 * Matrix.diagonal e) a b
  rw [Matrix.diagonal_mul, Matrix.mul_diagonal]
  by_cases hf : f.1 a b = 0
  · rw [hf, mul_zero, zero_mul]
  · rw [h a b hf, mul_comm]

theorem deg_eq_of_ne_zero {X Y : GMat} (f : X ⟶ Y) {a b} (h : f.1 a b ≠ 0) :
    X.deg a = Y.deg b := by
  by_contra h'
  exact h (f.2 a b h')

theorem diagHom_whiskerRight (X Z : GMat) (d : X.ι → ℂ) :
    diagHom X d ▷ Z = diagHom (X ⊗ Z) fun p => d p.1 := by
  ext p q
  rw [whiskerRight_val]
  show Matrix.diagonal d p.1 q.1 * _ = Matrix.diagonal (fun p : X.ι × Z.ι => d p.1) p q
  obtain ⟨a, c⟩ := p
  obtain ⟨a', c'⟩ := q
  simp only [Matrix.diagonal_apply, Prod.mk.injEq]
  split_ifs <;> simp_all

theorem whiskerLeft_diagHom (X Y : GMat) (d : Y.ι → ℂ) :
    X ◁ diagHom Y d = diagHom (X ⊗ Y) fun p => d p.2 := by
  ext p q
  rw [whiskerLeft_val]
  show _ * Matrix.diagonal d p.2 q.2 = Matrix.diagonal (fun p : X.ι × Y.ι => d p.2) p q
  obtain ⟨a, c⟩ := p
  obtain ⟨a', c'⟩ := q
  simp only [Matrix.diagonal_apply, Prod.mk.injEq]
  split_ifs <;> simp_all

/-- The tensorator `μ_{X,Y} = diag((-1)^{deg x · deg y})` on `X ⊗ Y`. -/
def signTwistμ (X Y : GMat) : X ⊗ Y ⟶ X ⊗ Y :=
  diagHom (X ⊗ Y) fun p => signBichar (X.deg p.1) (Y.deg p.2)

/-- The tensorator is an involution. -/
theorem signTwistμ_comp_self (X Y : GMat) : signTwistμ X Y ≫ signTwistμ X Y = 𝟙 _ := by
  rw [signTwistμ, diagHom_comp_diagHom, ← diagHom_one]
  exact congrArg _ (funext fun _ => signBichar_mul_self _ _)

theorem signTwistμ_unit_left (X : GMat) : signTwistμ (𝟙_ GMat) X = 𝟙 _ := by
  rw [signTwistμ, ← diagHom_one]
  exact congrArg _ (funext fun _ => signBichar_zero_left _)

theorem signTwistμ_unit_right (X : GMat) : signTwistμ X (𝟙_ GMat) = 𝟙 _ := by
  rw [signTwistμ, ← diagHom_one]
  exact congrArg _ (funext fun _ => signBichar_zero_right _)

/-- The tensorator as an isomorphism (an involution). -/
def signTwistμIso (X Y : GMat) : X ⊗ Y ≅ X ⊗ Y where
  hom := signTwistμ X Y
  inv := signTwistμ X Y
  hom_inv_id := signTwistμ_comp_self X Y
  inv_hom_id := signTwistμ_comp_self X Y

/-- The identity functor of `GMat` with tensorator `diag((-1)^{deg x · deg y})`. -/
def signTwistCoreMonoidal : (𝟭 GMat).CoreMonoidal where
  εIso := Iso.refl _
  μIso := signTwistμIso
  μIso_hom_natural_left {X Y} f X' := by
    refine (diagHom_comp_eq _ _ _ fun p q h => ?_).symm
    rw [whiskerRight_val] at h
    have h1 : f.1 p.1 q.1 ≠ 0 := left_ne_zero_of_mul h
    have h2 : p.2 = q.2 := by by_contra h2; exact h (by rw [if_neg h2, mul_zero])
    show signBichar _ _ = signBichar _ _
    rw [deg_eq_of_ne_zero f h1, h2]
  μIso_hom_natural_right {X Y} X' f := by
    refine (diagHom_comp_eq _ _ _ fun p q h => ?_).symm
    rw [whiskerLeft_val] at h
    have h1 : f.1 p.2 q.2 ≠ 0 := right_ne_zero_of_mul h
    have h2 : p.1 = q.1 := by by_contra h2; exact h (by rw [if_neg h2, zero_mul])
    show signBichar _ _ = signBichar _ _
    rw [deg_eq_of_ne_zero f h1, h2]
  associativity X Y Z := by
    show signTwistμ X Y ▷ Z ≫ signTwistμ (X ⊗ Y) Z ≫ (α_ X Y Z).hom =
      (α_ X Y Z).hom ≫ X ◁ signTwistμ Y Z ≫ signTwistμ X (Y ⊗ Z)
    rw [signTwistμ, signTwistμ, signTwistμ, signTwistμ, diagHom_whiskerRight, whiskerLeft_diagHom,
      ← Category.assoc, diagHom_comp_diagHom, diagHom_comp_diagHom]
    refine diagHom_comp_eq _ _ _ fun p q h => ?_
    have hq : FMat.assocFun X.toFMat Y.toFMat Z.toFMat p = q := by
      by_contra hq
      exact h (if_neg hq)
    subst hq
    show signBichar _ _ * signBichar (X.deg _ + Y.deg _) _ =
      signBichar _ _ * signBichar _ (Y.deg _ + Z.deg _)
    rw [signBichar_add_left, signBichar_add_right]
    ring
  left_unitality X := by
    show (λ_ X).hom = 𝟙 _ ▷ X ≫ signTwistμ (𝟙_ GMat) X ≫ (λ_ X).hom
    rw [signTwistμ_unit_left]
    simp
  right_unitality X := by
    show (ρ_ X).hom = X ◁ 𝟙 _ ≫ signTwistμ X (𝟙_ GMat) ≫ (ρ_ X).hom
    rw [signTwistμ_unit_right]
    simp

/-- The identity functor `𝟭 GMat` with the sign-twisted tensorator. -/
@[instance_reducible]
def signTwistMonoidal : (𝟭 GMat).Monoidal := signTwistCoreMonoidal.toMonoidal

/-- The monoidal isomorphism `𝟭 GMat` of `Vec_{ℤ/2}` with the non-identity tensorator
`μ_{X,Y} = diag((-1)^{deg x · deg y})` (a bicharacter of `ℤ/2`, so associative and unital) and
`ε = 𝟙`; the inverse is the same twisted functor, since `μ ≫ μ = 𝟙`, with identity unit and
counit. `GMat` is not thin, and `μ ≠ 𝟙` on `(simple 1, simple 1)`
(`signTwistMonoidalIsomorphism_μ_ne`). -/
def signTwistMonoidalIsomorphism : MonoidalIsomorphism GMat GMat where
  toEquivalence := CategoryTheory.Equivalence.refl
  functorMonoidal := signTwistMonoidal
  inverseMonoidal := signTwistMonoidal
  isMonoidal :=
    letI : (CategoryTheory.Equivalence.refl (C := GMat)).functor.Monoidal := signTwistMonoidal
    letI : (CategoryTheory.Equivalence.refl (C := GMat)).inverse.Monoidal := signTwistMonoidal
    { leftAdjoint_ε := by
        show 𝟙 (𝟙_ GMat) = 𝟙 _ ≫ 𝟙 _
        simp
      leftAdjoint_μ := fun X Y => by
        show signTwistμ X Y = 𝟙 _ ≫ (𝟭 GMat).map (signTwistμ X Y ≫ (𝟙 X ⊗ₘ 𝟙 Y))
        simp }
  isIso := inferInstanceAs (𝟭 GMat).IsIso

/-- The functor of the isomorphism is `𝟭 GMat`. -/
theorem signTwistMonoidalIsomorphism_functor :
    signTwistMonoidalIsomorphism.toEquivalence.functor = 𝟭 GMat := rfl

/-- The sign twist is `-1` on `simple 1 ⊗ simple 1`, so it is not the identity. -/
theorem signTwistμ_ne : signTwistμ (simple 1) (simple 1) ≠ 𝟙 _ := by
  intro h
  have := congrArg (fun f => f.1 (PUnit.unit, PUnit.unit) (PUnit.unit, PUnit.unit)) h
  simp [signTwistμ, diagHom, signBichar, id_val] at this
  norm_num at this

/-- Non-degeneracy: the tensorator of the isomorphism is not the identity on
`(simple 1, simple 1)`, where it is `-1`. -/
theorem signTwistMonoidalIsomorphism_μ_ne :
    Functor.LaxMonoidal.μ signTwistMonoidalIsomorphism.toEquivalence.functor (simple 1)
      (simple 1) ≠ 𝟙 _ :=
  signTwistμ_ne

end QT.Witnesses.CategoryTheory.Monoidal.DavydovYetter
