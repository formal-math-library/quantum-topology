import Canon.CategoryTheory.Monoidal.CategoricalGroup.Basic
import Canon.CategoryTheory.Monoidal.Center.Modularization
import Canon.CategoryTheory.Monoidal.Fusion.Distinguished
import Canon.CategoryTheory.Monoidal.Fusion.ModularData.Abstract
import Mathlib.Algebra.Category.FGModuleCat.Abelian
import Mathlib.CategoryTheory.Abelian.Transfer
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.LinearAlgebra.Matrix.ToLin

noncomputable section

namespace QT.Witnesses.CategoryTheory.Monoidal.Fusion.ModularCategory

open _root_.CategoryTheory MonoidalCategory Limits

/-- Finite-dimensional complex vector spaces with a chosen orthonormal basis, labelled by `ι`. -/
structure HMat where
  /-- The basis labels. -/
  ι : Type
  [fintype : Fintype ι]
  [decEq : DecidableEq ι]

attribute [instance] HMat.fintype HMat.decEq

namespace HMat

instance : Category HMat where
  Hom X Y := Matrix X.ι Y.ι ℂ
  id X := (1 : Matrix X.ι X.ι ℂ)
  comp {X Y Z} f g := (show Matrix X.ι Y.ι ℂ from f) * (show Matrix Y.ι Z.ι ℂ from g)
  id_comp := Matrix.one_mul
  comp_id := Matrix.mul_one
  assoc := Matrix.mul_assoc

@[ext]
theorem hom_ext {X Y : HMat} {f g : X ⟶ Y} (h : ∀ i j, f i j = g i j) : f = g :=
  Matrix.ext h

theorem comp_apply {X Y Z : HMat} (f : X ⟶ Y) (g : Y ⟶ Z) (i : X.ι) (k : Z.ι) :
    (f ≫ g) i k = ∑ j, f i j * g j k :=
  Matrix.mul_apply

theorem id_apply (X : HMat) (i j : X.ι) : (𝟙 X : X ⟶ X) i j = if i = j then 1 else 0 :=
  Matrix.one_apply

instance (X Y : HMat) : AddCommGroup (X ⟶ Y) :=
  inferInstanceAs (AddCommGroup (Matrix X.ι Y.ι ℂ))

instance (X Y : HMat) : Module ℂ (X ⟶ Y) :=
  inferInstanceAs (Module ℂ (Matrix X.ι Y.ι ℂ))

@[simp] theorem add_apply {X Y : HMat} (f g : X ⟶ Y) (i j) : (f + g) i j = f i j + g i j := rfl
@[simp] theorem zero_apply {X Y : HMat} (i j) : (0 : X ⟶ Y) i j = 0 := rfl
@[simp] theorem smul_apply {X Y : HMat} (c : ℂ) (f : X ⟶ Y) (i j) : (c • f) i j = c * f i j :=
  rfl

instance : Preadditive HMat where
  add_comp _ _ _ f f' g := by
    ext i k; simp only [comp_apply, add_apply, add_mul, Finset.sum_add_distrib]
  comp_add _ _ _ f g g' := by
    ext i k; simp only [comp_apply, add_apply, mul_add, Finset.sum_add_distrib]

instance : Linear ℂ HMat where
  smul_comp _ _ _ c f g := by
    ext i k; simp only [comp_apply, smul_apply, mul_assoc, Finset.mul_sum]
  comp_smul _ _ _ f c g := by
    ext i k; simp only [comp_apply, smul_apply, mul_left_comm, Finset.mul_sum]

/-- The tensor product: labels are pairs. -/
abbrev tensorObj (X Y : HMat) : HMat := ⟨X.ι × Y.ι⟩

/-- The unit: one label. -/
abbrev unitObj : HMat := ⟨PUnit.{1}⟩

variable {X Y Z X' Y' Z' : HMat}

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

theorem perm_id (X : HMat) : perm (id : X.ι → X.ι) = 𝟙 X := by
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

theorem kron_id (X Y : HMat) : kron (𝟙 X) (𝟙 Y) = 𝟙 (tensorObj X Y) := by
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
abbrev assocFun (X Y Z : HMat) : (X.ι × Y.ι) × Z.ι → X.ι × (Y.ι × Z.ι) :=
  fun p => (p.1.1, (p.1.2, p.2))

/-- Its inverse. -/
abbrev assocInvFun (X Y Z : HMat) : X.ι × (Y.ι × Z.ι) → (X.ι × Y.ι) × Z.ι :=
  fun p => ((p.1, p.2.1), p.2.2)

instance : MonoidalCategoryStruct HMat where
  tensorObj := tensorObj
  whiskerLeft X _ _ g := kron (𝟙 X) g
  whiskerRight f Y := kron f (𝟙 Y)
  tensorHom f g := kron f g
  tensorUnit := unitObj
  associator X Y Z := permIso (assocFun X Y Z) (assocInvFun X Y Z) (fun _ => rfl) (fun _ => rfl)
  leftUnitor _ := permIso (fun p => p.2) (fun a => (PUnit.unit, a)) (fun _ => rfl) (fun _ => rfl)
  rightUnitor _ := permIso (fun p => p.1) (fun a => (a, PUnit.unit)) (fun _ => rfl)
    (fun _ => rfl)

theorem whiskerLeft_def (X : HMat) (g : Y ⟶ Z) : X ◁ g = kron (𝟙 X) g := rfl
theorem whiskerRight_def (f : Y ⟶ Z) (X : HMat) : f ▷ X = kron f (𝟙 X) := rfl
theorem tensorHom_def' (f : X ⟶ Y) (g : X' ⟶ Y') : f ⊗ₘ g = kron f g := rfl
theorem associator_hom (X Y Z : HMat) : (α_ X Y Z).hom = perm (assocFun X Y Z) := rfl
theorem leftUnitor_hom (X : HMat) :
    (λ_ X).hom = perm (fun p : PUnit.{1} × X.ι => p.2) := rfl
theorem rightUnitor_hom (X : HMat) :
    (ρ_ X).hom = perm (fun p : X.ι × PUnit.{1} => p.1) := rfl

instance : MonoidalCategory HMat where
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
    show (𝟙 (𝟙_ HMat) : _ ⟶ _) PUnit.unit PUnit.unit * f a b = f a b
    simp [id_apply]
  rightUnitor_naturality {X Y} f := by
    ext ⟨a, ⟨⟩⟩ b
    rw [rightUnitor_hom, rightUnitor_hom, comp_perm_apply _ _ (fun b => (b, PUnit.unit))
      (fun _ => rfl) (fun _ => rfl), perm_comp_apply]
    show f a b * (𝟙 (𝟙_ HMat) : _ ⟶ _) PUnit.unit PUnit.unit = f a b
    simp [id_apply]
  pentagon W X Y Z := by
    simp only [whiskerLeft_def, whiskerRight_def, associator_hom, ← perm_id, kron_perm,
      perm_comp]
    rfl
  triangle X Y := by
    simp only [whiskerLeft_def, whiskerRight_def, associator_hom, leftUnitor_hom,
      rightUnitor_hom, ← perm_id, kron_perm, perm_comp]
    rfl

instance : MonoidalPreadditive HMat where
  whiskerLeft_zero := by intros; ext; simp [whiskerLeft_def]
  zero_whiskerRight := by intros; ext; simp [whiskerRight_def]
  whiskerLeft_add := by intros; ext; simp [whiskerLeft_def, mul_add]
  add_whiskerRight := by intros; ext; simp [whiskerRight_def, add_mul]

instance : MonoidalLinear ℂ HMat where
  whiskerLeft_smul := by intros; ext; simp [whiskerLeft_def]; ring
  smul_whiskerRight := by intros; ext; simp [whiskerRight_def]; ring

end HMat

namespace HMat

instance : DaggerCategory HMat where
  dagger {X Y} f := Matrix.conjTranspose (show Matrix X.ι Y.ι ℂ from f)
  dagger_id _ := Matrix.conjTranspose_one
  dagger_comp _ _ := Matrix.conjTranspose_mul _ _
  dagger_dagger _ := Matrix.conjTranspose_conjTranspose _

theorem dagger_apply {X Y : HMat} (f : X ⟶ Y) (b : Y.ι) (a : X.ι) : f† b a = star (f a b) := rfl

/-- The linear map `v ↦ v ᵥ* f` of a matrix. -/
def lin {X Y : HMat} (f : X ⟶ Y) : (X.ι → ℂ) →ₗ[ℂ] (Y.ι → ℂ) :=
  Matrix.toLin' (Matrix.transpose (show Matrix X.ι Y.ι ℂ from f))

/-- `HMat ⥤ FGModuleCat ℂ`, `X ↦ ℂ^X.ι`. -/
def toFG : HMat ⥤ FGModuleCat.{0} ℂ where
  obj X := FGModuleCat.of ℂ (X.ι → ℂ)
  map f := FGModuleCat.ofHom (lin f)
  map_id X := by
    ext1
    change lin (1 : Matrix X.ι X.ι ℂ) = LinearMap.id
    rw [lin, Matrix.transpose_one, Matrix.toLin'_one]
  map_comp {X Y Z} f g := by
    ext1
    change Matrix.toLin' (Matrix.transpose
      ((show Matrix X.ι Y.ι ℂ from f) * (show Matrix Y.ι Z.ι ℂ from g))) = lin g ∘ₗ lin f
    rw [lin, lin, Matrix.transpose_mul, Matrix.toLin'_mul]

/-- `toFG` is fully faithful. -/
def toFGFullyFaithful : toFG.FullyFaithful where
  preimage {X Y} φ := show Matrix X.ι Y.ι ℂ from
    Matrix.transpose (LinearMap.toMatrix' (φ.hom.hom : (X.ι → ℂ) →ₗ[ℂ] (Y.ι → ℂ)))
  map_preimage {X Y} φ := by
    ext1
    exact (congrArg Matrix.toLin' (Matrix.transpose_transpose _)).trans
      (Matrix.toLin'_toMatrix' _)
  preimage_map {X Y} f := by
    change Matrix.transpose (LinearMap.toMatrix' (lin f)) = f
    rw [lin, LinearMap.toMatrix'_toLin', Matrix.transpose_transpose]

instance : toFG.Full := toFGFullyFaithful.full

instance : toFG.Faithful := toFGFullyFaithful.faithful

instance : toFG.EssSurj where
  mem_essImage V := ⟨⟨Fin (Module.finrank ℂ V)⟩,
    ⟨((Module.finBasis ℂ V).equivFun.toFGModuleCatIso).symm⟩⟩

instance : toFG.IsEquivalence where

instance : HasFiniteProducts HMat :=
  ⟨fun _ => Adjunction.hasLimitsOfShape_of_equivalence toFG⟩

instance : Abelian HMat := abelianOfEquivalence toFG

/-- The coevaluation `1 ↦ Σ_a e_a ⊗ e_a`. -/
def cup (X : HMat) : 𝟙_ HMat ⟶ X ⊗ X := fun _ p => if p.1 = p.2 then 1 else 0

/-- The evaluation `e_a ⊗ e_b ↦ δ_ab`. -/
def cap (X : HMat) : X ⊗ X ⟶ 𝟙_ HMat := fun p _ => if p.1 = p.2 then 1 else 0

theorem associator_inv (X Y Z : HMat) : (α_ X Y Z).inv = perm (assocInvFun X Y Z) := rfl
theorem leftUnitor_inv (X : HMat) :
    (λ_ X).inv = perm (fun a : X.ι => (PUnit.unit, a)) := rfl
theorem rightUnitor_inv (X : HMat) :
    (ρ_ X).inv = perm (fun a : X.ι => (a, PUnit.unit)) := rfl

theorem sum_tensor {X Y : HMat} (f : (X ⊗ Y).ι → ℂ) : ∑ p, f p = ∑ a, ∑ b, f (a, b) :=
  Fintype.sum_prod_type f

theorem sum_tensorObj {X Y : HMat} (f : (tensorObj X Y).ι → ℂ) :
    ∑ p, f p = ∑ a, ∑ b, f (a, b) :=
  Fintype.sum_prod_type f

instance exactPairing (X : HMat) : ExactPairing X X where
  coevaluation' := cup X
  evaluation' := cap X
  coevaluation_evaluation' := by
    ext ⟨a, ⟨⟩⟩ ⟨⟨⟩, b⟩
    rw [associator_inv, rightUnitor_hom, leftUnitor_inv, perm_comp_apply, comp_apply]
    simp only [perm_comp_apply]
    erw [Fintype.sum_prod_type]
    simp only [whiskerLeft_def, whiskerRight_def, kron_apply, id_apply,
      cup, cap, perm]
    simp [sum_tensor, mul_ite, Finset.sum_ite_eq, eq_comm]
    split_ifs with h₁ h₂ h₂
    · rfl
    · exact absurd (h₁ ▸ rfl) h₂
    · exact absurd (congrArg Prod.snd h₂) h₁
    · rfl
  evaluation_coevaluation' := by
    ext ⟨⟨⟩, a⟩ ⟨b, ⟨⟩⟩
    rw [associator_hom, leftUnitor_hom, rightUnitor_inv, perm_comp_apply, comp_apply]
    simp only [perm_comp_apply]
    erw [Fintype.sum_prod_type]
    simp only [whiskerLeft_def, whiskerRight_def, kron_apply, id_apply,
      cup, cap, perm]
    simp [sum_tensor, mul_ite, Finset.sum_ite_eq, eq_comm]
    split_ifs with h₁ h₂ h₂
    · rfl
    · exact absurd (h₁ ▸ rfl) h₂
    · exact absurd (congrArg Prod.fst h₂) h₁
    · rfl

instance : RigidCategory HMat where
  rightDual X := ⟨X⟩
  leftDual X := ⟨X⟩

theorem unit_id_apply : (𝟙 (𝟙_ HMat) : 𝟙_ HMat ⟶ 𝟙_ HMat) PUnit.unit PUnit.unit = 1 := rfl

/-- A matrix as a morphism. -/
def ofMat {X Y : HMat} (m : X.ι → Y.ι → ℂ) : X ⟶ Y := m

theorem sum_unit (φ : (𝟙_ HMat).ι → ℂ) : ∑ x, φ x = φ PUnit.unit :=
  Finset.sum_eq_single PUnit.unit (fun _ _ h => absurd rfl h)
    (fun h => absurd (Finset.mem_univ _) h)

theorem zero_apply' {X Y : HMat} (a : X.ι) (b : Y.ι) : (0 : X ⟶ Y) a b = 0 := rfl

/-- A morphism into the unit that is mono and nonzero has one row. -/
theorem subsingleton_of_mono {Y : HMat} (f : Y ⟶ 𝟙_ HMat) [Mono f] {y : Y.ι}
    (hy : f y PUnit.unit ≠ 0) (y' : Y.ι) : y' = y := by
  by_contra hne
  let g : 𝟙_ HMat ⟶ Y := ofMat fun _ z =>
    (if z = y then f y' PUnit.unit else 0) - (if z = y' then f y PUnit.unit else 0)
  have hg : g ≫ f = 0 ≫ f := by
    rw [Limits.zero_comp]
    refine hom_ext fun a b => ?_
    change ∑ z, g a z * f z b = 0
    simp only [g, ofMat, sub_mul, ite_mul, zero_mul, Finset.sum_sub_distrib,
      Finset.sum_ite_eq', Finset.mem_univ, if_true]
    cases b
    ring
  have h0 : g PUnit.unit y' = 0 := congrFun (congrFun ((cancel_mono f).1 hg) PUnit.unit) y'
  simp only [g, ofMat, if_neg hne, if_true, zero_sub, neg_eq_zero] at h0
  exact hy h0

instance simple_unit : Simple (𝟙_ HMat) where
  mono_isIso_iff_nonzero {Y} f _ := by
    constructor
    · intro _ h0
      have h : 𝟙 (𝟙_ HMat) = 0 := by
        rw [← IsIso.inv_hom_id f]
        simp [h0]
      have : (1 : ℂ) = 0 := congrFun (congrFun h PUnit.unit) PUnit.unit
      exact one_ne_zero this
    · intro hf
      obtain ⟨y, hy⟩ : ∃ y, f y PUnit.unit ≠ 0 := by
        by_contra h
        push Not at h
        exact hf (hom_ext fun a b => by cases b; exact h a)
      have hY := subsingleton_of_mono f hy
      refine ⟨⟨ofMat fun _ z => if z = y then (f y PUnit.unit)⁻¹ else 0, ?_, ?_⟩⟩
      · refine hom_ext fun a b => ?_
        rw [comp_apply, hY a, hY b, id_apply, sum_unit]
        simp [ofMat, hy]
      · refine hom_ext fun a b => ?_
        rw [comp_apply, id_apply]
        cases a; cases b
        simp [ofMat, hy, Finset.sum_ite_eq']

instance : IsAbsolutelySimple ℂ (𝟙_ HMat) where
  surjective_algebraMap f := ⟨f PUnit.unit PUnit.unit, by
    refine hom_ext fun a b => ?_
    rw [Algebra.algebraMap_eq_smul_one]
    cases a; cases b
    change f PUnit.unit PUnit.unit * 1 = _
    rw [mul_one]⟩

/-- The scalar of an endomorphism of the unit is its one entry. -/
theorem scalar_eq (g : 𝟙_ HMat ⟶ 𝟙_ HMat) :
    IsAbsolutelySimple.scalar ℂ g = g PUnit.unit PUnit.unit := by
  have h : algebraMap ℂ (End (𝟙_ HMat)) (IsAbsolutelySimple.scalar ℂ g) = g :=
    Classical.choose_spec (IsAbsolutelySimple.surjective_algebraMap (k := ℂ) (X := 𝟙_ HMat) g)
  have := congrFun (congrFun h PUnit.unit) PUnit.unit
  rw [Algebra.algebraMap_eq_smul_one] at this
  change IsAbsolutelySimple.scalar ℂ g * 1 = _ at this
  rwa [mul_one] at this

/-- Every simple object is isomorphic to the unit. -/
theorem nonempty_iso_unit (X : HMat) [Simple X] : Nonempty (X ≅ 𝟙_ HMat) := by
  have hne : Nonempty X.ι := by
    by_contra h
    rw [not_nonempty_iff] at h
    exact id_nonzero X (hom_ext fun a => isEmptyElim a)
  obtain ⟨x⟩ := hne
  let f : 𝟙_ HMat ⟶ X := ofMat fun _ z => if z = x then 1 else 0
  have : Mono f := ⟨fun g h hgh => hom_ext fun a b => by
    cases b
    have := congrFun (congrFun hgh a) x
    rw [comp_apply, comp_apply] at this
    simpa [f, ofMat, sum_unit] using this⟩
  have hf : f ≠ 0 := fun h => by
    have h' : f PUnit.unit x = (0 : 𝟙_ HMat ⟶ X) PUnit.unit x := by rw [h]
    change (if x = x then (1 : ℂ) else 0) = 0 at h'
    simp at h'
  have : IsIso f := (Simple.mono_isIso_iff_nonzero f).2 hf
  exact ⟨(asIso f).symm⟩

theorem hom_sum_apply {J : Type*} {X Y : HMat} (s : Finset J) (g : J → (X ⟶ Y)) (a : X.ι)
    (b : Y.ι) : (∑ j ∈ s, g j) a b = ∑ j ∈ s, g j a b :=
  Matrix.sum_apply a b s g

/-- The bicone exhibiting `X` as `⨁_{Fin n} 𝟙`, `n = |X.ι|`. -/
def unitBicone (X : HMat) : Bicone fun _ : Fin (Fintype.card X.ι) => 𝟙_ HMat where
  pt := X
  π i := ofMat fun a _ => if Fintype.equivFin X.ι a = i then 1 else 0
  ι i := ofMat fun _ a => if Fintype.equivFin X.ι a = i then 1 else 0
  ι_π i j := by
    split_ifs with h
    · subst h
      rw [eqToHom_refl]
      ext ⟨⟩ ⟨⟩
      change ∑ a, (if Fintype.equivFin X.ι a = i then (1 : ℂ) else 0) *
        (if Fintype.equivFin X.ι a = i then 1 else 0) = 1
      refine ((Fintype.equivFin X.ι).sum_comp
        (fun k => (if k = i then (1 : ℂ) else 0) * (if k = i then 1 else 0))).trans ?_
      simp
    · ext ⟨⟩ ⟨⟩
      change ∑ a, (if Fintype.equivFin X.ι a = i then (1 : ℂ) else 0) *
        (if Fintype.equivFin X.ι a = j then 1 else 0) = 0
      refine ((Fintype.equivFin X.ι).sum_comp
        (fun k => (if k = i then (1 : ℂ) else 0) * (if k = j then 1 else 0))).trans ?_
      simp [Ne.symm h]

theorem isBilimit_unitBicone (X : HMat) : Nonempty (unitBicone X).IsBilimit :=
  ⟨isBilimitOfTotal _ (by
    ext a b
    rw [hom_sum_apply]
    change ∑ j, ∑ _u : PUnit.{1}, (if Fintype.equivFin X.ι a = j then (1 : ℂ) else 0) *
      (if Fintype.equivFin X.ι b = j then 1 else 0) = if a = b then 1 else 0
    simp only [Fintype.univ_punit, Finset.sum_singleton, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, if_true]
    split_ifs with h₁ h₂ h₂
    · rfl
    · exact absurd ((Fintype.equivFin X.ι).injective h₁).symm h₂
    · exact absurd (congrArg _ h₂.symm) h₁
    · rfl)⟩

attribute [local instance] Abelian.hasFiniteBiproducts in
instance isFusionCategory : IsFusionCategory ℂ HMat where
  finiteDimensional_hom X Y := inferInstanceAs (FiniteDimensional ℂ (Matrix X.ι Y.ι ℂ))
  exists_iso_biproduct_simple X := ⟨Fintype.card X.ι, fun _ => 𝟙_ HMat,
    fun _ => inferInstance, ⟨biproduct.uniqueUpToIso _ (isBilimit_unitBicone X).some⟩⟩
  exists_simple_representatives := ⟨1, fun _ => 𝟙_ HMat, fun X _ => ⟨0, nonempty_iso_unit X⟩⟩
  finrank_end_tensorUnit := by
    change Module.finrank ℂ (Matrix PUnit.{1} PUnit.{1} ℂ) = 1
    simp [Module.finrank_matrix]

variable {X Y : HMat}

theorem perm_dagger (e : X.ι → Y.ι) (e' : Y.ι → X.ι) (h₁ : ∀ x, e' (e x) = x)
    (h₂ : ∀ y, e (e' y) = y) : (perm e)† = perm e' := by
  ext b a
  rw [dagger_apply]
  simp only [perm]
  split_ifs with h h' h'
  · exact star_one ℂ
  · exact absurd (h ▸ h₁ a) h'
  · exact absurd (h' ▸ h₂ b) h
  · exact star_zero ℂ

theorem isUnitary_perm (e : X.ι → Y.ι) (e' : Y.ι → X.ι) (h₁ : ∀ x, e' (e x) = x)
    (h₂ : ∀ y, e (e' y) = y) : IsUnitary (perm e) where
  hom_dagger_id := by
    rw [perm_dagger e e' h₁ h₂]
    exact (permIso e e' h₁ h₂).hom_inv_id
  dagger_hom_id := by
    rw [perm_dagger e e' h₁ h₂]
    exact (permIso e e' h₁ h₂).inv_hom_id

instance isDaggerMonoidal : IsDaggerMonoidal HMat where
  dagger_tensorHom f g := by
    ext p q
    simp only [tensorHom_def', dagger_apply, kron_apply, star_mul']
  isUnitary_associator X Y Z := isUnitary_perm _ (assocInvFun X Y Z) (fun _ => rfl) (fun _ => rfl)
  isUnitary_leftUnitor X :=
    isUnitary_perm _ (fun a : X.ι => (PUnit.unit, a)) (fun _ => rfl) (fun _ => rfl)
  isUnitary_rightUnitor X :=
    isUnitary_perm _ (fun a : X.ι => (a, PUnit.unit)) (fun _ => rfl) (fun _ => rfl)

/-- `⟨f, f⟩ = Σ_a |f_a|²`. -/
theorem self_comp_dagger_apply (f : 𝟙_ HMat ⟶ X) :
    (f ≫ f†) PUnit.unit PUnit.unit = ((∑ a, Complex.normSq (f PUnit.unit a) : ℝ) : ℂ) := by
  rw [comp_apply, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [dagger_apply, Complex.star_def, Complex.mul_conj]

theorem exists_ne_zero {f : 𝟙_ HMat ⟶ X} (hf : f ≠ 0) : ∃ a, f PUnit.unit a ≠ 0 := by
  by_contra h
  push Not at h
  exact hf (hom_ext fun u a => by cases u; exact h a)

theorem normSq_sum_pos {f : 𝟙_ HMat ⟶ X} (hf : f ≠ 0) :
    0 < ∑ a, Complex.normSq (f PUnit.unit a) := by
  obtain ⟨a, ha⟩ := exists_ne_zero hf
  exact Finset.sum_pos' (fun b _ => Complex.normSq_nonneg _)
    ⟨a, Finset.mem_univ _, Complex.normSq_pos.2 ha⟩

instance : BraidedCategory HMat where
  braiding X Y := permIso Prod.swap Prod.swap (fun _ => rfl) (fun _ => rfl)
  braiding_naturality_right X {Y Z} f := by
    ext ⟨a, b⟩ ⟨c, d⟩
    change (X ◁ f ≫ perm (X := X ⊗ Z) (Y := Z ⊗ X) Prod.swap) (a, b) (c, d) =
      (perm (X := X ⊗ Y) (Y := Y ⊗ X) Prod.swap ≫ f ▷ X) (a, b) (c, d)
    rw [comp_perm_apply _ _ Prod.swap (fun _ => rfl) (fun _ => rfl), perm_comp_apply]
    exact mul_comm _ _
  braiding_naturality_left {X Y} f Z := by
    ext ⟨a, b⟩ ⟨c, d⟩
    change (f ▷ Z ≫ perm (X := Y ⊗ Z) (Y := Z ⊗ Y) Prod.swap) (a, b) (c, d) =
      (perm (X := X ⊗ Z) (Y := Z ⊗ X) Prod.swap ≫ Z ◁ f) (a, b) (c, d)
    rw [comp_perm_apply _ _ Prod.swap (fun _ => rfl) (fun _ => rfl), perm_comp_apply]
    exact mul_comm _ _
  hexagon_forward X Y Z := by
    simp only [whiskerLeft_def, whiskerRight_def, associator_hom, permIso, ← perm_id, kron_perm,
      perm_comp]
    rfl
  hexagon_reverse X Y Z := by
    simp only [whiskerLeft_def, whiskerRight_def, associator_inv, permIso, ← perm_id, kron_perm,
      perm_comp]
    rfl

theorem braiding_hom (X Y : HMat) : (β_ X Y).hom = perm Prod.swap := rfl

theorem monodromy_eq (X Y : HMat) : (β_ X Y).hom ≫ (β_ Y X).hom = 𝟙 (X ⊗ Y) := by
  rw [braiding_hom, braiding_hom, perm_comp, ← perm_id]
  rfl

instance : BalancedCategory HMat where
  twist X := Iso.refl X
  twist_naturality f := by simp
  twist_tensor X Y := by
    rw [reassoc_of% (monodromy_eq X Y)]
    simp

instance : RibbonCategory HMat where
  twist_rightDual X := by
    change 𝟙 _ = (𝟙 X)ᘁ
    rw [rightAdjointMate_id]

theorem comp_leftUnitor_apply {X Z : HMat} (f : Z ⟶ 𝟙_ HMat ⊗ X) (a : Z.ι) (b : X.ι) :
    (f ≫ (λ_ X).hom) a b = f a (PUnit.unit, b) :=
  comp_perm_apply f _ (fun a : X.ι => (PUnit.unit, a)) (fun _ => rfl) (fun _ => rfl) a b

theorem canonicalPivotal_eq (X : HMat) : RibbonCategory.canonicalPivotal X = 𝟙 X := by
  ext a b
  simp only [RibbonCategory.canonicalPivotal]
  change (𝟙 X ≫ (ρ_ X).inv ≫ X ◁ cup X ≫ (α_ X X X).inv ≫ (β_ X X).hom ▷ X ≫ cap X ▷ X ≫
    (λ_ X).hom) a b = _
  rw [Category.id_comp, rightUnitor_inv, perm_comp_apply, whiskerRight_def,
    braiding_hom, ← perm_id, kron_perm, associator_inv, comp_apply]
  simp only [perm_comp_apply, comp_leftUnitor_apply]
  simp only [sum_tensor, whiskerLeft_def, whiskerRight_def, kron_apply, id_apply, cup, cap, perm]
  simp [mul_ite, Finset.sum_ite_eq, eq_comm, Prod.swap]

theorem qtrace_eq {X : HMat} (f : X ⟶ X) : RibbonCategory.qtrace f = Matrix.trace f := by
  rw [RibbonCategory.qtrace, scalar_eq, canonicalPivotal_eq, Category.comp_id]
  change (cup X ≫ f ▷ X ≫ cap X) PUnit.unit PUnit.unit = _
  rw [comp_apply]
  simp only [sum_tensor, comp_apply, whiskerRight_def, kron_apply, id_apply, cup, cap]
  simp [Matrix.trace, mul_ite, ite_mul, Finset.sum_ite_eq]

/-- A simple object has exactly one label. -/
theorem exists_eq_of_simple (X : HMat) [Simple X] : ∃ x : X.ι, ∀ y, y = x := by
  obtain ⟨e⟩ := nonempty_iso_unit X
  have hne : e.hom ≠ 0 := (Simple.mono_isIso_iff_nonzero e.hom).1 inferInstance
  obtain ⟨x, hx⟩ : ∃ x, e.hom x PUnit.unit ≠ 0 := by
    by_contra h
    push Not at h
    exact hne (hom_ext fun a b => by cases b; exact h a)
  exact ⟨x, subsingleton_of_mono e.hom hx⟩

theorem card_eq_one_of_simple (X : HMat) [Simple X] : Fintype.card X.ι = 1 := by
  obtain ⟨x, hx⟩ := exists_eq_of_simple X
  exact Fintype.card_eq_one_iff.2 ⟨x, hx⟩

/-- The class of the unit. -/
def unitClass : SimpleClass HMat :=
  ⟨⟦𝟙_ HMat⟧, Simple.of_iso (Quotient.mk_out (s := isIsomorphicSetoid HMat) (𝟙_ HMat)).some⟩

instance : Unique (SimpleClass HMat) where
  default := unitClass
  uniq x := by
    have := x.2
    refine Subtype.ext ?_
    rw [← Quotient.out_eq x.1]
    exact Quotient.sound (nonempty_iso_unit _)

theorem qtrace_monodromy (X Y : HMat) [Simple X] [Simple Y] :
    RibbonCategory.qtrace ((β_ X Y).hom ≫ (β_ Y X).hom) = 1 := by
  rw [monodromy_eq, qtrace_eq]
  change Matrix.trace (1 : Matrix (X.ι × Y.ι) (X.ι × Y.ι) ℂ) = 1
  rw [Matrix.trace_one, Fintype.card_prod, card_eq_one_of_simple, card_eq_one_of_simple]
  simp

theorem twistScalar_eq (X : HMat) [Simple X] : RibbonCategory.twistScalar X = 1 := by
  have h : ∃ c : ℂ, (BalancedCategory.twist X).hom = c • 𝟙 X := ⟨1, (one_smul ℂ _).symm⟩
  have hc := Classical.epsilon_spec h
  obtain ⟨x, _⟩ := exists_eq_of_simple X
  have := congrFun (congrFun hc x) x
  change (if x = x then (1 : ℂ) else 0) = RibbonCategory.twistScalar X *
    (if x = x then (1 : ℂ) else 0) at this
  simp only [if_true, mul_one] at this
  exact this.symm

end HMat

end QT.Witnesses.CategoryTheory.Monoidal.Fusion.ModularCategory
