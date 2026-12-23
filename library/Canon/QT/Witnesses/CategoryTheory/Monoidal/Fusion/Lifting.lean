import Canon.CategoryTheory.Monoidal.Fusion.Lifting
import Mathlib.RingTheory.WittVector.DiscreteValuationRing
import Mathlib.RingTheory.WittVector.Teichmuller
import Mathlib.RepresentationTheory.FDRep

namespace QT.Witnesses.CategoryTheory.Monoidal.Fusion.Lifting

open _root_.CategoryTheory MonoidalCategory Limits

/-- Finite free `R`-modules with a chosen basis, labelled by a finite type `ι`. -/
structure FMat (R : Type) where
  /-- The basis labels. -/
  ι : Type
  [fintype : Fintype ι]
  [decEq : DecidableEq ι]

attribute [instance] FMat.fintype FMat.decEq

namespace FMat

variable {R : Type} [CommRing R]

instance : Category (FMat R) where
  Hom X Y := Matrix X.ι Y.ι R
  id X := (1 : Matrix X.ι X.ι R)
  comp {X Y Z} f g := (show Matrix X.ι Y.ι R from f) * (show Matrix Y.ι Z.ι R from g)
  id_comp := Matrix.one_mul
  comp_id := Matrix.mul_one
  assoc := Matrix.mul_assoc

@[ext]
theorem hom_ext {X Y : FMat R} {f g : X ⟶ Y} (h : ∀ i j, f i j = g i j) : f = g :=
  Matrix.ext h

theorem comp_apply {X Y Z : FMat R} (f : X ⟶ Y) (g : Y ⟶ Z) (i : X.ι) (k : Z.ι) :
    (f ≫ g) i k = ∑ j, f i j * g j k :=
  Matrix.mul_apply

theorem id_apply (X : FMat R) (i j : X.ι) : (𝟙 X : X ⟶ X) i j = if i = j then 1 else 0 :=
  Matrix.one_apply

instance (X Y : FMat R) : AddCommGroup (X ⟶ Y) :=
  inferInstanceAs (AddCommGroup (Matrix X.ι Y.ι R))

instance (X Y : FMat R) : Module R (X ⟶ Y) :=
  inferInstanceAs (Module R (Matrix X.ι Y.ι R))

@[simp] theorem add_apply {X Y : FMat R} (f g : X ⟶ Y) (i j) : (f + g) i j = f i j + g i j := rfl
@[simp] theorem zero_apply {X Y : FMat R} (i j) : (0 : X ⟶ Y) i j = 0 := rfl
@[simp] theorem smul_apply {X Y : FMat R} (c : R) (f : X ⟶ Y) (i j) : (c • f) i j = c * f i j :=
  rfl
theorem sum_apply {X Y : FMat R} {J : Type} (s : Finset J) (f : J → (X ⟶ Y)) (i j) :
    (∑ a ∈ s, f a) i j = ∑ a ∈ s, f a i j :=
  Matrix.sum_apply i j s f

instance : Preadditive (FMat R) where
  add_comp _ _ _ f f' g := by
    ext i k; simp only [comp_apply, add_apply, add_mul, Finset.sum_add_distrib]
  comp_add _ _ _ f g g' := by
    ext i k; simp only [comp_apply, add_apply, mul_add, Finset.sum_add_distrib]

instance : Linear R (FMat R) where
  smul_comp _ _ _ c f g := by
    ext i k; simp only [comp_apply, smul_apply, mul_assoc, Finset.mul_sum]
  comp_smul _ _ _ f c g := by
    ext i k; simp only [comp_apply, smul_apply, mul_left_comm, Finset.mul_sum]

section Biproducts

variable {J : Type} [Fintype J] [DecidableEq J] (F : J → FMat R)

/-- The direct sum, labelled by the disjoint union of the labels. -/
abbrev sigmaObj : FMat R := ⟨Σ j, (F j).ι⟩

/-- The projection onto a summand. -/
def sπ (j : J) : sigmaObj F ⟶ F j := fun a b => if a = ⟨j, b⟩ then 1 else 0

/-- The inclusion of a summand. -/
def sι (j : J) : F j ⟶ sigmaObj F := fun b a => if a = ⟨j, b⟩ then 1 else 0

theorem sι_sπ_apply (j j' : J) (b : (F j).ι) (b' : (F j').ι) :
    (sι F j ≫ sπ F j') b b' =
      if (⟨j, b⟩ : Σ j, (F j).ι) = ⟨j', b'⟩ then 1 else 0 := by
  rw [comp_apply]
  simp only [sι, sπ, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]

theorem sπ_sι_apply (j : J) (a a' : Σ j, (F j).ι) :
    (sπ F j ≫ sι F j) a a' =
      ∑ b : (F j).ι,
        (if a = ⟨j, b⟩ then (1 : R) else 0) * if a' = ⟨j, b⟩ then 1 else 0 := by
  rw [comp_apply]
  rfl

/-- The direct sum as a bicone. -/
def sigmaBicone : Bicone F where
  pt := sigmaObj F
  π := sπ F
  ι := sι F
  ι_π j j' := by
    by_cases h : j = j'
    · subst h
      ext b b'
      rw [sι_sπ_apply, dif_pos rfl, eqToHom_refl, id_apply]
      simp
    · rw [dif_neg h]
      ext b b'
      rw [sι_sπ_apply]
      simp [h]

theorem sπ_sι_total : ∑ j, sπ F j ≫ sι F j = 𝟙 (sigmaObj F) := by
  ext a a'
  rw [sum_apply, id_apply]
  simp only [sπ_sι_apply]
  rw [← Fintype.sum_sigma (fun c : Σ j, (F j).ι =>
    (if a = c then (1 : R) else 0) * if a' = c then 1 else 0)]
  simp

theorem sigmaBicone_total : ∑ j, (sigmaBicone F).π j ≫ (sigmaBicone F).ι j = 𝟙 _ :=
  sπ_sι_total F

instance hasBiproduct : HasBiproduct F :=
  HasBiproduct.mk ⟨sigmaBicone F, isBilimitOfTotal _ (sigmaBicone_total F)⟩

end Biproducts

instance : HasFiniteBiproducts (FMat R) where
  out _ := ⟨fun F => hasBiproduct F⟩

section Monoidal

/-- The tensor product: labels are pairs. -/
abbrev tensorObj (X Y : FMat R) : FMat R := ⟨X.ι × Y.ι⟩

/-- The unit: one label. -/
abbrev unitObj : FMat R := ⟨PUnit.{1}⟩

variable {X Y Z X' Y' Z' : FMat R}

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

theorem perm_id (X : FMat R) : perm (id : X.ι → X.ι) = 𝟙 X := by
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

theorem kron_id (X Y : FMat R) : kron (𝟙 X) (𝟙 Y) = 𝟙 (tensorObj X Y) := by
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
abbrev assocFun (X Y Z : FMat R) : (X.ι × Y.ι) × Z.ι → X.ι × (Y.ι × Z.ι) :=
  fun p => (p.1.1, (p.1.2, p.2))

/-- Its inverse. -/
abbrev assocInvFun (X Y Z : FMat R) : X.ι × (Y.ι × Z.ι) → (X.ι × Y.ι) × Z.ι :=
  fun p => ((p.1, p.2.1), p.2.2)

instance : MonoidalCategoryStruct (FMat R) where
  tensorObj := tensorObj
  whiskerLeft X _ _ g := kron (𝟙 X) g
  whiskerRight f Y := kron f (𝟙 Y)
  tensorHom f g := kron f g
  tensorUnit := unitObj
  associator X Y Z := permIso (assocFun X Y Z) (assocInvFun X Y Z) (fun _ => rfl) (fun _ => rfl)
  leftUnitor _ := permIso (fun p => p.2) (fun a => (PUnit.unit, a)) (fun _ => rfl) (fun _ => rfl)
  rightUnitor _ := permIso (fun p => p.1) (fun a => (a, PUnit.unit)) (fun _ => rfl)
    (fun _ => rfl)

theorem whiskerLeft_def (X : FMat R) (g : Y ⟶ Z) : X ◁ g = kron (𝟙 X) g := rfl
theorem whiskerRight_def (f : Y ⟶ Z) (X : FMat R) : f ▷ X = kron f (𝟙 X) := rfl
theorem tensorHom_def' (f : X ⟶ Y) (g : X' ⟶ Y') : f ⊗ₘ g = kron f g := rfl
theorem associator_hom (X Y Z : FMat R) : (α_ X Y Z).hom = perm (assocFun X Y Z) := rfl
theorem associator_inv (X Y Z : FMat R) : (α_ X Y Z).inv = perm (assocInvFun X Y Z) := rfl
theorem leftUnitor_hom (X : FMat R) :
    (λ_ X).hom = perm (fun p : PUnit.{1} × X.ι => p.2) := rfl
theorem leftUnitor_inv (X : FMat R) :
    (λ_ X).inv = perm (fun a : X.ι => ((PUnit.unit : PUnit.{1}), a)) := rfl
theorem rightUnitor_hom (X : FMat R) :
    (ρ_ X).hom = perm (fun p : X.ι × PUnit.{1} => p.1) := rfl
theorem rightUnitor_inv (X : FMat R) :
    (ρ_ X).inv = perm (fun a : X.ι => (a, (PUnit.unit : PUnit.{1}))) := rfl

instance : MonoidalCategory (FMat R) where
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
    show (𝟙 (𝟙_ (FMat R)) : _ ⟶ _) PUnit.unit PUnit.unit * f a b = f a b
    simp [id_apply]
  rightUnitor_naturality {X Y} f := by
    ext ⟨a, ⟨⟩⟩ b
    rw [rightUnitor_hom, rightUnitor_hom, comp_perm_apply _ _ (fun b => (b, PUnit.unit))
      (fun _ => rfl) (fun _ => rfl), perm_comp_apply]
    show f a b * (𝟙 (𝟙_ (FMat R)) : _ ⟶ _) PUnit.unit PUnit.unit = f a b
    simp [id_apply]
  pentagon W X Y Z := by
    simp only [whiskerLeft_def, whiskerRight_def, associator_hom, ← perm_id, kron_perm,
      perm_comp]
    rfl
  triangle X Y := by
    simp only [whiskerLeft_def, whiskerRight_def, associator_hom, leftUnitor_hom,
      rightUnitor_hom, ← perm_id, kron_perm, perm_comp]
    rfl

theorem perm_whiskerRight (e : X.ι → Y.ι) (Z : FMat R) :
    perm e ▷ Z = perm (Y := Y ⊗ Z) (Prod.map e id) := by
  rw [whiskerRight_def, ← perm_id, kron_perm]

theorem whiskerLeft_perm (Z : FMat R) (e : X.ι → Y.ι) :
    Z ◁ perm e = perm (Y := Z ⊗ Y) (Prod.map id e) := by
  rw [whiskerLeft_def, ← perm_id, kron_perm]

instance : MonoidalPreadditive (FMat R) where
  whiskerLeft_zero := by intros; ext; simp [whiskerLeft_def]
  zero_whiskerRight := by intros; ext; simp [whiskerRight_def]
  whiskerLeft_add := by intros; ext; simp [whiskerLeft_def, mul_add]
  add_whiskerRight := by intros; ext; simp [whiskerRight_def, add_mul]

instance : MonoidalLinear R (FMat R) where
  whiskerLeft_smul := by intros; ext; simp [whiskerLeft_def]; ring
  smul_whiskerRight := by intros; ext; simp [whiskerRight_def]; ring

end Monoidal

section Rigid

variable {X A B C W : FMat R}

theorem comp_apply_tensor₃ (f : X ⟶ A ⊗ (B ⊗ C)) (g : A ⊗ (B ⊗ C) ⟶ W) (i : X.ι)
    (k : W.ι) :
    (f ≫ g) i k = ∑ a : A.ι, ∑ b : B.ι, ∑ c : C.ι, f i (a, (b, c)) * g (a, (b, c)) k :=
      by
  rw [comp_apply]
  exact (Fintype.sum_prod_type _).trans (Finset.sum_congr rfl fun a _ =>
    Fintype.sum_prod_type (fun q : B.ι × C.ι => f i (a, q) * g (a, q) k))

theorem comp_apply_tensor₃' (f : X ⟶ (A ⊗ B) ⊗ C) (g : (A ⊗ B) ⊗ C ⟶ W) (i : X.ι)
    (k : W.ι) :
    (f ≫ g) i k = ∑ a : A.ι, ∑ b : B.ι, ∑ c : C.ι, f i ((a, b), c) * g ((a, b), c) k :=
      by
  rw [comp_apply]
  exact (Fintype.sum_prod_type (fun q : (A.ι × B.ι) × C.ι => f i q * g q k)).trans
    (Fintype.sum_prod_type (fun q : A.ι × B.ι => ∑ c : C.ι, f i (q, c) * g (q, c) k))

/-- The coevaluation `𝟙 ⟶ X ⊗ X`, `1 ↦ Σ_a e_a ⊗ e_a`. -/
def coev (X : FMat R) : 𝟙_ (FMat R) ⟶ X ⊗ X := fun _ q => if q.1 = q.2 then 1 else 0

/-- The evaluation `X ⊗ X ⟶ 𝟙`, `e_a ⊗ e_b ↦ δ_{ab}`. -/
def ev (X : FMat R) : X ⊗ X ⟶ 𝟙_ (FMat R) := fun q _ => if q.1 = q.2 then 1 else 0

instance exactPairing (X : FMat R) : ExactPairing X X where
  coevaluation' := coev X
  evaluation' := ev X
  coevaluation_evaluation' := by
    rw [rightUnitor_hom, leftUnitor_inv, perm_comp, associator_inv, whiskerLeft_def,
      whiskerRight_def]
    ext ⟨y, ⟨⟩⟩ ⟨⟨⟩, y'⟩
    rw [comp_apply_tensor₃]
    simp only [perm_comp_apply]
    simp [coev, ev, perm, id_apply, mul_ite]
    by_cases h : y = y'
    · subst h; simp
    · rw [if_neg h, if_neg fun h' => h (congrArg Prod.snd h')]
  evaluation_coevaluation' := by
    rw [leftUnitor_hom, rightUnitor_inv, perm_comp, associator_hom, whiskerLeft_def,
      whiskerRight_def]
    ext ⟨⟨⟩, x⟩ ⟨x', ⟨⟩⟩
    rw [comp_apply_tensor₃']
    simp only [perm_comp_apply]
    simp [coev, ev, perm, id_apply, mul_ite]
    by_cases h : x' = x
    · subst h; simp
    · rw [if_neg h, if_neg fun h' => h (congrArg Prod.fst h').symm]

instance : RightRigidCategory (FMat R) where
  rightDual X := ⟨X⟩

instance : LeftRigidCategory (FMat R) where
  leftDual X := ⟨X⟩

instance : RigidCategory (FMat R) where

end Rigid

section Fusion

/-- The row matrix `A ⟶ 𝟙` reading off the coordinate `a`. -/
def row (A : FMat R) (a : A.ι) : A ⟶ 𝟙_ (FMat R) := fun a' _ => if a' = a then 1 else 0

/-- The column matrix `𝟙 ⟶ A` of the basis vector `a`. -/
def col (A : FMat R) (a : A.ι) : 𝟙_ (FMat R) ⟶ A := fun _ a' => if a' = a then 1 else 0

theorem row_col_apply (A : FMat R) (a b x y : A.ι) :
    (row A a ≫ col A b) x y = (if x = a then 1 else 0) * if y = b then 1 else 0 := by
  rw [comp_apply]
  have : Fintype.card (𝟙_ (FMat R)).ι = 1 :=
    Fintype.card_eq_one_iff.mpr ⟨PUnit.unit, fun _ => rfl⟩
  simp [row, col, this]

theorem col_row (A : FMat R) (a b : A.ι) :
    col A a ≫ row A b = if a = b then 𝟙 (𝟙_ (FMat R)) else 0 := by
  ext ⟨⟩ ⟨⟩
  rw [comp_apply]
  split_ifs with h
  · subst h
    simp [row, col, id_apply]
  · show ∑ j, (if j = a then (1 : R) else 0) * (if j = b then 1 else 0) = 0
    refine Finset.sum_eq_zero fun j _ => ?_
    split_ifs <;> simp_all

/-- Every object `A` of `FMat R` is isomorphic to a biproduct of copies of the monoidal unit,
one for each basis label. -/
noncomputable def isoBiproductUnit (A : FMat R) :
    A ≅ ⨁ fun _ : Fin (Fintype.card A.ι) => 𝟙_ (FMat R) where
  hom := biproduct.lift fun m => row A ((Fintype.equivFin A.ι).symm m)
  inv := biproduct.desc fun m => col A ((Fintype.equivFin A.ι).symm m)
  hom_inv_id := by
    rw [biproduct.lift_desc]
    ext a a'
    rw [sum_apply, id_apply]
    simp only [row_col_apply]
    rw [Equiv.sum_comp (Fintype.equivFin A.ι).symm
      (fun c => (if a = c then (1 : R) else 0) * if a' = c then 1 else 0)]
    simp
  inv_hom_id := by
    refine biproduct.hom_ext' _ _ fun j => biproduct.hom_ext _ _ fun k => ?_
    simp only [biproduct.ι_desc_assoc, Category.assoc, biproduct.lift_π, Category.id_comp,
      biproduct.ι_π, col_row, (Fintype.equivFin A.ι).symm.injective.eq_iff]
    split_ifs with h
    · subst h
      rfl
    · rfl

variable (R) in
/-- `Vec_R`: finite free `R`-modules form a fusion category over `R` with the single simple
object `R`. -/
noncomputable def vecFusion : FusionCategoryOver R (FMat R) where
  ι := PUnit
  X _ := 𝟙_ (FMat R)
  one := PUnit.unit
  nonempty_iso_unit := ⟨Iso.refl _⟩
  bijective_smul_id _ := by
    constructor
    · intro c d h
      have := congrArg (fun f : 𝟙_ (FMat R) ⟶ 𝟙_ (FMat R) => f PUnit.unit PUnit.unit) h
      simpa [id_apply] using this
    · intro f
      refine ⟨f PUnit.unit PUnit.unit, ?_⟩
      ext ⟨⟩ ⟨⟩
      simp [id_apply]
  subsingleton_hom i j h := absurd (Subsingleton.elim i j) h
  exists_iso_biproduct A := ⟨Fintype.card A.ι, fun _ => PUnit.unit, ⟨isoBiproductUnit A⟩⟩

end Fusion

section Map

variable {S : Type} [CommRing S] (φ : R →+* S)

/-- Base change of finite free modules along `φ : R →+* S`: apply `φ` to the matrix entries. -/
abbrev mapFunctor : FMat R ⥤ FMat S where
  obj X := { ι := X.ι }
  map f := fun a b => φ (f a b)
  map_id X := by
    ext a b
    rw [id_apply, id_apply]
    split_ifs <;> simp
  map_comp f g := by
    ext a c
    change φ ((f ≫ g) a c) = ∑ j, φ (f a j) * φ (g j c)
    rw [comp_apply, map_sum]
    simp only [map_mul]

theorem mapFunctor_map_apply {X Y : FMat R} (f : X ⟶ Y) (a : X.ι) (b : Y.ι) :
    (mapFunctor φ).map f a b = φ (f a b) := rfl

theorem mapFunctor_map_perm {X Y : FMat R} (e : X.ι → Y.ι) :
    (mapFunctor φ).map (perm e) =
      perm (X := (mapFunctor φ).obj X) (Y := (mapFunctor φ).obj Y) e := by
  ext a b
  change φ (perm e a b) = perm (X := (mapFunctor φ).obj X) (Y := (mapFunctor φ).obj Y) e a b
  simp only [perm]
  split_ifs <;> simp_all

theorem mapFunctor_map_smul {X Y : FMat R} (c : R) (f : X ⟶ Y) :
    (mapFunctor φ).map (c • f) = φ c • (mapFunctor φ).map f := by
  ext a b
  exact map_mul φ c (f a b)

/-- The identity matrix `F X ⊗ F Y ⟶ F (X ⊗ Y)`. -/
abbrev mapμ (X Y : FMat R) :
    (mapFunctor φ).obj X ⊗ (mapFunctor φ).obj Y ≅ (mapFunctor φ).obj (X ⊗ Y) :=
  permIso id id (fun _ => rfl) (fun _ => rfl)

/-- The identity matrix `𝟙 ⟶ F 𝟙`. -/
abbrev mapε : 𝟙_ (FMat S) ≅ (mapFunctor φ).obj (𝟙_ (FMat R)) :=
  permIso id id (fun _ => rfl) (fun _ => rfl)

theorem mapFunctor_id_apply (X : FMat R) (b d : X.ι) :
    (𝟙 ((mapFunctor φ).obj X) : _ ⟶ _) b d = φ ((𝟙 X : X ⟶ X) b d) :=
  (congrArg (fun g : (mapFunctor φ).obj X ⟶ (mapFunctor φ).obj X => g b d)
    ((mapFunctor φ).map_id X)).symm

theorem mapμ_hom (X Y : FMat R) : (mapμ φ X Y).hom = perm id := rfl

theorem mapε_hom : (mapε φ).hom = perm id := rfl

/-- Base change is strong monoidal, with identity structure maps. -/
noncomputable def mapFunctorCoreMonoidal : (mapFunctor φ).CoreMonoidal where
  εIso := mapε φ
  μIso := mapμ φ
  μIso_hom_natural_left {X Y} f X' := by
    rw [mapμ_hom, mapμ_hom]
    ext ⟨a, b⟩ ⟨c, d⟩
    refine (comp_perm_apply _ _ id (fun _ => rfl) (fun _ => rfl) _ _).trans
      (Eq.trans ?_ (perm_comp_apply _ _ _ _).symm)
    exact (congrArg (φ (f a c) * ·) (mapFunctor_id_apply φ X' b d)).trans (map_mul φ _ _).symm
  μIso_hom_natural_right {X Y} X' f := by
    rw [mapμ_hom, mapμ_hom]
    ext ⟨a, b⟩ ⟨c, d⟩
    refine (comp_perm_apply _ _ id (fun _ => rfl) (fun _ => rfl) _ _).trans
      (Eq.trans ?_ (perm_comp_apply _ _ _ _).symm)
    exact (congrArg (· * φ (f b d)) (mapFunctor_id_apply φ X' a c)).trans (map_mul φ _ _).symm
  associativity X Y Z := by
    rw [associator_hom, associator_hom, mapFunctor_map_perm]
    simp only [mapμ_hom, perm_whiskerRight, whiskerLeft_perm, perm_comp]
    rfl
  left_unitality X := by
    rw [leftUnitor_hom, leftUnitor_hom, mapFunctor_map_perm]
    simp only [mapμ_hom, mapε_hom, perm_whiskerRight, perm_comp]
    rfl
  right_unitality X := by
    rw [rightUnitor_hom, rightUnitor_hom, mapFunctor_map_perm]
    simp only [mapμ_hom, mapε_hom, whiskerLeft_perm, perm_comp]
    rfl

noncomputable instance : (mapFunctor φ).Monoidal := (mapFunctorCoreMonoidal φ).toMonoidal

instance : (mapFunctor φ).Additive where
  map_add {X Y f g} := by
    ext a b
    exact map_add φ (f a b) (g a b)

instance : (mapFunctor φ).EssSurj where
  mem_essImage Y := ⟨{ ι := Y.ι }, ⟨Iso.refl _⟩⟩

theorem mapFunctor_full (hφ : Function.Surjective φ) : (mapFunctor φ).Full where
  map_surjective {X Y} g := ⟨fun a b => Function.surjInv hφ (g a b), by
    ext a b
    exact Function.surjInv_eq hφ (g a b)⟩

end Map

end FMat

/-- `ℤ/2`-graded finite free `R`-modules with a chosen homogeneous basis: a finite label type with
a degree in `ℤ/2` for each label. Morphisms are the degree-preserving matrices. -/
structure GMat (R : Type) where
  /-- The basis labels. -/
  ι : Type
  [fintype : Fintype ι]
  [decEq : DecidableEq ι]
  /-- The degree of each basis vector. -/
  deg : ι → ZMod 2

attribute [instance] GMat.fintype GMat.decEq

namespace GMat

variable {R : Type} [CommRing R]

/-- The underlying finite free module, forgetting the grading. -/
abbrev toFMat (X : GMat R) : FMat R := ⟨X.ι⟩

/-- The degree-preserving matrices `X ⟶ Y`. -/
def homSubmodule (X Y : GMat R) : Submodule R (Matrix X.ι Y.ι R) where
  carrier := {f | ∀ a b, X.deg a ≠ Y.deg b → f a b = 0}
  add_mem' {f g} hf hg a b h := by
    rw [Matrix.add_apply, hf a b h, hg a b h, add_zero]
  zero_mem' _ _ _ := rfl
  smul_mem' c f hf a b h := by
    rw [Matrix.smul_apply, hf a b h, smul_zero]

theorem mul_mem {X Y Z : GMat R} {f : Matrix X.ι Y.ι R} {g : Matrix Y.ι Z.ι R}
    (hf : f ∈ homSubmodule X Y) (hg : g ∈ homSubmodule Y Z) : f * g ∈ homSubmodule X Z :=
  fun a c h => Finset.sum_eq_zero fun b _ => by
    show f a b * g b c = 0
    by_cases hab : X.deg a = Y.deg b
    · rw [hg b c fun e => h (hab.trans e), mul_zero]
    · rw [hf a b hab, zero_mul]

theorem one_mem (X : GMat R) : (1 : Matrix X.ι X.ι R) ∈ homSubmodule X X :=
  fun _ _ h => Matrix.one_apply_ne fun e => h (congrArg X.deg e)

instance : Category (GMat R) where
  Hom X Y := homSubmodule X Y
  id X := ⟨1, one_mem X⟩
  comp f g := ⟨f.1 * g.1, mul_mem f.2 g.2⟩
  id_comp f := Subtype.ext (Matrix.one_mul f.1)
  comp_id f := Subtype.ext (Matrix.mul_one f.1)
  assoc f g h := Subtype.ext (Matrix.mul_assoc f.1 g.1 h.1)

@[ext]
theorem hom_ext {X Y : GMat R} {f g : X ⟶ Y} (h : ∀ a b, f.1 a b = g.1 a b) : f = g :=
  Subtype.ext (Matrix.ext h)

theorem comp_val {X Y Z : GMat R} (f : X ⟶ Y) (g : Y ⟶ Z) : (f ≫ g).1 = f.1 * g.1 := rfl

theorem id_val (X : GMat R) : (𝟙 X : X ⟶ X).1 = 1 := rfl

instance (X Y : GMat R) : AddCommGroup (X ⟶ Y) :=
  inferInstanceAs (AddCommGroup (homSubmodule X Y))

instance (X Y : GMat R) : Module R (X ⟶ Y) :=
  inferInstanceAs (Module R (homSubmodule X Y))

theorem add_val {X Y : GMat R} (f g : X ⟶ Y) : (f + g).1 = f.1 + g.1 := rfl
theorem zero_val {X Y : GMat R} : (0 : X ⟶ Y).1 = 0 := rfl
theorem smul_val {X Y : GMat R} (c : R) (f : X ⟶ Y) : (c • f).1 = c • f.1 := rfl

instance : Preadditive (GMat R) where
  add_comp _ _ _ f f' g := Subtype.ext (Matrix.add_mul f.1 f'.1 g.1)
  comp_add _ _ _ f g g' := Subtype.ext (Matrix.mul_add f.1 g.1 g'.1)

instance : Linear R (GMat R) where
  smul_comp _ _ _ c f g := Subtype.ext (Matrix.smul_mul c f.1 g.1)
  comp_smul _ _ _ f c g := Subtype.ext (Matrix.mul_smul f.1 c g.1)

/-- Forgetting the grading: `Vec_{ℤ/2} ⥤ Vec`. -/
def forget : GMat R ⥤ FMat R where
  obj X := X.toFMat
  map f := f.1
  map_id _ := rfl
  map_comp _ _ := rfl

theorem forget_map {X Y : GMat R} (f : X ⟶ Y) : forget.map f = f.1 := rfl

instance : (forget : GMat R ⥤ FMat R).Faithful where
  map_injective h := Subtype.ext h

instance : (forget : GMat R ⥤ FMat R).Additive where
  map_add := rfl

instance : (forget : GMat R ⥤ FMat R).Linear R where
  map_smul _ _ := rfl

theorem sum_val {X Y : GMat R} {J : Type} (s : Finset J) (f : J → (X ⟶ Y)) :
    (∑ j ∈ s, f j).1 = ∑ j ∈ s, (f j).1 :=
  map_sum (forget.mapAddHom (X := X) (Y := Y)) f s

section Biproducts

variable {J : Type} [Fintype J] [DecidableEq J] (F : J → GMat R)

/-- The direct sum, labelled by the disjoint union of the labels. -/
abbrev sigmaObj : GMat R := ⟨Σ j, (F j).ι, fun a => (F a.1).deg a.2⟩

/-- The projection onto a summand. -/
def sπ (j : J) : sigmaObj F ⟶ F j :=
  ⟨FMat.sπ (fun j => (F j).toFMat) j, fun a b h => if_neg fun e => h (by subst e; rfl)⟩

/-- The inclusion of a summand. -/
def sι (j : J) : F j ⟶ sigmaObj F :=
  ⟨FMat.sι (fun j => (F j).toFMat) j, fun b a h => if_neg fun e => h (by subst e; rfl)⟩

/-- The direct sum as a bicone. -/
def sigmaBicone : Bicone F where
  pt := sigmaObj F
  π := sπ F
  ι := sι F
  ι_π j j' := by
    refine forget.map_injective ?_
    rw [forget.map_comp]
    refine ((FMat.sigmaBicone fun j => (F j).toFMat).ι_π j j').trans ?_
    by_cases h : j = j'
    · subst h
      rw [dif_pos rfl, dif_pos rfl, eqToHom_refl, eqToHom_refl, forget.map_id]
      rfl
    · rw [dif_neg h, dif_neg h, forget.map_zero]
      rfl

theorem sigmaBicone_total : ∑ j, (sigmaBicone F).π j ≫ (sigmaBicone F).ι j = 𝟙 _ := by
  refine forget.map_injective ?_
  rw [forget.map_sum, forget.map_id]
  exact FMat.sπ_sι_total fun j => (F j).toFMat

instance hasBiproduct : HasBiproduct F :=
  HasBiproduct.mk ⟨sigmaBicone F, isBilimitOfTotal _ (sigmaBicone_total F)⟩

end Biproducts

instance : HasFiniteBiproducts (GMat R) where
  out _ := ⟨fun F => hasBiproduct F⟩

section Monoidal

/-- The tensor product: labels are pairs, degrees add. -/
abbrev tensorObj (X Y : GMat R) : GMat R := ⟨X.ι × Y.ι, fun q => X.deg q.1 + Y.deg q.2⟩

/-- The unit: one label, in degree `0`. -/
abbrev unitObj : GMat R := ⟨PUnit.{1}, fun _ => 0⟩

variable {X Y Z X' Y' : GMat R}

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

instance : MonoidalCategoryStruct (GMat R) where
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

/-- Each law is the law of `FMat R`, read through the faithful forgetful functor. -/
instance : MonoidalCategory (GMat R) where
  tensorHom_def f g := forget.map_injective
    (MonoidalCategory.tensorHom_def (C := FMat R) (forget.map f) (forget.map g))
  id_tensorHom_id X Y := forget.map_injective
    (MonoidalCategory.id_tensorHom_id (C := FMat R) X.toFMat Y.toFMat)
  tensorHom_comp_tensorHom f₁ f₂ g₁ g₂ := forget.map_injective
    (MonoidalCategory.tensorHom_comp_tensorHom (C := FMat R) (forget.map f₁) (forget.map f₂)
      (forget.map g₁) (forget.map g₂))
  whiskerLeft_id X Y := forget.map_injective
    (MonoidalCategory.whiskerLeft_id (C := FMat R) X.toFMat Y.toFMat)
  id_whiskerRight X Y := forget.map_injective
    (MonoidalCategory.id_whiskerRight (C := FMat R) X.toFMat Y.toFMat)
  associator_naturality f₁ f₂ f₃ := forget.map_injective
    (MonoidalCategory.associator_naturality (C := FMat R) (forget.map f₁) (forget.map f₂)
      (forget.map f₃))
  leftUnitor_naturality f := forget.map_injective
    (MonoidalCategory.leftUnitor_naturality (C := FMat R) (forget.map f))
  rightUnitor_naturality f := forget.map_injective
    (MonoidalCategory.rightUnitor_naturality (C := FMat R) (forget.map f))
  pentagon W X Y Z := forget.map_injective
    (MonoidalCategory.pentagon (C := FMat R) W.toFMat X.toFMat Y.toFMat Z.toFMat)
  triangle X Y := forget.map_injective
    (MonoidalCategory.triangle (C := FMat R) X.toFMat Y.toFMat)

/-- The forgetful functor preserves the monoidal structure on the nose. -/
noncomputable def forgetCoreMonoidal : (forget : GMat R ⥤ FMat R).CoreMonoidal where
  εIso := Iso.refl _
  μIso _ _ := Iso.refl _
  μIso_hom_natural_left _ _ := by
    repeat
      first
      | erw [Iso.refl_hom]
      | erw [id_whiskerRight]
      | erw [MonoidalCategory.whiskerLeft_id]
      | erw [Category.id_comp]
      | erw [Category.comp_id]
    rfl
  μIso_hom_natural_right _ _ := by
    repeat
      first
      | erw [Iso.refl_hom]
      | erw [id_whiskerRight]
      | erw [MonoidalCategory.whiskerLeft_id]
      | erw [Category.id_comp]
      | erw [Category.comp_id]
    rfl
  associativity _ _ _ := by
    repeat
      first
      | erw [Iso.refl_hom]
      | erw [id_whiskerRight]
      | erw [MonoidalCategory.whiskerLeft_id]
      | erw [Category.id_comp]
      | erw [Category.comp_id]
    rfl
  left_unitality _ := by
    repeat
      first
      | erw [Iso.refl_hom]
      | erw [id_whiskerRight]
      | erw [MonoidalCategory.whiskerLeft_id]
      | erw [Category.id_comp]
      | erw [Category.comp_id]
    rfl
  right_unitality _ := by
    repeat
      first
      | erw [Iso.refl_hom]
      | erw [id_whiskerRight]
      | erw [MonoidalCategory.whiskerLeft_id]
      | erw [Category.id_comp]
      | erw [Category.comp_id]
    rfl

noncomputable instance : (forget : GMat R ⥤ FMat R).Monoidal := forgetCoreMonoidal.toMonoidal

instance : MonoidalPreadditive (GMat R) := monoidalPreadditive_of_faithful forget

instance : MonoidalLinear R (GMat R) := MonoidalLinear.ofFaithful R forget

end Monoidal

section Rigid

theorem add_self (g : ZMod 2) : g + g = 0 := by
  revert g
  decide

/-- The coevaluation `𝟙 ⟶ X ⊗ X`, `1 ↦ Σ_a e_a ⊗ e_a`. -/
def coev (X : GMat R) : 𝟙_ (GMat R) ⟶ X ⊗ X :=
  ⟨FMat.coev X.toFMat, fun _ q h => if_neg fun e => h (by
    show (0 : ZMod 2) = X.deg q.1 + X.deg q.2
    rw [e, add_self])⟩

/-- The evaluation `X ⊗ X ⟶ 𝟙`, `e_a ⊗ e_b ↦ δ_{ab}`. -/
def ev (X : GMat R) : X ⊗ X ⟶ 𝟙_ (GMat R) :=
  ⟨FMat.ev X.toFMat, fun q _ h => if_neg fun e => h (by
    show X.deg q.1 + X.deg q.2 = (0 : ZMod 2)
    rw [e, add_self])⟩

instance exactPairing (X : GMat R) : ExactPairing X X where
  coevaluation' := coev X
  evaluation' := ev X
  coevaluation_evaluation' :=
    forget.map_injective (FMat.exactPairing X.toFMat).coevaluation_evaluation'
  evaluation_coevaluation' :=
    forget.map_injective (FMat.exactPairing X.toFMat).evaluation_coevaluation'

instance : RightRigidCategory (GMat R) where
  rightDual X := ⟨X⟩

instance : LeftRigidCategory (GMat R) where
  leftDual X := ⟨X⟩

instance : RigidCategory (GMat R) where

end Rigid

section Fusion

/-- The simple object `R` in degree `g`. -/
abbrev simple (g : ZMod 2) : GMat R := ⟨PUnit.{1}, fun _ => g⟩

/-- The row matrix `A ⟶ R[deg a]` reading off the coordinate `a`. -/
def row (A : GMat R) (a : A.ι) : A ⟶ simple (A.deg a) :=
  ⟨FMat.row A.toFMat a, fun a' _ h => if_neg fun e => h (by subst e; rfl)⟩

/-- The column matrix `R[deg a] ⟶ A` of the basis vector `a`. -/
def col (A : GMat R) (a : A.ι) : simple (A.deg a) ⟶ A :=
  ⟨FMat.col A.toFMat a, fun _ a' h => if_neg fun e => h (by subst e; rfl)⟩

theorem col_row_self (A : GMat R) (a : A.ι) : col A a ≫ row A a = 𝟙 _ :=
  forget.map_injective ((FMat.col_row A.toFMat a a).trans (if_pos rfl))

theorem col_row_of_ne (A : GMat R) {a b : A.ι} (h : a ≠ b) :
    forget.map (col A a) ≫ forget.map (row A b) = 0 :=
  (FMat.col_row A.toFMat a b).trans (if_neg h)

/-- Every object is the direct sum of the simples `R[deg a]`, one for each basis label. -/
noncomputable def isoBiproduct (A : GMat R) :
    A ≅ ⨁ fun m : Fin (Fintype.card A.ι) => simple (R := R) (A.deg ((Fintype.equivFin A.ι).symm m))
    where
  hom := biproduct.lift fun m => row A ((Fintype.equivFin A.ι).symm m)
  inv := biproduct.desc fun m => col A ((Fintype.equivFin A.ι).symm m)
  hom_inv_id := by
    rw [biproduct.lift_desc]
    refine forget.map_injective ?_
    rw [forget.map_sum, forget.map_id]
    simp only [forget.map_comp]
    refine Eq.trans ?_ (FMat.isoBiproductUnit A.toFMat).hom_inv_id
    rw [FMat.isoBiproductUnit, biproduct.lift_desc]
    rfl
  inv_hom_id := by
    refine biproduct.hom_ext' _ _ fun j => biproduct.hom_ext _ _ fun j' => ?_
    simp only [biproduct.ι_desc_assoc, Category.assoc, biproduct.lift_π, Category.id_comp,
      biproduct.ι_π]
    by_cases h : j = j'
    · subst h
      rw [dif_pos rfl, eqToHom_refl, col_row_self]
    · rw [dif_neg h]
      exact forget.map_injective ((forget.map_comp _ _).trans (col_row_of_ne A
        fun e => h ((Fintype.equivFin A.ι).symm.injective e)))

variable (R) in
/-- `Vec_{ℤ/2}` over `R`: a fusion category over `R` with the two simple objects `R[0]`, `R[1]`. -/
noncomputable def fusion : FusionCategoryOver R (GMat R) where
  ι := ZMod 2
  X g := simple g
  one := 0
  nonempty_iso_unit := ⟨Iso.refl _⟩
  bijective_smul_id g := by
    constructor
    · intro c d h
      have := congrArg (fun f : simple (R := R) g ⟶ simple g => f.1 PUnit.unit PUnit.unit) h
      simpa only [smul_val, id_val, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul,
        mul_one] using this
    · intro f
      refine ⟨f.1 PUnit.unit PUnit.unit, hom_ext fun a b => ?_⟩
      cases a
      cases b
      rw [smul_val, id_val, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
  subsingleton_hom g g' h := ⟨fun f f' => hom_ext fun a b => by rw [f.2 a b h, f'.2 a b h]⟩
  exists_iso_biproduct A := ⟨Fintype.card A.ι, fun m => A.deg ((Fintype.equivFin A.ι).symm m),
    ⟨isoBiproduct A⟩⟩

end Fusion

section Map

variable {S : Type} [CommRing S] (φ : R →+* S)

/-- Base change along `φ : R →+* S`: apply `φ` to the matrix entries, keeping the degrees. -/
def mapFunctor : GMat R ⥤ GMat S where
  obj X := ⟨X.ι, X.deg⟩
  map f := ⟨fun a b => φ (f.1 a b), fun a b h => by
    show φ (f.1 a b) = 0
    rw [f.2 a b h, map_zero]⟩
  map_id X := forget.map_injective ((FMat.mapFunctor φ).map_id X.toFMat)
  map_comp f g := forget.map_injective
    ((FMat.mapFunctor φ).map_comp (forget.map f) (forget.map g))

theorem mapFunctor_map_val {X Y : GMat R} (f : X ⟶ Y) (a : X.ι) (b : Y.ι) :
    ((mapFunctor φ).map f).1 a b = φ (f.1 a b) := rfl

/-- `φ` applied to the identity matrix `F X ⊗ F Y ⟶ F (X ⊗ Y)`. -/
abbrev mapμ (X Y : GMat R) :
    (mapFunctor φ).obj X ⊗ (mapFunctor φ).obj Y ≅ (mapFunctor φ).obj (X ⊗ Y) :=
  permIso id id (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)

/-- The identity matrix `𝟙 ⟶ F 𝟙`. -/
abbrev mapε : 𝟙_ (GMat S) ≅ (mapFunctor φ).obj (𝟙_ (GMat R)) :=
  permIso id id (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)

/-- Base change is strong monoidal, with identity structure maps. -/
noncomputable def mapFunctorCoreMonoidal : (mapFunctor φ).CoreMonoidal where
  εIso := mapε φ
  μIso := mapμ φ
  μIso_hom_natural_left f X' := forget.map_injective
    ((FMat.mapFunctorCoreMonoidal φ).μIso_hom_natural_left (forget.map f)
      X'.toFMat)
  μIso_hom_natural_right X' f := forget.map_injective
    ((FMat.mapFunctorCoreMonoidal φ).μIso_hom_natural_right X'.toFMat
      (forget.map f))
  associativity X Y Z := forget.map_injective
    ((FMat.mapFunctorCoreMonoidal φ).associativity X.toFMat Y.toFMat Z.toFMat)
  left_unitality X := forget.map_injective
    ((FMat.mapFunctorCoreMonoidal φ).left_unitality X.toFMat)
  right_unitality X := forget.map_injective
    ((FMat.mapFunctorCoreMonoidal φ).right_unitality X.toFMat)

noncomputable instance : (mapFunctor φ).Monoidal := (mapFunctorCoreMonoidal φ).toMonoidal

instance : (mapFunctor φ).Additive where
  map_add {_ _ f g} := hom_ext fun a b => map_add φ (f.1 a b) (g.1 a b)

instance : (mapFunctor φ).EssSurj where
  mem_essImage Y := ⟨⟨Y.ι, Y.deg⟩, ⟨Iso.refl _⟩⟩

theorem mapFunctor_map_smul {X Y : GMat R} (c : R) (f : X ⟶ Y) :
    (mapFunctor φ).map (c • f) = φ c • (mapFunctor φ).map f :=
  hom_ext fun a b => map_mul φ c (f.1 a b)

open Classical in
theorem mapFunctor_full (hφ : Function.Surjective φ) : (mapFunctor φ).Full where
  map_surjective {X Y} g :=
    ⟨⟨fun a b => if X.deg a = Y.deg b then Function.surjInv hφ (g.1 a b) else 0,
      fun a b h => if_neg h⟩, hom_ext fun a b => by
        show φ (if X.deg a = Y.deg b then Function.surjInv hφ (g.1 a b) else 0) = g.1 a b
        split_ifs with h
        · exact Function.surjInv_eq hφ (g.1 a b)
        · rw [map_zero, g.2 a b h]⟩

end Map

end GMat

section Witt

open FMat

variable (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharP k p] [PerfectRing k p]

/-- The kernel of `W(k) → k` is `(p)` (`k` perfect). -/
theorem exists_eq_p_mul {x : WittVector p k} (hx : WittVector.constantCoeff x = 0) :
    ∃ y, x = (p : WittVector p k) * y := by
  by_cases h0 : x = 0
  · exact ⟨0, by rw [h0, mul_zero]⟩
  obtain ⟨m, b, hb, rfl⟩ := WittVector.exists_eq_pow_p_mul x h0
  cases m with
  | zero =>
    rw [pow_zero, one_mul, WittVector.constantCoeff_apply] at hx
    exact absurd hx hb
  | succ m => exact ⟨(p : WittVector p k) ^ m * b, by ring⟩

omit [CharP k p] [PerfectRing k p] in
theorem constantCoeff_surjective :
    Function.Surjective (WittVector.constantCoeff : WittVector p k →+* k) := fun a =>
  ⟨WittVector.teichmuller p a, by
    rw [WittVector.constantCoeff_apply, WittVector.teichmuller_coeff_zero]⟩

/-- The lifting of `Vec_k` to the Witt vectors: `Vec_{W(k)}` (finite free `W(k)`-modules) with
reduction mod `p`, `M ↦ k ⊗_{W(k)} M`, on matrices entrywise `W(k) → k`. -/
noncomputable def vecLift : WittVectorLift p k (FMat k) (FMat (WittVector p k)) where
  fusion := vecFusion (WittVector p k)
  reduction := mapFunctor WittVector.constantCoeff
  map_smul c f := mapFunctor_map_smul _ c f
  full := mapFunctor_full _ (constantCoeff_surjective p k)
  map_eq_zero_iff {X Y} f := by
    constructor
    · intro h
      have hf : ∀ a b, WittVector.constantCoeff (f a b) = 0 := fun a b => by
        rw [← mapFunctor_map_apply, h]
        rfl
      refine ⟨fun a b => Classical.choose (exists_eq_p_mul p k (hf a b)), ?_⟩
      refine FMat.hom_ext fun a b => ?_
      exact Classical.choose_spec (exists_eq_p_mul p k (hf a b))
    · rintro ⟨g, rfl⟩
      rw [mapFunctor_map_smul, map_natCast, CharP.cast_eq_zero, zero_smul]

variable (R : Type) [CommRing R] in
/-- The identity tensor functor of `Vec_R`. -/
noncomputable abbrev idTensorFunctor : TensorFunctorOver R (FMat R) (FMat R) := ⟨𝟭 _⟩

/-- The identity tensor functor of `Vec_k` lifts to the identity tensor functor of `Vec_{W(k)}`
along `vecLift`. -/
noncomputable def vecLiftId :
    (idTensorFunctor k).WittVectorLift (vecLift p k) (vecLift p k) where
  lift := idTensorFunctor (WittVector p k)
  iso := Functor.leftUnitor _ ≪≫ (Functor.rightUnitor _).symm
  isMonoidal := by
    dsimp only [Iso.trans_hom, Iso.symm_hom]
    infer_instance

omit [Fact p.Prime] [CharP k p] [PerfectRing k p] in
theorem ε_fmapFunctor {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) :
    Functor.LaxMonoidal.ε (FMat.mapFunctor φ) = 𝟙 _ :=
  FMat.perm_id _

omit [Fact p.Prime] [CharP k p] [PerfectRing k p] in
theorem μ_fmapFunctor {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) (X Y : FMat R) :
    Functor.LaxMonoidal.μ (FMat.mapFunctor φ) X Y = 𝟙 _ :=
  FMat.perm_id _

omit [Fact p.Prime] [CharP k p] [PerfectRing k p] in
theorem ε_gmapFunctor {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) :
    Functor.LaxMonoidal.ε (GMat.mapFunctor φ) = 𝟙 _ :=
  GMat.forget.map_injective (FMat.perm_id _)

omit [Fact p.Prime] [CharP k p] [PerfectRing k p] in
theorem μ_gmapFunctor {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) (X Y : GMat R) :
    Functor.LaxMonoidal.μ (GMat.mapFunctor φ) X Y = 𝟙 _ :=
  GMat.forget.map_injective (FMat.perm_id _)

omit [Fact p.Prime] [CharP k p] [PerfectRing k p] in
theorem ε_forget {R : Type} [CommRing R] :
    Functor.LaxMonoidal.ε (GMat.forget : GMat R ⥤ FMat R) = 𝟙 _ := rfl

omit [Fact p.Prime] [CharP k p] [PerfectRing k p] in
theorem μ_forget {R : Type} [CommRing R] (X Y : GMat R) :
    Functor.LaxMonoidal.μ (GMat.forget : GMat R ⥤ FMat R) X Y = 𝟙 _ := rfl

/-- The lifting of `Vec_{ℤ/2}` over `k` to the Witt vectors: `Vec_{ℤ/2}` over `W(k)` with
reduction mod `p` on the matrix entries, the degrees kept. -/
noncomputable def gvecLift : WittVectorLift p k (GMat k) (GMat (WittVector p k)) where
  fusion := GMat.fusion (WittVector p k)
  reduction := GMat.mapFunctor WittVector.constantCoeff
  map_smul c f := GMat.mapFunctor_map_smul _ c f
  full := GMat.mapFunctor_full _ (constantCoeff_surjective p k)
  map_eq_zero_iff {X Y} f := by
    classical
    constructor
    · intro h
      have hf : ∀ a b, WittVector.constantCoeff (f.1 a b) = 0 := fun a b =>
        congrFun (congrFun (congrArg Subtype.val h) a) b
      refine ⟨⟨fun a b => if X.deg a = Y.deg b then
        Classical.choose (exists_eq_p_mul p k (hf a b)) else 0, fun a b h => if_neg h⟩,
        GMat.hom_ext fun a b => ?_⟩
      show f.1 a b = (p : WittVector p k) * (if X.deg a = Y.deg b then
        Classical.choose (exists_eq_p_mul p k (hf a b)) else 0)
      split_ifs with hd
      · exact Classical.choose_spec (exists_eq_p_mul p k (hf a b))
      · rw [mul_zero, f.2 a b hd]
    · rintro ⟨g, rfl⟩
      rw [GMat.mapFunctor_map_smul, map_natCast, CharP.cast_eq_zero, zero_smul]

variable (R : Type) [CommRing R] in
/-- The fibre functor `Vec_{ℤ/2} ⥤ Vec` over `R`: forget the grading. -/
noncomputable abbrev forgetGrading : TensorFunctorOver R (GMat R) (FMat R) := ⟨GMat.forget⟩

/-- The fibre functor of `Vec_{ℤ/2}` over `k` lifts to the fibre functor over `W(k)`, along
`gvecLift` and `vecLift`: reducing the entries commutes with forgetting the grading. -/
noncomputable def forgetGradingLift :
    (forgetGrading k).WittVectorLift (gvecLift p k) (vecLift p k) where
  lift := forgetGrading (WittVector p k)
  iso := NatIso.ofComponents (fun _ => Iso.refl _) fun _ => by
    erw [Category.comp_id, Category.id_comp]
    rfl
  isMonoidal :=
    { unit := by
        simp only [Functor.LaxMonoidal.comp_ε]
        repeat
          first
          | erw [ε_forget]
          | erw [ε_fmapFunctor]
          | erw [ε_gmapFunctor]
          | erw [CategoryTheory.Functor.map_id]
          | erw [id_tensorHom_id]
          | erw [Category.id_comp]
          | erw [Category.comp_id]
        rfl

      tensor X Y := by
        simp only [Functor.LaxMonoidal.comp_μ]
        repeat
          first
          | erw [μ_forget]
          | erw [μ_fmapFunctor]
          | erw [ε_gmapFunctor]
          | erw [μ_gmapFunctor]
          | erw [CategoryTheory.Functor.map_id]
          | erw [id_tensorHom_id]
          | erw [Category.id_comp]
          | erw [Category.comp_id] }

end Witt

section Regular

open MonoidalLeftAction

variable {R : Type} [CommRing R] {C : Type*} [Category C] [Preadditive C] [Linear R C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear R C] [RigidCategory C]
  [HasFiniteBiproducts C]

/-- The regular module category: a fusion category over `R` acting on itself by `⊗`, with the
simple objects of the fusion category as simples; `⊗` is `R`-bilinear (`IsLinearLeftAction`). -/
def regularModule (F : FusionCategoryOver R C) : ModuleCategoryOver R C C where
  isLinearLeftAction :=
    { add_actionHomLeft := fun f g _ => MonoidalPreadditive.add_whiskerRight f g
      smul_actionHomLeft := fun c {_ _} f X => MonoidalLinear.smul_whiskerRight c f X
      actionHomRight_add := fun _ _ _ f g => MonoidalPreadditive.whiskerLeft_add f g
      actionHomRight_smul := fun c X _ _ f => MonoidalLinear.whiskerLeft_smul X c f }
  ι := F.ι
  N := F.X
  bijective_smul_id := F.bijective_smul_id
  subsingleton_hom := F.subsingleton_hom
  exists_iso_biproduct := F.exists_iso_biproduct

end Regular

section RegularLift

open MonoidalLeftAction

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [CharP k p] [PerfectRing k p]
  {C : Type*} [Category C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  {C' : Type*} [Category C'] [Preadditive C'] [Linear (WittVector p k) C']
  [MonoidalCategory C'] [MonoidalPreadditive C'] [MonoidalLinear (WittVector p k) C']
  [RigidCategory C'] [HasFiniteBiproducts C']

/-- A lifting of a fusion category is a lifting of its regular module category, with the
identification `red(X ⊗ N) ≅ red X ⊗ red N` of the monoidal structure of the reduction. -/
noncomputable def regularModuleLift (L : WittVectorLift p k C C') :
    ModuleCategoryOver.WittVectorLift L C C' where
  module := regularModule L.fusion
  reduction := L.reduction
  map_smul := L.map_smul
  map_eq_zero_iff := L.map_eq_zero_iff
  actionIso X N := (Functor.Monoidal.μIso L.reduction X N).symm
  actionIso_hom_naturality_left f N :=
    (Functor.OplaxMonoidal.δ_natural_left L.reduction f N).symm
  actionIso_hom_naturality_right X {_ _} g :=
    (Functor.OplaxMonoidal.δ_natural_right L.reduction X g).symm
  actionIso_hom_assoc X Y N := Functor.OplaxMonoidal.associativity L.reduction X Y N
  actionIso_hom_unit N := (Functor.OplaxMonoidal.left_unitality_hom L.reduction N).symm

end RegularLift

/-- `Vec_{ℤ/2}` over `W(𝔽₂) = ℤ₂`: `ℤ/2`-graded finite free `ℤ₂`-modules, a fusion category over
`ℤ₂` with the two simple objects `ℤ₂` in degree `0` and in degree `1` (`Hom` between them zero).
Catalogue: qt-def-fusion-category-over-a-commutative-ring. -/
noncomputable def fusionCategoryOverWittZModTwo :
    FusionCategoryOver (WittVector 2 (ZMod 2)) (GMat (WittVector 2 (ZMod 2))) :=
  GMat.fusion (WittVector 2 (ZMod 2))

/-- The fibre functor `Rep(ℤ/2) ⥤ Vec` over `ℚ`: forget the action.
Catalogue: qt-def-tensor-functor-between-fusion-categories-over-a-commutative. -/
noncomputable def forgetTensorFunctor :
    TensorFunctorOver ℚ (FDRep ℚ (Multiplicative (ZMod 2))) (FGModuleCat ℚ) :=
  ⟨Action.forget _ _⟩

/-- The lifting of `Vec_{ℤ/2}` over `𝔽₂` to `W(𝔽₂) = ℤ₂`: `Vec_{ℤ/2}` over `ℤ₂` with reduction
mod `2` on the matrix entries.
Catalogue: qt-def-lifting-to-characteristic-zero-witt-vectors. -/
noncomputable def wittVectorLiftZModTwo :
    WittVectorLift 2 (ZMod 2) (GMat (ZMod 2)) (GMat (WittVector 2 (ZMod 2))) :=
  gvecLift 2 (ZMod 2)

/-- The lifting of the fibre functor `Vec_{ℤ/2} ⥤ Vec` over `𝔽₂` (forget the grading) to the
fibre functor over `ℤ₂`, along `wittVectorLiftZModTwo` and the lifting of `Vec_{𝔽₂}` to `Vec_{ℤ₂}`.
Catalogue: qt-def-lifting-to-characteristic-zero-witt-vectors. -/
noncomputable def tensorFunctorWittVectorLiftZModTwo :
    (forgetGrading (ZMod 2)).WittVectorLift wittVectorLiftZModTwo (vecLift 2 (ZMod 2)) :=
  forgetGradingLift 2 (ZMod 2)

/-- `Vec_{ℤ/2}` over `ℤ₂` as a module category over itself (the regular module category), with
the two simple objects of degree `0` and `1`.
Catalogue: qt-def-lifting-to-characteristic-zero-witt-vectors. -/
noncomputable def moduleCategoryOverWittZModTwo :
    ModuleCategoryOver (WittVector 2 (ZMod 2)) (GMat (WittVector 2 (ZMod 2)))
      (GMat (WittVector 2 (ZMod 2))) :=
  regularModule fusionCategoryOverWittZModTwo

/-- The lifting of the regular module category `Vec_{ℤ/2}` over `𝔽₂` to the regular module
category over `ℤ₂`, along `wittVectorLiftZModTwo`.
Catalogue: qt-def-lifting-to-characteristic-zero-witt-vectors. -/
noncomputable def moduleWittVectorLiftZModTwo :
    ModuleCategoryOver.WittVectorLift wittVectorLiftZModTwo (GMat (ZMod 2))
      (GMat (WittVector 2 (ZMod 2))) :=
  regularModuleLift wittVectorLiftZModTwo

end QT.Witnesses.CategoryTheory.Monoidal.Fusion.Lifting
