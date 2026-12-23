import Canon.Other.Proofs.Lemmas.Category.UnitGenerated.Vect
import Canon.Other.Proofs.HigherCategory.BraidedMorita.Product
import Canon.PrTensor.Presentation.Proofs.Model.TensorTransport

/-!
# The code of vector spaces as a symmetric monoidal category

The code of the category of all vector spaces is symmetric monoidal, and morphisms out of its unit
serve as elements: they form the vector space that an object decodes to, every linear map of
elements is that of one morphism, and the elements of a tensor product are the tensors of elements.

## Main definitions

* `BraidedDualizability.TensModel.UnitVect.code`: the code of vector spaces;
* `BraidedDualizability.TensModel.UnitVect.pair`: the product of two elements;
* `BraidedDualizability.TensModel.UnitVect.homEquiv`: morphisms are the linear maps of elements.
-/

noncomputable section

open CategoryTheory MonoidalCategory TensorProduct

namespace BraidedDualizability.TensModel

open Canon

universe u

namespace UnitVect

variable (k : Type u) [Field k]

/-- The code of vector spaces. -/
abbrev code : PrCode k := TensorCat.code (BraidedTensorCat.vect k).toTensorCat

/-- The code of vector spaces decodes to vector spaces. -/
abbrev decode : (code k).Obj ⥤ ModuleCat.{u} k :=
  TensorCat.decode (BraidedTensorCat.vect k).toTensorCat

/-- Decoding is monoidal. -/
instance : (decode k).Monoidal :=
  inferInstanceAs (TensorCat.decode (BraidedTensorCat.vect k).toTensorCat).Monoidal

/-- Decoding is an equivalence. -/
instance : (decode k).IsEquivalence :=
  inferInstanceAs (TensorCat.decode (BraidedTensorCat.vect k).toTensorCat).IsEquivalence

/-- Decoding is additive. -/
instance : (decode k).Additive :=
  inferInstanceAs (TensorCat.decode (BraidedTensorCat.vect k).toTensorCat).Additive

/-- Decoding is linear. -/
instance : (decode k).Linear k :=
  inferInstanceAs ((TensorCat.decode (BraidedTensorCat.vect k).toTensorCat).Linear k)

/-- The code of vector spaces is symmetric monoidal. -/
instance symmetric : SymmetricCategory (code k).Obj :=
  SymmetricCategory.ofFullyFaithful (decode k)

variable {k}

/-- An element of an object: a morphism out of the unit. -/
abbrev Elem (X : (code k).Obj) : Type u := 𝟙_ (code k).Obj ⟶ X

/-- The elements of an object are the vectors of the space that it decodes to. -/
def elemEquiv (X : (code k).Obj) : Elem X ≃ₗ[k] (decode k).obj X :=
  LinearEquiv.ofBijective ((decode k).mapLinearMap k)
      ⟨(decode k).map_injective, (decode k).map_surjective⟩ ≪≫ₗ
    CategoryTheory.Linear.homCongr k (Functor.Monoidal.εIso (decode k)).symm (Iso.refl _) ≪≫ₗ
      ModuleCat.homLinearEquiv (S := k) ≪≫ₗ LinearMap.ringLmapEquivSelf k k _

/-- The vector of an element is its decoding at the unit. -/
theorem elemEquiv_apply {X : (code k).Obj} (x : Elem X) :
    elemEquiv X x = ((decode k).map x).hom ((Functor.LaxMonoidal.ε (decode k)).hom (1 : k)) := by
  simp [elemEquiv, CategoryTheory.Linear.homCongr, ModuleCat.homLinearEquiv,
    LinearMap.ringLmapEquivSelf]
  rfl

/-- The vector of a composite is the image of the vector. -/
theorem elemEquiv_comp {X Y : (code k).Obj} (x : Elem X) (f : X ⟶ Y) :
    elemEquiv Y (x ≫ f) = ((decode k).map f).hom (elemEquiv X x) := by
  rw [elemEquiv_apply, elemEquiv_apply, Functor.map_comp]
  rfl

/-- The unit has scalar endomorphisms only. -/
theorem bijective_smul_id :
    Function.Bijective fun c : k ↦ c • 𝟙 (𝟙_ (code k).Obj) := by
  let e := elemEquiv (𝟙_ (code k).Obj) ≪≫ₗ
    (Functor.Monoidal.εIso (decode k)).toLinearEquiv.symm
  have he : e (𝟙 _) = (1 : k) := by
    change (Functor.OplaxMonoidal.η (decode k)).hom (elemEquiv _ (𝟙 _)) = 1
    rw [elemEquiv_apply, CategoryTheory.Functor.map_id]
    exact LinearMap.congr_fun (congrArg (·.hom) (Functor.Monoidal.ε_η (decode k))) (1 : k)
  refine ⟨fun c d h ↦ ?_, fun g ↦ ⟨e g, e.injective ?_⟩⟩
  · have := congrArg e h
    simpa [he] using this
  · simp [he]

/-- Morphisms are the linear maps of elements. -/
def homEquiv (X Y : (code k).Obj) : (X ⟶ Y) ≃ₗ[k] (Elem X →ₗ[k] Elem Y) :=
  LinearEquiv.ofBijective ((decode k).mapLinearMap k)
      ⟨(decode k).map_injective, (decode k).map_surjective⟩ ≪≫ₗ
    ModuleCat.homLinearEquiv (S := k) ≪≫ₗ
      ((elemEquiv X).symm.arrowCongr (elemEquiv Y).symm)

/-- The linear map of a morphism composes elements with it. -/
@[simp]
theorem homEquiv_apply {X Y : (code k).Obj} (f : X ⟶ Y) (x : Elem X) :
    homEquiv X Y f x = x ≫ f :=
  (elemEquiv Y).injective (by
    rw [elemEquiv_comp]
    simp [homEquiv, ModuleCat.homLinearEquiv]
    rfl)

/-- The morphism of a linear map of elements has its values. -/
@[simp]
theorem comp_homEquiv_symm {X Y : (code k).Obj} (φ : Elem X →ₗ[k] Elem Y) (x : Elem X) :
    x ≫ (homEquiv X Y).symm φ = φ x := by
  rw [← homEquiv_apply, LinearEquiv.apply_symm_apply]

/-- Morphisms are known by their values on elements. -/
theorem hom_ext {X Y : (code k).Obj} {f g : X ⟶ Y}
    (h : ∀ x : Elem X, x ≫ f = x ≫ g) : f = g :=
  (homEquiv X Y).injective (LinearMap.ext fun x ↦ by simpa using h x)

/-- The product of two elements. -/
def pair {X Y : (code k).Obj} (x : Elem X) (y : Elem Y) : Elem (X ⊗ Y) :=
  (λ_ (𝟙_ _)).inv ≫ (x ⊗ₘ y)

/-- The product of elements is the product of morphisms out of the unit. -/
theorem pair_eq {X Y : (code k).Obj} (x : Elem X) (y : Elem Y) :
    sectionProduct (k := k) X Y (x ⊗ₜ y) = pair x y :=
  rfl

/-- The vector of a product of elements is their tensor. -/
theorem elemEquiv_pair {X Y : (code k).Obj} (x : Elem X) (y : Elem Y) :
    elemEquiv (X ⊗ Y) (pair x y) =
      (Functor.LaxMonoidal.μ (decode k) X Y).hom (elemEquiv X x ⊗ₜ[k] elemEquiv Y y) := by
  have h : Functor.LaxMonoidal.ε (decode k) ≫ (decode k).map (pair x y) =
      (λ_ (𝟙_ (ModuleCat.{u} k))).inv ≫
        ((Functor.LaxMonoidal.ε (decode k) ≫ (decode k).map x) ⊗ₘ
          (Functor.LaxMonoidal.ε (decode k) ≫ (decode k).map y)) ≫
        Functor.LaxMonoidal.μ (decode k) X Y := by
    rw [← tensorHom_comp_tensorHom, Category.assoc, Functor.LaxMonoidal.μ_natural, pair,
      Functor.map_comp, Functor.Monoidal.map_leftUnitor_inv]
    simp only [Category.assoc]
    rw [leftUnitor_inv_naturality_assoc]
    simp [tensorHom_def_assoc, unitors_equal, unitors_inv_equal]
  rw [elemEquiv_apply, elemEquiv_apply, elemEquiv_apply]
  exact LinearMap.congr_fun (congrArg (·.hom) h) (1 : k)

/-- Products of elements are additive in the first one. -/
@[simp]
theorem pair_add_left {X Y : (code k).Obj} (x x' : Elem X) (y : Elem Y) :
    pair (x + x') y = pair x y + pair x' y := by
  rw [← pair_eq, ← pair_eq, ← pair_eq, add_tmul, map_add]

/-- Products of elements are additive in the second one. -/
@[simp]
theorem pair_add_right {X Y : (code k).Obj} (x : Elem X) (y y' : Elem Y) :
    pair x (y + y') = pair x y + pair x y' := by
  rw [← pair_eq, ← pair_eq, ← pair_eq, tmul_add, map_add]

/-- Products of elements are homogeneous in the first one. -/
@[simp]
theorem pair_smul_left {X Y : (code k).Obj} (c : k) (x : Elem X) (y : Elem Y) :
    pair (c • x) y = c • pair x y := by
  rw [← pair_eq, ← pair_eq, ← map_smul, smul_tmul']

/-- Products of elements are homogeneous in the second one. -/
@[simp]
theorem pair_smul_right {X Y : (code k).Obj} (c : k) (x : Elem X) (y : Elem Y) :
    pair x (c • y) = c • pair x y := by
  rw [← pair_eq, ← pair_eq, ← map_smul, tmul_smul]

/-- A tensor product of morphisms on a product of elements. -/
theorem pair_tensorHom {X X' Y Y' : (code k).Obj} (x : Elem X) (y : Elem Y) (f : X ⟶ X')
    (g : Y ⟶ Y') : pair x y ≫ (f ⊗ₘ g) = pair (x ≫ f) (y ≫ g) := by
  simp [pair, tensorHom_comp_tensorHom]

/-- A morphism whiskered on the right, on a product of elements. -/
@[simp]
theorem pair_whiskerRight {X X' Y : (code k).Obj} (x : Elem X) (y : Elem Y) (f : X ⟶ X') :
    pair x y ≫ f ▷ Y = pair (x ≫ f) y := by
  simp [← tensorHom_id, pair_tensorHom]

/-- A morphism whiskered on the left, on a product of elements. -/
@[reassoc (attr := simp)]
theorem pair_whiskerLeft {X Y Y' : (code k).Obj} (x : Elem X) (y : Elem Y) (g : Y ⟶ Y') :
    pair x y ≫ X ◁ g = pair x (y ≫ g) := by
  simp [← id_tensorHom, pair_tensorHom]

/-- The associator on a product of elements. -/
@[reassoc (attr := simp)]
theorem pair_associator {X Y Z : (code k).Obj} (x : Elem X) (y : Elem Y) (z : Elem Z) :
    pair (pair x y) z ≫ (α_ X Y Z).hom = pair x (pair y z) :=
  sectionProduct_assoc (k := k) x y z

/-- The inverse associator on a product of elements. -/
@[simp]
theorem pair_associator_inv {X Y Z : (code k).Obj} (x : Elem X) (y : Elem Y) (z : Elem Z) :
    pair x (pair y z) ≫ (α_ X Y Z).inv = pair (pair x y) z := by
  rw [← cancel_mono (α_ X Y Z).hom, Category.assoc, Iso.inv_hom_id, Category.comp_id,
    pair_associator]

/-- The braiding exchanges the factors of a product of elements. -/
@[reassoc (attr := simp)]
theorem pair_braiding {X Y : (code k).Obj} (x : Elem X) (y : Elem Y) :
    pair x y ≫ (β_ X Y).hom = pair y x := by
  simp only [pair, Category.assoc, BraidedCategory.braiding_naturality]
  rw [braiding_tensorUnit_left, Category.assoc, Iso.inv_hom_id_assoc, unitors_inv_equal]

/-- The left unitor on a product with the identity element. -/
@[simp]
theorem pair_leftUnitor {X : (code k).Obj} (x : Elem X) :
    pair (𝟙 _) x ≫ (λ_ X).hom = x := by
  simp [pair]

/-- The right unitor on a product with the identity element. -/
@[simp]
theorem pair_rightUnitor {X : (code k).Obj} (x : Elem X) :
    pair x (𝟙 _) ≫ (ρ_ X).hom = x := by
  simp [pair, unitors_inv_equal]

/-- Elements of a product are combinations of products of elements, in one way. -/
theorem bijective_pair (X Y : (code k).Obj) :
    Function.Bijective (sectionProduct (k := k) X Y) := by
  let e : Elem X ⊗[k] Elem Y ≃ₗ[k] Elem (X ⊗ Y) :=
    TensorProduct.congr (elemEquiv X) (elemEquiv Y) ≪≫ₗ
      (Functor.Monoidal.μIso (decode k) X Y).toLinearEquiv ≪≫ₗ (elemEquiv (X ⊗ Y)).symm
  have h : sectionProduct (k := k) X Y = e.toLinearMap := TensorProduct.ext' fun x y ↦
    (elemEquiv (X ⊗ Y)).injective (by
      rw [pair_eq, elemEquiv_pair]
      simp [e]
      rfl)
  rw [h]
  exact e.bijective

/-- Morphisms out of a product are known by their values on products of elements. -/
theorem tensor_hom_ext {X Y Z : (code k).Obj} {f g : X ⊗ Y ⟶ Z}
    (h : ∀ (x : Elem X) (y : Elem Y), pair x y ≫ f = pair x y ≫ g) : f = g := by
  refine hom_ext fun v ↦ ?_
  obtain ⟨t, rfl⟩ := (bijective_pair X Y).2 v
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => simp [ha, hb]
  | tmul x y => exact h x y

/-- The exchange of middle factors on products of elements. -/
@[reassoc (attr := simp)]
theorem pair_tensorμ {A B C D : (code k).Obj} (a : Elem A) (b : Elem B) (c : Elem C)
    (d : Elem D) :
    pair (pair a b) (pair c d) ≫ tensorμ A B C D = pair (pair a c) (pair b d) := by
  simp [tensorμ]

end UnitVect

end BraidedDualizability.TensModel

end
