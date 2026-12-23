/-
Tests for tensor categories and braided tensor categories in the presentable setting as
bundled objects, for the braiding reverse, for the category of vector spaces and for
presentations of products.
-/
import Canon.PrTensor.Cells
import Canon.PrTensor.DeligneKelly.Sanity
import Canon.PrTensor.IndCompletion.Sanity
import Canon.Lemmas.Supplements.PrTensor.CyclicBraiding
import Canon.Lemmas.FurtherNotions.KellyProduct.TensorCategory
import Canon.Lemmas.FurtherNotions.PrTensor.RepProduct
import Canon.Lemmas.PrTensor.Basic
import Canon.Lemmas.PrTensor.CentralFunctor
import Canon.Lemmas.PrTensor.CompactProjective
import Canon.Lemmas.PrTensor.FamilyTensor
import Canon.Lemmas.PrTensor.ProductUnique
import Canon.Lemmas.PrTensor.ReverseMonoidal
import Canon.Lemmas.PrTensor.TwistedRep
import Canon.Lemmas.PrTensor.UnitFunctor
import Canon.Lemmas.TensorCat.ProdBraided
import Canon.TensorCat.TC.Vect

/-!
# Tests for bundled (braided) tensor categories and their products

* Tensor categories: the representations of a monoid on vector spaces form one; the
  finite-dimensional vector spaces do not, even up to equivalence. The tensor product with a
  zero object is a zero object, and the tensor product distributes over small coproducts in
  each variable.
* The multiplication opposite: the same linear category with the tensor product in the other
  order is again a tensor category; its associativity constraint is the inverse one and its
  unit constraints are exchanged; taking it twice gives the tensor category back; it is
  monoidally equivalent to the monoidal opposite of the category, and for a braided tensor
  category to the category itself.
* Braided tensor categories and the braiding reverse: the representations of the Klein
  four-group carry a braiding that is not symmetric; the braiding reverse has the same
  underlying tensor category and the inverse braidings, reversing twice gives the category
  back, and the braiding reverse is the category itself exactly when the braiding is
  symmetric; some braided tensor category over the complex numbers is not even equivalent to its
  braiding reverse; the canonical functors from a braided tensor category and from its braiding
  reverse to the Drinfeld centre assemble into a braided functor of two variables.
* Vector spaces: the unit object is the ground field, the tensor product is the one over the
  field, the braiding is the flip, every object is a coproduct of copies of the unit, and
  some object has no dual.
* Products: any two (braided) tensor categories have a product; the external tensor product
  presents the representations of `G × H` as the product of the representations of `G` and of
  `H`; the tensor product presents the vector spaces as the product of two copies of
  themselves, and `(V, x) ↦ V ⊗ x` presents the representations of a monoid as the product
  of the vector spaces with these representations, also with the twisted braiding of the Klein
  four-group; products are unique up to an equivalence compatible with the functors, which
  is monoidal, and braided for braided tensor categories, so that the tensor product and the
  braiding of all objects of a product are determined, and conversely a presentation may be
  transported along such an equivalence; products are symmetric in the two
  factors; the factors of a product of braided tensor categories centralize each other, and
  a product of symmetric braided tensor categories is symmetric; the representations of a
  group of order two are not a product of two copies of the vector spaces, and no product of
  the vector spaces with the twisted representations of the Klein four-group is symmetric.
* The unit law: every braided tensor category is a product of the vector spaces with itself,
  on either side, and every such product is equivalent to it; its braiding reverse need not be such
  a product.
* Families: the families of objects of a (braided) tensor category indexed by a small type,
  with the tensor product and the braiding computed degree by degree, form a (braided) tensor
  category; products commute with families in a factor, so that the doubly indexed families
  `(V i ⊗ W j)` of vector spaces are a product of the families indexed by `I` and by `J`,
  neither of which is the unit when `I` and `J` have two distinct elements. The unit object of
  the pairs of vector spaces is not simple, so nothing is asked of the unit object.
-/

namespace PrTensor

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorProduct

universe u

variable {k : Type u} [Field k]

/-! ### Tensor categories -/

variable (k) in
/-- The representations of a monoid `G` on vector spaces, with the tensor product of
representations, as a tensor category in the presentable setting. -/
noncomputable def TensCat.rep (G : Type) [Monoid G] : TensCat k where
  carrier := Action (ModuleCat.{u} k) G
  isPrTensor := PrTensorLemmas.isPrTensor_action k G

variable (k) in
/-- The category of finite-dimensional vector spaces is not the underlying category of a
tensor category in the presentable setting, even up to equivalence: it is not cocomplete. -/
theorem TensCat.not_equivalence_fgModuleCat :
    ¬ ∃ C : TensCat k, Nonempty (C.carrier ≌ FGModuleCat.{u} k) := by
  rintro ⟨C, ⟨e⟩⟩
  have := C.isPrTensor.locallyPresentable
  exact PrTensorLemmas.not_isLocallyPresentable_fgModuleCat k e.isLocallyPresentable

/-- The tensor product of a tensor category in the presentable setting is cocontinuous and
linear in each variable. -/
theorem TensCat.isCocontinuousBilinear_curriedTensor (C : TensCat k) :
    IsCocontinuousBilinear k (curriedTensor C.carrier) :=
  C.isPrTensor.isCocontinuousBilinear_curriedTensor

/-- In a tensor category in the presentable setting the tensor product with a zero object,
on either side, is a zero object. -/
theorem TensCat.isZero_tensorObj (C : TensCat k) {z : C.carrier} (hz : IsZero z)
    (x : C.carrier) : IsZero (x ⊗ z) ∧ IsZero (z ⊗ x) := by
  have := C.isPrTensor.monoidalPreadditiveB
  have h0 : 𝟙 z = 0 := hz.eq_of_src _ _
  constructor
  · exact (IsZero.iff_id_eq_zero _).2
      (by rw [← whiskerLeft_id, h0, MonoidalPreadditive.whiskerLeft_zero])
  · exact (IsZero.iff_id_eq_zero _).2
      (by rw [← id_whiskerRight, h0, MonoidalPreadditive.zero_whiskerRight])

/-- In a tensor category in the presentable setting the tensor product distributes over
small coproducts in each variable: if the morphisms `ι i : y i ⟶ s` present `s` as a
coproduct of a small family of objects `y i`, then the morphisms `x ◁ ι i` present `x ⊗ s`
as a coproduct of the objects `x ⊗ y i`, and the morphisms `ι i ▷ x` present `s ⊗ x` as a
coproduct of the objects `y i ⊗ x`. -/
theorem TensCat.nonempty_isColimit_cofan_tensor (C : TensCat k) (x : C.carrier) {I : Type u}
    {y : I → C.carrier} {s : C.carrier} (ι : ∀ i, y i ⟶ s) (h : IsColimit (Cofan.mk s ι)) :
    Nonempty (IsColimit (Cofan.mk (x ⊗ s) fun i => x ◁ ι i)) ∧
      Nonempty (IsColimit (Cofan.mk (s ⊗ x) fun i => ι i ▷ x)) := by
  have hl := C.isPrTensor.preservesColimits_tensorLeft x
  have hr := C.isPrTensor.preservesColimits_tensorRight x
  exact ⟨⟨isColimitCofanMkObjOfIsColimit (tensorLeft x) y ι h⟩,
    ⟨isColimitCofanMkObjOfIsColimit (tensorRight x) y ι h⟩⟩

/-! ### The multiplication opposite -/

/-- The multiplication opposite of a tensor category in the presentable setting: the same
linear category with the tensor product `x ⊗ y` replaced by `y ⊗ x`, the associativity
constraint replaced by its inverse and the two unit constraints exchanged. -/
noncomputable def TensCat.mop (C : TensCat k) : TensCat k where
  carrier := C.carrier
  monoidal := PrTensorLemmas.reverseMonoidal C.carrier
  isPrTensor := PrTensorLemmas.isPrTensor_reverseMonoidal k C.isPrTensor

/-- The identity functor from a tensor category to its multiplication opposite: an object or
a morphism of `C`, regarded in the multiplication opposite. -/
def TensCat.toMop (C : TensCat k) : C.carrier ⥤ C.mop.carrier :=
  𝟭 C.carrier

/-- The tensor product of the multiplication opposite is the tensor product in the other
order. -/
theorem TensCat.toMop_tensorObj (C : TensCat k) (x y : C.carrier) :
    C.toMop.obj x ⊗ C.toMop.obj y = C.toMop.obj (y ⊗ x) :=
  rfl

/-- The unit object of the multiplication opposite is the unit object. -/
theorem TensCat.toMop_tensorUnit (C : TensCat k) :
    𝟙_ C.mop.carrier = C.toMop.obj (𝟙_ C.carrier) :=
  rfl

/-- The tensor product of morphisms of the multiplication opposite is the tensor product in
the other order. -/
theorem TensCat.toMop_tensorHom (C : TensCat k) {x x' y y' : C.carrier} (f : x ⟶ x')
    (g : y ⟶ y') : C.toMop.map f ⊗ₘ C.toMop.map g = C.toMop.map (g ⊗ₘ f) :=
  rfl

/-- The associativity constraint of the multiplication opposite is the inverse of the
associativity constraint, at the objects in the other order. -/
theorem TensCat.toMop_associator (C : TensCat k) (x y z : C.carrier) :
    (α_ (C.toMop.obj x) (C.toMop.obj y) (C.toMop.obj z)).hom = C.toMop.map (α_ z y x).inv :=
  rfl

/-- The unit constraints of the multiplication opposite are the unit constraints of the
other side. -/
theorem TensCat.toMop_unitors (C : TensCat k) (x : C.carrier) :
    (λ_ (C.toMop.obj x)).hom = C.toMop.map (ρ_ x).hom ∧
      (ρ_ (C.toMop.obj x)).hom = C.toMop.map (λ_ x).hom :=
  ⟨rfl, rfl⟩

/-- The multiplication opposite of the multiplication opposite is the tensor category
itself. -/
theorem TensCat.mop_mop (C : TensCat k) : C.mop.mop = C :=
  rfl

/-- The multiplication opposite is the monoidal opposite: there is a monoidal equivalence
from the multiplication opposite of `C` to the monoidal opposite of the category of `C` that
is the identity on objects. -/
theorem TensCat.mop_exists_monoidal (C : TensCat k) :
    ∃ (F : C.mop.carrier ⥤ C.carrierᴹᵒᵖ) (_ : F.Monoidal), F.IsEquivalence ∧
      ∀ x : C.carrier, F.obj (C.toMop.obj x) = MonoidalOpposite.mop x :=
  ⟨mopFunctor C.carrier, PrTensorLemmas.mopFunctorMonoidal C.carrier,
    (MonoidalOpposite.mopEquiv C.carrier).isEquivalence_functor, fun _ => rfl⟩

/-- A braided tensor category is monoidally equivalent to its multiplication opposite, by a
functor that is the identity on objects. -/
theorem BrTensCat.exists_monoidal_toTensCat_mop (A : BrTensCat k) :
    ∃ (F : A.carrier ⥤ A.toTensCat.mop.carrier) (_ : F.Monoidal), F.IsEquivalence ∧
      ∀ x : A.carrier, F.obj x = A.toTensCat.toMop.obj x := by
  let e : A.toTensCat.mop.carrier ≌ A.carrierᴹᵒᵖ := MonoidalOpposite.mopEquiv A.carrier
  let m : e.functor.Monoidal := PrTensorLemmas.mopFunctorMonoidal A.carrier
  let m' : e.inverse.Monoidal := e.inverseMonoidal
  have : (mopFunctor A.carrier).IsEquivalence :=
    (MonoidalOpposite.mopEquiv A.carrier).isEquivalence_functor
  exact ⟨mopFunctor A.carrier ⋙ e.inverse, inferInstance, inferInstance, fun _ => rfl⟩

/-! ### Braided tensor categories and the braiding reverse -/

namespace BrTensCat

variable (k) in
/-- The category of finite-dimensional vector spaces is not the underlying category of a
braided tensor category in the presentable setting, even up to equivalence. -/
theorem not_equivalence_fgModuleCat :
    ¬ ∃ A : BrTensCat k, Nonempty (A.carrier ≌ FGModuleCat.{u} k) := fun ⟨A, h⟩ =>
  TensCat.not_equivalence_fgModuleCat k ⟨A.toTensCat, h⟩

/-- The braiding of a braided tensor category at two objects. -/
def braidingIso (A : BrTensCat k) (x y : A.carrier) : x ⊗ y ≅ y ⊗ x :=
  β_ x y

/-- The braiding of the braiding reverse at `x`, `y` is the inverse of the braiding of the
category at `y`, `x`. -/
theorem bop_braidingIso (A : BrTensCat k) (x y : A.carrier) :
    A.bop.braidingIso x y = (A.braidingIso y x).symm :=
  rfl

/-- The braiding reverse has the same underlying tensor category. -/
theorem toTensCat_bop (A : BrTensCat k) : A.bop.toTensCat = A.toTensCat :=
  rfl

/-- Reversing the braiding twice gives the braided tensor category back. -/
theorem bop_bop (A : BrTensCat k) : A.bop.bop = A := by
  obtain ⟨C, h⟩ := A
  rfl

/-- A braided tensor category is its own braiding reverse exactly when its braiding is
symmetric. -/
theorem bop_eq_self_iff (A : BrTensCat k) :
    A.bop = A ↔ ∀ x y : A.carrier, (β_ x y).hom ≫ (β_ y x).hom = 𝟙 (x ⊗ y) := by
  constructor
  · intro h x y
    have h₁ : A.bop.braided ≍ A.braided := by rw [h]
    have h₂ : (A.bop.braidingIso x y).hom = (β_ x y).hom :=
      congrArg (fun b : BraidedCategory A.carrier => (b.braiding x y).hom) (eq_of_heq h₁)
    rw [← h₂, bop_braidingIso]
    exact (β_ y x).inv_hom_id
  · intro h
    obtain ⟨C, hC⟩ := A
    rename_i cat pre lin mon br
    have key : ∀ X Y : C, (br.braiding Y X).inv = (br.braiding X Y).hom :=
      fun X Y => ((Iso.comp_hom_eq_id _).1 (h X Y)).symm
    have : reverseBraiding C = br := by
      cases br
      dsimp only [reverseBraiding]
      congr
      funext X Y
      exact Iso.ext (key X Y)
    change BrTensCat.mk C (braided := reverseBraiding C) hC = BrTensCat.mk C hC
    rw [this]

variable (k) in
/-- The representations of a monoid `G` on vector spaces, with the tensor product of
representations and the symmetry `x ⊗ y ↦ y ⊗ x`, as a braided tensor category in the
presentable setting. -/
noncomputable def rep (G : Type) [Monoid G] : BrTensCat k where
  carrier := Action (ModuleCat.{u} k) G
  isPrTensor := PrTensorLemmas.isPrTensor_action k G

variable (k) in
/-- The tensor category underlying the braided tensor category of representations of a
monoid is the tensor category of its representations, and its braiding is symmetric. -/
theorem toTensCat_rep (G : Type) [Monoid G] :
    (rep k G).toTensCat = TensCat.rep k G ∧
      ∀ x y : (rep k G).carrier, (β_ x y).hom ≫ (β_ y x).hom = 𝟙 (x ⊗ y) :=
  ⟨rfl, fun x y => SymmetricCategory.symmetry (C := Action (ModuleCat.{u} k) G) x y⟩

variable (k) in
/-- The representations of the Klein four-group `ℤˣ × ℤˣ` over a field in which `2` is
invertible, with the tensor product of representations and the braiding
`x ⊗ y ↦ ½(y ⊗ x + y ⊗ g x + h y ⊗ x − h y ⊗ g x)` for `g = (-1, 1)` and `h = (1, -1)`, as a
braided tensor category in the presentable setting. -/
noncomputable def klein [NeZero (2 : k)] : BrTensCat k where
  carrier := Action (ModuleCat.{u} k) (ℤˣ × ℤˣ)
  braided := PrTensorLemmas.kleinBraiding k
  isPrTensor := PrTensorLemmas.isPrTensor_action k _

/-- The braiding of the representations of the Klein four-group is the flip precomposed with
the operator `½(1 + g ⊗ 1 + 1 ⊗ h − g ⊗ h)`, for `g = (-1, 1)` and `h = (1, -1)`. -/
theorem klein_braidingIso_hom [NeZero (2 : k)] (X Y : (klein k).carrier) :
    ((klein k).braidingIso X Y).hom.hom.hom =
      (TensorProduct.comm k X.V Y.V).toLinearMap ∘ₗ ((2 : k)⁻¹ •
        ((LinearMap.id : X.V ⊗[k] Y.V →ₗ[k] X.V ⊗[k] Y.V) + (X.ρ (-1, 1)).hom.rTensor Y.V +
          (Y.ρ (1, -1)).hom.lTensor X.V - TensorProduct.map (X.ρ (-1, 1)).hom (Y.ρ (1, -1)).hom)) :=
  rfl

/-- In the representations of the Klein four-group, the double braiding of a vector on which
`(-1, 1)` acts by `-1` and `(1, -1)` trivially with a vector on which `(-1, 1)` acts trivially
and `(1, -1)` by `-1` is `-1`: the braiding is not symmetric. -/
theorem klein_braidingIso_braidingIso_tmul [NeZero (2 : k)] (X Y : (klein k).carrier)
    (x : X.V) (y : Y.V) (hx : (X.ρ (-1, 1)).hom x = -x) (hx' : (X.ρ (1, -1)).hom x = x)
    (hy : (Y.ρ (-1, 1)).hom y = y) (hy' : (Y.ρ (1, -1)).hom y = -y) :
    ((klein k).braidingIso Y X).hom.hom.hom
      (((klein k).braidingIso X Y).hom.hom.hom (x ⊗ₜ[k] y)) = -(x ⊗ₜ[k] y) :=
  PrTensorLemmas.twistedFlipₗ_twistedFlipₗ_tmul_of_neg hx hx' hy hy'

variable (k) in
/-- There is a braided tensor category in the presentable setting whose braiding is not
symmetric: the representations of the Klein four-group over a field in which `2` is
invertible, with the twisted braiding. -/
theorem exists_braiding_comp_braiding_ne_id [NeZero (2 : k)] :
    ∃ (A : BrTensCat k) (x y : A.carrier), (β_ x y).hom ≫ (β_ y x).hom ≠ 𝟙 (x ⊗ y) :=
  ⟨klein k, PrTensorLemmas.charRep (PrTensorLemmas.kleinChar₁ k),
    PrTensorLemmas.charRep (PrTensorLemmas.kleinChar₂ k),
    PrTensorLemmas.kleinBraiding_not_symmetric k⟩

/-- The canonical functor from the braiding reverse of `A` to the Drinfeld centre of `A`
sends `y` to `y` with the half-braiding `y ⊗ x ≅ x ⊗ y` inverse to the braiding of `x` with
`y` in `A`. -/
theorem bop_ofBraided_obj_β (A : BrTensCat k) (x y : A.carrier) :
    ((Center.ofBraided A.bop.carrier).obj y).2.β x = (A.braidingIso x y).symm :=
  rfl

/-- The canonical functors to the Drinfeld centre of `A` from `A`, `x ↦ (x, β_{x,-})`, and
from its braiding reverse, `y ↦ (y, β_{-,y}⁻¹)`, assemble into a functor of two variables
`(x, y) ↦ (x, β_{x,-}) ⊗ (y, β_{-,y}⁻¹)` that is braided for the braiding of `A` on the first
factor and that of the braiding reverse on the second. -/
theorem bop_isProdBraided_ofBraided_prod_ofBraided (A : BrTensCat k) :
    TensorCat.IsProdBraided (C := A.carrier) (D := A.bop.carrier)
      ((Center.ofBraided A.carrier).prod (Center.ofBraided A.bop.carrier) ⋙
        tensor (Center A.carrier)) :=
  PrTensorLemmas.isProdBraided_regularFunctor A.carrier

variable (k) in
/-- The braiding reverse of a braided tensor category in the presentable setting can be a
different braided tensor category. -/
theorem exists_bop_ne [NeZero (2 : k)] : ∃ A : BrTensCat k, A.bop ≠ A :=
  ⟨klein k, fun h => PrTensorLemmas.kleinBraiding_not_symmetric k
    (((klein k).bop_eq_self_iff).1 h (PrTensorLemmas.charRep (PrTensorLemmas.kleinChar₁ k))
      (PrTensorLemmas.charRep (PrTensorLemmas.kleinChar₂ k)))⟩

variable (k) in
/-- The braiding reverse of the representations of the Klein four-group with the twisted
braiding is a different braided tensor category. -/
theorem bop_klein_ne [NeZero (2 : k)] : (klein k).bop ≠ klein k := fun h =>
  PrTensorLemmas.kleinBraiding_not_symmetric k
    (((klein k).bop_eq_self_iff).1 h (PrTensorLemmas.charRep (PrTensorLemmas.kleinChar₁ k))
      (PrTensorLemmas.charRep (PrTensorLemmas.kleinChar₂ k)))

/-- A braided tensor category need not even be equivalent to its braiding reverse: over the complex
numbers there is a braided tensor category `A` such that no equivalence from `A` to `A.bop` has a
functor that is cocontinuous, linear and braided. -/
theorem exists_not_braided_equivalence_bop :
    ∃ A : BrTensCat ℂ, ¬ ∃ (e : A.carrier ≌ A.bop.carrier) (_ : e.functor.Braided),
      IsCocontinuousLinear ℂ e.functor :=
  have : NeZero ((3 : ℕ) : ℂ) := ⟨by norm_num⟩
  have hχ := AddChar.zmodChar_primitive_of_primitive_root 3
    (Complex.isPrimitiveRoot_exp 3 (by norm_num))
  ⟨{  carrier := Action (ModuleCat.{0} ℂ) (Multiplicative (ZMod 3))
      braided := Supplements.CyclicBraiding.braiding hχ
      isPrTensor := PrTensorLemmas.isPrTensor_action ℂ _ }, fun ⟨e, he, hadd, hlin, _⟩ =>
    (@Supplements.CyclicBraiding.isEmpty_braided_reverseBraiding ℂ _ _ hχ this e.functor
      inferInstance hadd hlin).false he⟩

/-! ### Vector spaces -/

variable (k) in
/-- The unit object of the braided tensor category of vector spaces is the ground field. -/
theorem vect_unit : 𝟙_ (vect k).carrier = ModuleCat.of k k :=
  rfl

variable (k) in
/-- Some object of the braided tensor category of vector spaces has no dual: a vector space
of infinite dimension. -/
theorem vect_exists_isEmpty_hasRightDual : ∃ V : (vect k).carrier, IsEmpty (HasRightDual V) :=
  ⟨ModuleCat.of k (ℕ →₀ k), ⟨fun h =>
    have : HasRightDual (C := ModuleCat.{u} k) (ModuleCat.of k (ℕ →₀ k)) := h
    PrTensorLemmas.not_finite_finsupp_nat k
      (PrTensorLemmas.finite_of_hasRightDual k (ModuleCat.of k (ℕ →₀ k)))⟩⟩

/-- In the braided tensor category of vector spaces the tensor product is the tensor product
over the ground field, and the braiding is the flip `v ⊗ w ↦ w ⊗ v`. -/
theorem vect_braidingIso_tmul (V W : ModuleCat.{u} k) (v : V) (w : W) :
    ((vect k).braidingIso V W).hom.hom (v ⊗ₜ[k] w) = w ⊗ₜ[k] v :=
  rfl

/-- The braiding of the braided tensor category of vector spaces is symmetric. -/
theorem vect_braiding_comp_braiding (V W : (vect k).carrier) :
    (β_ V W).hom ≫ (β_ W V).hom = 𝟙 (V ⊗ W) :=
  SymmetricCategory.symmetry (C := ModuleCat.{u} k) V W

variable (k) in
/-- The braided tensor category of vector spaces is its own braiding reverse. -/
theorem vect_bop : (vect k).bop = vect k :=
  ((vect k).bop_eq_self_iff).2 vect_braiding_comp_braiding

/-- Every object of the braided tensor category of vector spaces is a coproduct of copies
of the unit object. -/
theorem vect_exists_isColimit_cofan_unit (V : (vect k).carrier) :
    ∃ (ι : Type u) (c : Cofan fun _ : ι => 𝟙_ (vect k).carrier),
      Nonempty (IsColimit c) ∧ Nonempty (c.pt ≅ V) := by
  obtain ⟨ι, c, hc, rfl⟩ := PrTensorLemmas.nonempty_isColimit_cofan_basis k V
  exact ⟨ι, c, hc, ⟨Iso.refl _⟩⟩

/-- Every endomorphism of the unit object of the braided tensor category of vector spaces is
a scalar multiple of the identity. -/
theorem vect_end_unit (f : 𝟙_ (vect k).carrier ⟶ 𝟙_ (vect k).carrier) :
    ∃ c : k, f = c • 𝟙 _ := by
  have key : ∀ g : ModuleCat.of k k ⟶ ModuleCat.of k k, ∃ c : k, g = c • 𝟙 _ := fun g =>
    ⟨g.hom (1 : k), ModuleCat.hom_ext (LinearMap.ext_ring (by simp))⟩
  exact key f

end BrTensCat

/-! ### Families -/

/-- The tensor category of families of objects of `C` indexed by a small type `I`, with the
tensor product computed degree by degree: the product of copies of `C` indexed by `I`. The
category `C` is assumed to have pullbacks, from which Mathlib derives that the families form
a locally presentable category. -/
noncomputable def TensCat.family (C : TensCat k) [HasPullbacks C.carrier] (I : Type u) :
    TensCat k where
  carrier := Discrete I ⥤ C.carrier
  isPrTensor := PrTensorLemmas.isPrTensor_discrete_functor k C.carrier I

instance TensCat.hasPullbacks_family (C : TensCat k) [HasPullbacks C.carrier] (I : Type u) :
    HasPullbacks (C.family I).carrier :=
  inferInstanceAs (HasPullbacks (Discrete I ⥤ C.carrier))

namespace BrTensCat

/-- The braided tensor category of families of objects of `A` indexed by a small type `I`,
with the tensor product and the braiding computed degree by degree: the product of copies of
`A` indexed by `I`. The category `A` is assumed to have pullbacks, from which Mathlib derives
that the families form a locally presentable category. -/
noncomputable def family (A : BrTensCat k) [HasPullbacks A.carrier] (I : Type u) :
    BrTensCat k where
  carrier := Discrete I ⥤ A.carrier
  isPrTensor := PrTensorLemmas.isPrTensor_discrete_functor k A.carrier I

instance hasPullbacks_family (A : BrTensCat k) [HasPullbacks A.carrier] (I : Type u) :
    HasPullbacks (A.family I).carrier :=
  inferInstanceAs (HasPullbacks (Discrete I ⥤ A.carrier))

instance hasPullbacks_toTensCat (A : BrTensCat k) [HasPullbacks A.carrier] :
    HasPullbacks A.toTensCat.carrier :=
  inferInstanceAs (HasPullbacks A.carrier)

instance hasPullbacks_vect : HasPullbacks (vect k).carrier :=
  inferInstanceAs (HasPullbacks (ModuleCat.{u} k))

/-- The tensor product, the unit object and the braiding of families are computed degree by
degree. -/
theorem family_tensorObj_obj (A : BrTensCat k) [HasPullbacks A.carrier] (I : Type u)
    (X Y : (A.family I).carrier) (i : Discrete I) :
    (X ⊗ Y).obj i = X.obj i ⊗ Y.obj i ∧ (𝟙_ (A.family I).carrier).obj i = 𝟙_ A.carrier ∧
      (braidingIso (A.family I) X Y).hom.app i = (braidingIso A (X.obj i) (Y.obj i)).hom :=
  ⟨rfl, rfl, rfl⟩

/-- The tensor category underlying the families in a braided tensor category is the tensor
category of families in the underlying tensor category. -/
theorem toTensCat_family (A : BrTensCat k) [HasPullbacks A.carrier] (I : Type u) :
    (A.family I).toTensCat = A.toTensCat.family I :=
  rfl

variable (k) in
/-- The families of vector spaces indexed by a type with two distinct elements are not
equivalent to the vector spaces. -/
theorem isEmpty_equivalence_family_vect {I : Type u} {i j : I} (hij : i ≠ j) :
    IsEmpty (((vect k).family I).carrier ≌ (vect k).carrier) :=
  PrTensorLemmas.isEmpty_equivalence_discrete_functor_moduleCat k hij

variable (k) in
/-- Nothing is asked of the unit object of a braided tensor category: in the pairs of vector
spaces, with the tensor product computed degree by degree, the endomorphism of the unit
object that is the identity in one degree and zero in the other is not a scalar multiple of
the identity. -/
theorem exists_end_unit_ne_smul_id :
    ∃ (A : BrTensCat k) (f : 𝟙_ A.carrier ⟶ 𝟙_ A.carrier), ∀ c : k, f ≠ c • 𝟙 _ :=
  ⟨(vect k).family (ULift.{u} Bool),
    PrTensorLemmas.exists_end_unit_discrete_functor_ne_smul k (ModuleCat.{u} k)
      (i := ULift.up true) (j := ULift.up false) (by simp)
      (PrTensorLemmas.id_moduleCat_unit_ne_zero k)⟩

end BrTensCat

variable (k) in
/-- Nothing is asked of the unit object of a tensor category either: the unit object of the
tensor category of pairs of vector spaces has an endomorphism that is not a scalar multiple
of the identity. -/
theorem TensCat.exists_end_unit_ne_smul_id :
    ∃ (C : TensCat k) (f : 𝟙_ C.carrier ⟶ 𝟙_ C.carrier), ∀ c : k, f ≠ c • 𝟙 _ :=
  ⟨(BrTensCat.vect k).toTensCat.family (ULift.{u} Bool),
    PrTensorLemmas.exists_end_unit_discrete_functor_ne_smul k (ModuleCat.{u} k)
      (i := ULift.up true) (j := ULift.up false) (by simp)
      (PrTensorLemmas.id_moduleCat_unit_ne_zero k)⟩

/-! ### Products of tensor categories -/

namespace TensCat

open Functor.LaxMonoidal

variable (k) in
/-- The tensor product of vector spaces, as a functor on pairs, exhibits the category of
vector spaces as the Deligne–Kelly product of two copies of itself. -/
theorem isDeligneKellyProduct_curry_tensor_moduleCat :
    IsDeligneKellyProduct k (Functor.curry.obj (tensor (ModuleCat.{u} k))) := by
  have := (isPrTensor_moduleCat k).locallyPresentable
  have hC := (isPrTensor_moduleCat k).isCocontinuousBilinear_curriedTensor
  refine isDeligneKellyProduct_of_unit k _ ⟨fun V => ?_, fun W => ?_⟩
    (NatIso.ofComponents (fun W => λ_ W) (fun f => by
      dsimp
      rw [id_tensorHom]
      exact leftUnitor_naturality f))
  · obtain ⟨h₁, h₂, h₃⟩ := hC.1 V
    let e : (curriedTensor (ModuleCat.{u} k)).obj V ≅
        (Functor.curry.obj (tensor (ModuleCat.{u} k))).obj V :=
      NatIso.ofComponents (fun _ => Iso.refl _) (fun f => by simp)
    exact ⟨Functor.additive_of_iso e, Functor.linear_of_iso k e, preservesColimits_of_natIso e⟩
  · obtain ⟨h₁, h₂, h₃⟩ := hC.2 W
    let e : (curriedTensor (ModuleCat.{u} k)).flip.obj W ≅
        (Functor.curry.obj (tensor (ModuleCat.{u} k))).flip.obj W :=
      NatIso.ofComponents (fun _ => Iso.refl _) (fun f => by simp)
    exact ⟨Functor.additive_of_iso e, Functor.linear_of_iso k e, preservesColimits_of_natIso e⟩

variable {C D E E' : TensCat k}

/-- In a presentation of a product of tensor categories the tensor product is computed
componentwise on pure tensors, `(c ⊠ d) ⊗ (c' ⊠ d') ≅ (c ⊗ c') ⊠ (d ⊗ d')`, and the unit
object is `𝟙 ⊠ 𝟙`. -/
theorem Product.nonempty_tensor_iso (T : TensCat.Product C D E) (c c' : C.carrier)
    (d d' : D.carrier) :
    Nonempty (T.functor.obj (c, d) ⊗ T.functor.obj (c', d') ≅
      T.functor.obj (c ⊗ c', d ⊗ d')) ∧
    Nonempty (𝟙_ E.carrier ≅ T.functor.obj (𝟙_ C.carrier, 𝟙_ D.carrier)) :=
  ⟨⟨Functor.Monoidal.μIso T.functor (c, d) (c', d')⟩, ⟨Functor.Monoidal.εIso T.functor⟩⟩

/-- The functor of a presentation of a product of tensor categories is cocontinuous and
linear in each variable. -/
theorem Product.isCocontinuousBilinear (T : TensCat.Product C D E) :
    IsCocontinuousBilinear k (Functor.curry.obj T.functor) :=
  T.isDeligneKellyProduct.isCocontinuousBilinear

/-- The product of two tensor categories is unique: two presentations of products of the same
two tensor categories are related by an equivalence of categories, with a cocontinuous linear
functor, that carries the first functor to the second. -/
theorem Product.exists_equivalence (T : TensCat.Product C D E) (T' : TensCat.Product C D E') :
    ∃ e : E.carrier ≌ E'.carrier, IsCocontinuousLinear k e.functor ∧
      Nonempty (T.functor ⋙ e.functor ≅ T'.functor) := by
  obtain ⟨e, he, ⟨i⟩⟩ := T.isDeligneKellyProduct.exists_equivalence k T'.isDeligneKellyProduct
  refine ⟨e, he, ⟨NatIso.ofComponents (fun p => (i.app p.1).app p.2) ?_⟩⟩
  rintro ⟨c, d⟩ ⟨c', d'⟩ ⟨f, g⟩
  have h₁ := congrArg (fun t => t.app d) (i.hom.naturality f)
  have h₂ := (i.hom.app c').naturality g
  dsimp at h₁ h₂ ⊢
  have hfg : ((f, g) : ((c, d) : C.carrier × D.carrier) ⟶ (c', d')) =
      Prod.mkHom f (𝟙 d) ≫ Prod.mkHom (𝟙 c') g := by
    ext <;> simp
  rw [hfg, Functor.map_comp, Functor.map_comp, Functor.map_comp, Category.assoc, h₂,
    ← Category.assoc, h₁, Category.assoc]

/-- The tensor structure of a product of tensor categories is unique: two presentations of
products of the same two tensor categories are related by an equivalence of categories whose
functor is cocontinuous linear and carries a monoidal structure for which its composite with
the first functor is isomorphic to the second by a monoidal isomorphism. So the tensor
product of all objects of a product, not only of the pure tensors, is determined. -/
theorem Product.exists_monoidal_equivalence (T : TensCat.Product C D E)
    (T' : TensCat.Product C D E') :
    ∃ (e : E.carrier ≌ E'.carrier) (_ : e.functor.Monoidal)
      (i : T.functor ⋙ e.functor ≅ T'.functor),
      IsCocontinuousLinear k e.functor ∧ NatTrans.IsMonoidal i.hom := by
  obtain ⟨e, he, ⟨i⟩⟩ := T.exists_equivalence T'
  obtain ⟨m, hm⟩ := PrTensorLemmas.exists_monoidal_isMonoidal k T.functor T'.functor
    T.isDeligneKellyProduct E.isPrTensor E'.isPrTensor he i
  exact ⟨e, m, i, he, hm⟩

/-- Conversely, a presentation of a product may be transported along a monoidal equivalence:
if `T` presents `E` as a product of `C` and `D` and `e` is an equivalence of categories from
`E` to `E'` whose functor is additive, linear and monoidal, then `T` followed by `e` presents
`E'` as a product of `C` and `D`. -/
theorem Product.exists_comp_equivalence (T : TensCat.Product C D E)
    (e : E.carrier ≌ E'.carrier) [e.functor.Additive] [e.functor.Linear k]
    [e.functor.Monoidal] :
    ∃ T' : TensCat.Product C D E', T'.functor = T.functor ⋙ e.functor :=
  have := E'.isPrTensor.locallyPresentable
  ⟨{ functor := T.functor ⋙ e.functor
     isDeligneKellyProduct :=
       PrTensorLemmas.isDeligneKellyProduct_comp_equivalence k T.isDeligneKellyProduct e },
    rfl⟩

/-- The product of tensor categories is symmetric: exchanging the two variables of a
presentation of a product of `C` and `D` gives a presentation of a product of `D` and `C`. -/
theorem Product.exists_swap (T : TensCat.Product C D E) :
    ∃ S : TensCat.Product D C E, ∀ (d : D.carrier) (c : C.carrier),
      S.functor.obj (d, c) = T.functor.obj (c, d) := by
  let _ : (CategoryTheory.Prod.swap D.carrier C.carrier).Monoidal :=
    Functor.CoreMonoidal.toMonoidal
      { εIso := Iso.refl _
        μIso := fun _ _ => Iso.refl _ }
  exact ⟨{ functor := CategoryTheory.Prod.swap D.carrier C.carrier ⋙ T.functor
           isDeligneKellyProduct := T.isDeligneKellyProduct.flip k }, fun _ _ => rfl⟩

variable (k) in
/-- The category of vector spaces, with the tensor product functor, is a product of the
tensor category of vector spaces with itself. -/
theorem nonempty_product_vect_vect :
    Nonempty (TensCat.Product (BrTensCat.vect k).toTensCat (BrTensCat.vect k).toTensCat
      (BrTensCat.vect k).toTensCat) :=
  ⟨{ functor := tensor (ModuleCat.{u} k)
     monoidal := (inferInstance : (tensor (ModuleCat.{u} k)).Monoidal)
     isDeligneKellyProduct := isDeligneKellyProduct_curry_tensor_moduleCat k }⟩

variable (k) in
/-- The representations of a monoid `G`, with the functor `(V, x) ↦ V ⊗ x` letting `G` act on
the second factor, are a product of the tensor category of vector spaces with the
representations of `G`. -/
theorem nonempty_product_vect_rep (G : Type) [Monoid G] :
    Nonempty (TensCat.Product (BrTensCat.vect k).toTensCat (rep k G) (rep k G)) :=
  ⟨{ functor := PrTensorLemmas.trivTensor k G
     monoidal := (inferInstance : (PrTensorLemmas.trivTensor k G).Monoidal)
     isDeligneKellyProduct :=
       have := PrTensorLemmas.isLocallyPresentable_action k G
       isDeligneKellyProduct_of_unit k (X := Action (ModuleCat.{u} k) G) _
         (PrTensorLemmas.isCocontinuousBilinear_curry_trivTensor k G)
         (PrTensorLemmas.trivTensorUnitIso k G) }⟩

/-- Any two tensor categories have a product. -/
theorem exists_product (C D : TensCat k) : ∃ E : TensCat k, Nonempty (TensCat.Product C D E) :=
  FurtherNotions.KellyProduct.exists_tensProduct C D

variable (k) in
/-- The representations of a product `G × H` of monoids are a product of the tensor categories of
representations of `G` and of `H`, by the external tensor product: the pair of `x` and `y` goes to
`x ⊗ y`, on which `(g, h)` acts as `g ⊗ h`. -/
theorem exists_product_rep_rep (G H : Type) [Monoid G] [Monoid H] :
    ∃ T : TensCat.Product (rep k G) (rep k H) (rep k (G × H)),
      ∀ (x : Action (ModuleCat.{u} k) G) (y : Action (ModuleCat.{u} k) H),
        T.functor.obj (x, y) =
          (Action.res (ModuleCat.{u} k) (MonoidHom.fst G H)).obj x ⊗
            (Action.res (ModuleCat.{u} k) (MonoidHom.snd G H)).obj y :=
  ⟨{ functor := FurtherNotions.RepProduct.externalTensor k G H
     monoidal := (inferInstance : (FurtherNotions.RepProduct.externalTensor k G H).Monoidal)
     isDeligneKellyProduct := FurtherNotions.RepProduct.isDeligneKellyProduct_externalTensor k G H },
    fun _ _ => rfl⟩

/-- In a product of the tensor category of vector spaces with itself, every object is a
coproduct of copies of the unit object. -/
theorem Product.exists_isColimit_cofan_unit_of_vect
    (T : TensCat.Product (BrTensCat.vect k).toTensCat (BrTensCat.vect k).toTensCat E)
    (x : E.carrier) :
    ∃ (ι : Type u) (c : Cofan fun _ : ι => 𝟙_ E.carrier),
      Nonempty (IsColimit c) ∧ Nonempty (c.pt ≅ x) := by
  obtain ⟨e, ⟨i⟩⟩ := T.isDeligneKellyProduct.exists_equivalence_moduleCat k
  obtain ⟨ι, c, ⟨hc⟩, hpt⟩ :=
    PrTensorLemmas.nonempty_isColimit_cofan_basis k (e.inverse.obj x)
  let u : e.functor.obj (ModuleCat.of k k) ≅ 𝟙_ E.carrier :=
    e.functor.mapIso (λ_ (ModuleCat.of k k)).symm ≪≫
      (i.app (ModuleCat.of k k)).app (ModuleCat.of k k) ≪≫
        (Functor.Monoidal.εIso T.functor).symm
  have hc' := (Cofan.isColimitMapCoconeEquiv e.functor _ c) (isColimitOfPreserves e.functor hc)
  refine ⟨ι, Cofan.mk (e.functor.obj c.pt) (fun j => u.inv ≫ e.functor.map (c.inj j)), ⟨?_⟩,
    ⟨e.functor.mapIso (eqToIso hpt) ≪≫ e.counitIso.app x⟩⟩
  refine Cofan.IsColimit.mk _ (fun s => Cofan.IsColimit.desc hc' fun j => u.hom ≫ s.inj j)
    (fun s j => ?_) (fun s m hm => ?_)
  · have h := Cofan.IsColimit.fac hc' (fun j => u.hom ≫ s.inj j) j
    rw [cofan_mk_inj] at h ⊢
    rw [Category.assoc, h, Iso.inv_hom_id_assoc]
  · refine Cofan.IsColimit.hom_ext hc' _ _ fun j => ?_
    have h := hm j
    rw [cofan_mk_inj, Category.assoc] at h
    rw [Cofan.IsColimit.fac, cofan_mk_inj, ← h, Iso.hom_inv_id_assoc]

variable (k) in
/-- The representations of the group `ℤˣ` of order two are not a product of the tensor
category of vector spaces with itself. -/
theorem not_nonempty_product_vect_vect_rep :
    ¬ Nonempty (TensCat.Product (BrTensCat.vect k).toTensCat (BrTensCat.vect k).toTensCat
      (rep k ℤˣ)) := by
  rintro ⟨T⟩
  obtain ⟨x, hx⟩ := PrTensorLemmas.exists_not_iso_coproduct_unit_action (k := k)
    (G := ℤˣ) (a := -1) (by decide)
  exact hx (T.exists_isColimit_cofan_unit_of_vect x)

/-- The product of tensor categories commutes with families in the first factor: a
presentation `(c, d) ↦ c ⊠ d` of a product of `C` and `D` gives the presentation
`((c i), d) ↦ (c i ⊠ d)` of the families in the product as a product of the families in `C`
with `D`. -/
theorem Product.exists_family (T : TensCat.Product C D E) [HasPullbacks C.carrier]
    [HasPullbacks E.carrier] (I : Type u) :
    ∃ S : TensCat.Product (C.family I) D (E.family I),
      ∀ (X : (C.family I).carrier) (d : D.carrier) (i : Discrete I),
        (S.functor.obj (X, d)).obj i = T.functor.obj (X.obj i, d) := by
  have hC : HasColimitsOfSize.{u, u} C.carrier := by
    obtain ⟨κ, hκ, h'⟩ := IsLocallyPresentable.exists_cardinal (C := C.carrier)
      (self := C.isPrTensor.locallyPresentable)
    infer_instance
  exact ⟨{ functor := PrTensorLemmas.familyProd T.functor I
           monoidal := PrTensorLemmas.familyProdMonoidal T.functor I
           isDeligneKellyProduct := PrTensorLemmas.isDeligneKellyProduct_of_iso k
             (PrTensorLemmas.curryFamilyProdIso T.functor I).symm
             (T.isDeligneKellyProduct.family k I) }, fun _ _ _ => rfl⟩

variable (k) in
/-- A product neither factor of which is the unit: for small types `I` and `J`, the doubly
indexed families of vector spaces are a product of the tensor categories of families of
vector spaces indexed by `I` and by `J`, presented by `((V i), (W j)) ↦ (V i ⊗ W j)`. -/
theorem exists_product_family_family (I J : Type u) :
    ∃ S : TensCat.Product ((BrTensCat.vect k).toTensCat.family I)
        ((BrTensCat.vect k).toTensCat.family J)
        (((BrTensCat.vect k).toTensCat.family I).family J),
      ∀ (V : ((BrTensCat.vect k).toTensCat.family I).carrier)
        (W : ((BrTensCat.vect k).toTensCat.family J).carrier) (i : Discrete I)
        (j : Discrete J), ((S.functor.obj (V, W)).obj j).obj i = V.obj i ⊗ W.obj j := by
  let T₀ : TensCat.Product (BrTensCat.vect k).toTensCat (BrTensCat.vect k).toTensCat
      (BrTensCat.vect k).toTensCat :=
    { functor := tensor (ModuleCat.{u} k)
      monoidal := (inferInstance : (tensor (ModuleCat.{u} k)).Monoidal)
      isDeligneKellyProduct := isDeligneKellyProduct_curry_tensor_moduleCat k }
  obtain ⟨T₁, h₁⟩ := T₀.exists_family I
  obtain ⟨S₁, hS₁⟩ := T₁.exists_swap
  obtain ⟨T₂, h₂⟩ := S₁.exists_family J
  obtain ⟨S₂, hS₂⟩ := T₂.exists_swap
  refine ⟨S₂, fun V W i j => ?_⟩
  rw [hS₂, h₂, hS₁, h₁]
  rfl

end TensCat

/-! ### Products of braided tensor categories -/

namespace BrTensCat

open Functor.LaxMonoidal

variable {A B P : BrTensCat k}

/-- A presentation of a product of braided tensor categories is, with the same functor, a
presentation of a product of the underlying tensor categories. -/
theorem Product.exists_tensCat_product (T : BrTensCat.Product A B P) :
    ∃ T' : TensCat.Product A.toTensCat B.toTensCat P.toTensCat, T'.functor = T.functor :=
  ⟨{ functor := T.functor
     monoidal := T.monoidal
     isDeligneKellyProduct := T.isDeligneKellyProduct }, rfl⟩

/-- A presentation of a product of braided tensor categories carries double braidings to
double braidings: through the tensorator, the double braiding of `a ⊠ b` and `a' ⊠ b'` is the
image of the pair of the double braidings of `a`, `a'` and of `b`, `b'`. -/
theorem Product.map_braiding_comp_braiding (T : BrTensCat.Product A B P) (a a' : A.carrier)
    (b b' : B.carrier) :
    μ T.functor (a, b) (a', b') ≫ T.functor.map
        (Prod.mkHom ((β_ a a').hom ≫ (β_ a' a).hom) ((β_ b b').hom ≫ (β_ b' b).hom)) =
      ((β_ (T.functor.obj (a, b)) (T.functor.obj (a', b'))).hom ≫
        (β_ (T.functor.obj (a', b')) (T.functor.obj (a, b))).hom) ≫
          μ T.functor (a, b) (a', b') := by
  have h₁ := T.isProdBraided a a' b b'
  have h₂ := T.isProdBraided a' a b' b
  have e : (Prod.mkHom ((β_ a a').hom ≫ (β_ a' a).hom) ((β_ b b').hom ≫ (β_ b' b).hom) :
      ((a ⊗ a', b ⊗ b') : A.carrier × B.carrier) ⟶ (a ⊗ a', b ⊗ b')) =
      Prod.mkHom (β_ a a').hom (β_ b b').hom ≫ Prod.mkHom (β_ a' a).hom (β_ b' b).hom := rfl
  rw [e, Functor.map_comp, ← Category.assoc, h₁, Category.assoc, h₂, Category.assoc]

/-- In a product of braided tensor categories the two factors centralize each other: the
double braiding of `a ⊠ 𝟙` with `𝟙 ⊠ b` is the identity. -/
theorem Product.braiding_comp_braiding_unit (T : BrTensCat.Product A B P) (a : A.carrier)
    (b : B.carrier) :
    (β_ (T.functor.obj (a, 𝟙_ B.carrier)) (T.functor.obj (𝟙_ A.carrier, b))).hom ≫
      (β_ (T.functor.obj (𝟙_ A.carrier, b)) (T.functor.obj (a, 𝟙_ B.carrier))).hom = 𝟙 _ := by
  have h := T.map_braiding_comp_braiding a (𝟙_ A.carrier) (𝟙_ B.carrier) b
  have e : T.functor.map (Prod.mkHom ((β_ a (𝟙_ A.carrier)).hom ≫ (β_ (𝟙_ A.carrier) a).hom)
      ((β_ (𝟙_ B.carrier) b).hom ≫ (β_ b (𝟙_ B.carrier)).hom)) = 𝟙 _ := by
    rw [← T.functor.map_id]
    congr 1
    ext <;> simp
  rw [e] at h
  exact ((cancel_mono (μ T.functor _ _)).1
    ((Category.id_comp _).trans ((Category.comp_id _).symm.trans h))).symm

/-- The product of two braided tensor categories is unique: two presentations of products of
the same two braided tensor categories are related by an equivalence of categories, with a
cocontinuous linear functor, that carries the first functor to the second. -/
theorem Product.exists_equivalence {P' : BrTensCat k} (T : BrTensCat.Product A B P)
    (T' : BrTensCat.Product A B P') :
    ∃ e : P.carrier ≌ P'.carrier, IsCocontinuousLinear k e.functor ∧
      Nonempty (T.functor ⋙ e.functor ≅ T'.functor) := by
  obtain ⟨S, hS⟩ := T.exists_tensCat_product
  obtain ⟨S', hS'⟩ := T'.exists_tensCat_product
  obtain ⟨e, he, ⟨i⟩⟩ := S.exists_equivalence S'
  exact ⟨e, he, ⟨Functor.isoWhiskerRight (eqToIso hS.symm) e.functor ≪≫ i ≪≫ eqToIso hS'⟩⟩

/-- The braided tensor structure of a product of braided tensor categories is unique: two
presentations of products of the same two braided tensor categories are related by an
equivalence of categories whose functor is cocontinuous linear and carries a braided monoidal
structure for which its composite with the first functor is isomorphic to the second by a
monoidal isomorphism. -/
theorem Product.exists_braided_equivalence {P' : BrTensCat k} (T : BrTensCat.Product A B P)
    (T' : BrTensCat.Product A B P') :
    ∃ (e : P.carrier ≌ P'.carrier) (_ : e.functor.Braided)
      (i : T.functor ⋙ e.functor ≅ T'.functor),
      IsCocontinuousLinear k e.functor ∧ NatTrans.IsMonoidal i.hom := by
  obtain ⟨e, he, ⟨i⟩⟩ := T.exists_equivalence T'
  obtain ⟨m, hm⟩ := PrTensorLemmas.exists_braided_isMonoidal k T.functor T'.functor
    T.isDeligneKellyProduct P.isPrTensor P'.isPrTensor he i T.isProdBraided T'.isProdBraided
  exact ⟨e, m, i, he, hm⟩

/-- Conversely, a presentation of a product of braided tensor categories may be transported
along a braided monoidal equivalence: if `T` presents `P` as a product of `A` and `B` and `e`
is an equivalence of categories from `P` to `P'` whose functor is additive, linear and braided
monoidal, then `T` followed by `e` presents `P'` as a product of `A` and `B`. -/
theorem Product.exists_comp_equivalence {P' : BrTensCat k} (T : BrTensCat.Product A B P)
    (e : P.carrier ≌ P'.carrier) [e.functor.Additive] [e.functor.Linear k]
    [e.functor.Braided] :
    ∃ T' : BrTensCat.Product A B P', T'.functor = T.functor ⋙ e.functor :=
  have := P'.isPrTensor.locallyPresentable
  ⟨{ functor := T.functor ⋙ e.functor
     isProdBraided := TensorCat.comp_braided_braiding T.functor e.functor T.isProdBraided
     isDeligneKellyProduct :=
       PrTensorLemmas.isDeligneKellyProduct_comp_equivalence k T.isDeligneKellyProduct e },
    rfl⟩

/-- A product of two symmetric braided tensor categories is symmetric: the double braiding is
the identity on all objects, since it is on the pure tensors. -/
theorem Product.symmetric (T : BrTensCat.Product A B P)
    (hA : ∀ a a' : A.carrier, (β_ a a').hom ≫ (β_ a' a).hom = 𝟙 (a ⊗ a'))
    (hB : ∀ b b' : B.carrier, (β_ b b').hom ≫ (β_ b' b).hom = 𝟙 (b ⊗ b'))
    (x y : P.carrier) : (β_ x y).hom ≫ (β_ y x).hom = 𝟙 (x ⊗ y) := by
  have := P.isPrTensor.locallyPresentable
  let l : curriedTensor P.carrier ⟶ curriedTensor P.carrier :=
    { app := fun x =>
        { app := fun y => (β_ x y).hom ≫ (β_ y x).hom
          naturality := fun y y' g => by
            change x ◁ g ≫ (β_ x y').hom ≫ (β_ y' x).hom = ((β_ x y).hom ≫ (β_ y x).hom) ≫ x ◁ g
            rw [BraidedCategory.braiding_naturality_right_assoc,
              BraidedCategory.braiding_naturality_left, Category.assoc] }
      naturality := fun x x' f => by
        ext y
        change f ▷ y ≫ (β_ x' y).hom ≫ (β_ y x').hom = ((β_ x y).hom ≫ (β_ y x).hom) ≫ f ▷ y
        rw [BraidedCategory.braiding_naturality_left_assoc,
          BraidedCategory.braiding_naturality_right, Category.assoc] }
  have h : l = 𝟙 _ := PrTensorLemmas.natTrans_ext_of_isDeligneKellyProduct₂ k
    T.isDeligneKellyProduct T.isDeligneKellyProduct
    P.isPrTensor.isCocontinuousBilinear_curriedTensor
    P.isPrTensor.isCocontinuousBilinear_curriedTensor fun p q => by
      have h₁ := T.map_braiding_comp_braiding p.1 q.1 p.2 q.2
      rw [hA, hB] at h₁
      have h₂ : T.functor.map (Prod.mkHom (𝟙 (p.1 ⊗ q.1)) (𝟙 (p.2 ⊗ q.2))) = 𝟙 _ :=
        T.functor.map_id _
      rw [h₂] at h₁
      exact ((cancel_mono (μ T.functor p q)).1
        ((Category.id_comp _).trans ((Category.comp_id _).symm.trans h₁))).symm
  exact congrArg (fun σ => NatTrans.app (NatTrans.app σ x) y) h

/-- The product of braided tensor categories is symmetric: exchanging the two variables of a
presentation of a product of `A` and `B` gives a presentation of a product of `B` and `A`. -/
theorem Product.exists_swap (T : BrTensCat.Product A B P) :
    ∃ S : BrTensCat.Product B A P, ∀ (b : B.carrier) (a : A.carrier),
      S.functor.obj (b, a) = T.functor.obj (a, b) := by
  let _ : (CategoryTheory.Prod.swap B.carrier A.carrier).Monoidal :=
    Functor.CoreMonoidal.toMonoidal
      { εIso := Iso.refl _
        μIso := fun _ _ => Iso.refl _ }
  refine ⟨{ functor := CategoryTheory.Prod.swap B.carrier A.carrier ⋙ T.functor
            isProdBraided := fun X X' Y Y' => ?_
            isDeligneKellyProduct := T.isDeligneKellyProduct.flip k }, fun _ _ => rfl⟩
  have h := T.isProdBraided Y Y' X X'
  change (μ T.functor (Y, X) (Y', X') ≫ T.functor.map (𝟙 _)) ≫
      T.functor.map (Prod.mkHom (β_ Y Y').hom (β_ X X').hom) =
    _ ≫ (μ T.functor (Y', X') (Y, X) ≫ T.functor.map (𝟙 _))
  rw [T.functor.map_id, T.functor.map_id, Category.comp_id, Category.comp_id]
  exact h

variable (k) in
/-- The braided tensor category of vector spaces, with the tensor product functor, is a
product of the braided tensor category of vector spaces with itself. -/
theorem nonempty_product_vect_vect :
    Nonempty (BrTensCat.Product (vect k) (vect k) (vect k)) :=
  ⟨{ functor := tensor (ModuleCat.{u} k)
     monoidal := (inferInstance : (tensor (ModuleCat.{u} k)).Monoidal)
     isProdBraided := (TensorCat.tensor_braiding_iff (C := ModuleCat.{u} k)).2
       fun X Y => SymmetricCategory.symmetry X Y
     isDeligneKellyProduct := TensCat.isDeligneKellyProduct_curry_tensor_moduleCat k }⟩

variable (k) in
/-- The representations of the Klein four-group with the twisted braiding, with the functor
`(V, x) ↦ V ⊗ x`, are a product of the braided tensor category of vector spaces with the
representations of the Klein four-group with the twisted braiding. -/
theorem nonempty_product_vect_klein [NeZero (2 : k)] :
    Nonempty (BrTensCat.Product (vect k) (klein k) (klein k)) :=
  ⟨{ functor := PrTensorLemmas.trivTensor k (ℤˣ × ℤˣ)
     monoidal := PrTensorLemmas.trivTensorMonoidal k (g := ((-1, 1) : ℤˣ × ℤˣ))
       (h := (1, -1)) (by decide) (by decide)
     isProdBraided := PrTensorLemmas.isProdBraided_trivTensor k _ _
     isDeligneKellyProduct :=
       have := PrTensorLemmas.isLocallyPresentable_action k (ℤˣ × ℤˣ)
       isDeligneKellyProduct_of_unit k (X := Action (ModuleCat.{u} k) (ℤˣ × ℤˣ)) _
         (PrTensorLemmas.isCocontinuousBilinear_curry_trivTensor k _)
         (PrTensorLemmas.trivTensorUnitIso k _) }⟩

/-- Any two braided tensor categories have a product. -/
theorem exists_product (A B : BrTensCat k) :
    ∃ P : BrTensCat k, Nonempty (BrTensCat.Product A B P) :=
  FurtherNotions.KellyProduct.exists_brProduct A B

variable (k) in
/-- The representations of a product `G × H` of monoids, with the flip as braiding, are a product of
the braided tensor categories of representations of `G` and of `H`, by the external tensor
product. -/
theorem exists_product_rep_rep (G H : Type) [Monoid G] [Monoid H] :
    ∃ T : BrTensCat.Product (rep k G) (rep k H) (rep k (G × H)),
      T.functor = FurtherNotions.RepProduct.externalTensor k G H :=
  ⟨{ functor := FurtherNotions.RepProduct.externalTensor k G H
     monoidal := (inferInstance : (FurtherNotions.RepProduct.externalTensor k G H).Monoidal)
     isProdBraided := FurtherNotions.RepProduct.isProdBraided_externalTensor k G H
     isDeligneKellyProduct := FurtherNotions.RepProduct.isDeligneKellyProduct_externalTensor k G H },
    rfl⟩

/-- The braided tensor category of vector spaces is a unit for the product of braided tensor
categories: every braided tensor category `A` is a product of the vector spaces with `A`,
presented by a functor `(V, a) ↦ V ⊗ a`. -/
theorem nonempty_product_vect (A : BrTensCat k) :
    Nonempty (BrTensCat.Product (vect k) A A) := by
  obtain ⟨T, hT, hb, hc, ⟨e⟩⟩ := PrTensorLemmas.exists_unitTensor k A.carrier A.isPrTensor
  have := A.isPrTensor.locallyPresentable
  exact ⟨{ functor := T
           monoidal := hT
           isProdBraided := hb
           isDeligneKellyProduct := isDeligneKellyProduct_of_unit k _ hc e }⟩

/-- The braided tensor category of vector spaces is a unit on the right as well: every
braided tensor category `A` is a product of `A` with the vector spaces. -/
theorem nonempty_product_vect_right (A : BrTensCat k) :
    Nonempty (BrTensCat.Product A (vect k) A) := by
  obtain ⟨T⟩ := nonempty_product_vect A
  obtain ⟨S, -⟩ := T.exists_swap
  exact ⟨S⟩

/-- Every product of the braided tensor category of vector spaces with `A` is equivalent to
`A`, by an equivalence whose functor is cocontinuous and linear. -/
theorem Product.exists_equivalence_of_vect (T : BrTensCat.Product (vect k) A P) :
    ∃ e : A.carrier ≌ P.carrier, IsCocontinuousLinear k e.functor := by
  obtain ⟨S⟩ := nonempty_product_vect A
  obtain ⟨e, he, -⟩ := S.exists_equivalence T
  exact ⟨e, he⟩

/-- The second factor enters a product with its own braiding, not with the reversed one: over the
complex numbers there is a braided tensor category `A` whose braiding reverse is not a product of
the vector spaces with `A`. -/
theorem exists_isEmpty_product_vect_bop :
    ∃ A : BrTensCat ℂ, IsEmpty (BrTensCat.Product (vect ℂ) A A.bop) := by
  obtain ⟨A, hA⟩ := exists_not_braided_equivalence_bop
  obtain ⟨S⟩ := nonempty_product_vect A
  refine ⟨A, ⟨fun T => ?_⟩⟩
  obtain ⟨e, he, -, hc, -⟩ := S.exists_braided_equivalence T
  exact hA ⟨e, he, hc⟩

/-- If a product of the braided tensor category of vector spaces with `B` is symmetric, then
`B` is symmetric. -/
theorem Product.symmetric_of_vect (T : BrTensCat.Product (vect k) B P)
    (hP : ∀ x y : P.carrier, (β_ x y).hom ≫ (β_ y x).hom = 𝟙 (x ⊗ y)) (x y : B.carrier) :
    (β_ x y).hom ≫ (β_ y x).hom = 𝟙 (x ⊗ y) := by
  obtain ⟨S₀, _, -, hS, ⟨e⟩⟩ := PrTensorLemmas.exists_unitTensor k B.carrier B.isPrTensor
  have := B.isPrTensor.locallyPresentable
  obtain ⟨E, -, ⟨i⟩⟩ :=
    (isDeligneKellyProduct_of_unit k _ hS e).exists_equivalence k T.isDeligneKellyProduct
  let V : ModuleCat.{u} k := 𝟙_ (ModuleCat.{u} k) ⊗ 𝟙_ (ModuleCat.{u} k)
  have j : (Functor.curry.obj T.functor).obj V ≅ E.functor :=
    (i.app V).symm ≪≫ Functor.isoWhiskerRight
      ((Functor.curry.obj S₀).mapIso (λ_ (𝟙_ (ModuleCat.{u} k))) ≪≫ e) E.functor ≪≫
        E.functor.leftUnitor
  have hf : ∀ {x y : B.carrier} (m m' : x ⟶ y),
      ((Functor.curry.obj T.functor).obj V).map m =
        ((Functor.curry.obj T.functor).obj V).map m' → m = m' := by
    intro x y m m' hm
    have h₁ := j.hom.naturality m
    rw [hm, j.hom.naturality m'] at h₁
    exact E.functor.map_injective ((Iso.cancel_iso_hom_left (j.app x) _ _).1 h₁.symm)
  have h := T.map_braiding_comp_braiding (𝟙_ (vect k).carrier) (𝟙_ (vect k).carrier) x y
  rw [hP, Category.id_comp] at h
  have h' := (cancel_epi (μ T.functor _ _)).1 (h.trans (Category.comp_id _).symm)
  have hs : (β_ (𝟙_ (vect k).carrier) (𝟙_ (vect k).carrier)).hom ≫
      (β_ (𝟙_ (vect k).carrier) (𝟙_ (vect k).carrier)).hom = 𝟙 _ :=
    SymmetricCategory.symmetry (C := ModuleCat.{u} k) _ _
  rw [hs] at h'
  exact hf _ _ (h'.trans (T.functor.map_id _).symm)

/-- No product of the braided tensor category of vector spaces with the representations of
the Klein four-group with the twisted braiding is symmetric. -/
theorem Product.exists_braiding_comp_braiding_ne_id_of_klein [NeZero (2 : k)]
    (T : BrTensCat.Product (vect k) (klein k) P) :
    ∃ x y : P.carrier, (β_ x y).hom ≫ (β_ y x).hom ≠ 𝟙 (x ⊗ y) := by
  by_contra hP
  replace hP : ∀ x y : P.carrier, (β_ x y).hom ≫ (β_ y x).hom = 𝟙 (x ⊗ y) :=
    fun x y => by_contra fun hxy => hP ⟨x, y, hxy⟩
  exact PrTensorLemmas.kleinBraiding_not_symmetric k
    (T.symmetric_of_vect hP (PrTensorLemmas.charRep (PrTensorLemmas.kleinChar₁ k))
      (PrTensorLemmas.charRep (PrTensorLemmas.kleinChar₂ k)))

variable (k) in
/-- The braided tensor category of vector spaces is not a product of itself with the
representations of the Klein four-group with the twisted braiding. -/
theorem not_nonempty_product_vect_klein_vect [NeZero (2 : k)] :
    ¬ Nonempty (BrTensCat.Product (vect k) (klein k) (vect k)) := by
  rintro ⟨T⟩
  obtain ⟨x, y, h⟩ := T.exists_braiding_comp_braiding_ne_id_of_klein
  exact h (SymmetricCategory.symmetry (C := ModuleCat.{u} k) x y)

variable (k) in
/-- The representations of the group `ℤˣ` of order two, with the symmetry of the underlying
vector spaces, are not a product of the braided tensor category of vector spaces with
itself: a product of the vector spaces with themselves is equivalent to the vector spaces. -/
theorem not_nonempty_product_vect_vect_rep :
    ¬ Nonempty (BrTensCat.Product (vect k) (vect k) (rep k ℤˣ)) := by
  rintro ⟨T⟩
  obtain ⟨S, -⟩ := T.exists_tensCat_product
  exact TensCat.not_nonempty_product_vect_vect_rep k ⟨S⟩

/-- The product of braided tensor categories commutes with families in the first factor: a
presentation `(a, b) ↦ a ⊠ b` of a product of `A` and `B` gives the presentation
`((a i), b) ↦ (a i ⊠ b)` of the families in the product as a product of the families in `A`
with `B`. -/
theorem Product.exists_family (T : BrTensCat.Product A B P) [HasPullbacks A.carrier]
    [HasPullbacks P.carrier] (I : Type u) :
    ∃ S : BrTensCat.Product (A.family I) B (P.family I),
      ∀ (X : (A.family I).carrier) (b : B.carrier) (i : Discrete I),
        (S.functor.obj (X, b)).obj i = T.functor.obj (X.obj i, b) := by
  have hA : HasColimitsOfSize.{u, u} A.carrier := by
    obtain ⟨κ, hκ, h'⟩ := IsLocallyPresentable.exists_cardinal (C := A.carrier)
      (self := A.isPrTensor.locallyPresentable)
    infer_instance
  exact ⟨{ functor := PrTensorLemmas.familyProd T.functor I
           monoidal := PrTensorLemmas.familyProdMonoidal T.functor I
           isProdBraided := PrTensorLemmas.isProdBraided_familyProd T.functor T.isProdBraided I
           isDeligneKellyProduct := PrTensorLemmas.isDeligneKellyProduct_of_iso k
             (PrTensorLemmas.curryFamilyProdIso T.functor I).symm
             (T.isDeligneKellyProduct.family k I) }, fun _ _ _ => rfl⟩

variable (k) in
/-- A product neither factor of which is the unit: for small types `I` and `J`, the doubly
indexed families of vector spaces are a product of the braided tensor categories of families
of vector spaces indexed by `I` and by `J`, presented by `((V i), (W j)) ↦ (V i ⊗ W j)`. -/
theorem exists_product_family_family (I J : Type u) :
    ∃ S : BrTensCat.Product ((vect k).family I) ((vect k).family J)
        (((vect k).family I).family J),
      ∀ (V : ((vect k).family I).carrier) (W : ((vect k).family J).carrier) (i : Discrete I)
        (j : Discrete J), ((S.functor.obj (V, W)).obj j).obj i = V.obj i ⊗ W.obj j := by
  let T₀ : BrTensCat.Product (vect k) (vect k) (vect k) :=
    { functor := tensor (ModuleCat.{u} k)
      monoidal := (inferInstance : (tensor (ModuleCat.{u} k)).Monoidal)
      isProdBraided := (TensorCat.tensor_braiding_iff (C := ModuleCat.{u} k)).2
        fun X Y => SymmetricCategory.symmetry X Y
      isDeligneKellyProduct := TensCat.isDeligneKellyProduct_curry_tensor_moduleCat k }
  obtain ⟨T₁, h₁⟩ := T₀.exists_family I
  obtain ⟨S₁, hS₁⟩ := T₁.exists_swap
  obtain ⟨T₂, h₂⟩ := S₁.exists_family J
  obtain ⟨S₂, hS₂⟩ := T₂.exists_swap
  refine ⟨S₂, fun V W i j => ?_⟩
  rw [hS₂, h₂, hS₁, h₁]
  rfl

variable (k) in
/-- The families of vector spaces indexed by a type with two distinct elements are not a
product of the braided tensor category of vector spaces with itself. -/
theorem not_nonempty_product_vect_vect_family {I : Type u} {i j : I} (hij : i ≠ j) :
    ¬ Nonempty (BrTensCat.Product (vect k) (vect k) ((vect k).family I)) := by
  rintro ⟨T⟩
  obtain ⟨e, -⟩ := T.exists_equivalence_of_vect
  exact (isEmpty_equivalence_family_vect k hij).false e.symm

end BrTensCat

section FiniteSetting

variable (k : Type u) [Field k]

/-- Link with `TensorCat.FinTensorCat.vect`, the unit object of the 3-category of finite tensor
categories: the unit object `PrTensor.BrTensCat.vect` of the presentable setting is its
ind-completion, by the inclusion of the finite-dimensional vector spaces in all vector spaces,
which is monoidal. -/
theorem isIndCompletion_finTensorCat_vect :
    ∃ I : (TensorCat.FinTensorCat.vect k).carrier ⥤ (BrTensCat.vect k).carrier,
      IsIndCompletion I ∧ Nonempty I.Monoidal :=
  ⟨forget₂ (FGModuleCat.{u} k) (ModuleCat.{u} k), isIndCompletion_forget₂_fgModuleCat k,
    ⟨(inferInstance : (ModuleCat.isFG k).ι.Monoidal)⟩⟩

end FiniteSetting

end PrTensor
