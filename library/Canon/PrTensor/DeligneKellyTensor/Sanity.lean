/-
Tests for the Deligne–Kelly tensor product of tensor categories as a datum.
-/
import Canon.Lemmas.PrTensor.RepBrTensCat
import Canon.Lemmas.PrTensor.VectProduct
import Canon.Lemmas.PrTensor.ZeroCells
import Canon.Lemmas.PrTensor.ZeroTensor
import Canon.PrTensor.Cells.Sanity
import Canon.PrTensor.DeligneKellyTensor
import Mathlib.Algebra.Field.Rat

/-!
# Tests for the Deligne–Kelly tensor product of tensor categories

* Link with `PrTensor.TensCat.Product`: the Deligne–Kelly tensor products of `C` and `D` are
  the pairs of a tensor category and a presentation of it as the product.
* Examples: the vector spaces are a Deligne–Kelly tensor product of the vector spaces with
  themselves, by the tensor product of vector spaces; over the rationals the pure tensor of
  two copies of `ℚ` is `ℚ ⊗ ℚ`. The representations of a monoid are a product of the vector
  spaces with the representations of the monoid.
* What fails: the representations of the group of order two are the tensor category of no
  product of the vector spaces with themselves, and the vector spaces are that of no product
  of the vector spaces with these representations; the zero tensor category is that of no
  product of the vector spaces with themselves, although every functor to it is monoidal,
  cocontinuous and linear in each variable.
* Properties: the rule `(c₁ ⊠ d₁) ⊗ (c₂ ⊠ d₂) ≅ (c₁ ⊗ c₂) ⊠ (d₁ ⊗ d₂)` on pure tensors and
  the unit `𝟙 ⊠ 𝟙`; the tensor product is cocontinuous in each variable; any two products of
  the same tensor categories are monoidally equivalent, compatibly with the pure tensors, so
  that the tensor structure is unique; the product is symmetric; in a product of the vector
  spaces with themselves every object is a coproduct of copies of the unit object, and the
  product is monoidally equivalent to the vector spaces.
-/

namespace PrTensor

namespace DeligneKellyTensorProduct

open CategoryTheory CategoryTheory.Limits MonoidalCategory

universe u

variable {k : Type u} [Field k] {C D : TensCat k}

/-! ### Link with presentations of products -/

/-- The presentation of the tensor category of a Deligne–Kelly tensor product of `C` and `D`
as the product of `C` and `D`, by the functor of pure tensors. -/
def product (P : DeligneKellyTensorProduct C D) : TensCat.Product C D P.carrier where
  functor := P.pureTensor
  isDeligneKellyProduct := P.isDeligneKellyProduct

/-- The Deligne–Kelly tensor products of `C` and `D` are the pairs of a tensor category and a
presentation of it as the product of `C` and `D`. -/
def equivSigma : DeligneKellyTensorProduct C D ≃ Σ E : TensCat k, TensCat.Product C D E where
  toFun P := ⟨P.carrier, P.product⟩
  invFun s :=
    { carrier := s.1
      pureTensor := s.2.functor
      isDeligneKellyProduct := s.2.isDeligneKellyProduct }
  left_inv _ := rfl
  right_inv _ := rfl

/-- The tensor category `E` is the tensor category of a Deligne–Kelly tensor product of `C`
and `D` exactly when it has a presentation as the product of `C` and `D`. -/
theorem exists_carrier_eq_iff (E : TensCat k) :
    (∃ P : DeligneKellyTensorProduct C D, P.carrier = E) ↔ Nonempty (TensCat.Product C D E) :=
  ⟨fun ⟨P, h⟩ => h ▸ ⟨P.product⟩, fun ⟨T⟩ => ⟨equivSigma.symm ⟨E, T⟩, rfl⟩⟩

/-! ### Examples -/

variable (k) in
/-- The vector spaces as a Deligne–Kelly tensor product of the vector spaces with
themselves, by the tensor product of vector spaces. -/
noncomputable def vectVect :
    DeligneKellyTensorProduct (BrTensCat.vect k).toTensCat (BrTensCat.vect k).toTensCat :=
  equivSigma.symm ⟨(BrTensCat.vect k).toTensCat, PrTensorLemmas.vectProduct k⟩

/-- The pure tensor of two vector spaces in this product is their tensor product. -/
theorem vectVect_pureTensor_obj (V W : ModuleCat.{u} k) :
    (vectVect k).pureTensor.obj (V, W) = V ⊗ W :=
  rfl

/-- Over the rationals, the vector spaces are a Deligne–Kelly tensor product of the vector
spaces with themselves, in which the pure tensor of two copies of `ℚ` is `ℚ ⊗ ℚ`, a copy of
`ℚ`, the unit object. -/
theorem vectVect_rat :
    (vectVect ℚ).carrier = (BrTensCat.vect ℚ).toTensCat ∧
      Nonempty ((vectVect ℚ).pureTensor.obj (ModuleCat.of ℚ ℚ, ModuleCat.of ℚ ℚ) ≅
        ModuleCat.of ℚ ℚ) :=
  ⟨rfl, ⟨(λ_ (ModuleCat.of.{0} ℚ ℚ) :
    ModuleCat.of ℚ ℚ ⊗ ModuleCat.of ℚ ℚ ≅ ModuleCat.of ℚ ℚ)⟩⟩

variable (k) in
/-- The representations of a monoid `G` are the tensor category of a Deligne–Kelly tensor
product of the vector spaces with the representations of `G`. -/
theorem exists_carrier_eq_rep (G : Type) [Monoid G] :
    ∃ P : DeligneKellyTensorProduct (BrTensCat.vect k).toTensCat
        (PrTensorLemmas.repBrTensCat k G).toTensCat,
      P.carrier = (PrTensorLemmas.repBrTensCat k G).toTensCat := by
  obtain ⟨T⟩ := TensCat.nonempty_product_vect_rep k G
  exact ⟨equivSigma.symm ⟨_, T⟩, rfl⟩

/-! ### Properties -/

/-- The product of two pure tensors is computed componentwise,
`(c₁ ⊠ d₁) ⊗ (c₂ ⊠ d₂) ≅ (c₁ ⊗ c₂) ⊠ (d₁ ⊗ d₂)`, and the unit object is `𝟙 ⊠ 𝟙`. -/
theorem nonempty_tensor_iso (P : DeligneKellyTensorProduct C D) (c₁ c₂ : C.carrier)
    (d₁ d₂ : D.carrier) :
    Nonempty (P.pureTensor.obj (c₁, d₁) ⊗ P.pureTensor.obj (c₂, d₂) ≅
      P.pureTensor.obj (c₁ ⊗ c₂, d₁ ⊗ d₂)) ∧
    Nonempty (𝟙_ P.carrier.carrier ≅ P.pureTensor.obj (𝟙_ C.carrier, 𝟙_ D.carrier)) :=
  P.product.nonempty_tensor_iso c₁ c₂ d₁ d₂

/-- The tensor product of a Deligne–Kelly tensor product of tensor categories is cocontinuous
and linear in each variable. -/
theorem isCocontinuousBilinear_curriedTensor (P : DeligneKellyTensorProduct C D) :
    IsCocontinuousBilinear k (curriedTensor P.carrier.carrier) :=
  P.carrier.isCocontinuousBilinear_curriedTensor

/-- The tensor structure is unique: two Deligne–Kelly tensor products of the same two tensor
categories are related by an equivalence of categories whose functor is cocontinuous linear
and monoidal, and which carries the pure tensors of the first to those of the second by a
monoidal isomorphism. -/
theorem exists_monoidal_equivalence (P Q : DeligneKellyTensorProduct C D) :
    ∃ (e : P.carrier.carrier ≌ Q.carrier.carrier) (_ : e.functor.Monoidal)
      (i : P.pureTensor ⋙ e.functor ≅ Q.pureTensor),
      IsCocontinuousLinear k e.functor ∧ NatTrans.IsMonoidal i.hom :=
  P.product.exists_monoidal_equivalence Q.product

/-- The Deligne–Kelly tensor product of tensor categories is symmetric: a product of `C` and
`D` gives a product of `D` and `C` with the same tensor category, whose functor of pure
tensors is `(d, c) ↦ c ⊠ d`. -/
theorem exists_swap (P : DeligneKellyTensorProduct C D) :
    ∃ Q : DeligneKellyTensorProduct D C,
      (⟨Q.carrier, Q.pureTensor⟩ : Σ E : TensCat k, D.carrier × C.carrier ⥤ E.carrier) =
        ⟨P.carrier, CategoryTheory.Prod.swap D.carrier C.carrier ⋙ P.pureTensor⟩ := by
  let _ : (CategoryTheory.Prod.swap D.carrier C.carrier).Monoidal :=
    Functor.CoreMonoidal.toMonoidal
      { εIso := Iso.refl _
        μIso := fun _ _ => Iso.refl _ }
  exact ⟨{ carrier := P.carrier
           pureTensor := CategoryTheory.Prod.swap D.carrier C.carrier ⋙ P.pureTensor
           isDeligneKellyProduct := P.isDeligneKellyProduct.flip k }, rfl⟩

/-- In a Deligne–Kelly tensor product of the vector spaces with themselves every object is a
coproduct of copies of the unit object. -/
theorem exists_isColimit_cofan_unit_of_vect
    (P : DeligneKellyTensorProduct (BrTensCat.vect k).toTensCat (BrTensCat.vect k).toTensCat)
    (x : P.carrier.carrier) :
    ∃ (ι : Type u) (c : Cofan fun _ : ι => 𝟙_ P.carrier.carrier),
      Nonempty (IsColimit c) ∧ Nonempty (c.pt ≅ x) :=
  P.product.exists_isColimit_cofan_unit_of_vect x

/-- Every Deligne–Kelly tensor product of the vector spaces with themselves is monoidally
equivalent to the vector spaces. -/
theorem exists_monoidal_equivalence_moduleCat
    (P : DeligneKellyTensorProduct (BrTensCat.vect k).toTensCat (BrTensCat.vect k).toTensCat) :
    ∃ (e : P.carrier.carrier ≌ ModuleCat.{u} k) (_ : e.functor.Monoidal),
      IsCocontinuousLinear k e.functor := by
  obtain ⟨e, m, -, he, -⟩ := P.exists_monoidal_equivalence (vectVect k)
  exact ⟨e, m, he⟩

/-! ### What fails -/

variable (k) in
/-- The representations of the group `ℤˣ` of order two are the tensor category of no
Deligne–Kelly tensor product of the vector spaces with themselves. -/
theorem not_exists_carrier_eq_rep_units :
    ¬ ∃ P : DeligneKellyTensorProduct (BrTensCat.vect k).toTensCat
        (BrTensCat.vect k).toTensCat,
      P.carrier = (PrTensorLemmas.repBrTensCat k ℤˣ).toTensCat := by
  rintro ⟨P, h⟩
  have h' : P.carrier = TensCat.rep k ℤˣ := h
  exact TensCat.not_nonempty_product_vect_vect_rep k ⟨h' ▸ P.product⟩

variable (k) in
/-- The vector spaces are the tensor category of no Deligne–Kelly tensor product of the
vector spaces with the representations of the group `ℤˣ` of order two: such a product is
monoidally equivalent to the representations, and some representation is not a coproduct of
copies of the unit object, as every vector space is. -/
theorem not_exists_carrier_eq_vect_of_rep_units :
    ¬ ∃ P : DeligneKellyTensorProduct (BrTensCat.vect k).toTensCat
        (PrTensorLemmas.repBrTensCat k ℤˣ).toTensCat,
      P.carrier = (BrTensCat.vect k).toTensCat := by
  rintro ⟨P, h⟩
  obtain ⟨Q, hQ⟩ := exists_carrier_eq_rep k ℤˣ
  obtain ⟨e, m, -, -, -⟩ := P.exists_monoidal_equivalence Q
  have hP : ∀ a : P.carrier.carrier, ∃ (ι : Type u) (c : Cofan fun _ : ι => 𝟙_ P.carrier.carrier),
      Nonempty (IsColimit c) ∧ Nonempty (c.pt ≅ a) := by
    rw [h]
    exact BrTensCat.vect_exists_isColimit_cofan_unit
  have hQ' : ∀ b : Q.carrier.carrier, ∃ (ι : Type u)
      (c : Cofan fun _ : ι => 𝟙_ Q.carrier.carrier),
      Nonempty (IsColimit c) ∧ Nonempty (c.pt ≅ b) := by
    intro b
    obtain ⟨ι, c, ⟨hc⟩, ⟨φ⟩⟩ := hP (e.inverse.obj b)
    let u : e.functor.obj (𝟙_ P.carrier.carrier) ≅ 𝟙_ Q.carrier.carrier :=
      (Functor.Monoidal.εIso e.functor).symm
    have hc' := (Cofan.isColimitMapCoconeEquiv e.functor _ c) (isColimitOfPreserves e.functor hc)
    refine ⟨ι, Cofan.mk (e.functor.obj c.pt) (fun j => u.inv ≫ e.functor.map (c.inj j)), ⟨?_⟩,
      ⟨e.functor.mapIso φ ≪≫ e.counitIso.app b⟩⟩
    refine Cofan.IsColimit.mk _ (fun s => Cofan.IsColimit.desc hc' fun j => u.hom ≫ s.inj j)
      (fun s j => ?_) (fun s f hf => ?_)
    · have h₁ := Cofan.IsColimit.fac hc' (fun j => u.hom ≫ s.inj j) j
      rw [cofan_mk_inj] at h₁ ⊢
      rw [Category.assoc, h₁, Iso.inv_hom_id_assoc]
    · refine Cofan.IsColimit.hom_ext hc' _ _ fun j => ?_
      have h₁ := hf j
      rw [cofan_mk_inj, Category.assoc] at h₁
      rw [Cofan.IsColimit.fac, cofan_mk_inj, ← h₁, Iso.hom_inv_id_assoc]
  rw [hQ] at hQ'
  obtain ⟨x, hx⟩ := PrTensorLemmas.exists_not_iso_coproduct_unit_action (k := k) (G := ℤˣ)
    (a := -1) (by decide)
  exact hx (hQ' x)

variable (k) in
/-- The zero tensor category is the tensor category of no Deligne–Kelly tensor product of the
vector spaces with themselves, although every functor from pairs of vector spaces to it is
monoidal and is cocontinuous and linear in each variable: such a functor is not universal. -/
theorem not_exists_carrier_eq_zeroTensCat :
    ¬ ∃ P : DeligneKellyTensorProduct (BrTensCat.vect k).toTensCat
        (BrTensCat.vect k).toTensCat,
      P.carrier = PrTensorLemmas.zeroTensCat k := by
  rintro ⟨P, h⟩
  obtain ⟨e, -, -⟩ := P.exists_monoidal_equivalence_moduleCat
  have hs : ∀ X Y : P.carrier.carrier, Subsingleton (X ⟶ Y) := by
    rw [h]
    exact subsingleton_hom_moduleCat_punit
  have h1 : 𝟙 (ModuleCat.of k k) = 0 :=
    e.inverse.map_injective ((hs _ _).elim _ _)
  have h2 := congrArg (fun f => f.hom (1 : k)) h1
  exact one_ne_zero h2

end DeligneKellyTensorProduct

end PrTensor
