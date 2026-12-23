import Canon.TensorCat.SuperTensorProduct
import Canon.Lemmas.TensorCat.ModularDeligneProduct
import Canon.ModularExtension.Product.Sanity
import Canon.TensorCat.SuperVec.Sanity
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Tests for the tensor product over super vector spaces

`TensorCat.IsSuperTensorProduct k e₁ e₂ Z` says that the braided category `Z` is the tensor
product `C₁ ⊠_sVec C₂` of two braided fusion categories with `sVec` embedded in their Müger
centres: the modules over `E = 𝟙 ⊕ (e₁ f ⊠ e₂ f)` in the Deligne product.

The general tests are stated for two factors `A` and `B`, each a braided fusion category with
its embedding of `sVec` (`Factor`), and for the presentations of `Z` (`Presentation`): the
Deligne product, the algebra `E` and the equivalence that the definition asks to exist.

Over an algebraically closed field of characteristic zero:

* the definition unfolded: the two images of `sVec` are transparent and `Z` has a presentation;
* the product is a notion up to linear braided equivalence;
* the product does not depend on the order of the two factors;
* the odd lines of both factors are transparent;
* the unit object of a product has only scalar endomorphisms;
* the algebra `E` of every presentation is transparent, so every action of `E` is local: the
  local modules of the definition are all the modules;
* the diagonal line `X = f ⊠ f` is a boson, while the two other non-trivial lines `f ⊠ 𝟙` and
  `𝟙 ⊠ f` of `sVec ⊠ sVec` are fermions: the unit object and `X` span the largest Tannakian
  subcategory of `sVec ⊠ sVec`;
* the algebra `E` does not depend on the isomorphism `X ⊗ X ≅ 𝟙` that multiplies it: every
  algebra of the form `𝟙 ⊕ X` in the Deligne product is isomorphic to it, as an algebra.  Two
  such isomorphisms differ by a scalar, which has a square root.

Over the complex numbers:

* link, in both directions, with `TensorCat.IsDiagonalCondensation`, the condensation of the
  diagonal fermion in the product of modular extensions over `sVec`: a diagonal condensation
  of `(C₁, e₁)` and `(C₂, ι')` is a tensor product over `sVec` when the embeddings land in the
  Müger centres, and a tensor product is a diagonal condensation of `(C₁, 𝟭)` and `(C₂, ι')`;
* each of the two factors embeds in the product by a full and faithful braided functor;
* example: `sVec ⊠_sVec sVec = sVec`;
* example: `(sVec ⊠ sVec) ⊠_sVec (sVec ⊠ sVec) = sVec ⊠ sVec ⊠ sVec`;
* non-example: the toric code contains `sVec` along the diagonal, as a symmetric subcategory
  that is not transparent, and has no tensor square over `sVec`, although it is its own square
  as a modular extension of `sVec`;
* non-example: the representations of `ℤ/2`, which have the tensor product of `sVec` and
  another braiding, are not `sVec ⊠_sVec sVec`.
-/

namespace TensorCat

namespace SuperTensorProductSanity

open CategoryTheory MonoidalCategory Limits groupCohomology

universe w v u u₁ u₂ u₃ u₄

section LeftMultiplication

open MonObj

variable {P : Type u} [Category.{v} P] [MonoidalCategory P] {A : P} [MonObj A]

/-- Left multiplication by a morphism `g : 𝟙 ⟶ A` commutes with right multiplication. -/
theorem mul_comp_leftMul' (g : 𝟙_ P ⟶ A) :
    μ[A] ≫ (λ_ A).inv ≫ g ▷ A ≫ μ[A] = ((λ_ A).inv ≫ g ▷ A ≫ μ[A]) ▷ A ≫ μ[A] := by
  rw [comp_whiskerRight, comp_whiskerRight, Category.assoc, Category.assoc, MonObj.mul_assoc,
    leftUnitor_inv_naturality_assoc, whisker_exchange_assoc]
  monoidal

/-- The value on the unit of the left multiplication by `g : 𝟙 ⟶ A` is `g`. -/
theorem one_comp_leftMul' (g : 𝟙_ P ⟶ A) : η[A] ≫ (λ_ A).inv ≫ g ▷ A ≫ μ[A] = g := by
  rw [leftUnitor_inv_naturality_assoc, whisker_exchange_assoc, MonObj.mul_one,
    rightUnitor_naturality, ← unitors_equal, Iso.inv_hom_id_assoc]

/-- An endomorphism of an algebra that commutes with right multiplication and vanishes on the
unit is zero. -/
theorem eq_zero_of_one_comp_eq_zero' [Preadditive P] [MonoidalPreadditive P] (f : A ⟶ A)
    (hf : μ[A] ≫ f = f ▷ A ≫ μ[A]) (h0 : η[A] ≫ f = 0) : f = 0 := by
  have h1 : f = (λ_ A).inv ≫ (η[A] ≫ f) ▷ A ≫ μ[A] := by
    rw [comp_whiskerRight, Category.assoc, ← hf, ← Category.assoc (η[A] ▷ A), MonObj.one_mul,
      Iso.inv_hom_id_assoc]
  rw [h1, h0, MonoidalPreadditive.zero_whiskerRight, zero_comp, comp_zero]

end LeftMultiplication

section Transparent

variable {k : Type w} [Field k]
  {C₁ : Type u₁} [Category.{v} C₁] [Preadditive C₁] [Linear k C₁] [MonoidalCategory C₁]
  [BraidedCategory C₁]
  {C₂ : Type u₂} [Category.{v} C₂] [Preadditive C₂] [Linear k C₂] [MonoidalCategory C₂]
  [BraidedCategory C₂]
  {P : Type u₃} [Category.{v} P] [Preadditive P] [Linear k P] [MonoidalCategory P]
  [BraidedCategory P] [MonoidalPreadditive P]

/-- In a Deligne product of two braided categories, an object that is a direct sum of the unit
object and of `T (X, Y)`, for transparent objects `X` and `Y` of the factors, is centralized by
every object. -/
theorem centralize_of_bicone_unit_obj (T : C₁ × C₂ ⥤ P) [T.Monoidal]
    (hT : IsDeligneProduct k T) (hT' : IsProdBraided T) {X : C₁} {Y : C₂}
    (hX : mugerCenter C₁ X) (hY : mugerCenter C₂ Y) {E : P}
    (b : BinaryBicone (𝟙_ P) (T.obj (X, Y))) (hb : b.IsBilimit) (i : E ≅ b.pt) (W : P) :
    Centralize W E := by
  have hW : Centralize W (T.obj (X, Y)) := by
    obtain ⟨n, X', Y', bc, ⟨hbc⟩, ⟨j⟩⟩ := hT.exists_biproduct W
    exact (Centralize.of_isBilimit hbc fun l =>
      (IsProdBraided.centralize_map_prod (T := T) hT'
        ((mugerCenter_iff C₁).1 hX (X' l)) ((mugerCenter_iff C₂).1 hY (Y' l))).symm).of_iso_left j
  have h1 : Centralize b.toBicone.pt W :=
    Centralize.of_isBilimit (b.toBiconeIsBilimit.symm hb) fun l => by
      rcases l with _ | _
      · exact centralize_unit_left W
      · exact hW.symm
  exact (h1.of_iso_left i.symm).symm

end Transparent

section Unique

open MonObj

variable {k : Type w} [Field k] {P : Type u} [Category.{v} P] [Preadditive P] [Linear k P]
  [MonoidalCategory P] [MonoidalPreadditive P]

/-- A morphism out of the tensor square of a direct sum `𝟙 ⊕ X` is determined by its values on
the four summands of the square. -/
theorem hom_ext_tensor_bicone {E X W : P} (b : BinaryBicone (𝟙_ P) X) (hb : b.IsBilimit)
    (i : E ≅ b.pt) {h₁ h₂ : E ⊗ E ⟶ W}
    (h00 : ((b.inl ≫ i.inv) ⊗ₘ (b.inl ≫ i.inv)) ≫ h₁ = ((b.inl ≫ i.inv) ⊗ₘ (b.inl ≫ i.inv)) ≫ h₂)
    (h01 : ((b.inl ≫ i.inv) ⊗ₘ (b.inr ≫ i.inv)) ≫ h₁ = ((b.inl ≫ i.inv) ⊗ₘ (b.inr ≫ i.inv)) ≫ h₂)
    (h10 : ((b.inr ≫ i.inv) ⊗ₘ (b.inl ≫ i.inv)) ≫ h₁ = ((b.inr ≫ i.inv) ⊗ₘ (b.inl ≫ i.inv)) ≫ h₂)
    (h11 : ((b.inr ≫ i.inv) ⊗ₘ (b.inr ≫ i.inv)) ≫ h₁ = ((b.inr ≫ i.inv) ⊗ₘ (b.inr ≫ i.inv)) ≫ h₂) :
    h₁ = h₂ := by
  have hid : 𝟙 E = (i.hom ≫ b.fst) ≫ (b.inl ≫ i.inv) + (i.hom ≫ b.snd) ≫ (b.inr ≫ i.inv) := by
    have h := IsBilimit.binary_total hb
    calc 𝟙 E = i.hom ≫ 𝟙 b.pt ≫ i.inv := by simp
      _ = _ := by rw [← h]; simp
  have key : ∀ h : E ⊗ E ⟶ W, h =
      ((i.hom ≫ b.fst) ⊗ₘ (i.hom ≫ b.fst)) ≫ ((b.inl ≫ i.inv) ⊗ₘ (b.inl ≫ i.inv)) ≫ h +
      ((i.hom ≫ b.fst) ⊗ₘ (i.hom ≫ b.snd)) ≫ ((b.inl ≫ i.inv) ⊗ₘ (b.inr ≫ i.inv)) ≫ h +
      (((i.hom ≫ b.snd) ⊗ₘ (i.hom ≫ b.fst)) ≫ ((b.inr ≫ i.inv) ⊗ₘ (b.inl ≫ i.inv)) ≫ h +
      ((i.hom ≫ b.snd) ⊗ₘ (i.hom ≫ b.snd)) ≫ ((b.inr ≫ i.inv) ⊗ₘ (b.inr ≫ i.inv)) ≫ h) := by
    intro h
    have h0 : h = (𝟙 E ⊗ₘ 𝟙 E) ≫ h := by simp
    conv_lhs => rw [h0, hid]
    simp only [MonoidalPreadditive.add_tensor, MonoidalPreadditive.tensor_add,
      Preadditive.add_comp, ← tensorHom_comp_tensorHom, Category.assoc]
    abel
  rw [key h₁, key h₂, h00, h01, h10, h11]

variable [MonoidalLinear k P]

/-- Over an algebraically closed field, an algebra `𝟙 ⊕ X` with one-dimensional space of
morphisms from the unit object, whose unit is the inclusion of `𝟙` and whose multiplication on
`X ⊗ X` is an isomorphism onto `𝟙`, does not depend on that isomorphism: any two such algebras
are isomorphic, as algebras.  Two isomorphisms `X ⊗ X ≅ 𝟙` differ by a scalar `c`, and
multiplication by a square root of `c⁻¹` on the summand `X` is an isomorphism of algebras. -/
theorem exists_algebra_iso_of_bicone_unit_mul [IsAlgClosed k] {X E E' : P} [MonObj E]
    [MonObj E'] (hE : Module.finrank k (𝟙_ P ⟶ E) = 1)
    (b : BinaryBicone (𝟙_ P) X) (hb : b.IsBilimit) (i : E ≅ b.pt) (hη : η[E] ≫ i.hom = b.inl)
    (φ : X ⊗ X ≅ 𝟙_ P) (hφ : ((b.inr ≫ i.inv) ⊗ₘ (b.inr ≫ i.inv)) ≫ μ[E] = φ.hom ≫ η[E])
    (b' : BinaryBicone (𝟙_ P) X) (hb' : b'.IsBilimit) (i' : E' ≅ b'.pt)
    (hη' : η[E'] ≫ i'.hom = b'.inl) (φ' : X ⊗ X ≅ 𝟙_ P)
    (hφ' : ((b'.inr ≫ i'.inv) ⊗ₘ (b'.inr ≫ i'.inv)) ≫ μ[E'] = φ'.hom ≫ η[E']) :
    ∃ g : E ≅ E', IsMonHom g.hom := by
  -- the unit of `E` spans the morphisms from the unit object
  have hη0 : η[E] ≠ 0 := fun h0 => by
    have h1 : ∀ t : 𝟙_ P ⟶ E, t = 0 := fun t => by
      have h2 := MonObj.one_mul_hom (M := E) t
      rw [h0, MonoidalPreadditive.zero_tensor, zero_comp] at h2
      rw [← cancel_epi (λ_ (𝟙_ P)).hom, ← h2, comp_zero]
    have h3 : Module.finrank k (𝟙_ P ⟶ E) = 0 :=
      haveI : Subsingleton (𝟙_ P ⟶ E) := ⟨fun a b => (h1 a).trans (h1 b).symm⟩
      Module.finrank_zero_of_subsingleton
    omega
  have hspan := (finrank_eq_one_iff_of_nonzero' η[E] hη0).1 hE
  have hsplit : η[E] ≫ i.hom ≫ b.fst = 𝟙 _ := by
    rw [← Category.assoc, hη, b.inl_fst]
  -- the endomorphisms of the unit object are scalars
  have hsc : ∀ t : 𝟙_ P ⟶ 𝟙_ P, ∃ c : k, t = c • 𝟙 (𝟙_ P) := fun t => by
    obtain ⟨c, hc⟩ := hspan (t ≫ η[E])
    refine ⟨c, ?_⟩
    calc t = (t ≫ η[E]) ≫ i.hom ≫ b.fst := by rw [Category.assoc, hsplit, Category.comp_id]
      _ = c • 𝟙 (𝟙_ P) := by rw [← hc, Linear.smul_comp, hsplit]
  have hone : 𝟙 (𝟙_ P) ≠ 0 := fun h0 => hη0 (by rw [← Category.id_comp η[E], h0, zero_comp])
  obtain ⟨c, hc⟩ := hsc (φ.inv ≫ φ'.hom)
  have hφc : φ'.hom = c • φ.hom := by
    calc φ'.hom = φ.hom ≫ φ.inv ≫ φ'.hom := by rw [Iso.hom_inv_id_assoc]
      _ = c • φ.hom := by rw [hc, Linear.comp_smul, Category.comp_id]
  have hc0 : c ≠ 0 := fun h0 => hone (by
    rw [← φ'.inv_hom_id, hφc, h0, zero_smul, comp_zero])
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq c⁻¹ (n := 2) (by norm_num)
  have hs0 : s ≠ 0 := fun h0 => inv_ne_zero hc0 (by rw [← hs, h0]; norm_num)
  have hsc' : s * s * c = 1 := by rw [← pow_two, hs, inv_mul_cancel₀ hc0]
  let g₀ : b.pt ≅ b'.pt :=
    { hom := b.fst ≫ b'.inl + s • (b.snd ≫ b'.inr)
      inv := b'.fst ≫ b.inl + s⁻¹ • (b'.snd ≫ b.inr)
      hom_inv_id := by
        simp only [Preadditive.add_comp, Preadditive.comp_add, Linear.smul_comp,
          Linear.comp_smul, Category.assoc, BinaryBicone.inl_fst_assoc,
          BinaryBicone.inl_snd_assoc, BinaryBicone.inr_fst_assoc, BinaryBicone.inr_snd_assoc,
          zero_comp, comp_zero, smul_zero, add_zero, zero_add, smul_smul,
          inv_mul_cancel₀ hs0, one_smul]
        exact IsBilimit.binary_total hb
      inv_hom_id := by
        simp only [Preadditive.add_comp, Preadditive.comp_add, Linear.smul_comp,
          Linear.comp_smul, Category.assoc, BinaryBicone.inl_fst_assoc,
          BinaryBicone.inl_snd_assoc, BinaryBicone.inr_fst_assoc, BinaryBicone.inr_snd_assoc,
          zero_comp, comp_zero, smul_zero, add_zero, zero_add, smul_smul,
          mul_inv_cancel₀ hs0, one_smul]
        exact IsBilimit.binary_total hb' }
  have hone' : η[E'] = b'.inl ≫ i'.inv := by rw [← hη', Category.assoc, Iso.hom_inv_id,
    Category.comp_id]
  have hη₁ : b.inl ≫ i.inv = η[E] := by rw [← hη, Category.assoc, Iso.hom_inv_id,
    Category.comp_id]
  have h1 : η[E] ≫ (i ≪≫ g₀ ≪≫ i'.symm).hom = η[E'] := by
    change η[E] ≫ i.hom ≫ (b.fst ≫ b'.inl + s • (b.snd ≫ b'.inr)) ≫ i'.inv = _
    rw [reassoc_of% hη, hone']
    simp
  have h2 : (b.inr ≫ i.inv) ≫ (i ≪≫ g₀ ≪≫ i'.symm).hom = s • (b'.inr ≫ i'.inv) := by
    change (b.inr ≫ i.inv) ≫ i.hom ≫ (b.fst ≫ b'.inl + s • (b.snd ≫ b'.inr)) ≫ i'.inv = _
    simp
  refine ⟨i ≪≫ g₀ ≪≫ i'.symm, ⟨h1, ?_⟩⟩
  refine hom_ext_tensor_bicone b hb i ?_ ?_ ?_ ?_
  · rw [hη₁, MonObj.one_mul_hom_assoc, tensorHom_comp_tensorHom_assoc, h1, MonObj.one_mul_hom]
  · rw [hη₁, MonObj.one_mul_hom_assoc, tensorHom_comp_tensorHom_assoc, h1, MonObj.one_mul_hom]
  · rw [hη₁, MonObj.mul_one_hom_assoc, tensorHom_comp_tensorHom_assoc, h1, MonObj.mul_one_hom]
  · have h3 : ((s • (b'.inr ≫ i'.inv)) ⊗ₘ (s • (b'.inr ≫ i'.inv))) ≫ μ[E'] =
        (s * s) • (((b'.inr ≫ i'.inv) ⊗ₘ (b'.inr ≫ i'.inv)) ≫ μ[E']) := by
      simp only [MonoidalCategory.tensorHom_def, MonoidalLinear.smul_whiskerRight,
        MonoidalLinear.whiskerLeft_smul, Linear.smul_comp, Linear.comp_smul, smul_smul,
        Category.assoc]
    rw [reassoc_of% hφ, h1, tensorHom_comp_tensorHom_assoc, h2, h3, hφ', hφc, Linear.smul_comp,
      smul_smul, hsc', one_smul]

end Unique

section Diagonal

variable {k : Type w} [Field k]

/-- The braiding of the odd line of super vector spaces with itself is `-1`. -/
theorem braiding_fermionLine :
    (β_ (SuperVec.fermionLine k) (SuperVec.fermionLine k)).hom =
      (-1 : k) • 𝟙 (SuperVec.fermionLine k ⊗ SuperVec.fermionLine k) := by
  have h := VecG.braiding_single_self (k := k) (ζ := VecG.sVecCocycle k)
    (Multiplicative.ofAdd (1 : ZMod 2))
  have h1 : (VecG.sVecCocycle k).1.2 (Multiplicative.ofAdd (1 : ZMod 2))
      (Multiplicative.ofAdd (1 : ZMod 2)) = -1 := VecG.zsign_one k
  rw [h1, Units.val_neg, Units.val_one] at h
  exact h

variable {C : Type u₁} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [BraidedCategory C]
  {D : Type u₂} [Category.{v} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
  [BraidedCategory D]
  {P : Type u₃} [Category.{v} P] [Preadditive P] [Linear k P] [MonoidalCategory P]
  [BraidedCategory P]

/-- A linear braided functor sends an object whose braiding with itself is a scalar to such an
object, with the same scalar. -/
theorem braiding_map_eq_smul {S : Type u} [Category.{u₄} S] [Preadditive S] [Linear k S]
    [MonoidalCategory S] [BraidedCategory S] (F : S ⥤ C) [F.Braided] [F.Linear k] {X : S} {a : k}
    (h : (β_ X X).hom = a • 𝟙 (X ⊗ X)) :
    (β_ (F.obj X) (F.obj X)).hom = a • 𝟙 (F.obj X ⊗ F.obj X) := by
  have h1 := Functor.Braided.braided (F := F) X X
  rw [h, Functor.map_smul, CategoryTheory.Functor.map_id, Linear.comp_smul,
    Category.comp_id] at h1
  rw [← cancel_mono (Functor.LaxMonoidal.μ F X X), ← h1, Linear.smul_comp, Category.id_comp]

/-- In a Deligne product with the product braiding, the braiding of `T (x, y)` with itself is
the product of the braidings of `x` and of `y` with themselves, when these are scalars. -/
theorem braiding_prod_self (T : C × D ⥤ P) [T.Monoidal] (hT : IsDeligneProduct k T)
    (hT' : IsProdBraided T) {x : C} {y : D} {a a' : k} (hx : (β_ x x).hom = a • 𝟙 (x ⊗ x))
    (hy : (β_ y y).hom = a' • 𝟙 (y ⊗ y)) :
    (β_ (T.obj (x, y)) (T.obj (x, y))).hom = (a * a') • 𝟙 (T.obj (x, y) ⊗ T.obj (x, y)) := by
  have h1 := hT' x x y y
  rw [hx, hy, hT.map_smul_id_smul_id] at h1
  rw [← cancel_mono (Functor.LaxMonoidal.μ T (x, y) (x, y)), ← h1, Linear.smul_comp,
    Category.id_comp]
  exact (Linear.comp_smul ..).trans (congrArg _ (Category.comp_id _))

/-- The braiding of the unit object with itself is the identity. -/
theorem braiding_unit_self : (β_ (𝟙_ C) (𝟙_ C)).hom = (1 : k) • 𝟙 (𝟙_ C ⊗ 𝟙_ C) := by
  rw [braiding_tensorUnit_left, unitors_equal, Iso.hom_inv_id, one_smul]

end Diagonal

section Fermion

variable {C : Type u₁} [Category.{v} C] [Preadditive C] [MonoidalCategory C] [BraidedCategory C]
  {D : Type u₂} [Category.{u₄} D] [Preadditive D] [MonoidalCategory D] [BraidedCategory D]

/-- An additive braided functor sends an object whose braiding with itself is `-𝟙` to such an
object. -/
theorem braiding_map_eq_neg (F : C ⥤ D) [F.Braided] [F.Additive] {X : C}
    (h : (β_ X X).hom = -𝟙 (X ⊗ X)) :
    (β_ (F.obj X) (F.obj X)).hom = -𝟙 (F.obj X ⊗ F.obj X) := by
  have h1 := Functor.Braided.braided (F := F) X X
  rw [h, Functor.map_neg, CategoryTheory.Functor.map_id, Preadditive.comp_neg,
    Category.comp_id] at h1
  rw [← cancel_mono (Functor.LaxMonoidal.μ F X X), ← h1, Preadditive.neg_comp, Category.id_comp]

end Fermion

section Swap

variable {C : Type u₁} [Category.{v} C] [MonoidalCategory C]
  {D : Type u₂} [Category.{v} D] [MonoidalCategory D]

/-- The exchange of the two factors of a product of monoidal categories is a monoidal functor,
with identities as structure morphisms. -/
@[instance_reducible]
def swapMonoidal : (CategoryTheory.Prod.swap C D).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := Iso.refl _
      μIso := fun _ _ => Iso.refl _ }

variable {k : Type w} [Field k] [Preadditive C] [Linear k C] [Preadditive D] [Linear k D]
  {P : Type u₃} [Category.{v} P] [Preadditive P] [Linear k P]

omit [MonoidalCategory C] [MonoidalCategory D] in
/-- A Deligne product of `C` and `D` is a Deligne product of `D` and `C`, by the functor
`(y, x) ↦ x ⊠ y`. -/
theorem isDeligneProduct_swap (T : C × D ⥤ P) (hT : IsDeligneProduct k T) :
    IsDeligneProduct k (CategoryTheory.Prod.swap D C ⋙ T) where
  hasFiniteBiproducts := hT.hasFiniteBiproducts
  exists_homEquiv X X' Y Y' := by
    obtain ⟨e, he⟩ := hT.exists_homEquiv Y Y' X X'
    exact ⟨(TensorProduct.comm k _ _).trans e, fun f g => he g f⟩
  exists_biproduct Z := by
    obtain ⟨n, X, Y, b, hb, hi⟩ := hT.exists_biproduct Z
    exact ⟨n, Y, X, b, hb, hi⟩

omit [Preadditive C] [Preadditive D] [Preadditive P] in
/-- A functor that is braided for the product braiding of `C × D` stays so after the exchange
of the two factors. -/
theorem isProdBraided_swap [BraidedCategory C] [BraidedCategory D] [MonoidalCategory P]
    [BraidedCategory P] (T : C × D ⥤ P) [T.Monoidal] (hT : IsProdBraided T) :
    letI := swapMonoidal (C := D) (D := C)
    IsProdBraided (CategoryTheory.Prod.swap D C ⋙ T) := by
  let _ := swapMonoidal (C := D) (D := C)
  intro Y Y' X X'
  have hμ : ∀ a b : D × C,
      Functor.LaxMonoidal.μ (CategoryTheory.Prod.swap D C) a b = 𝟙 _ := fun _ _ => rfl
  rw [Functor.LaxMonoidal.comp_μ, Functor.LaxMonoidal.comp_μ, hμ, hμ]
  simpa using hT X X' Y Y'

end Swap

set_option linter.checkUnivs false in
/-- A braided fusion category with a copy of super vector spaces: a braided fusion category `C`
over `k` and a full and faithful `k`-linear braided functor `e` from `sVec` to `C`.  These are
the arguments `C₁`, `e₁` and `C₂`, `e₂` of `TensorCat.IsSuperTensorProduct`, put together: the
general tests are stated for two factors, and every category and functor of this kind make
one.  Nothing is asked of the image of `e`; that it lies in the Müger centre is the first
condition of the definition. -/
structure Factor (k : Type w) [Field k] where
  /-- The braided fusion category. -/
  C : Type u
  [category : Category.{v} C]
  [preadditive : Preadditive C]
  [linear : Linear k C]
  [monoidalCategory : MonoidalCategory C]
  [braidedCategory : BraidedCategory C]
  [isFusion : IsFusion k C]
  /-- The embedding of super vector spaces. -/
  e : (SuperVec k).1 ⥤ C
  [braided : e.Braided]
  [additive : e.Additive]
  [linearFunctor : e.Linear k]
  [full : e.Full]
  [faithful : e.Faithful]

attribute [local instance] Factor.category Factor.preadditive Factor.linear
  Factor.monoidalCategory Factor.braidedCategory Factor.isFusion Factor.braided Factor.additive
  Factor.linearFunctor Factor.full Factor.faithful

open MonObj in
/-- The algebra `E` has the form of the algebra of the definition: it is a direct sum `𝟙 ⊕ X`,
with unit the inclusion of `𝟙` and with multiplication on `X ⊗ X` an isomorphism `X ⊗ X ≅ 𝟙`
followed by the unit. -/
def IsUnitPlus {P : Type u} [Category.{v} P] [Preadditive P] [MonoidalCategory P] (X E : P)
    [MonObj E] : Prop :=
  ∃ (b : BinaryBicone (𝟙_ P) X) (i : E ≅ b.pt), Nonempty b.IsBilimit ∧ η[E] ≫ i.hom = b.inl ∧
    ∃ φ : X ⊗ X ≅ 𝟙_ P, ((b.inr ≫ i.inv) ⊗ₘ (b.inr ≫ i.inv)) ≫ μ[E] = φ.hom ≫ η[E]

/-- The braiding of the object `X` with itself is the scalar `a`: a boson for `a = 1`, a
fermion for `a = -1`. -/
def SelfBraidingEq {k : Type w} [Field k] {P : Type u} [Category.{v} P] [Preadditive P]
    [Linear k P] [MonoidalCategory P] [BraidedCategory P] (a : k) (X : P) : Prop :=
  (β_ X X).hom = a • 𝟙 (X ⊗ X)

/-- A presentation of the braided category `Z` as a tensor product of the factors `A` and `B`
over `sVec`: the data that the definition asks to exist, put together.  They are a Deligne
product `T : A.C × B.C ⥤ P` with the product braiding; a condensable algebra `E` of the form
`𝟙 ⊕ X`, for `X = T (e₁ f, e₂ f)` and `f` the odd line; and a linear braided equivalence `H`
of `Z` with the local `E`-modules. -/
structure Presentation {k : Type w} [Field k] (A : Factor.{w, v, u₁} k)
    (B : Factor.{w, v, u₂} k) (Z : Type u₃) [Category.{v} Z] [Preadditive Z] [Linear k Z]
    [MonoidalCategory Z] [BraidedCategory Z] where
  /-- The Deligne product of the two categories. -/
  P : Type (max u₁ u₂)
  [category : Category.{v} P]
  [preadditive : Preadditive P]
  [linear : Linear k P]
  [monoidalCategory : MonoidalCategory P]
  [braidedCategory : BraidedCategory P]
  [monoidalPreadditive : MonoidalPreadditive P]
  [monoidalLinear : MonoidalLinear k P]
  [hasCoequalizers : HasCoequalizers P]
  [preservesTensorLeft : ∀ X : P, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [preservesTensorRight : ∀ X : P, PreservesColimitsOfSize.{0, 0} (tensorRight X)]
  /-- The functor `(x, y) ↦ x ⊠ y` to the Deligne product. -/
  T : A.C × B.C ⥤ P
  [monoidal : T.Monoidal]
  isDeligneProduct : IsDeligneProduct k T
  isProdBraided : IsProdBraided T
  /-- The algebra `𝟙 ⊕ X`. -/
  E : P
  [monObj : MonObj E]
  [isCommMonObj : IsCommMonObj E]
  isCondensable : IsCondensable k E
  isUnitPlus :
    IsUnitPlus (T.obj (A.e.obj (SuperVec.fermionLine k), B.e.obj (SuperVec.fermionLine k))) E
  /-- The equivalence of `Z` with the local `E`-modules. -/
  H : Z ⥤ LocalMod E
  [braided : H.Braided]
  [isEquivalence : H.IsEquivalence]
  [additive : H.Additive]
  [linearFunctor : H.Linear k]

attribute [local instance] Presentation.category Presentation.preadditive Presentation.linear
  Presentation.monoidalCategory Presentation.braidedCategory Presentation.monoidalPreadditive
  Presentation.monoidalLinear Presentation.hasCoequalizers Presentation.preservesTensorLeft
  Presentation.preservesTensorRight Presentation.monoidal Presentation.monObj
  Presentation.isCommMonObj Presentation.braided Presentation.isEquivalence
  Presentation.additive Presentation.linearFunctor

/-- The object `x ⊠ y` of the Deligne product of a presentation, for two super vector spaces
`x` and `y`: the image of the object `(e₁ x, e₂ y)`. -/
abbrev Presentation.line {k : Type w} [Field k] {A : Factor.{w, v, u₁} k}
    {B : Factor.{w, v, u₂} k} {Z : Type u₃} [Category.{v} Z] [Preadditive Z] [Linear k Z]
    [MonoidalCategory Z] [BraidedCategory Z] (p : Presentation A B Z) (x y : (SuperVec k).1) :
    p.P :=
  p.T.obj (A.e.obj x, B.e.obj y)

section General

open MonObj

variable {k : Type w} [Field k] [IsAlgClosed k] [CharZero k]
  {A : Factor.{w, v, u₁} k} {B : Factor.{w, v, u₂} k}
  {Z : Type u₃} [Category.{v} Z] [Preadditive Z] [Linear k Z] [MonoidalCategory Z]
  [BraidedCategory Z]
  {Z' : Type u₄} [Category.{v} Z'] [Preadditive Z'] [Linear k Z'] [MonoidalCategory Z']
  [BraidedCategory Z']

/-- The definition unfolded: `Z` is a tensor product of `A` and `B` over `sVec` when the images
of the two embeddings of `sVec` lie in the Müger centres and `Z` has a presentation. -/
theorem isSuperTensorProduct_iff_nonempty_presentation :
    IsSuperTensorProduct k A.e B.e Z ↔
      A.e.essImage ≤ mugerCenter A.C ∧ B.e.essImage ≤ mugerCenter B.C ∧
        Nonempty (Presentation A B Z) := by
  constructor
  · rintro ⟨h₁, h₂, P, _, _, _, _, _, _, _, _, _, _, T, _, hT, hT', E, _, _, hE, hb, H, _, _,
      _, _⟩
    exact ⟨h₁, h₂,
      ⟨{ P := P
         T := T
         isDeligneProduct := hT
         isProdBraided := hT'
         E := E
         isCondensable := hE
         isUnitPlus := hb
         H := H }⟩⟩
  · rintro ⟨h₁, h₂, ⟨p⟩⟩
    exact ⟨h₁, h₂, p.P, inferInstance, inferInstance, inferInstance, inferInstance,
      inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
      p.T, inferInstance, p.isDeligneProduct, p.isProdBraided, p.E, inferInstance,
      inferInstance, p.isCondensable, p.isUnitPlus, p.H, inferInstance, inferInstance,
      inferInstance, inferInstance⟩

/-- The tensor product over `sVec` is determined up to linear braided equivalence only: a
braided category that is equivalent, by a linear braided equivalence, to a tensor product of
`A` and `B` over `sVec` is one. -/
theorem IsSuperTensorProduct.of_equivalence (h : IsSuperTensorProduct k A.e B.e Z) (G : Z' ⥤ Z)
    [G.Braided] [G.IsEquivalence] [G.Additive] [G.Linear k] :
    IsSuperTensorProduct k A.e B.e Z' := by
  obtain ⟨h₁, h₂, ⟨p⟩⟩ := isSuperTensorProduct_iff_nonempty_presentation.1 h
  exact isSuperTensorProduct_iff_nonempty_presentation.2 ⟨h₁, h₂,
    ⟨{ p with
       H := G ⋙ p.H
       braided := inferInstance
       isEquivalence := inferInstance
       additive := inferInstance
       linearFunctor := inferInstance }⟩⟩

/-- The tensor product over `sVec` does not depend on the order of the two factors: a tensor
product of `A` and `B` is one of `B` and `A`, presented by the Deligne product with its two
factors exchanged and the same algebra. -/
theorem IsSuperTensorProduct.symm (h : IsSuperTensorProduct k A.e B.e Z) :
    IsSuperTensorProduct k B.e A.e Z := by
  obtain ⟨h₁, h₂, ⟨p⟩⟩ := isSuperTensorProduct_iff_nonempty_presentation.1 h
  let _ := swapMonoidal (C := B.C) (D := A.C)
  exact isSuperTensorProduct_iff_nonempty_presentation.2 ⟨h₂, h₁,
    ⟨{ P := p.P
       T := CategoryTheory.Prod.swap B.C A.C ⋙ p.T
       isDeligneProduct := isDeligneProduct_swap p.T p.isDeligneProduct
       isProdBraided := isProdBraided_swap p.T p.isProdBraided
       E := p.E
       isCondensable := p.isCondensable
       isUnitPlus := p.isUnitPlus
       H := p.H }⟩⟩

/-- The odd lines of the two copies of `sVec` are transparent in the two factors: the
categories are categories over `sVec`. -/
theorem IsSuperTensorProduct.mugerCenter_fermionLine (h : IsSuperTensorProduct k A.e B.e Z) :
    mugerCenter A.C (A.e.obj (SuperVec.fermionLine k)) ∧
      mugerCenter B.C (B.e.obj (SuperVec.fermionLine k)) :=
  ⟨h.1 _ (A.e.obj_mem_essImage _), h.2.1 _ (B.e.obj_mem_essImage _)⟩

/-- The unit object of a tensor product over `sVec` has only scalar endomorphisms: its
endomorphism space is one-dimensional, so the product is neither the zero category nor a
direct sum of two categories.  The endomorphisms of the unit are those of the algebra `E` as a
module over itself, the left multiplications by the morphisms `𝟙 ⟶ E`, and `E` is connected. -/
theorem IsSuperTensorProduct.finrank_end_unit (h : IsSuperTensorProduct k A.e B.e Z) :
    Module.finrank k (𝟙_ Z ⟶ 𝟙_ Z) = 1 := by
  obtain ⟨-, -, P, _, _, _, _, _, _, _, _, _, _, T, _, -, -, A, _, _, hA, -, H, _, hE, _,
    _⟩ := h
  let ε : 𝟙_ (LocalMod A) ≅ H.obj (𝟙_ Z) := Functor.Monoidal.εIso H
  let φ : (𝟙_ Z ⟶ 𝟙_ Z) →ₗ[k] (𝟙_ P ⟶ A) :=
    { toFun := fun f => η[A] ≫ (ε.hom ≫ H.map f ≫ ε.inv).1
      map_add' := fun f g => by
        rw [H.map_add, Preadditive.add_comp, Preadditive.comp_add]
        exact Preadditive.comp_add ..
      map_smul' := fun r f => by
        rw [H.map_smul, Linear.smul_comp, Linear.comp_smul]
        exact Linear.comp_smul .. }
  have hinj : Function.Injective φ := by
    refine (injective_iff_map_eq_zero φ).2 fun f hf => ?_
    have h1 : (ε.hom ≫ H.map f ≫ ε.inv).1 = 0 :=
      eq_zero_of_one_comp_eq_zero' (A := A) _ (ε.hom ≫ H.map f ≫ ε.inv).2 hf
    have h2 : ε.hom ≫ H.map f ≫ ε.inv = 0 := Subtype.ext h1
    have h3 : H.map f = 0 := by
      have h4 : H.map f = ε.inv ≫ (ε.hom ≫ H.map f ≫ ε.inv) ≫ ε.hom := by simp
      rw [h4, h2, zero_comp, comp_zero]
    exact H.map_injective (h3.trans (H.map_zero _ _).symm)
  have hsurj : Function.Surjective φ := by
    intro g
    let m : 𝟙_ (LocalMod A) ⟶ 𝟙_ (LocalMod A) :=
      ⟨(λ_ A).inv ≫ g ▷ A ≫ μ[A], mul_comp_leftMul' g⟩
    refine ⟨H.preimage (ε.inv ≫ m ≫ ε.hom), ?_⟩
    have h1 : ε.hom ≫ H.map (H.preimage (ε.inv ≫ m ≫ ε.hom)) ≫ ε.inv = m := by
      rw [H.map_preimage]
      simp
    change η[A] ≫ (ε.hom ≫ H.map (H.preimage (ε.inv ≫ m ≫ ε.hom)) ≫ ε.inv).1 = g
    rw [h1]
    exact one_comp_leftMul' g
  rw [← hA.2.2]
  exact (LinearEquiv.ofBijective φ ⟨hinj, hsurj⟩).finrank_eq

/-- The algebra `E` of every presentation of a tensor product over `sVec` is transparent: it
centralizes every object of the Deligne product. -/
theorem IsSuperTensorProduct.centralize_algebra (h : IsSuperTensorProduct k A.e B.e Z)
    (p : Presentation A B Z) (Y : p.P) : Centralize Y p.E := by
  obtain ⟨b, i, ⟨hb⟩, -⟩ := p.isUnitPlus
  exact centralize_of_bicone_unit_obj p.T p.isDeligneProduct p.isProdBraided
    (h.1 _ (A.e.obj_mem_essImage _)) (h.2.1 _ (B.e.obj_mem_essImage _)) b hb i Y

/-- The category of all modules is recovered: in every presentation of a tensor product over
`sVec`, every action of the algebra `E` on an object is local, so that the local `E`-modules
of the definition are all the `E`-modules. -/
theorem IsSuperTensorProduct.braiding_comp_braiding_comp_act
    (h : IsSuperTensorProduct k A.e B.e Z) (p : Presentation A B Z) {X : p.P}
    (a : X ⊗ p.E ⟶ X) : (β_ X p.E).hom ≫ (β_ p.E X).hom ≫ a = a := by
  rw [← Category.assoc, (IsSuperTensorProduct.centralize_algebra h p X : _ = 𝟙 _), Category.id_comp]

/-- The algebra of the definition is built on the largest Tannakian subcategory of
`sVec ⊠ sVec`.  A tensor product over `sVec` has a presentation in which the diagonal line
`X = f ⊠ f` is a boson, its braiding with itself being the identity, while the two other
non-trivial lines `f ⊠ 𝟙` and `𝟙 ⊠ f` of `sVec ⊠ sVec` are fermions, with braiding `-1` with
themselves: the unit object and `X` span the only copy of the representations of `ℤ/2` in
`sVec ⊠ sVec`.  The same holds in every presentation. -/
theorem IsSuperTensorProduct.exists_braiding_diagonal (h : IsSuperTensorProduct k A.e B.e Z) :
    ∃ p : Presentation A B Z,
      SelfBraidingEq (1 : k) (p.line (SuperVec.fermionLine k) (SuperVec.fermionLine k)) ∧
      SelfBraidingEq (-1 : k) (p.line (SuperVec.fermionLine k) (𝟙_ _)) ∧
      SelfBraidingEq (-1 : k) (p.line (𝟙_ _) (SuperVec.fermionLine k)) := by
  obtain ⟨-, -, ⟨p⟩⟩ := isSuperTensorProduct_iff_nonempty_presentation.1 h
  have hf := braiding_fermionLine (k := k)
  have hu := braiding_unit_self (k := k) (C := (SuperVec k).1)
  refine ⟨p, ?_, ?_, ?_⟩
  · exact (braiding_prod_self p.T p.isDeligneProduct p.isProdBraided
      (braiding_map_eq_smul A.e hf) (braiding_map_eq_smul B.e hf)).trans
      (by rw [neg_mul_neg, _root_.one_mul])
  · exact (braiding_prod_self p.T p.isDeligneProduct p.isProdBraided
      (braiding_map_eq_smul A.e hf) (braiding_map_eq_smul B.e hu)).trans
      (by rw [_root_.mul_one])
  · exact (braiding_prod_self p.T p.isDeligneProduct p.isProdBraided
      (braiding_map_eq_smul A.e hu) (braiding_map_eq_smul B.e hf)).trans
      (by rw [_root_.one_mul])

/-- The algebra of the definition does not depend on the isomorphism `X ⊗ X ≅ 𝟙` that gives
its multiplication: a tensor product over `sVec` has a presentation in which every algebra
`E'` of the Deligne product of the form `𝟙 ⊕ X`, for `X = f ⊠ f`, is isomorphic, as an
algebra, to the algebra `E` of the presentation.  This uses that the field is algebraically
closed: two isomorphisms `X ⊗ X ≅ 𝟙` differ by a scalar, and a square root of it rescales the
summand `X`.  The same holds in every presentation. -/
theorem IsSuperTensorProduct.exists_algebra_unique (h : IsSuperTensorProduct k A.e B.e Z) :
    ∃ p : Presentation A B Z, ∀ (E' : p.P) [MonObj E'],
      IsUnitPlus (p.line (SuperVec.fermionLine k) (SuperVec.fermionLine k)) E' →
        ∃ g : p.E ≅ E', IsMonHom g.hom := by
  obtain ⟨-, -, ⟨p⟩⟩ := isSuperTensorProduct_iff_nonempty_presentation.1 h
  obtain ⟨b, i, ⟨hb⟩, hη, φ, hφ⟩ := p.isUnitPlus
  refine ⟨p, ?_⟩
  rintro E' _ ⟨b', i', ⟨hb'⟩, hη', φ', hφ'⟩
  exact exists_algebra_iso_of_bicone_unit_mul p.isCondensable.2.2 b hb i hη φ hφ b' hb' i' hη'
    φ' hφ'

end General

section Bridge

variable {A : Factor.{0, 0, u₁} ℂ} {B : Factor.{0, 0, u₂} ℂ}
  {Z : Type u₃} [Category.{0} Z] [Preadditive Z] [Linear ℂ Z] [MonoidalCategory Z]
  [BraidedCategory Z]

/-- Link with the diagonal condensation of the product of modular extensions over `sVec`
(Lan, Kong and Wen): over the complex numbers, when the embeddings `e₁` and `e₂` of super
vector spaces land in the Müger centres, a diagonal condensation of `(C₁, e₁)` and `(C₂, ι')`
along the odd line, where `ι'` sends the fermion of the representation model of `sVec` to
`e₂ f`, is a tensor product of `C₁` and `C₂` over `sVec`. -/
theorem isSuperTensorProduct_of_isDiagonalCondensation
    (h₁ : A.e.essImage ≤ mugerCenter A.C) (h₂ : B.e.essImage ≤ mugerCenter B.C)
    {ι' : SVec.1 ⥤ B.C} (t : ι'.obj SVec.fermion ≅ B.e.obj (SuperVec.fermionLine ℂ))
    {j : (SuperVec ℂ).1 ⥤ Z} [j.Monoidal]
    (h : IsDiagonalCondensation A.e ι' j (SuperVec.fermionLine ℂ)) :
    IsSuperTensorProduct ℂ A.e B.e Z := by
  obtain ⟨P, _, _, _, _, _, _, _, _, _, _, T, _, hT, hT', E, _, _, hE, hb, H, _, hHe, hHa,
    hHl, -⟩ := h
  exact ⟨h₁, h₂, P, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, T, inferInstance,
    hT, hT', E, inferInstance, inferInstance, hE,
    exists_bicone_unit_mul_of_iso (T.mapIso (Iso.prod (Iso.refl _) t.symm)) hb, H,
    inferInstance, hHe, hHa, hHl⟩

/-- Converse link: over the complex numbers, a tensor product `Z` of `C₁` and `C₂` over `sVec`
is a diagonal condensation of `(C₁, 𝟭)` and `(C₂, ι')` along `e₁ f`, for some additive braided
functor `j : C₁ ⥤ Z`, the embedding of the first factor: the free module functor
`c ↦ T (c, 𝟙) ⊗ E` followed by the inverse of the equivalence of `Z` with the `E`-modules. -/
theorem IsSuperTensorProduct.exists_isDiagonalCondensation
    (h : IsSuperTensorProduct ℂ A.e B.e Z) {ι' : SVec.1 ⥤ B.C}
    (t : ι'.obj SVec.fermion ≅ B.e.obj (SuperVec.fermionLine ℂ)) :
    ∃ (j : A.C ⥤ Z) (_ : j.Braided), j.Additive ∧
      IsDiagonalCondensation (𝟭 A.C) ι' j (A.e.obj (SuperVec.fermionLine ℂ)) := by
  obtain ⟨-, -, ⟨p⟩⟩ := isSuperTensorProduct_iff_nonempty_presentation.1 h
  have hc : ∀ W : p.P, Centralize W p.E := IsSuperTensorProduct.centralize_algebra h p
  obtain ⟨b', i', ⟨hb'⟩, -, φ', -⟩ := exists_bicone_unit_mul_of_iso
    (p.T.mapIso (Iso.prod (Iso.refl (A.e.obj (SuperVec.fermionLine ℂ))) t)) p.isUnitPlus
  let _ := Functor.constUnitMonoidalB A.C (D := B.C)
  let _ : (Functor.prod' (𝟭 A.C) ((Functor.const A.C).obj (𝟙_ B.C)) ⋙ p.T).Braided :=
    prodConstCompBraided (𝟭 A.C) p.T p.isProdBraided
  have : (Functor.prod' (𝟭 A.C) ((Functor.const A.C).obj (𝟙_ B.C)) ⋙ p.T).Additive :=
    ⟨fun {X Y f g} => by
      obtain ⟨e, he⟩ := p.isDeligneProduct.exists_homEquiv X Y (𝟙_ B.C) (𝟙_ B.C)
      exact map_add_left_of_tmul (k := ℂ) e.toLinearMap he f g (𝟙 (𝟙_ B.C))⟩
  have hfree := isDiagonalCondensation_freeFunctor (ι := 𝟭 A.C) ι' p.T p.isDeligneProduct
    p.isProdBraided p.E p.isCondensable b' hb' i' φ' (fun c => hc _)
  let _ : p.H.asEquivalence.functor.Braided := inferInstanceAs p.H.Braided
  let _ := inverseBraided p.H.asEquivalence
  have : p.H.asEquivalence.functor.Additive := inferInstanceAs p.H.Additive
  let F := LocalMod.freeFunctor (Functor.prod' (𝟭 A.C) ((Functor.const A.C).obj (𝟙_ B.C)) ⋙ p.T)
    (fun c => hc _)
  let e : (F ⋙ p.H.asEquivalence.inverse) ⋙ p.H ≅ F :=
    Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft F p.H.asEquivalence.counitIso ≪≫
      Functor.rightUnitor F
  have : NatTrans.IsMonoidal e.hom := by
    change NatTrans.IsMonoidal ((Functor.associator _ _ _).hom ≫
      Functor.whiskerLeft F p.H.asEquivalence.counit ≫ (Functor.rightUnitor F).hom)
    have := isMonoidal_inverseMonoidal p.H.asEquivalence
    infer_instance
  exact ⟨F ⋙ p.H.asEquivalence.inverse, inferInstance, inferInstance,
    hfree.of_equivalence p.H e⟩

/-- The tensor product over `sVec` comes with a braided embedding of the first factor: over the
complex numbers there is a full and faithful additive braided functor from `C₁` to any tensor
product of `C₁` and `C₂` over `sVec`, so the braiding of the product restricts to that of
`C₁`.  It is the free module functor `c ↦ T (c, 𝟙) ⊗ E`; it is full because the unit object
of `C₂` has only scalar endomorphisms and no non-zero morphism to the image of the odd line,
the embedding `e₂` being full and faithful. -/
theorem IsSuperTensorProduct.exists_braided_full_faithful
    (h : IsSuperTensorProduct ℂ A.e B.e Z) :
    ∃ (j : A.C ⥤ Z) (_ : j.Braided), j.Additive ∧ j.Full ∧ j.Faithful := by
  obtain ⟨t₀⟩ := VecG.nonempty_inv_toSVec_fermion_iso
  let t₁ : ((VecG.toSVec (mulAbelianCocycles₃.toCocycle (VecG.sVecCocycle ℂ))).inv ⋙ B.e).obj
      SVec.fermion ≅ B.e.obj (SuperVec.fermionLine ℂ) := B.e.mapIso t₀
  obtain ⟨j, _, hadd, hj⟩ := IsSuperTensorProduct.exists_isDiagonalCondensation h t₁
  refine ⟨j, inferInstance, hadd, hj.full (fun t => ?_) (fun t => ?_), hj.faithful⟩
  · obtain ⟨a, ha⟩ := (IsFusion.unit_end (k := ℂ) (C := B.C)).2 t
    exact ⟨a, ha.symm.trans (Algebra.algebraMap_eq_smul_one a)⟩
  · obtain ⟨g, hg⟩ := B.e.map_surjective (X := 𝟙_ (SuperVec ℂ).1) (Y := SuperVec.fermionLine ℂ)
      ((Functor.Monoidal.εIso B.e).inv ≫ t ≫ t₁.hom)
    have hg0 : g = 0 := VecG.single_hom_eq_zero (k := ℂ)
      (ω := mulAbelianCocycles₃.toCocycle (VecG.sVecCocycle ℂ)) (g := 1)
      (h := Multiplicative.ofAdd (1 : ZMod 2)) (by decide) g
    have h1 : (Functor.Monoidal.εIso B.e).inv ≫ t ≫ t₁.hom = 0 := by
      rw [← hg, hg0, B.e.map_zero]
    have h2 : t ≫ t₁.hom = 0 := by
      rw [← cancel_epi (Functor.Monoidal.εIso B.e).inv, h1, comp_zero]
    rw [← cancel_mono t₁.hom, h2, zero_comp]

/-- The second factor embeds in the same way: over the complex numbers there is a full and
faithful additive braided functor from `C₂` to any tensor product of `C₁` and `C₂` over
`sVec`, which is a tensor product of `C₂` and `C₁`.  So the braiding of the product restricts
to the braidings of both factors. -/
theorem IsSuperTensorProduct.exists_braided_full_faithful_right
    (h : IsSuperTensorProduct ℂ A.e B.e Z) :
    ∃ (j : B.C ⥤ Z) (_ : j.Braided), j.Additive ∧ j.Full ∧ j.Faithful :=
  IsSuperTensorProduct.exists_braided_full_faithful (IsSuperTensorProduct.symm h)

end Bridge

section Example

/-- Super vector spaces form a fusion category; used as an instance in the tests below. -/
local instance superVec_isFusion : IsFusion ℂ (SuperVec ℂ).1 := SuperVecSanity.isFusion ℂ

/-- Super vector spaces are their own tensor square over super vector spaces:
`sVec ⊠_sVec sVec = sVec`, for the identity embeddings.  The Deligne square is the category of
`ℤ/2 × ℤ/2`-graded vector spaces, the algebra is `δ_(0, 0) ⊕ δ_(1, 1)`, and every local module
is free on an object of the first factor. -/
theorem isSuperTensorProduct_superVec :
    IsSuperTensorProduct ℂ (𝟭 (SuperVec ℂ).1) (𝟭 (SuperVec ℂ).1) (SuperVec ℂ).1 := by
  obtain ⟨t⟩ := VecG.nonempty_inv_toSVec_fermion_iso
  have hμ : ∀ F : (SuperVec ℂ).1 ⥤ (SuperVec ℂ).1, F.essImage ≤ mugerCenter (SuperVec ℂ).1 :=
    fun F => by rw [SuperVecSanity.mugerCenter_eq_top]; exact le_top
  have h : IsDiagonalCondensation (𝟭 (SuperVec ℂ).1)
      (VecG.toSVec (mulAbelianCocycles₃.toCocycle (VecG.sVecCocycle ℂ))).inv
      (𝟭 (SuperVec ℂ).1) ((𝟭 (SuperVec ℂ).1).obj (SuperVec.fermionLine ℂ)) :=
    isDiagonalCondensation_sVecModel
  exact isSuperTensorProduct_of_isDiagonalCondensation (A := ⟨(SuperVec ℂ).1, 𝟭 _⟩)
    (B := ⟨(SuperVec ℂ).1, 𝟭 _⟩) (hμ _) (hμ _) t h

end Example

section Square

open VecG

/-- The embedding of super vector spaces into the first factor of their Deligne square
`sVec ⊠ sVec`, the symmetric category of `ℤ/2 × ℤ/2`-graded vector spaces with braiding
`(-1)^(a a' + b b')`: the odd line goes to the line `(1, 0)`. -/
noncomputable def sVecSqEmbedding : (SuperVec ℂ).1 ⥤ SVecSq :=
  pushforward sVecSqFst.toCocycleHom

/-- The embedding of the first factor is braided; used as an instance in the tests below. -/
noncomputable local instance sVecSqEmbedding_braided : sVecSqEmbedding.Braided :=
  VecG.pushforward_braided sVecSqFst

/-- The embedding of the first factor is additive; used as an instance in the tests below. -/
local instance sVecSqEmbedding_additive : sVecSqEmbedding.Additive :=
  VecG.pushforward_additive sVecSqFst.toCocycleHom

/-- The embedding of the first factor is linear; used as an instance in the tests below. -/
local instance sVecSqEmbedding_linear : sVecSqEmbedding.Linear ℂ :=
  VecG.pushforward_linear sVecSqFst.toCocycleHom

/-- The embedding of the first factor is full; used as an instance in the tests below. -/
local instance sVecSqEmbedding_full : sVecSqEmbedding.Full :=
  VecG.pushforward_full _ fun _ _ h => Multiplicative.toAdd.injective
    (congrArg (fun p : Multiplicative (ZMod 2 × ZMod 2) => p.toAdd.1) h)

/-- The embedding of the first factor is faithful; used as an instance in the tests below. -/
local instance sVecSqEmbedding_faithful : sVecSqEmbedding.Faithful :=
  VecG.pushforward_faithful sVecSqFst.toCocycleHom

/-- The embedding `a ↦ ((a, 0), 0)` of the model of super vector spaces into the cube
`(ℤ/2 × ℤ/2) × ℤ/2` with braiding `(-1)^(a a' + b b' + c c')`. -/
def sVecToCube : AbelianCocycleHom (sVecCocycle ℂ)
    (mulAbelianCocycles₃.prod sVecSqCocycle (sVecCocycle ℂ)) where
  toMonoidHom := sVecSqFst.toMonoidHom.prod 1
  map_cocycle _ _ _ := mul_one 1
  map_braid a b :=
    (congrArg (sVecSqCocycle.1.2 (sVecSqFst.toMonoidHom a) (sVecSqFst.toMonoidHom b) * ·)
      (zsign_zero ℂ)).trans ((mul_one _).trans (sVecSqFst.map_braid a b))

/-- The section `((a, b), c) ↦ ((a, b), (0, c))` of the square of `sVec ⊠ sVec`. -/
def cubeSection : AbelianCocycleHom (mulAbelianCocycles₃.prod sVecSqCocycle (sVecCocycle ℂ))
    (mulAbelianCocycles₃.prod sVecSqCocycle sVecSqCocycle) where
  toMonoidHom := (MonoidHom.fst _ _).prod (sVecSqSnd.toMonoidHom.comp (MonoidHom.snd _ _))
  map_cocycle _ _ _ := rfl
  map_braid a b := congrArg (sVecSqCocycle.1.2 a.1 b.1 * ·) (sVecSqSnd.map_braid a.2 b.2)

/-- A second example, with factors larger than `sVec` whose Müger centres are larger than the
images of `sVec`: for the symmetric category `sVec ⊠ sVec` of `ℤ/2 × ℤ/2`-graded vector
spaces, with `sVec` embedded as the first factor,
`(sVec ⊠ sVec) ⊠_sVec (sVec ⊠ sVec) = sVec ⊠ sVec ⊠ sVec`, the category of
`(ℤ/2 × ℤ/2) × ℤ/2`-graded vector spaces with braiding `(-1)^(a a' + b b' + c c')`.  The
Deligne product is the category of `(ℤ/2)^4`-graded vector spaces, the algebra is
`δ_0 ⊕ δ_((1, 0), (1, 0))`, and its modules are free on the objects with degrees
`((a, b), (0, c))`. -/
theorem isSuperTensorProduct_sVecSq :
    IsSuperTensorProduct ℂ sVecSqEmbedding sVecSqEmbedding
      (VecG ℂ (mulAbelianCocycles₃.toCocycle
        (mulAbelianCocycles₃.prod sVecSqCocycle (sVecCocycle ℂ)))) := by
  have hpair : ∀ p q : Multiplicative (ZMod 2 × ZMod 2),
      sVecSqCocycle.1.2 p q * sVecSqCocycle.1.2 q p = 1 := fun p q => by
    refine (signCocycle_pairing _ _ _ _ _).trans ?_
    rw [mul_comm q.toAdd.1, mul_comm q.toAdd.2, CharTwo.add_self_eq_zero]
    exact zsign_zero ℂ
  have hne : sVecSqFst.toMonoidHom (Multiplicative.ofAdd 1) ≠ 1 := fun h =>
    absurd (congrArg (fun p : Multiplicative (ZMod 2 × ZMod 2) => p.toAdd.1) h) (by decide)
  have hinj : Function.Injective cubeSection.toMonoidHom := fun a b h => by
    have h1 : a.1 = b.1 := congrArg (fun q :
      Multiplicative (ZMod 2 × ZMod 2) × Multiplicative (ZMod 2 × ZMod 2) => q.1) h
    have h2 : a.2.toAdd = b.2.toAdd := congrArg (fun q :
      Multiplicative (ZMod 2 × ZMod 2) × Multiplicative (ZMod 2 × ZMod 2) => q.2.toAdd.2) h
    exact Prod.ext h1 (Multiplicative.toAdd.injective h2)
  have hs : ∀ g : Multiplicative (ZMod 2 × ZMod 2) × Multiplicative (ZMod 2 × ZMod 2),
      (g * (sVecSqFst.toMonoidHom (Multiplicative.ofAdd 1),
        sVecSqFst.toMonoidHom (Multiplicative.ofAdd 1))).2.toAdd.1 = 0 ↔ ¬ g.2.toAdd.1 = 0 :=
    fun g => by
      have h : ∀ y : ZMod 2, y + 1 = 0 ↔ ¬ y = 0 := by decide
      exact h g.2.toAdd.1
  have hmem : ∀ g : Multiplicative (ZMod 2 × ZMod 2) × Multiplicative (ZMod 2 × ZMod 2),
      g.2.toAdd.1 = 0 → g ∈ Set.range cubeSection.toMonoidHom := fun g hg => by
    refine ⟨(g.1, Multiplicative.ofAdd g.2.toAdd.2), Prod.ext rfl ?_⟩
    have h1 : ((0 : ZMod 2), g.2.toAdd.2) = g.2.toAdd := Prod.ext hg.symm rfl
    exact Multiplicative.toAdd.injective h1
  have h : IsDiagonalCondensation (pushforward sVecSqFst.toCocycleHom) (ofSVec sVecSqFst)
      (pushforward sVecToCube.toCocycleHom) (single ℂ _ (Multiplicative.ofAdd (1 : ZMod 2))) := by
    refine isDiagonalCondensation_of_section sVecSqFst sVecSqFst sVecToCube cubeSection
      (fun _ _ _ => rfl) (fun _ _ _ => rfl) hne
      (fun b => Prod.ext rfl (map_one sVecSqSnd.toMonoidHom)) hinj
      (fun g => g.2.toAdd.1 = 0) hs (fun _ => rfl) (fun g hg _ => hmem g hg) (fun g => ?_)
    rw [mulAbelianCocycles₃.prod_braid, mulAbelianCocycles₃.prod_braid, mul_mul_mul_comm,
      hpair, hpair, mul_one]
  obtain ⟨t⟩ := nonempty_ofSVec_fermion_iso sVecSqFst
  have hμ : sVecSqEmbedding.essImage ≤ mugerCenter SVecSq :=
    fun X _ => (TensorCat.mugerCenter_iff SVecSq).2 fun Y => centralize_sVecSq X Y
  let _ : (show (SuperVec ℂ).1 ⥤ _ from pushforward sVecToCube.toCocycleHom).Monoidal :=
    inferInstanceAs (pushforward sVecToCube.toCocycleHom).Monoidal
  exact isSuperTensorProduct_of_isDiagonalCondensation (A := ⟨SVecSq, sVecSqEmbedding⟩)
    (B := ⟨SVecSq, sVecSqEmbedding⟩) hμ hμ t h

end Square

section Toric

open VecG

/-- The diagonal embedding of super vector spaces into the toric code, the category of
`ℤ/2 × ℤ/2`-graded vector spaces with braiding `(-1)^(a b')`: the odd line goes to the
fermion `(1, 1)`. -/
noncomputable def toricEmbedding :
    (SuperVec ℂ).1 ⥤ VecG ℂ (mulAbelianCocycles₃.toCocycle (toricCocycle ℂ)) :=
  pushforward (sVecToToric ℂ).toCocycleHom

/-- The diagonal embedding is braided; used as an instance in the tests below. -/
noncomputable local instance toricEmbedding_braided : toricEmbedding.Braided :=
  VecG.pushforward_braided (sVecToToric ℂ)

/-- The diagonal embedding is additive; used as an instance in the tests below. -/
local instance toricEmbedding_additive : toricEmbedding.Additive :=
  VecG.pushforward_additive (sVecToToric ℂ).toCocycleHom

/-- The diagonal embedding is linear; used as an instance in the tests below. -/
local instance toricEmbedding_linear : toricEmbedding.Linear ℂ :=
  VecG.pushforward_linear (sVecToToric ℂ).toCocycleHom

/-- The diagonal embedding is full; used as an instance in the tests below. -/
local instance toricEmbedding_full : toricEmbedding.Full :=
  VecG.pushforward_sVecToToric_full ℂ

/-- The diagonal embedding is faithful; used as an instance in the tests below. -/
local instance toricEmbedding_faithful : toricEmbedding.Faithful :=
  VecG.pushforward_faithful (sVecToToric ℂ).toCocycleHom

/-- Non-example: the embeddings must land in the Müger centres.  The toric code contains
super vector spaces along the diagonal, and the image is a symmetric subcategory, but its
fermion `(1, 1)` is not transparent: its double braiding with the line `(1, 0)` is `-1`.  So
no braided category is a tensor product over `sVec` of the toric code with itself. -/
theorem not_isSuperTensorProduct_toric {Z : Type u₃} [Category.{0} Z] [Preadditive Z]
    [Linear ℂ Z] [MonoidalCategory Z] [BraidedCategory Z] :
    ¬ IsSuperTensorProduct ℂ toricEmbedding toricEmbedding Z := by
  intro h
  have h1 := (VecG.mugerCenter_iff _).1
    (h.1 _ (toricEmbedding.obj_mem_essImage (SuperVec.fermionLine ℂ)))
    PUnit.unit (Multiplicative.ofAdd ((1, 0) : ZMod 2 × ZMod 2))
  rw [toricCocycle_pairing, zsign_eq_one_iff ℂ two_ne_zero] at h1
  exact absurd h1 (by decide)

/-- In particular the toric code is not its own tensor square over `sVec`, although it is its
own square as a modular extension of `sVec` (`TensorCat.isProductOverSVec_toric_toric`), where
the diagonal fermion is condensed without any transparency: the tensor product over `sVec` is
for categories over `sVec`, the product of modular extensions for categories containing
`sVec`. -/
theorem not_isSuperTensorProduct_toric_toric :
    ¬ IsSuperTensorProduct ℂ toricEmbedding toricEmbedding
      (VecG ℂ (mulAbelianCocycles₃.toCocycle (toricCocycle ℂ))) :=
  not_isSuperTensorProduct_toric

end Toric

section Rep

open VecG

attribute [local instance] superVec_isFusion

/-- Non-example: the braiding of a tensor product over `sVec` is determined.  The category of
`ℤ/2`-graded vector spaces with the trivial braiding, that of the representations of `ℤ/2`,
has the objects, the morphisms and the tensor product of super vector spaces, and another
braiding; it is not `sVec ⊠_sVec sVec`, which is `sVec`.  A tensor product contains the image
of the odd line of the first factor under an additive braided functor: an object with square
the unit object and with braiding `-1` with itself.  There is none among the representations
of `ℤ/2`. -/
theorem not_isSuperTensorProduct_superVec_rep :
    ¬ IsSuperTensorProduct ℂ (𝟭 (SuperVec ℂ).1) (𝟭 (SuperVec ℂ).1)
      (VecG ℂ (mulAbelianCocycles₃.toCocycle
        (1 : mulAbelianCocycles₃ (Multiplicative (ZMod 2)) ℂˣ))) := by
  intro h
  obtain ⟨j, _, _, -, -⟩ := IsSuperTensorProduct.exists_braided_full_faithful
    (A := ⟨(SuperVec ℂ).1, 𝟭 _⟩) (B := ⟨(SuperVec ℂ).1, 𝟭 _⟩) h
  obtain ⟨e⟩ := nonempty_single_tensor_single_iso (k := ℂ)
    (ω := mulAbelianCocycles₃.toCocycle (sVecCocycle ℂ)) (Multiplicative.ofAdd (1 : ZMod 2))
    (Multiplicative.ofAdd (1 : ZMod 2))
  obtain ⟨u⟩ := nonempty_unit_iso_single (k := ℂ)
    (ω := mulAbelianCocycles₃.toCocycle (sVecCocycle ℂ))
  refine not_exists_transparent_fermion (k := ℂ)
    (ζ := (1 : mulAbelianCocycles₃ (Multiplicative (ZMod 2)) ℂˣ)) two_ne_zero (fun _ _ => rfl)
    ⟨j.obj (SuperVec.fermionLine ℂ), (VecG.mugerCenter_iff _).2 fun _ _ => mul_one 1, ?_, ⟨?_⟩⟩
  · exact braiding_map_eq_neg j (by rw [braiding_fermionLine, neg_smul, one_smul])
  · exact Functor.Monoidal.μIso j _ _ ≪≫ j.mapIso (e ≪≫ u.symm) ≪≫
      (Functor.Monoidal.εIso j).symm

end Rep

end SuperTensorProductSanity

end TensorCat
