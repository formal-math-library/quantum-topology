/-
Tests for `Canon.TensorCat.QuotientBraided`: the braiding and the twist of the quotient of a
braided linear monoidal category by a tensor ideal.
-/
import Canon.TensorCat.QuotientBraided
import Canon.TensorCat.QuotientPivotal
import Canon.TensorCat.Ribbon
import Canon.Lemmas.TensorCat.TensorIdeal
import Canon.Lemmas.TensorCat.PointedPivotal
import Canon.Lemmas.TensorCat.PointedExamples
import Canon.Lemmas.TensorCat.PointedCharacter
import Canon.TensorCat.NegligibleIdeal
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic.NormNum

/-!
# Tests: the braiding and the twist of a quotient by a tensor ideal

* In general: the braiding of the quotient is the only braiding for which the quotient functor
  sends braidings to braidings; the quotient functor, with its monoidal structure, is a braided
  functor; a twist of the category descends to a twist of the quotient, and a ribbon structure
  to a ribbon structure.
* The descent of automorphisms of the identity functor sends the identity to the identity,
  composites to composites and inverses to inverses, and the induced automorphism is the only
  one whose components at classes are the classes of the components.  The quotient of a
  symmetric category is symmetric, and the double braiding of two classes is the identity
  exactly when the double braiding of the objects is the identity modulo the ideal.
* In a quotient of the pointed braided category of a bicharacter `b` (objects the elements of
  an abelian group, braiding `c_{x,y} = b(x, y)`): the braiding of the classes of `x` and `y` is
  the class of the scalar `b(x, y)`; when `b(x, y) b(y, x) ≠ 1` and the ideal does not contain
  the identity of `x ⊗ y`, the double braiding of the two classes is not the identity, so the
  quotient is not symmetric; the automorphism of the identity induced by scalars `t` has the
  scalar `t(x)` on the class of `x`, and it is not the identity when `t(x) ≠ 1` and the ideal
  does not contain the identity of `x`; the twist `b(x, x)` descends to a ribbon structure.
* In the toric code modulo the zero and the negligible ideal: the classes of `e` and `m` have a
  non-trivial double braiding, and the class of the fermion `e ⊗ m` has twist `-1`.
-/

namespace CategoryTheory

namespace TensorIdeal

namespace Quotient

open MonoidalCategory TensorCat

universe w v u

section General

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  (I : TensorIdeal k C) [BraidedCategory C]

/-- The braiding of the quotient is the only braiding of the quotient for which the quotient
functor sends the braiding of two objects to the braiding of their classes. -/
theorem braiding_eq_of_map_braiding (b : BraidedCategory I.Quotient)
    (h : ∀ X Y : C, I.quotientFunctor.map (β_ X Y).hom =
      (b.braiding (I.quotientFunctor.obj X) (I.quotientFunctor.obj Y)).hom)
    (X Y : I.Quotient) :
    b.braiding X Y = (Quotient.braidedCategory I).braiding X Y := by
  obtain ⟨X⟩ := X
  obtain ⟨Y⟩ := Y
  exact Iso.ext (h X Y).symm

/-- A twist of a braided category descends to a twist of its quotient by a tensor ideal. -/
theorem isTwist_natIsoId (θ : 𝟭 C ≅ 𝟭 C) (h : IsTwist θ) : IsTwist (Quotient.natIsoId I θ) := by
  rintro ⟨X⟩ ⟨Y⟩
  have h1 := congrArg I.quotientFunctor.map (h X Y)
  rw [Functor.map_comp, Functor.map_comp, quotientFunctor_map_tensorHom] at h1
  exact h1

/-- A ribbon structure of a braided category with duals descends to a ribbon structure of its
quotient by a tensor ideal. -/
theorem isRibbon_natIsoId [RightRigidCategory C] (θ : 𝟭 C ≅ 𝟭 C) (h : IsRibbon θ) :
    IsRibbon (Quotient.natIsoId I θ) := by
  refine ⟨isTwist_natIsoId I θ h.1, ?_⟩
  rintro ⟨X⟩
  have h1 := congrArg I.quotientFunctor.map (h.2 X)
  rw [quotientFunctor_map_rightAdjointMate] at h1
  exact h1

/-- The quotient functor is a braided functor: with its monoidal structure `δ`, `μ` it carries
the braiding of two objects to the braiding of their classes. -/
theorem quotientFunctor_map_braiding (X Y : C) :
    I.quotientFunctor.map (β_ X Y).hom =
      Functor.OplaxMonoidal.δ I.quotientFunctor X Y ≫
        (β_ (I.quotientFunctor.obj X) (I.quotientFunctor.obj Y)).hom ≫
        Functor.LaxMonoidal.μ I.quotientFunctor Y X := by
  change I.quotientFunctor.map (β_ X Y).hom =
    𝟙 (I.quotientFunctor.obj (X ⊗ Y)) ≫ I.quotientFunctor.map (β_ X Y).hom ≫
      𝟙 (I.quotientFunctor.obj (Y ⊗ X))
  rw [Category.id_comp, Category.comp_id]

end General

section Descent

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  (I : TensorIdeal k C)

/-- The identity automorphism of the identity functor descends to the identity automorphism of
the identity functor of the quotient. -/
theorem natIsoId_refl : Quotient.natIsoId I (Iso.refl (𝟭 C)) = Iso.refl (𝟭 I.Quotient) := by
  ext ⟨X⟩
  exact I.quotientFunctor.map_id X

/-- The composite of two automorphisms of the identity functor descends to the composite of
the automorphisms that they induce on the quotient. -/
theorem natIsoId_trans (θ θ' : 𝟭 C ≅ 𝟭 C) :
    Quotient.natIsoId I (θ ≪≫ θ') = Quotient.natIsoId I θ ≪≫ Quotient.natIsoId I θ' := by
  ext ⟨X⟩
  exact I.quotientFunctor.map_comp (θ.hom.app X) (θ'.hom.app X)

/-- The inverse of an automorphism of the identity functor descends to the inverse of the
automorphism that it induces on the quotient. -/
theorem natIsoId_symm (θ : 𝟭 C ≅ 𝟭 C) :
    Quotient.natIsoId I θ.symm = (Quotient.natIsoId I θ).symm := by
  ext ⟨X⟩
  rfl

/-- The induced automorphism is the only automorphism of the identity functor of the quotient
whose component at the class of an object is the class of the original component. -/
theorem natIsoId_unique (θ : 𝟭 C ≅ 𝟭 C) (η : 𝟭 I.Quotient ≅ 𝟭 I.Quotient)
    (h : ∀ X : C, η.hom.app (I.quotientFunctor.obj X) = I.quotientFunctor.map (θ.hom.app X)) :
    η = Quotient.natIsoId I θ := by
  ext ⟨X⟩
  exact h X

/-- The quotient of a symmetric category is symmetric: the double braiding of two objects of
the quotient is the identity. -/
theorem braiding_comp_braiding_of_symmetric [SymmetricCategory C] (X Y : I.Quotient) :
    (β_ X Y).hom ≫ (β_ Y X).hom = 𝟙 (X ⊗ Y) := by
  obtain ⟨X⟩ := X
  obtain ⟨Y⟩ := Y
  have h := congrArg I.quotientFunctor.map (SymmetricCategory.symmetry X Y)
  rw [Functor.map_comp, Functor.map_id] at h
  exact h

/-- The double braiding of the classes of two objects is the identity exactly when the double
braiding of the objects differs from the identity by a morphism of the ideal. -/
theorem braiding_comp_braiding_eq_id_iff [BraidedCategory C] (X Y : C) :
    (β_ (I.quotientFunctor.obj X) (I.quotientFunctor.obj Y)).hom ≫
        (β_ (I.quotientFunctor.obj Y) (I.quotientFunctor.obj X)).hom =
      𝟙 (I.quotientFunctor.obj X ⊗ I.quotientFunctor.obj Y) ↔
      (β_ X Y).hom ≫ (β_ Y X).hom - 𝟙 (X ⊗ Y) ∈ I.hom (X ⊗ Y) (X ⊗ Y) := by
  rw [← quotientFunctor_map_eq_iff, Functor.map_comp, Functor.map_id]
  rfl

end Descent

section Pointed

variable {G : Type u} [AddCommGroup G] {k : Type v} [Field k] (b : Bicharacter G k)
  (I : TensorIdeal k (Pointed b))

/-- In a quotient of the pointed braided category of a bicharacter `b`, the braiding of the
classes of `x` and `y` is the class of the scalar `b(x, y)`. -/
theorem braiding_hom_pointed (x y : Pointed b) :
    (β_ (I.quotientFunctor.obj x) (I.quotientFunctor.obj y)).hom =
      I.quotientFunctor.map
        (Pointed.ofScalar (b.toFun x.deg y.deg : k) (add_comm x.deg y.deg) : x ⊗ y ⟶ y ⊗ x) :=
  rfl

/-- When `b(x, y) b(y, x) ≠ 1` and the ideal does not contain the identity of `x ⊗ y`, the
double braiding of the classes of `x` and `y` is not the identity: the quotient is not
symmetric. -/
theorem braiding_comp_braiding_ne_id_pointed (x y : Pointed b)
    (hb : b.toFun x.deg y.deg * b.toFun y.deg x.deg ≠ 1)
    (hI : 𝟙 (x ⊗ y) ∉ I.hom (x ⊗ y) (x ⊗ y)) :
    (β_ (I.quotientFunctor.obj x) (I.quotientFunctor.obj y)).hom ≫
        (β_ (I.quotientFunctor.obj y) (I.quotientFunctor.obj x)).hom ≠
      𝟙 (I.quotientFunctor.obj x ⊗ I.quotientFunctor.obj y) := by
  intro h
  have h1 : I.quotientFunctor.map ((β_ x y).hom ≫ (β_ y x).hom) =
      I.quotientFunctor.map (𝟙 (x ⊗ y)) := by
    rw [Functor.map_comp, Functor.map_id]
    exact h
  rw [quotientFunctor_map_eq_iff] at h1
  have h2 : (β_ x y).hom ≫ (β_ y x).hom - 𝟙 (x ⊗ y) =
      ((b.toFun x.deg y.deg * b.toFun y.deg x.deg : kˣ) - 1 : k) • 𝟙 (x ⊗ y) := by
    apply Pointed.hom_ext
    simp
  rw [h2] at h1
  have hc : ((b.toFun x.deg y.deg * b.toFun y.deg x.deg : kˣ) - 1 : k) ≠ 0 := by
    intro h0
    exact hb (Units.ext (by rw [Units.val_one]; exact sub_eq_zero.mp h0))
  have h3 := (I.hom (x ⊗ y) (x ⊗ y)).smul_mem
    (((b.toFun x.deg y.deg * b.toFun y.deg x.deg : kˣ) - 1 : k))⁻¹ h1
  rw [smul_smul, inv_mul_cancel₀ hc, one_smul] at h3
  exact hI h3

/-- The automorphism of the identity functor of a quotient of the pointed category induced by
the automorphism with scalars `t` has the scalar `t(x)` on the class of `x`. -/
theorem natIsoId_autOfUnits_hom_app (t : G → kˣ) (x : Pointed b) :
    (Quotient.natIsoId I (Pointed.autOfUnits t)).hom.app (I.quotientFunctor.obj x) =
      (t x.deg : k) • 𝟙 (I.quotientFunctor.obj x) := by
  have h : (Pointed.autOfUnits t).hom.app x = (t x.deg : k) • 𝟙 x := by
    apply Pointed.hom_ext
    simp
  change I.quotientFunctor.map ((Pointed.autOfUnits t).hom.app x) = _
  rw [h, Functor.map_smul]
  rfl

/-- When `t(x) ≠ 1` and the ideal does not contain the identity of `x`, the automorphism of the
identity functor of the quotient induced by the scalars `t` is not the identity: on the class
of `x` it is the scalar `t(x)`, and that class is not zero. -/
theorem natIsoId_autOfUnits_ne_refl (t : G → kˣ) (x : Pointed b) (ht : t x.deg ≠ 1)
    (hI : 𝟙 x ∉ I.hom x x) :
    Quotient.natIsoId I (Pointed.autOfUnits t) ≠ Iso.refl (𝟭 I.Quotient) := by
  intro h
  have h0 : (Pointed.autOfUnits t).hom.app x = (t x.deg : k) • 𝟙 x := by
    apply Pointed.hom_ext
    simp
  have h1 : I.quotientFunctor.map ((Pointed.autOfUnits t).hom.app x) =
      I.quotientFunctor.map (𝟙 x) := by
    rw [Functor.map_id]
    exact congrArg (fun η : 𝟭 I.Quotient ≅ 𝟭 I.Quotient => η.hom.app (I.quotientFunctor.obj x)) h
  rw [quotientFunctor_map_eq_iff, h0] at h1
  have h2 : (t x.deg : k) • 𝟙 x - 𝟙 x = ((t x.deg : k) - 1) • 𝟙 x := by
    rw [sub_smul, one_smul]
  rw [h2] at h1
  have hc : ((t x.deg : k) - 1) ≠ 0 := by
    intro h0
    exact ht (Units.ext (by rw [Units.val_one]; exact sub_eq_zero.mp h0))
  have h3 := (I.hom x x).smul_mem ((t x.deg : k) - 1)⁻¹ h1
  rw [smul_smul, inv_mul_cancel₀ hc, one_smul] at h3
  exact hI h3

/-- The twist `θ_x = b(x, x)` of the pointed braided category of a bicharacter descends to a
ribbon structure of every quotient by a tensor ideal. -/
theorem isRibbon_natIsoId_quadraticTwist :
    IsRibbon (Quotient.natIsoId I (Pointed.quadraticTwist b)) :=
  isRibbon_natIsoId I _ (Pointed.isRibbon_quadraticTwist b)

end Pointed

section VectorSpaces

open scoped TensorProduct

/-- In the quotient of rational vector spaces by the zero ideal the braiding of the classes of
`ℚ²` and `ℚ²` is the class of the swap `u ⊗ v ↦ v ⊗ u`. -/
theorem braiding_hom_moduleCat (u v : Fin 2 → ℚ) :
    ∃ f : ModuleCat.of ℚ (Fin 2 → ℚ) ⊗ ModuleCat.of ℚ (Fin 2 → ℚ) ⟶
        ModuleCat.of ℚ (Fin 2 → ℚ) ⊗ ModuleCat.of ℚ (Fin 2 → ℚ),
      (β_ ((⊥ : TensorIdeal ℚ (ModuleCat.{0} ℚ)).quotientFunctor.obj
          (ModuleCat.of ℚ (Fin 2 → ℚ)))
        ((⊥ : TensorIdeal ℚ (ModuleCat.{0} ℚ)).quotientFunctor.obj
          (ModuleCat.of ℚ (Fin 2 → ℚ)))).hom =
        (⊥ : TensorIdeal ℚ (ModuleCat.{0} ℚ)).quotientFunctor.map f ∧
      f.hom (u ⊗ₜ[ℚ] v) = v ⊗ₜ[ℚ] u :=
  ⟨(β_ (ModuleCat.of ℚ (Fin 2 → ℚ)) (ModuleCat.of ℚ (Fin 2 → ℚ))).hom, rfl, rfl⟩

/-- The class of the swap of `ℚ² ⊗ ℚ²` is not the class of the identity: the braiding of the
quotient of rational vector spaces by the zero ideal is not trivial. -/
theorem braiding_hom_moduleCat_ne_id :
    (β_ ((⊥ : TensorIdeal ℚ (ModuleCat.{0} ℚ)).quotientFunctor.obj
        (ModuleCat.of ℚ (Fin 2 → ℚ)))
      ((⊥ : TensorIdeal ℚ (ModuleCat.{0} ℚ)).quotientFunctor.obj
        (ModuleCat.of ℚ (Fin 2 → ℚ)))).hom ≠
      𝟙 ((⊥ : TensorIdeal ℚ (ModuleCat.{0} ℚ)).quotientFunctor.obj
          (ModuleCat.of ℚ (Fin 2 → ℚ) ⊗ ModuleCat.of ℚ (Fin 2 → ℚ))) := by
  intro h
  have h1 : (⊥ : TensorIdeal ℚ (ModuleCat.{0} ℚ)).quotientFunctor.map
      (β_ (ModuleCat.of ℚ (Fin 2 → ℚ)) (ModuleCat.of ℚ (Fin 2 → ℚ))).hom =
      (⊥ : TensorIdeal ℚ (ModuleCat.{0} ℚ)).quotientFunctor.map (𝟙 _) :=
    h.trans (Functor.map_id _ _).symm
  rw [quotientFunctor_map_eq_iff] at h1
  have h2 := sub_eq_zero.1 ((Submodule.mem_bot ℚ).1 h1)
  have h3 := congrArg
    (fun f : ModuleCat.of ℚ (Fin 2 → ℚ) ⊗ ModuleCat.of ℚ (Fin 2 → ℚ) ⟶
        ModuleCat.of ℚ (Fin 2 → ℚ) ⊗ ModuleCat.of ℚ (Fin 2 → ℚ) =>
      TensorProduct.lift
        (((LinearMap.mul ℚ ℚ).compl₂ (LinearMap.proj (1 : Fin 2) : (Fin 2 → ℚ) →ₗ[ℚ] ℚ)).comp
          (LinearMap.proj (0 : Fin 2) : (Fin 2 → ℚ) →ₗ[ℚ] ℚ))
        (f.hom ((Pi.single 0 1 : Fin 2 → ℚ) ⊗ₜ[ℚ] (Pi.single 1 1 : Fin 2 → ℚ)))) h2
  erw [ModuleCat.MonoidalCategory.braiding_hom_apply] at h3
  simp at h3

end VectorSpaces

section ToricCode

open TensorCat.Pointed (toricBicharacter toricSign)

/-- The electric charge of the toric code over `ℚ`. -/
def electric : Pointed (toricBicharacter ℚ) := ⟨(1, 0)⟩

/-- The magnetic charge of the toric code over `ℚ`. -/
def magnetic : Pointed (toricBicharacter ℚ) := ⟨(0, 1)⟩

/-- In the toric code over `ℚ` the identity of `e ⊗ m` is not zero. -/
theorem id_electric_magnetic_not_mem_bot :
    𝟙 (electric ⊗ magnetic) ∉
      (⊥ : TensorIdeal ℚ (Pointed (toricBicharacter ℚ))).hom _ _ := fun h =>
  one_ne_zero (α := ℚ) (by
    simpa using congrArg Pointed.scalar ((Submodule.mem_bot ℚ).1 h))

/-- In the toric code over `ℚ` with the pivotal structure of the trivial character the identity
of `e ⊗ m` is not negligible: its dimension is `1`. -/
theorem id_electric_magnetic_not_mem_negligible :
    letI := Pointed.pivotalOfCharacter (b := toricBicharacter ℚ) 1 fun _ _ => (mul_one 1).symm
    𝟙 (electric ⊗ magnetic) ∉
      (TensorIdeal.negligible ℚ (Pointed (toricBicharacter ℚ))).hom _ _ := by
  intro h
  let := Pointed.pivotalOfCharacter (b := toricBicharacter ℚ) 1 fun _ _ => (mul_one 1).symm
  unfold TensorIdeal.negligible at h
  split at h
  · rename_i hex
    have h0 := (hex.choose_spec _ _ _).1 h (𝟙 _)
    have h1 := congrArg Pointed.scalar
      ((Pointed.dim_eq_smul (electric ⊗ magnetic)).symm.trans
        (by simpa [PivotalCategoryB.dim] using h0))
    simp at h1
  · exact id_electric_magnetic_not_mem_bot h

/-- In the toric code over `ℚ` modulo the zero ideal the classes of `e` and `m` braid by `-1`,
which is not the class of the inverse of the braiding of `m` and `e`, that is `1`. -/
theorem braiding_toric_ne_inv :
    (β_ ((⊥ : TensorIdeal ℚ (Pointed (toricBicharacter ℚ))).quotientFunctor.obj electric)
        ((⊥ : TensorIdeal ℚ (Pointed (toricBicharacter ℚ))).quotientFunctor.obj magnetic)).hom ≠
      (⊥ : TensorIdeal ℚ (Pointed (toricBicharacter ℚ))).quotientFunctor.map
        (β_ magnetic electric).inv := by
  intro h
  have h1 : (⊥ : TensorIdeal ℚ (Pointed (toricBicharacter ℚ))).quotientFunctor.map
      (β_ electric magnetic).hom = _ := h
  rw [quotientFunctor_map_eq_iff] at h1
  have h2 := congrArg Pointed.scalar (sub_eq_zero.1 ((Submodule.mem_bot ℚ).1 h1))
  rw [Pointed.scalar_braiding_hom, Pointed.scalar_braiding_inv] at h2
  simp [electric, magnetic, toricBicharacter, Bicharacter.ofSign, toricSign] at h2
  norm_num at h2

/-- In the toric code over `ℚ` modulo the zero ideal the class of the inverse of the braiding of
`e` and `m` is the inverse of the braiding of their classes, and undoes it. -/
theorem braiding_toric_inv :
    (β_ ((⊥ : TensorIdeal ℚ (Pointed (toricBicharacter ℚ))).quotientFunctor.obj electric)
          ((⊥ : TensorIdeal ℚ (Pointed (toricBicharacter ℚ))).quotientFunctor.obj magnetic)).hom ≫
        (⊥ : TensorIdeal ℚ (Pointed (toricBicharacter ℚ))).quotientFunctor.map
          (β_ electric magnetic).inv =
      𝟙 _ :=
  (β_ ((⊥ : TensorIdeal ℚ (Pointed (toricBicharacter ℚ))).quotientFunctor.obj electric)
    ((⊥ : TensorIdeal ℚ (Pointed (toricBicharacter ℚ))).quotientFunctor.obj magnetic)).hom_inv_id

/-- In the toric code over `ℚ` modulo the zero ideal, and modulo the negligible ideal, the
double braiding of the classes of `e` and `m` is not the identity. -/
theorem braiding_comp_braiding_ne_id_toric :
    (β_ ((⊥ : TensorIdeal ℚ (Pointed (toricBicharacter ℚ))).quotientFunctor.obj electric)
          ((⊥ : TensorIdeal ℚ (Pointed (toricBicharacter ℚ))).quotientFunctor.obj magnetic)).hom ≫
        (β_ ((⊥ : TensorIdeal ℚ (Pointed (toricBicharacter ℚ))).quotientFunctor.obj magnetic)
          ((⊥ : TensorIdeal ℚ (Pointed (toricBicharacter ℚ))).quotientFunctor.obj electric)).hom ≠
        𝟙 _ ∧
      letI := Pointed.pivotalOfCharacter (b := toricBicharacter ℚ) 1 fun _ _ => (mul_one 1).symm
      (β_ ((TensorIdeal.negligible ℚ (Pointed (toricBicharacter ℚ))).quotientFunctor.obj electric)
          ((TensorIdeal.negligible ℚ (Pointed (toricBicharacter ℚ))).quotientFunctor.obj
            magnetic)).hom ≫
        (β_ ((TensorIdeal.negligible ℚ (Pointed (toricBicharacter ℚ))).quotientFunctor.obj
            magnetic)
          ((TensorIdeal.negligible ℚ (Pointed (toricBicharacter ℚ))).quotientFunctor.obj
            electric)).hom ≠ 𝟙 _ := by
  have hb : (toricBicharacter ℚ).toFun electric.deg magnetic.deg *
      (toricBicharacter ℚ).toFun magnetic.deg electric.deg ≠ 1 := by
    intro h
    have h' := congrArg (fun u : ℚˣ => (u : ℚ)) h
    simp [electric, magnetic, toricBicharacter, Bicharacter.ofSign, toricSign] at h'
    norm_num at h'
  exact ⟨braiding_comp_braiding_ne_id_pointed _ _ _ _ hb id_electric_magnetic_not_mem_bot,
    braiding_comp_braiding_ne_id_pointed _ _ _ _ hb id_electric_magnetic_not_mem_negligible⟩

/-- In the quotient of the toric code over `ℚ` by its negligible ideal the twist induced by
`θ_x = b(x, x)` is a ribbon structure, and on the class of the fermion `e ⊗ m` it is `-1`, which is
not the identity. -/
theorem natIsoId_fermion_toric :
    letI := Pointed.pivotalOfCharacter (b := toricBicharacter ℚ) 1 fun _ _ => (mul_one 1).symm
    IsRibbon (Quotient.natIsoId (TensorIdeal.negligible ℚ (Pointed (toricBicharacter ℚ)))
        (Pointed.quadraticTwist (toricBicharacter ℚ))) ∧
      (Quotient.natIsoId (TensorIdeal.negligible ℚ (Pointed (toricBicharacter ℚ)))
          (Pointed.quadraticTwist (toricBicharacter ℚ))).hom.app
        ((TensorIdeal.negligible ℚ (Pointed (toricBicharacter ℚ))).quotientFunctor.obj
          (electric ⊗ magnetic)) = (-1 : ℚ) • 𝟙 _ ∧
      Quotient.natIsoId (TensorIdeal.negligible ℚ (Pointed (toricBicharacter ℚ)))
          (Pointed.quadraticTwist (toricBicharacter ℚ)) ≠ Iso.refl _ := by
  let := Pointed.pivotalOfCharacter (b := toricBicharacter ℚ) 1 fun _ _ => (mul_one 1).symm
  have ht : ((toricBicharacter ℚ).quadratic (electric ⊗ magnetic).deg : ℚ) = -1 := by
    have hd : (electric ⊗ magnetic).deg = ((1, 1) : ZMod 2 × ZMod 2) := by decide
    erw [hd]
    simp [Bicharacter.quadratic, toricBicharacter, Bicharacter.ofSign, toricSign]
  refine ⟨isRibbon_natIsoId_quadraticTwist _ _, ?_, ?_⟩
  · rw [Pointed.quadraticTwist, natIsoId_autOfUnits_hom_app]
    exact congrArg (· • _) ht
  · refine natIsoId_autOfUnits_ne_refl _ _ _ (electric ⊗ magnetic) (fun h => ?_)
      id_electric_magnetic_not_mem_negligible
    rw [congrArg Units.val h] at ht
    norm_num at ht

end ToricCode

end Quotient

end TensorIdeal

end CategoryTheory
