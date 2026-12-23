import Canon.Published3.TensorCat.Boson
import Canon.Lemmas.Links.TensorCat.Boson
import Canon.Lemmas.Links3.TensorCat.BosonAlgebra
import Canon.Lemmas.TensorCat.InvertibleIso
import Canon.Lemmas.TensorCat.VecG.Semion
import Canon.TensorCat.ToricCode.Sanity
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
import Mathlib.CategoryTheory.Monoidal.Linear

/-!
# Tests for bosons and their algebras

* The bosons are the self-dual invertible objects with trivial twist. In dimension one the twist is
  trivial exactly when the braiding of the object with itself is.
* In the toric code the anyons `1`, `e` and `m` are bosons, and the fermion `ε` is not. The semion
  is not a boson.
* The multiplication on `𝟙 ⊕ z` is determined by the unit and the product of two elements of `z`. In
  dimension one it is commutative exactly when `z` is a boson.
-/

namespace Published3.Boson.Sanity

open CategoryTheory MonoidalCategory Limits

section Boson

variable {C : Type*} [Category* C] [MonoidalCategory C] [BraidedCategory C] {θ : 𝟭 C ≅ 𝟭 C}

/-- Example. The unit object is a boson. -/
theorem isBoson_unit (hθ : TensorCat.IsTwist θ) : IsBoson θ (𝟙_ C) where
  isTwist := hθ
  nonempty_iso := ⟨λ_ (𝟙_ C)⟩
  twist_eq := TensorCat.IsTwist.app_unit hθ

/-- Property. Every object isomorphic to a boson is a boson. -/
theorem isBoson_of_iso {z w : C} (i : z ≅ w) (hz : IsBoson θ z) : IsBoson θ w where
  isTwist := hz.isTwist
  nonempty_iso := hz.nonempty_iso.map fun e => (i.symm ⊗ᵢ i.symm) ≪≫ e
  twist_eq := by
    have h := θ.hom.naturality i.hom
    rw [hz.twist_eq] at h
    exact (cancel_epi i.hom).1 (h.trans ((Category.id_comp _).trans (Category.comp_id _).symm))

/-- Property. The bosons are the invertible objects that are isomorphic to their duals and have the
trivial twist. -/
theorem isBoson_iff_selfDual [RightRigidCategory C] (hθ : TensorCat.IsTwist θ) (z : C) :
    IsBoson θ z ↔ TensorCat.IsInvertible z ∧ Nonempty ((zᘁ : C) ≅ z) ∧ θ.hom.app z = 𝟙 z := by
  constructor
  · rintro ⟨-, ⟨e⟩, h⟩
    obtain ⟨Y, p, -, h1⟩ := TensorCat.IsInvertible.of_tensorIso e e
    refine ⟨.of_tensorIso e e, ⟨?_⟩, h⟩
    exact rightDualIso inferInstance p ≪≫ (λ_ Y).symm ≪≫ whiskerRightIso e.symm Y ≪≫ α_ z z Y ≪≫
      whiskerLeftIso z (asIso (η_ z Y)).symm ≪≫ ρ_ z
  · rintro ⟨⟨Y, p, -, h1⟩, ⟨i⟩, h⟩
    exact ⟨hθ, ⟨whiskerLeftIso z (i.symm ≪≫ rightDualIso inferInstance p) ≪≫
      (asIso (η_ z Y)).symm⟩, h⟩

/-- Property. Let `z` be an object of dimension one with `z ⊗ z ≅ 𝟙`. Then `z` is a boson exactly
when the braiding of `z` with itself is the identity, as in the representations of `ℤ/2`. -/
theorem isBoson_iff_braiding [RightRigidCategory C] (hθ : TensorCat.IsTwist θ) {z : C}
    (e : z ⊗ z ≅ 𝟙_ C) (hd : TensorCat.ribbonDim θ z = 𝟙 (𝟙_ C)) :
    IsBoson θ z ↔ (β_ z z).hom = 𝟙 (z ⊗ z) := by
  rw [Published.TensorCat.braiding_self_eq_id_iff hθ e hd]
  exact ⟨fun h => h.twist_eq, fun h => ⟨hθ, ⟨e⟩, h⟩⟩

end Boson

section Graded

open groupCohomology TensorCat

/-- Property. In a category of graded vector spaces whose braiding exchanges two vectors of degrees
`g` and `h` up to the factor `c (g, h)`, the line of degree `g` is a boson exactly when `g ^ 2 = 1`
and `c (g, g) = 1`. -/
theorem isBoson_single_iff {G k : Type*} [CommGroup G] [DecidableEq G] [Field k]
    (ζ : mulAbelianCocycles₃ G kˣ) (g : G) :
    IsBoson (VecG.twist ζ) (VecG.single k (mulAbelianCocycles₃.toCocycle ζ) g) ↔
      g * g = 1 ∧ ζ.1.2 g g = 1 := by
  obtain ⟨i⟩ := VecG.nonempty_single_tensor_single_iso (k := k)
    (ω := mulAbelianCocycles₃.toCocycle ζ) g g
  have hθ := VecG.twist_hom_app_single (k := k) ζ g
  constructor
  · rintro ⟨-, ⟨e⟩, h⟩
    refine ⟨VecG.single_iso_iff.1 ⟨i.symm ≪≫ e⟩, Units.ext ?_⟩
    have h1 : ((ζ.1.2 g g : k) - 1) •
        𝟙 (VecG.single k (mulAbelianCocycles₃.toCocycle ζ) g) = 0 := by
      rw [sub_smul, one_smul, sub_eq_zero]
      exact hθ.symm.trans h
    exact sub_eq_zero.1 ((smul_eq_zero.1 h1).resolve_right (VecG.id_single_ne_zero g))
  · rintro ⟨h, h1⟩
    refine ⟨VecG.isTwist_twist ζ, ⟨i ≪≫ eqToIso (congrArg _ h)⟩, hθ.trans ?_⟩
    rw [h1, Units.val_one, one_smul]

/-- Example. In the toric code the anyons `1`, `e` and `m`, of the degrees `(0, 0)`, `(0, 1)` and
`(1, 0)`, are bosons, and the fermion `ε`, of the degree `(1, 1)`, is not. -/
theorem toricCode_bosons (t : ZMod 2 × ZMod 2) :
    IsBoson ToricCode.twist (VecG.single ℂ (mulAbelianCocycles₃.toCocycle ToricCode.cocycle)
      (Multiplicative.ofAdd t)) ↔ t ≠ (1, 1) := by
  refine (isBoson_single_iff ToricCode.cocycle (Multiplicative.ofAdd t)).trans ?_
  rw [← Units.val_inj, ToricCodeSanity.toricCode_cocycle_self, Units.val_one]
  have ht : ∀ t : Multiplicative (ZMod 2 × ZMod 2), t * t = 1 := by decide
  constructor
  · rintro ⟨-, h⟩ rfl
    norm_num at h
  · exact fun h => ⟨ht _, if_neg h⟩

/-- Non-example. The semion is its own inverse, but its twist is `i`. -/
theorem not_isBoson_semion : ¬ IsBoson (VecG.twist VecG.semion)
    (VecG.single ℂ (mulAbelianCocycles₃.toCocycle VecG.semion) VecG.genTwo) := by
  rw [isBoson_single_iff, VecG.semion_braid, if_pos ⟨rfl, rfl⟩]
  exact fun h => absurd (congrArg (fun u : ℂˣ => (u : ℂ).im) h.2) (by simp [VecG.imagUnit])

/-- Non-example. The semion has the braiding `i` with itself, so that the identity is no twist of
its category, and nothing is a boson for it. -/
theorem not_isBoson_refl (z : VecG ℂ (mulAbelianCocycles₃.toCocycle VecG.semion)) :
    ¬ IsBoson (Iso.refl (𝟭 _)) z := by
  intro h
  have h1 := h.isTwist (VecG.single ℂ _ VecG.genTwo) (VecG.single ℂ _ VecG.genTwo)
  rw [← Category.assoc, VecG.braiding_single_comp_braiding_single, VecG.semion_braid,
    if_pos ⟨rfl, rfl⟩] at h1
  have h2 := congrArg (fun f => VecG.mat f (⟨⟩, ⟨⟩) (⟨⟩, ⟨⟩)) h1
  simp only [Iso.refl_hom, NatTrans.id_app, Functor.id_obj, id_tensorHom_id, Category.comp_id,
    VecG.mat_id_apply_self, VecG.mat_smul_apply] at h2
  norm_num [VecG.imagUnit] at h2

/-- Non-example. In the `ℤ/3`-graded vector spaces with the exchange of the factors as braiding, the
line of degree `1` is invertible and has the trivial twist, but it is not its own inverse. -/
theorem not_isBoson_three :
    ¬ IsBoson (VecG.twist (1 : mulAbelianCocycles₃ (Multiplicative (ZMod 3)) ℂˣ))
      (VecG.single ℂ (mulAbelianCocycles₃.toCocycle 1) (Multiplicative.ofAdd 1)) := by
  rw [isBoson_single_iff]
  exact fun h => absurd h.1 (by decide)

end Graded

section Algebra

open scoped MonObj

variable {C : Type*} [Category* C] [MonoidalCategory C] [Preadditive C] [HasBinaryBiproducts C]
  [MonoidalPreadditive C]

/-- Value. For the rational vector space `ℚ` and its isomorphism `ℚ ⊗ ℚ ≅ ℚ`, the second summand of
`ℚ ⊕ ℚ` squares to the first. -/
theorem rat_mul_self : (biprod.inr ⊗ₘ biprod.inr) ≫ bosonMul (λ_ (𝟙_ (ModuleCat.{0} ℚ))) =
    (λ_ (𝟙_ (ModuleCat.{0} ℚ))).hom ≫ biprod.inl := by
  simp [bosonMul]

/-- Value. For the rational vector space `ℚ` and its isomorphism `ℚ ⊗ ℚ ≅ ℚ`, the first summand of
`ℚ ⊕ ℚ` acts on the second as on `ℚ`. -/
theorem rat_mul : (biprod.inl ⊗ₘ biprod.inr) ≫ bosonMul (λ_ (𝟙_ (ModuleCat.{0} ℚ))) =
    (λ_ (𝟙_ (ModuleCat.{0} ℚ))).hom ≫ biprod.inr := by
  simp [bosonMul]

/-- Property (Kirillov and Ostrik). A multiplication on `𝟙 ⊕ z` with the unit `𝟙` for which the
product of two elements of `z` is given by `e` is `bosonMul e`. -/
theorem eq_bosonMul {z : C} (e : z ⊗ z ≅ 𝟙_ C) (m : (𝟙_ C ⊞ z) ⊗ (𝟙_ C ⊞ z) ⟶ 𝟙_ C ⊞ z)
    (h₁ : biprod.inl ▷ (𝟙_ C ⊞ z) ≫ m = (λ_ _).hom) (h₂ : (𝟙_ C ⊞ z) ◁ biprod.inl ≫ m = (ρ_ _).hom)
    (h : (biprod.inr ⊗ₘ biprod.inr) ≫ m = e.hom ≫ biprod.inl) : m = bosonMul e := by
  have h₃ : ∀ {X : C} (k : X ⟶ 𝟙_ C ⊞ z), (biprod.inl ⊗ₘ k) ≫ m = (λ_ X).hom ≫ k := fun k => by
    rw [tensorHom_def', Category.assoc, h₁, leftUnitor_naturality]
  have h₄ : ∀ {X : C} (k : X ⟶ 𝟙_ C ⊞ z), (k ⊗ₘ biprod.inl) ≫ m = (ρ_ X).hom ≫ k := fun k => by
    rw [MonoidalCategory.tensorHom_def, Category.assoc, h₂, rightUnitor_naturality]
  refine tensor_biprod_ext ?_ ?_ ?_ ?_
  · rw [h₃, inl_inl_bosonMul]
  · rw [h₃, inl_inr_bosonMul]
  · rw [h₄, inr_inl_bosonMul]
  · rw [h, inr_inr_bosonMul]

/-- Property (Kirillov and Ostrik). For an object `z` of dimension one the multiplication on `𝟙 ⊕ z`
is commutative exactly when `z` is a boson. -/
theorem bosonMul_comm_iff [BraidedCategory C] [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C}
    (hθ : TensorCat.IsTwist θ) {z : C} (e : z ⊗ z ≅ 𝟙_ C)
    (hd : TensorCat.ribbonDim θ z = 𝟙 (𝟙_ C)) :
    (β_ (𝟙_ C ⊞ z) (𝟙_ C ⊞ z)).hom ≫ bosonMul e = bosonMul e ↔ IsBoson θ z := by
  rw [isBoson_iff_braiding hθ e hd]
  refine ⟨fun h => ?_, fun hz => braiding_comp_bosonMul hz e⟩
  have h1 := congrArg ((biprod.inr ⊗ₘ biprod.inr) ≫ ·) h
  simp only [BraidedCategory.braiding_naturality_assoc, inr_inr_bosonMul] at h1
  rw [← Category.assoc, cancel_mono] at h1
  rw [← cancel_mono e.hom, h1, Category.id_comp]

end Algebra

end Published3.Boson.Sanity
