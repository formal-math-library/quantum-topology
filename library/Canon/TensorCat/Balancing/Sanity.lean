/-
Tests for balancings of braided monoidal categories.
-/
import Canon.TensorCat.Balancing
import Canon.TensorCat.Ribbon
import Canon.Lemmas.Pivotal.Ribbon
import Canon.Lemmas.TensorCat.PointedExamples
import Canon.Lemmas.TensorCat.PointedMonodromy
import Canon.Lemmas.TensorCat.PointedSymmetric

/-!
# Tests for balancings

* Link: the balancings on `C` are the automorphisms of the identity functor that satisfy
  `TensorCat.IsTwist` (`equivIsTwist`); a balancing is determined by its twist, and the
  condition at the unit object follows from the condition at tensor products.
* The example of the source: the lines graded by the integers, with braiding `2^(ac)` and the
  twist `θ_a = 2^(a²)` of the quadratic form (`intBalancing`), with its values.  On this
  category the identity and the linear function `2^a` are not twists of balancings.
* Further examples: the quadratic form of any bicharacter; on the super vector spaces, which
  are symmetric, exactly the trivial twist and the parity; in a symmetric category the
  identity.
* Properties: in the pointed category of a bicharacter `b`, the scalars `t` give a balancing
  exactly when `t (x + y) = b(x, y) b(y, x) t x t y`; the identity is the twist of a balancing
  exactly when the braiding is symmetric; the twist of a tensor product can also be written
  with the twists between the two braidings; two balancings differ by a monoidal automorphism
  of the identity functor.
-/

namespace TensorCat

namespace BalancingSanity

open CategoryTheory MonoidalCategory Pointed

universe v u

/-! ### Link with the proposition `IsTwist` -/

section General

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]

/-- The twist of a balancing is a twist in the sense of `TensorCat.IsTwist`. -/
theorem isTwist_twist (B : Balancing C) : IsTwist B.twist :=
  B.twist_tensor

/-- The condition at the unit object follows from the condition at tensor products. -/
theorem app_unit_of_tensor (θ : 𝟭 C ≅ 𝟭 C)
    (h : ∀ X Y : C, θ.hom.app (X ⊗ Y) =
      (β_ X Y).hom ≫ (β_ Y X).hom ≫ (θ.hom.app X ⊗ₘ θ.hom.app Y)) :
    θ.hom.app (𝟙_ C) = 𝟙 (𝟙_ C) :=
  IsTwist.app_unit h

/-- An automorphism of the identity functor that is a twist in the sense of
`TensorCat.IsTwist` is the twist of a balancing. -/
def ofIsTwist {θ : 𝟭 C ≅ 𝟭 C} (h : IsTwist θ) : Balancing C where
  twist := θ
  twist_tensor := h
  twist_unit := h.app_unit

/-- A balancing is determined by its twist. -/
theorem eq_of_twist_eq {B B' : Balancing C} (h : B.twist = B'.twist) : B = B' := by
  cases B
  cases B'
  cases h
  rfl

/-- The balancings on `C` are the automorphisms of the identity functor that are twists in
the sense of `TensorCat.IsTwist`. -/
def equivIsTwist : Balancing C ≃ {θ : 𝟭 C ≅ 𝟭 C // IsTwist θ} where
  toFun B := ⟨B.twist, isTwist_twist B⟩
  invFun θ := ofIsTwist θ.2
  left_inv _ := eq_of_twist_eq rfl
  right_inv _ := rfl

/-- An automorphism of the identity functor is the twist of a balancing exactly when it is a
twist in the sense of `TensorCat.IsTwist`. -/
theorem exists_twist_eq_iff_isTwist (θ : 𝟭 C ≅ 𝟭 C) :
    (∃ B : Balancing C, B.twist = θ) ↔ IsTwist θ :=
  ⟨fun ⟨B, hB⟩ => hB ▸ isTwist_twist B, fun h => ⟨ofIsTwist h, rfl⟩⟩

/-! ### Properties -/

/-- The twist of a tensor product, written with the twists between the two braidings:
`θ_{X ⊗ Y} = c_{Y,X} ∘ (θ_Y ⊗ θ_X) ∘ c_{X,Y}`. -/
theorem twist_tensor_between (B : Balancing C) (X Y : C) :
    B.twist.hom.app (X ⊗ Y) =
      (β_ X Y).hom ≫ (B.twist.hom.app Y ⊗ₘ B.twist.hom.app X) ≫ (β_ Y X).hom := by
  rw [B.twist_tensor]
  congr 1
  exact (BraidedCategory.braiding_naturality _ _).symm

/-- The identity of the identity functor is the twist of a balancing exactly when the double
braidings are identities, that is, when the braiding is symmetric. -/
theorem exists_twist_eq_refl_iff :
    (∃ B : Balancing C, B.twist = Iso.refl (𝟭 C)) ↔
      ∀ X Y : C, (β_ X Y).hom ≫ (β_ Y X).hom = 𝟙 (X ⊗ Y) := by
  constructor
  · rintro ⟨B, hB⟩ X Y
    have h := B.twist_tensor X Y
    rw [hB] at h
    simpa using h.symm
  · intro h
    exact ⟨{ twist := Iso.refl _
             twist_tensor := fun X Y => by simpa using (h X Y).symm
             twist_unit := rfl }, rfl⟩

/-- Two balancings differ by a monoidal automorphism of the identity functor: the quotient
of their twists at a tensor product is the tensor product of the quotients. -/
theorem twist_inv_comp_twist_tensor (B B' : Balancing C) (X Y : C) :
    B.twist.inv.app (X ⊗ Y) ≫ B'.twist.hom.app (X ⊗ Y) =
      (B.twist.inv.app X ≫ B'.twist.hom.app X) ⊗ₘ (B.twist.inv.app Y ≫ B'.twist.hom.app Y) := by
  have h : B.twist.inv.app (X ⊗ Y) =
      (B.twist.inv.app X ⊗ₘ B.twist.inv.app Y) ≫ (β_ Y X).inv ≫ (β_ X Y).inv := by
    rw [← cancel_mono (B.twist.hom.app (X ⊗ Y)), Iso.inv_hom_id_app, B.twist_tensor]
    simp [tensorHom_comp_tensorHom]
  rw [h, B'.twist_tensor]
  simp [tensorHom_comp_tensorHom]

end General

/-! ### Symmetric categories -/

section Symmetric

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]

/-- In a symmetric monoidal category the identity is a balancing. -/
def trivial : Balancing C where
  twist := Iso.refl _
  twist_tensor X Y := by simp
  twist_unit := rfl

end Symmetric

/-! ### Pointed categories -/

section Pointed

variable {G : Type u} {R : Type v} [AddCommGroup G] [CommRing R] {b : Bicharacter G R}

/-- In the pointed category of a bicharacter `b`, the automorphism of the identity functor
with scalars `t` is the twist of a balancing exactly when
`t (x + y) = b(x, y) b(y, x) t x t y`. -/
theorem exists_twist_eq_autOfUnits_iff (t : G → Rˣ) :
    (∃ B : Balancing (Pointed b), B.twist = autOfUnits t) ↔
      ∀ x y : G, t (x + y) = b.toFun x y * b.toFun y x * (t x * t y) :=
  (exists_twist_eq_iff_isTwist _).trans (isTwist_autOfUnits_iff t)

/-- The quadratic form `x ↦ b(x, x)` of a bicharacter is a balancing on its pointed
category. -/
def quadratic (b : Bicharacter G R) : Balancing (Pointed b) :=
  ofIsTwist (Pointed.isRibbon_quadraticTwist b).1

/-- The scalars of the balancing of the quadratic form. -/
theorem scalar_quadratic_twist (b : Bicharacter G R) (x : Pointed b) :
    scalar ((quadratic b).twist.hom.app x) = b.toFun x.deg x.deg :=
  rfl

end Pointed

/-! ### The lines graded by the integers -/

section IntegerGraded

/-- The rational unit `2`. -/
def two : ℚˣ :=
  Units.mk0 2 two_ne_zero

/-- The bicharacter `b(a, c) = 2^(ac)` on the integers, with rational values. -/
def intBichar : Bicharacter ℤ ℚ where
  toFun a c := two ^ (a * c)
  map_add_left x y z := by rw [add_mul, zpow_add]
  map_add_right x y z := by rw [mul_add, zpow_add]

/-- The example of the source: on the lines graded by the integers, with braiding `2^(ac)`,
the twist of the quadratic form, `θ_a = 2^(a²)`. -/
def intBalancing : Balancing (Pointed intBichar) :=
  quadratic intBichar

/-- The twist of `intBalancing` on the line of degree `a` is `2^(a²)`. -/
theorem scalar_intBalancing (a : ℤ) :
    scalar (intBalancing.twist.hom.app ⟨a⟩) = (2 : ℚ) ^ (a * a) := by
  rw [intBalancing, scalar_quadratic_twist]
  simp [intBichar, two]

/-- Values of the twist of `intBalancing`: `1` in degree `0`, `2` in degrees `1` and `-1`,
`512` in degree `3`. -/
theorem scalar_intBalancing_values :
    scalar (intBalancing.twist.hom.app ⟨0⟩) = 1 ∧
      scalar (intBalancing.twist.hom.app ⟨1⟩) = 2 ∧
      scalar (intBalancing.twist.hom.app ⟨-1⟩) = 2 ∧
      scalar (intBalancing.twist.hom.app ⟨3⟩) = 512 := by
  simp only [scalar_intBalancing]
  norm_num

/-- On the lines graded by the integers with braiding `2^(ac)` the identity is not the twist
of a balancing: the braiding is not symmetric. -/
theorem not_exists_twist_eq_refl_int :
    ¬ ∃ B : Balancing (Pointed intBichar), B.twist = Iso.refl _ := by
  rw [exists_twist_eq_refl_iff]
  intro h
  have h1 := (doubleBraiding_eq_id_iff (⟨1⟩ : Pointed intBichar) ⟨1⟩).1 (h _ _)
  have h2 : ((two ^ ((1 : ℤ) * 1) * two ^ ((1 : ℤ) * 1) : ℚˣ) : ℚ) = 1 := congrArg Units.val h1
  norm_num [two] at h2

/-- On the lines graded by the integers with braiding `2^(ac)` the linear function
`a ↦ 2^a` is not the twist of a balancing. -/
theorem not_exists_twist_eq_linear_int :
    ¬ ∃ B : Balancing (Pointed intBichar), B.twist = autOfUnits fun a => two ^ a := by
  rw [exists_twist_eq_autOfUnits_iff]
  intro h
  have h1 := congrArg Units.val (h 1 1)
  norm_num [intBichar, two] at h1

end IntegerGraded

/-! ### Graded lines over `ℤ/3` and super vector spaces -/

section Finite

/-- On the lines graded by `ℤ/3` over `ℤ/7`, with braiding `2^(xy)`, the quadratic form
`twistThree` is the twist of a balancing. -/
theorem exists_twist_eq_twistThree :
    ∃ B : Balancing (Pointed bicharThree), B.twist = twistThree :=
  ⟨quadratic bicharThree, rfl⟩

/-- A second balancing on the same category: the quadratic form multiplied by the character
`x ↦ 2^x`. -/
theorem exists_twist_eq_charTwistThree :
    ∃ B : Balancing (Pointed bicharThree), B.twist = charTwistThree :=
  (exists_twist_eq_autOfUnits_iff _).2 (by decide)

/-- On the lines graded by `ℤ/3` over `ℤ/7`, with braiding `2^(xy)`, the identity is not the
twist of a balancing. -/
theorem not_exists_twist_eq_refl_three :
    ¬ ∃ B : Balancing (Pointed bicharThree), B.twist = Iso.refl _ := by
  rw [exists_twist_eq_refl_iff]
  intro h
  have h1 := (doubleBraiding_eq_id_iff (⟨1⟩ : Pointed bicharThree) ⟨1⟩).1 (h _ _)
  revert h1
  decide

/-- On the super vector spaces, the lines graded by `ℤ/2` with braiding `(-1)^(xy)`, which
are symmetric, the scalars `t` give a balancing exactly when `t 0 = 1` and `(t 1)² = 1`: the
balancings are the trivial one and the parity. -/
theorem exists_twist_eq_autOfUnits_signTwo_iff (t : ZMod 2 → ℚˣ) :
    (∃ B : Balancing (Pointed signTwo), B.twist = autOfUnits t) ↔ t 0 = 1 ∧ t 1 ^ 2 = 1 := by
  rw [exists_twist_eq_autOfUnits_iff]
  constructor
  · intro h
    have h0 := h 0 0
    have h1 := h 1 1
    rw [signTwo_symm, one_mul, add_zero] at h0
    rw [signTwo_symm, one_mul, show (1 : ZMod 2) + 1 = 0 by decide] at h1
    have h0' : t 0 = 1 := by simpa using h0
    exact ⟨h0', by rw [pow_two, ← h1, h0']⟩
  · rintro ⟨h0, h1⟩ x y
    rw [signTwo_symm, one_mul]
    have hx : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
    rcases hx x with rfl | rfl <;> rcases hx y with rfl | rfl
    · rw [add_zero, h0, one_mul]
    · rw [zero_add, h0, one_mul]
    · rw [add_zero, h0, mul_one]
    · rw [show (1 : ZMod 2) + 1 = 0 by decide, h0, ← pow_two, h1]

/-- The parity is a balancing on the super vector spaces: `θ = 1` on the even line and
`θ = -1` on the odd line. -/
theorem exists_twist_eq_parity :
    ∃ B : Balancing (Pointed signTwo), B.twist = autOfUnits fun x => (-1) ^ x.val :=
  (exists_twist_eq_autOfUnits_signTwo_iff _).2 ⟨by simp, by decide⟩

end Finite

end BalancingSanity

end TensorCat
