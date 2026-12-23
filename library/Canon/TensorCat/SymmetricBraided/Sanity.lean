import Canon.TensorCat.SymmetricBraided
import Canon.CategoryTheory.Monoidal.Fusion.Symmetric
import Canon.Lemmas.TensorCat.Centralizer
import Canon.Lemmas.TensorCat.PointedMonodromy
import Canon.Lemmas.TensorCat.PointedSymmetric
import Mathlib.Algebra.Group.Int.Units

/-!
# Tests for symmetric braided categories

* The notion says that the Müger centre is everything; this holds exactly when every double
  braiding is an identity, when any two objects centralize each other, and when the braiding
  of each pair is the inverse of the braiding of the pair in the other order.
* It holds exactly when the braiding is the braiding of a symmetric monoidal structure, in
  Mathlib's sense, and it agrees with `BraidedCategory.mugerCenter C = ⊤`.
* The pointed category of a bicharacter `b` is symmetric exactly when `b x y * b y x = 1` for
  all `x` and `y`. So the category of the sign bicharacter on `ℤ/2`, that of super lines, is
  symmetric, and the toric code is not, although each of its objects centralizes itself and
  the unit object is transparent.
-/

namespace TensorCat.SymmetricBraidedSanity

universe v u

open CategoryTheory MonoidalCategory

section General

variable (C : Type u) [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]

/-- The notion in the terms of `TensorCat.mugerCenter`: every object is transparent. -/
theorem isSymmetricBraided_iff_mugerCenter :
    IsSymmetricBraided C ↔ ∀ X : C, mugerCenter C X :=
  ⟨fun h X => by rw [show mugerCenter C = ⊤ from h]; trivial,
    fun h => funext fun X => propext ⟨fun _ => trivial, fun _ => h X⟩⟩

/-- The second form of the source: `C` is symmetric exactly when `c_{Y,X} ∘ c_{X,Y}` is the
identity of `X ⊗ Y` for all objects `X` and `Y`. -/
theorem isSymmetricBraided_iff_forall :
    IsSymmetricBraided C ↔ ∀ X Y : C, (β_ X Y).hom ≫ (β_ Y X).hom = 𝟙 (X ⊗ Y) :=
  mugerCenter_eq_top_iff C

/-- `C` is symmetric exactly when any two of its objects centralize each other. -/
theorem isSymmetricBraided_iff_centralize :
    IsSymmetricBraided C ↔ ∀ X Y : C, Centralize X Y :=
  mugerCenter_eq_top_iff C

/-- `C` is symmetric exactly when the braiding of `X` and `Y` is the inverse of the braiding
of `Y` and `X`, for all objects `X` and `Y`. -/
theorem isSymmetricBraided_iff_braiding_eq_inv :
    IsSymmetricBraided C ↔ ∀ X Y : C, (β_ X Y).hom = (β_ Y X).inv :=
  (mugerCenter_eq_top_iff C).trans (forall₂_congr fun X Y =>
    ⟨fun h => by
      rw [← Category.id_comp (β_ Y X).inv, ← h, Category.assoc, Iso.hom_inv_id, Category.comp_id],
      fun h => by rw [h, Iso.inv_hom_id]⟩)

/-- A symmetric monoidal category, in Mathlib's sense, is a symmetric braided category. -/
theorem isSymmetricBraided_of_symmetricCategory (D : Type u) [Category.{v} D]
    [MonoidalCategory D] [SymmetricCategory D] : IsSymmetricBraided D :=
  (mugerCenter_eq_top_iff D).2 SymmetricCategory.symmetry

/-- A braided category is symmetric exactly when its braiding is the braiding of a symmetric
monoidal structure, in Mathlib's sense. -/
theorem isSymmetricBraided_iff_exists_symmetricCategory (D : Type u) [Category.{v} D]
    [MonoidalCategory D] (B : BraidedCategory D) :
    IsSymmetricBraided D ↔ ∃ S : SymmetricCategory D, S.toBraidedCategory = B := by
  constructor
  · intro h
    exact ⟨{ B with symmetry := (mugerCenter_eq_top_iff D).1 h }, rfl⟩
  · rintro ⟨S, rfl⟩
    exact (mugerCenter_eq_top_iff D).2 S.symmetry

/-- The notion agrees with the condition that the Müger centre `BraidedCategory.mugerCenter C`
is everything. -/
theorem isSymmetricBraided_iff_mugerCenter_eq_top :
    IsSymmetricBraided C ↔ BraidedCategory.mugerCenter C = ⊤ := by
  rw [isSymmetricBraided_iff_forall]
  constructor
  · intro h
    exact funext fun X => propext ⟨fun _ => trivial, fun _ Y => h X Y⟩
  · intro h X Y
    have hX : BraidedCategory.mugerCenter C X := by
      rw [show BraidedCategory.mugerCenter C = ⊤ from h]
      trivial
    exact hX Y

/-- In a symmetric braided category every object is transparent and every object centralizes
itself; the converse fails, as the toric code shows below. -/
theorem centralize_self_of_isSymmetricBraided (h : IsSymmetricBraided C) (X : C) :
    mugerCenter C X ∧ Centralize X X :=
  ⟨(isSymmetricBraided_iff_mugerCenter C).1 h X, (isSymmetricBraided_iff_centralize C).1 h X X⟩

end General

section Pointed

variable {G : Type u} {R : Type v} [AddCommGroup G] [CommRing R]

/-- The pointed braided category of a bicharacter `b` is symmetric exactly when
`b x y * b y x = 1` for all `x` and `y`. -/
theorem isSymmetricBraided_pointed_iff (b : Bicharacter G R) :
    IsSymmetricBraided (Pointed b) ↔ ∀ x y : G, b.toFun x y * b.toFun y x = 1 :=
  (mugerCenter_eq_top_iff (Pointed b)).trans
    ⟨fun h x y => (Pointed.doubleBraiding_eq_id_iff (⟨x⟩ : Pointed b) ⟨y⟩).1 (h _ _),
      fun h X Y => (Pointed.doubleBraiding_eq_id_iff X Y).2 (h X.deg Y.deg)⟩

/-- The category of super lines, the pointed category of the sign bicharacter
`b x y = (-1) ^ (x * y)` on `ℤ/2`, is symmetric, although the braiding of the odd line with
itself is `-1` and not the identity. -/
theorem isSymmetricBraided_pointed_signTwo :
    IsSymmetricBraided (Pointed Pointed.signTwo) ∧
      ((Pointed.signTwo.toFun 1 1 : ℚˣ) : ℚ) = -1 :=
  ⟨(isSymmetricBraided_pointed_iff _).2 Pointed.signTwo_symm, Pointed.signTwo_one_one⟩

/-- The toric code, the pointed category of the bicharacter `((a, a'), (c, c')) ↦ (-1)^(a c')`
on pairs of integers modulo two, is not symmetric: the electric charge `(1, 0)` and the
magnetic charge `(0, 1)` do not centralize each other. Yet each of its objects centralizes
itself, and its unit object is transparent. -/
theorem not_isSymmetricBraided_toric (b : Bicharacter (ZMod 2 × ZMod 2) ℤ)
    (hb : ∀ x y : ZMod 2 × ZMod 2, b.toFun x y = (-1) ^ (x.1.val * y.2.val)) :
    (∀ X : Pointed b, Centralize X X) ∧ mugerCenter (Pointed b) (𝟙_ (Pointed b)) ∧
      ¬ Centralize (⟨(1, 0)⟩ : Pointed b) ⟨(0, 1)⟩ ∧ ¬ IsSymmetricBraided (Pointed b) := by
  have h10 : b.toFun (1, 0) (0, 1) * b.toFun (0, 1) (1, 0) ≠ 1 := by
    rw [hb, hb]
    decide
  refine ⟨fun X => (Pointed.doubleBraiding_eq_id_iff X X).2 ?_, mugerCenter_unit _,
    fun h => h10 ((Pointed.doubleBraiding_eq_id_iff _ _).1 h),
    fun h => h10 ((isSymmetricBraided_pointed_iff b).1 h _ _)⟩
  rw [hb]
  generalize X.deg = x
  revert x
  decide

/-- The bicharacter of the toric code exists. -/
theorem exists_toricBicharacter :
    ∃ b : Bicharacter (ZMod 2 × ZMod 2) ℤ,
      ∀ x y : ZMod 2 × ZMod 2, b.toFun x y = (-1) ^ (x.1.val * y.2.val) :=
  ⟨⟨fun x y => (-1) ^ (x.1.val * y.2.val), by decide, by decide⟩, fun _ _ => rfl⟩

end Pointed

end TensorCat.SymmetricBraidedSanity
