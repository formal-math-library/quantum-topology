import Canon.RingTheory.HopfAlgebra.Quasitriangular.Basic
import Canon.Skein.Surfaces
import Canon.Topology.ThreeManifold.HomologySphere.GaloisWRT
import Canon.Topology.ThreeManifold.Surgery
import Mathlib.CategoryTheory.Monoidal.Bimod
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic
import Mathlib.Topology.Instances.AddCircle.Defs

noncomputable section

open Set LaurentPolynomial CategoryTheory MonoidalCategory Topology Canon.Skein
open scoped TensorProduct Matrix

namespace Kauffman

/-- The Turaev–Viro root of unity `q = A²` of the skein variable `A` (a primitive `2r`-th root of
unity, or a primitive `r`-th root for odd `r`); `A = e^{π√-1/r}` gives `q = e^{2π√-1/r}`.
See more: chen-yang-volume-conjectures-rt-tv, Remark 4.1.
Catalogue: qt-not-relation-between-the-skein-theoretic-variable-a-the-turaev-v. -/
def turaevViroVariable (A : ℂˣ) : ℂˣ := A ^ 2

/-- The coloured Jones variable `t = A⁴` (`A = e^{π√-1/r}` gives `t = e^{4π√-1/r}`).
See more: chen-yang-volume-conjectures-rt-tv, Remark 4.1.
Catalogue: qt-not-relation-between-the-skein-theoretic-variable-a-the-turaev-v. -/
def jonesVariable (A : ℂˣ) : ℂˣ := A ^ 4

end Kauffman

namespace CategoryTheory

open scoped MonObj
open BraidedCategory

variable {C : Type*} [Category C] [MonoidalCategory C]

/-- The left `A`-action of α-induction `α^±(X) = A ⊗ X`, by multiplication:
`A ⊗ (A ⊗ X) → (A ⊗ A) ⊗ X → A ⊗ X`.
See more: ohtsuki-problems-invariants, Remark after Problem 9.4 (Y. Kawahigashi).
Catalogue: qt-con-alpha-induction. -/
def alphaInductionActLeft (A : Mon C) (X : C) : A.X ⊗ (A.X ⊗ X) ⟶ A.X ⊗ X :=
  (α_ A.X A.X X).inv ≫ μ ▷ X

variable [BraidedCategory C]

/-- The right `A`-action of `α⁺(X) = A ⊗ X` through the braiding `c_{X,A}`:
`(A ⊗ X) ⊗ A → A ⊗ (X ⊗ A) → A ⊗ (A ⊗ X) → (A ⊗ A) ⊗ X → A ⊗ X`.
See more: ohtsuki-problems-invariants, Remark after Problem 9.4 (Y. Kawahigashi).
Catalogue: qt-con-alpha-induction. -/
def alphaInductionActRight (A : Mon C) (X : C) : (A.X ⊗ X) ⊗ A.X ⟶ A.X ⊗ X :=
  (α_ A.X X A.X).hom ≫ A.X ◁ (β_ X A.X).hom ≫ (α_ A.X A.X X).inv ≫ μ ▷ X

/-- α-induction `α⁺(X)` for an algebra (monoid object) `A` in a braided category: the
`A`-`A`-bimodule `A ⊗ X`, left action by multiplication, right action through `c_{X,A}`.
See more: ohtsuki-problems-invariants, Remark after Problem 9.4 (Y. Kawahigashi).
Catalogue: qt-con-alpha-induction. -/
def alphaInductionPlus (A : Mon C) (X : C) : Bimod A A where
  X := A.X ⊗ X
  actLeft := alphaInductionActLeft A X
  one_actLeft := by
    simp only [alphaInductionActLeft, associator_inv_naturality_left_assoc, ← comp_whiskerRight,
      MonObj.one_mul]
    monoidal
  left_assoc := by
    simp only [alphaInductionActLeft, associator_inv_naturality_left_assoc, ← comp_whiskerRight,
      MonObj.mul_assoc]
    monoidal
  actRight := alphaInductionActRight A X
  actRight_one := by
    have h := braiding_naturality_right X η[A.X]
    calc _ = (α_ A.X X _).hom ≫ A.X ◁ (X ◁ η ≫ (β_ X A.X).hom) ≫ (α_ A.X A.X X).inv ≫
          μ ▷ X := by simp only [alphaInductionActRight]; monoidal
      _ = (α_ A.X X _).hom ≫ A.X ◁ (β_ X (𝟙_ C)).hom ≫ (α_ A.X _ X).inv ≫
          (A.X ◁ η ≫ μ) ▷ X := by rw [h]; monoidal
      _ = _ := by rw [MonObj.mul_one, braiding_tensorUnit_right]; monoidal
  right_assoc := by
    have h := braiding_naturality_right X μ[A.X]
    calc _ = 𝟙 _ ⊗≫ A.X ◁ (X ◁ μ ≫ (β_ X A.X).hom) ⊗≫ μ ▷ X := by
          simp only [alphaInductionActRight]; monoidal
      _ = 𝟙 _ ⊗≫ A.X ◁ (β_ X A.X).hom ▷ A.X ⊗≫ A.X ◁ A.X ◁ (β_ X A.X).hom ⊗≫
          A.X ◁ μ[A.X] ▷ X ⊗≫ μ ▷ X := by rw [h, braiding_tensor_right_hom]; monoidal
      _ = 𝟙 _ ⊗≫ A.X ◁ (β_ X A.X).hom ▷ A.X ⊗≫ (A.X ⊗ A.X) ◁ (β_ X A.X).hom ⊗≫
          ((α_ A.X A.X A.X).hom ≫ A.X ◁ μ ≫ μ) ▷ X := by monoidal
      _ = 𝟙 _ ⊗≫ A.X ◁ (β_ X A.X).hom ▷ A.X ⊗≫ ((A.X ⊗ A.X) ◁ (β_ X A.X).hom ≫
          μ ▷ (A.X ⊗ X)) ⊗≫ μ ▷ X := by rw [← MonObj.mul_assoc]; monoidal
      _ = 𝟙 _ ⊗≫ A.X ◁ (β_ X A.X).hom ▷ A.X ⊗≫ (μ ▷ (X ⊗ A.X) ≫
          A.X ◁ (β_ X A.X).hom) ⊗≫ μ ▷ X := by rw [whisker_exchange]
      _ = _ := by simp only [alphaInductionActRight]; monoidal
  middle_assoc := by
    calc _ = 𝟙 _ ⊗≫ (μ ▷ (X ⊗ A.X) ≫ A.X ◁ (β_ X A.X).hom) ⊗≫ μ ▷ X := by
          simp only [alphaInductionActRight, alphaInductionActLeft]; monoidal
      _ = 𝟙 _ ⊗≫ ((A.X ⊗ A.X) ◁ (β_ X A.X).hom ≫ μ ▷ (A.X ⊗ X)) ⊗≫ μ ▷ X := by
          rw [whisker_exchange]
      _ = 𝟙 _ ⊗≫ (A.X ⊗ A.X) ◁ (β_ X A.X).hom ⊗≫ (μ ▷ A.X ≫ μ) ▷ X := by monoidal
      _ = _ := by
          rw [MonObj.mul_assoc]; simp only [alphaInductionActRight, alphaInductionActLeft]
          monoidal

/-- α-induction `α⁻(X)`: the bimodule `A ⊗ X` with right action through `c_{A,X}⁻¹`, i.e.
`α⁺(X)` for the reversed braiding `c'_{X,Y} = c_{Y,X}⁻¹`.
See more: ohtsuki-problems-invariants, Remark after Problem 9.4 (Y. Kawahigashi).
Catalogue: qt-con-alpha-induction. -/
def alphaInductionMinus (A : Mon C) (X : C) : Bimod A A :=
  @alphaInductionPlus C _ _ (reverseBraiding C) A X

end CategoryTheory

/-- The Blanchfield pairing `Bl(x, y) = (1 − t) x̄ᵀ (V − tVᵀ)⁻¹ y ∈ ℚ(t)/ℤ[t^{±1}]` of a knot with
Seifert matrix `V` on `H₁(X̃) = coker(V − tVᵀ)` (`X̃` the infinite cyclic cover, `x̄ = x(t⁻¹)`).
See more: ohtsuki-problems-invariants, p. 418, Remark (A. Kricker), unnumbered.
Catalogue: qt-def-blanchfield-pairing. -/
def Matrix.blanchfieldPairing {ι : Type*} [Fintype ι] [DecidableEq ι] (V : Matrix ι ι ℤ)
    (x y : ι → ℤ[T;T⁻¹]) : RatFunc ℚ ⧸ (eval₂ (Int.castRingHom (RatFunc ℚ))
      (Units.mk0 RatFunc.X RatFunc.X_ne_zero)).range.toAddSubgroup :=
  let φ := eval₂ (Int.castRingHom (RatFunc ℚ)) (Units.mk0 RatFunc.X RatFunc.X_ne_zero)
  QuotientAddGroup.mk ((1 - RatFunc.X : RatFunc ℚ) * ((fun i => φ (invert (x i))) ⬝ᵥ
    (V.map (Int.cast : ℤ → RatFunc ℚ) - (RatFunc.X : RatFunc ℚ) •
      Vᵀ.map (Int.cast : ℤ → RatFunc ℚ))⁻¹ *ᵥ fun i => φ (y i)))
