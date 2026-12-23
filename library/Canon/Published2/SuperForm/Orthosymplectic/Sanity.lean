/-
Tests for orthosymplectic forms.
-/
import Canon.LieSuper.Constructions
import Canon.LieSuper.Metrized
import Canon.Published2.SuperForm.Orthosymplectic
import Canon.Published2.SuperLinear.Coordinates
import Mathlib.LinearAlgebra.Matrix.SesquilinearForm
import Mathlib.LinearAlgebra.Matrix.Nondegenerate

/-!
# Tests for orthosymplectic forms

The standard form, its values and the matrices that preserve it; the sign rule, the even dimension
of the odd part, the metrized abelian Lie superalgebras; and forms that violate one condition each.
-/

namespace Published2.SuperForm.OrthosymplecticSanity

open LieSuperalgebraB Published2.SuperLinear

variable {K : Type*} [Field K] {V : Type*} [AddCommGroup V] [Module K V]

/-- Value. The standard form is the sum of squares on the even coordinates plus the standard
symplectic form on the two rows of odd coordinates. -/
theorem standardForm_apply (m n : ℕ) (v w : Fin m ⊕ (Fin n ⊕ Fin n) → K) :
    standardForm K m n v w = ∑ i, v (.inl i) * w (.inl i) +
      ∑ j, (v (.inr (.inr j)) * w (.inr (.inl j)) - v (.inr (.inl j)) * w (.inr (.inr j))) := by
  simp [standardForm, Matrix.toBilin'_apply, ospForm, Matrix.J, Fintype.sum_sum_type,
    Matrix.one_apply, Finset.sum_sub_distrib]
  ring

/-- Value. On the odd plane `ℚ^(0|2)` the standard form pairs the second basis vector with the first
one to `1` and the first with the second to `-1`. -/
theorem standardForm_odd_plane :
    standardForm ℚ 0 1 (Pi.single (.inr (.inr 0)) 1) (Pi.single (.inr (.inl 0)) 1) = 1 ∧
      standardForm ℚ 0 1 (Pi.single (.inr (.inl 0)) 1) (Pi.single (.inr (.inr 0)) 1) = -1 := by
  constructor <;> simp [standardForm_apply]

/-- Example. The standard form is an orthosymplectic form on `K^(m|2n)`. -/
theorem isOrthosymplectic_standardForm (m n : ℕ) :
    IsOrthosymplectic (coordinateSpace K (blockParity (Fin m) (Fin n ⊕ Fin n)))
      (standardForm K m n) := by
  have even : ∀ x ∈ (coordinateSpace K (blockParity (Fin m) (Fin n ⊕ Fin n))).part 0,
      ∀ j, x (.inr j) = 0 := fun x hx j => hx (.inr j) one_ne_zero
  have odd : ∀ x ∈ (coordinateSpace K (blockParity (Fin m) (Fin n ⊕ Fin n))).part 1,
      ∀ i, x (.inl i) = 0 := fun x hx i => hx (.inl i) zero_ne_one
  refine ⟨?_, fun x hx y hy => ⟨?_, ?_⟩, fun x hx y hy => ?_, fun x hx y hy => ?_⟩
  · refine Matrix.Nondegenerate.toBilin' (Matrix.nondegenerate_of_det_ne_zero ?_)
    rw [ospForm, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, one_mul]
    exact (Matrix.isUnit_det_J (Fin n) K).ne_zero
  · simp [standardForm_apply, even x hx, odd y hy]
  · simp [standardForm_apply, even x hx, odd y hy]
  · simp [standardForm_apply, even x hx, even y hy, mul_comm]
  · simp only [standardForm_apply, odd x hx, odd y hy, mul_zero, Finset.sum_const_zero, zero_add,
      ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring

/-- Property. An orthosymplectic form obeys the sign rule on homogeneous vectors. -/
theorem apply_eq_sign_mul {S : SuperVectorSpace K V} {B : LinearMap.BilinForm K V}
    (h : IsOrthosymplectic S B) (i j : ZMod 2) (x y : V) (hx : x ∈ S.part i) (hy : y ∈ S.part j) :
    B x y = (-1 : K) ^ (i.val * j.val) * B y x := by
  have two : ∀ i : ZMod 2, i = 0 ∨ i = 1 := by decide
  rcases two i with rfl | rfl <;> rcases two j with rfl | rfl
  · simpa using h.symm x hx y hy
  · rw [(h.orthogonal x hx y hy).1, (h.orthogonal x hx y hy).2, mul_zero]
  · rw [(h.orthogonal y hy x hx).1, (h.orthogonal y hy x hx).2, mul_zero]
  · simpa [ZMod.val_one] using h.skew x hx y hy

/-- Link. The orthosymplectic forms on a super vector space are the forms that make it a metrized
Lie superalgebra with the zero bracket. -/
theorem isOrthosymplectic_iff_isMetrized (S : SuperVectorSpace K V) (B : LinearMap.BilinForm K V) :
    IsOrthosymplectic S B ↔ (LieSuperalgebraB.abelian S.part S.isCompl).IsMetrized B := by
  refine ⟨fun h => ⟨h.nondegenerate, h.orthogonal, apply_eq_sign_mul h, fun x y z => ?_⟩,
    fun h => ⟨h.nondegenerate, h.even, fun x hx y hy => ?_, fun x hx y hy => ?_⟩⟩
  · simp [LieSuperalgebraB.abelian]
  · simpa using h.supersymmetric 0 0 x y hx hy
  · simpa [ZMod.val_one] using h.supersymmetric 1 1 x y hx hy

/-- Property. The restriction of an orthosymplectic form to the odd part is non-degenerate. -/
theorem nondegenerate_restrict_part_one {S : SuperVectorSpace K V} {B : LinearMap.BilinForm K V}
    (h : IsOrthosymplectic S B) : (B.restrict (S.part 1)).Nondegenerate := by
  have key : ∀ x ∈ S.part 1, (∀ y ∈ S.part 1, B x y = 0) → x = 0 := by
    intro x hx hxy
    refine h.nondegenerate.1 x fun v => ?_
    obtain ⟨v0, v1, hv0, hv1, rfl⟩ :=
      Submodule.codisjoint_iff_exists_add_eq.1 S.isCompl.codisjoint v
    rw [map_add, (h.orthogonal v0 hv0 x hx).2, hxy v1 hv1, add_zero]
  refine ⟨fun x hx => Subtype.ext (key x x.2 fun y hy => hx ⟨y, hy⟩), fun y hy =>
    Subtype.ext (key y y.2 fun x hx => ?_)⟩
  rw [h.skew y y.2 x hx]
  exact neg_eq_zero.2 (hy ⟨x, hx⟩)

/-- Property. In characteristic other than two, the odd part of a finite-dimensional space with an
orthosymplectic form has even dimension. -/
theorem even_finrank_part_one [FiniteDimensional K V] (h2 : (2 : K) ≠ 0) {S : SuperVectorSpace K V}
    {B : LinearMap.BilinForm K V} (h : IsOrthosymplectic S B) :
    Even (Module.finrank K (S.part 1)) := by
  let b := Module.finBasis K (S.part 1)
  let G := LinearMap.BilinForm.toMatrix b (B.restrict (S.part 1))
  have hdet : G.det ≠ 0 :=
    Matrix.nondegenerate_iff_det_ne_zero.1 ((nondegenerate_restrict_part_one h).toMatrix b)
  have hskew : G.transpose = -G := by
    ext i j
    simpa [G, LinearMap.BilinForm.toMatrix_apply] using h.skew _ (b j).2 _ (b i).2
  by_contra hodd
  have h3 := congrArg Matrix.det hskew
  rw [Matrix.det_transpose, Matrix.det_neg, Fintype.card_fin,
    (Nat.not_even_iff_odd.1 hodd).neg_one_pow, neg_one_mul, eq_neg_iff_add_eq_zero, ← two_mul] at h3
  exact (mul_ne_zero h2 hdet) h3

/-- Non-example. The zero form on the even line is not orthosymplectic: it is degenerate. -/
theorem not_isOrthosymplectic_zero :
    ¬ IsOrthosymplectic (coordinateSpace ℚ ![0]) (Matrix.toBilin' !![0]) := by
  intro h
  have h1 := h.nondegenerate.1 ![1] fun y => by simp [Matrix.toBilin'_apply]
  exact one_ne_zero (congrFun h1 0)

/-- Non-example. On `ℚ^(1|1)` a symmetric form that pairs the even with the odd basis vector is not
orthosymplectic, although it vanishes on the odd part. -/
theorem not_isOrthosymplectic_mixed :
    ¬ IsOrthosymplectic (coordinateSpace ℚ ![0, 1]) (Matrix.toBilin' !![1, 1; 1, 0]) := by
  intro h
  have h1 := (h.orthogonal ![1, 0] (fun a ha => by fin_cases a <;> simp_all) ![0, 1]
    fun a ha => by fin_cases a <;> simp_all).1
  simp [Matrix.toBilin'_apply] at h1

/-- Non-example. On the even plane a form that is not symmetric is not orthosymplectic. -/
theorem not_isOrthosymplectic_triangular :
    ¬ IsOrthosymplectic (coordinateSpace ℚ ![0, 0]) (Matrix.toBilin' !![1, 1; 0, 1]) := by
  intro h
  have h1 := h.symm ![1, 0] (fun a ha => by fin_cases a <;> simp_all) ![0, 1]
    fun a ha => by fin_cases a <;> simp_all
  simp [Matrix.toBilin'_apply] at h1

/-- Non-example. On the odd line the product of the coordinates is not orthosymplectic. -/
theorem not_isOrthosymplectic_odd_line :
    ¬ IsOrthosymplectic (coordinateSpace ℚ ![1]) (Matrix.toBilin' !![1]) := by
  intro h
  have h1 := h.skew ![1] (fun a ha => by fin_cases a; simp_all) ![1]
    fun a ha => by fin_cases a; simp_all
  simp [Matrix.toBilin'_apply] at h1
  norm_num at h1

end Published2.SuperForm.OrthosymplecticSanity
