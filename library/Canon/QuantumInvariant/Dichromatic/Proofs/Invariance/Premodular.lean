/-
The Kirby colour in a pre-modular category.
-/
import Canon.Bridge.Proofs.TensorCat.Ribbon
import Canon.Lemmas.HandleCalculus.Dichromatic.Dimensions
import Canon.Other.Proofs.Lemmas.Category.Modular.GaussSum

/-!
# The Kirby colour in a pre-modular category

In a pre-modular category a loop in the colour `∑ dim s • s` round a simple object is the dimension
of the category if the object is transparent and zero otherwise. If the twist of every transparent
simple object is trivial, the product of the two Gauss sums is the dimension times the sum of the
squared dimensions of the transparent simple objects, so that neither Gauss sum is zero over an
algebraically closed field of characteristic zero.

## Main results

* `HandleCalculus.sum_qdim_mul_loopScalar`: the loop round a simple object.
* `HandleCalculus.gaussSum_mul_gaussSumInv_of_transparent`: the product of the Gauss sums.
* `HandleCalculus.gaussSum_ne_zero_of_transparent`: neither Gauss sum is zero.
-/

noncomputable section

open CategoryTheory MonoidalCategory
open Canon (SimpleClass HasScalarEnd_o qdim sphericalDim muegerCentre rightPartialTrace)

namespace HandleCalculus

universe w v u

section ScalarEnd

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Abelian C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [BraidedCategory C] [Canon.RibbonCategory C] [Canon.IsFusionCategory k C]
  [∀ s : SimpleClass C, HasScalarEnd_o k s.rep] [Fintype (SimpleClass C)]

open scoped Classical in
/-- A row of the S-matrix against the dimensions is the dimension of its colour times that of
the category if the colour is transparent, and zero otherwise. -/
theorem sum_qdim_mul_sMatrix_eq (t : SimpleClass C) :
    ∑ s : SimpleClass C, qdim k s.rep * Canon.sMatrix k C t s =
      if muegerCentre C t.rep then qdim k t.rep * sphericalDim k C else 0 := by
  split_ifs with h
  · rw [sphericalDim, Finset.mul_sum]
    refine Finset.sum_congr (by ext; simp) fun s _ => ?_
    rw [Canon.sMatrix_apply_of_muegerCentre k t s h]
    ring
  · by_contra hne
    refine h (Canon.muegerCentre_of_sum_qdim_mul_sMatrix_ne_zero k t ?_)
    intro h0
    refine hne (Eq.trans ?_ h0)
    exact Finset.sum_congr (by ext; simp) fun s _ => by rw [Canon.sMatrix_comm t s]

open scoped Classical in
/-- The scalars of the loops round a simple object against the dimensions sum to the dimension of
the category if the object is transparent and to zero otherwise. -/
theorem sum_qdim_mul_loopScalar (t : SimpleClass C) :
    ∑ s : SimpleClass C, qdim k s.rep * Canon.loopScalar k t.rep s.rep =
      if muegerCentre C t.rep then sphericalDim k C else 0 := by
  have := Canon.simple_unit k (C := C)
  refine mul_right_cancel₀ (Canon.qdim_ne_zero (k := k) t.rep (id_nonzero _)) ?_
  rw [Finset.sum_mul, ite_mul, zero_mul, mul_comm (sphericalDim k C), ← sum_qdim_mul_sMatrix_eq]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Canon.sMatrix, Matrix.of_apply, Canon.hopfLinkScalar_eq_loopScalar_mul, mul_assoc]

open scoped Classical in
/-- If the transparent simple objects have trivial twist, the product of the two Gauss sums is
the dimension of the category times the sum of their squared dimensions. -/
theorem gaussSum_mul_gaussSumInv_of_transparent
    (hθ : ∀ s : SimpleClass C, muegerCentre C s.rep → Canon.twistScalar k s.rep = 1) :
    Canon.gaussSum k C * Canon.gaussSumInv k C =
      sphericalDim k C * ∑ s : SimpleClass C with muegerCentre C s.rep, qdim k s.rep ^ 2 := by
  calc Canon.gaussSum k C * Canon.gaussSumInv k C
      = ∑ Y : SimpleClass C, (Canon.twistScalar k Y.rep)⁻¹ * qdim k Y.rep *
          (qdim k Y.rep * Canon.gaussSum k C) := by
        rw [Canon.gaussSumInv, Finset.mul_sum]
        exact Finset.sum_congr (by ext; simp) fun Y _ => by ring
    _ = ∑ X : SimpleClass C, Canon.twistScalar k X.rep * qdim k X.rep *
          ∑ Y : SimpleClass C, qdim k Y.rep * Canon.sMatrix k C X Y := by
        simp only [← Canon.sum_twist_mul_qdim_mul_sMatrix, Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr (by ext; simp) fun X _ =>
          Finset.sum_congr (by ext; simp) fun Y _ => ?_
        have := Canon.twistScalar_ne_zero (k := k) Y.rep
        field_simp
    _ = _ := by
        simp only [sum_qdim_mul_sMatrix_eq, mul_ite, mul_zero, Finset.mul_sum, Finset.sum_filter]
        refine Finset.sum_congr rfl fun X _ => ?_
        split_ifs with h
        · rw [hθ X h]
          ring
        · rfl

end ScalarEnd

section CharZero

variable {k : Type w} [Field k] [IsAlgClosed k] [CharZero k] {C : Type u} [Category.{v} C]
  [Abelian C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [BraidedCategory C] [Canon.IsFusionCategory k C] [Finite (SimpleClass C)]
  {θ : 𝟭 C ≅ 𝟭 C}

/-- Over an algebraically closed field of characteristic zero neither Gauss sum of a pre-modular
category with trivial twist on the transparent simple objects is zero. -/
theorem gaussSum_ne_zero_of_transparent (hC : TensorCat.IsPremodular k θ)
    (hθ : ∀ Y : C, Simple Y → TensorCat.mugerCenter C Y → θ.hom.app Y = 𝟙 Y) :
    letI := TensorCat.toOtherRibbonCategory θ hC.2
    Canon.gaussSum k C ≠ 0 ∧ Canon.gaussSumInv k C ≠ 0 := by
  classical
  let _ := TensorCat.toOtherRibbonCategory θ hC.2
  let _ : Fintype (SimpleClass C) := Fintype.ofFinite _
  let _ : Fintype (TensorCat.SimpleClass C) :=
    Fintype.ofEquiv _ TensorCat.otherSimpleClassEquiv
  have h1 : ∀ s : SimpleClass C, muegerCentre C s.rep → Canon.twistScalar k s.rep = 1 :=
    fun s h => by
      rw [Canon.twistScalar, show (Canon.RibbonCategory.twist s.rep).hom = θ.hom.app s.rep from rfl,
        hθ s.rep inferInstance h, Canon.endScalar_id]
  have hsum : ∑ s : SimpleClass C with muegerCentre C s.rep, qdim k s.rep ^ 2 ≠ 0 := by
    have h := sum_sq_ribbonScalarDim_ne_zero k hC (TensorCat.mugerCenter C)
      fun _ hX => TensorCat.centralizer_of_exactPairing hX
    refine fun h0 => h (Eq.trans ?_ h0)
    refine (Finset.sum_equiv TensorCat.otherSimpleClassEquiv (fun s => ?_) fun s _ => ?_).symm
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and,
        TensorCat.out_otherSimpleClassEquiv]
      exact Iff.rfl
    · rw [TensorCat.qdim_eq_ribbonScalarDim k hC.2, TensorCat.out_otherSimpleClassEquiv]
  have hd : sphericalDim k C ≠ 0 := by
    rw [TensorCat.otherSphericalDim_eq k hC.2 hC]
    exact premodularDim_ne_zero k hC
  have h := gaussSum_mul_gaussSumInv_of_transparent k h1
  exact ⟨fun h0 => mul_ne_zero hd hsum (by rw [← h, h0, zero_mul]),
    fun h0 => mul_ne_zero hd hsum (by rw [← h, h0, mul_zero])⟩

end CharZero

end HandleCalculus

end
