import Canon.RingTheory.Frobenius.Super
import Canon.RingTheory.Frobenius.Super.Sanity
import Mathlib.Algebra.DualNumber
import Mathlib.Data.Complex.Basic

open AddMonoidAlgebra GradedAlgebra TrivSqZeroExt DualNumber

namespace QT.Witnesses.RingTheory.Frobenius.Super

variable (k : Type*) [Field k]

/-- The even part `k ⊆ k[θ]/θ²`: elements with vanishing `θ`-coefficient. -/
def evenPart : Submodule k (DualNumber k) where
  carrier := {x | x.snd = 0}
  add_mem' {a b} ha hb := by simp_all
  zero_mem' := rfl
  smul_mem' c x hx := by simp_all

/-- The odd part `kθ ⊆ k[θ]/θ²`: elements with vanishing constant term. -/
def oddPart : Submodule k (DualNumber k) where
  carrier := {x | x.fst = 0}
  add_mem' {a b} ha hb := by simp_all
  zero_mem' := rfl
  smul_mem' c x hx := by simp_all

/-- The `ZMod 2`-grading of `Λ[θ] = k[θ]/θ²` with `θ` odd. -/
def dualGrade : ZMod 2 → Submodule k (DualNumber k) := fun i =>
  if i = 0 then evenPart k else oddPart k

variable {k}

lemma mem_dualGrade_zero {x : DualNumber k} : x ∈ dualGrade k 0 ↔ x.snd = 0 := by
  rw [dualGrade, if_pos rfl]; rfl

lemma mem_dualGrade_one {x : DualNumber k} : x ∈ dualGrade k 1 ↔ x.fst = 0 := by
  rw [dualGrade, if_neg (by decide)]; rfl

instance : SetLike.GradedMonoid (dualGrade k) where
  one_mem := mem_dualGrade_zero.2 snd_one
  mul_mem i j a b ha hb := by
    rcases FrobeniusSuperSanity.zmod2_cases i with rfl | rfl <;>
      rcases FrobeniusSuperSanity.zmod2_cases j with rfl | rfl
    · rw [mem_dualGrade_zero] at ha hb
      rw [add_zero, mem_dualGrade_zero]; simp [ha, hb]
    · rw [mem_dualGrade_zero] at ha; rw [mem_dualGrade_one] at hb
      rw [zero_add, mem_dualGrade_one]; simp [hb]
    · rw [mem_dualGrade_one] at ha; rw [mem_dualGrade_zero] at hb
      rw [add_zero, mem_dualGrade_one]; simp [ha]
    · rw [mem_dualGrade_one] at ha hb
      rw [show (1 + 1 : ZMod 2) = 0 by decide, mem_dualGrade_zero]; simp [ha, hb]

lemma isCompl_dualGrade : IsCompl (dualGrade k 0) (dualGrade k 1) := by
  refine ⟨Submodule.disjoint_def.2 fun x h0 h1 => ?_, Submodule.codisjoint_iff_exists_add_eq.2
    fun x => ⟨inl x.fst, inr x.snd, mem_dualGrade_zero.2 rfl, mem_dualGrade_one.2 rfl,
      inl_fst_add_inr_snd_eq x⟩⟩
  exact TrivSqZeroExt.ext (mem_dualGrade_one.1 h1) (mem_dualGrade_zero.1 h0)

lemma isInternal_dualGrade : DirectSum.IsInternal (dualGrade k) :=
  (DirectSum.isInternal_submodule_iff_isCompl _ FrobeniusSuperSanity.h01
    (Set.eq_univ_of_forall fun i => by
      rcases FrobeniusSuperSanity.zmod2_cases i with rfl | rfl
      exacts [Set.mem_insert _ _, Set.mem_insert_of_mem _ rfl]).symm).2
    isCompl_dualGrade

noncomputable instance : GradedAlgebra (dualGrade k) :=
  DirectSum.IsInternal.gradedAlgebra (R := k) (M := dualGrade k) isInternal_dualGrade

variable (k) in
/-- The Poincaré pairing `η(x, y) = (xy)_θ` on `H*(S¹; k) = k[θ]/θ²`. -/
def dualForm : LinearMap.BilinForm k (DualNumber k) :=
  (LinearMap.mul k (DualNumber k)).compr₂ (sndHom k k)

lemma dualForm_apply (x y : DualNumber k) : dualForm k x y = x.fst * y.snd + x.snd * y.fst := by
  simp [dualForm, mul_comm]

lemma dualForm_symm (x y : DualNumber k) : dualForm k x y = dualForm k y x := by
  simp only [dualForm_apply]; ring

lemma dualForm_nondegenerate : (dualForm k).Nondegenerate := by
  have key : ∀ x : DualNumber k, (∀ y, dualForm k x y = 0) → x = 0 := by
    intro x hx
    have h0 := hx 1
    have h1 := hx ε
    simp only [dualForm_apply, fst_one, snd_one, fst_eps, snd_eps, mul_one, mul_zero, add_zero,
      zero_add] at h0 h1
    exact TrivSqZeroExt.ext h1 h0
  exact ⟨key, fun y hy => key y fun x => by rw [dualForm_symm]; exact hy x⟩

variable (k) in
/-- `Λ[θ] = H*(S¹; k)` with `θ` odd and the Poincaré pairing is a Frobenius superalgebra (bulk
algebra) with metric of degree `1`. -/
theorem dualForm_isFrobeniusSuperalgebra :
    IsFrobeniusSuperalgebra (dualGrade k) 1 (dualForm k) where
  finite := inferInstanceAs (Module.Finite k (k × k))
  nondegenerate := dualForm_nondegenerate
  invariant a b c := by
    simp only [dualForm, LinearMap.compr₂_apply, LinearMap.mul_apply', mul_assoc]
  gradedSymm i j a b ha hb := by
    rcases FrobeniusSuperSanity.zmod2_cases i with rfl | rfl
    · rw [ZMod.val_zero, zero_mul, pow_zero, one_mul, dualForm_symm]
    rcases FrobeniusSuperSanity.zmod2_cases j with rfl | rfl
    · rw [ZMod.val_zero, mul_zero, pow_zero, one_mul, dualForm_symm]
    rw [mem_dualGrade_one] at ha hb
    simp [dualForm_apply, ha, hb]
  supercomm i j a b ha hb := by
    rcases FrobeniusSuperSanity.zmod2_cases i with rfl | rfl
    · rw [ZMod.val_zero, zero_mul, pow_zero, one_mul, mul_comm]
    rcases FrobeniusSuperSanity.zmod2_cases j with rfl | rfl
    · rw [ZMod.val_zero, mul_zero, pow_zero, one_mul, mul_comm]
    rw [mem_dualGrade_one] at ha hb
    have h0 : ∀ x y : DualNumber k, x.fst = 0 → y.fst = 0 → x * y = 0 := fun x y hx hy =>
      TrivSqZeroExt.ext (by simp [hx]) (by simp [hx, hy])
    rw [h0 a b ha hb, h0 b a hb ha, mul_zero]
  degree i j a b ha hb hij := by
    rcases FrobeniusSuperSanity.zmod2_cases i with rfl | rfl <;>
      rcases FrobeniusSuperSanity.zmod2_cases j with rfl | rfl
    · rw [mem_dualGrade_zero] at ha hb; simp [dualForm_apply, ha, hb]
    · exact absurd (zero_add 1) hij
    · exact absurd (add_zero 1) hij
    · rw [mem_dualGrade_one] at ha hb; simp [dualForm_apply, ha, hb]

/-- Witness (uncited): the complex exterior algebra on one odd generator,
`Λ[θ] = H*(S¹; ℂ)`, with its Poincaré pairing `η(1, θ) = 1`, is a Frobenius superalgebra (bulk
algebra, Lazaroiu Definition 5.1) with metric of degree `1`; its odd part is nonzero. -/
theorem exteriorOne_isFrobeniusSuperalgebra_complex :
    IsFrobeniusSuperalgebra (dualGrade ℂ) 1 (dualForm ℂ) :=
  dualForm_isFrobeniusSuperalgebra ℂ

/-- Witness (uncited): the complex Clifford algebra `Cl₁ = ℂ[ZMod 2]` (`e` odd, `e² = 1`) with
the odd trace form `η(x, y) = (xy)₁` is a symmetric Frobenius superalgebra (boundary algebra,
Lazaroiu Definition 5.2); it is not supercommutative
(`FrobeniusSuperSanity.not_oddForm_isFrobeniusSuperalgebra`). -/
theorem cliffordOne_isSymmetricFrobeniusSuperalgebra_complex :
    IsSymmetricFrobeniusSuperalgebra (AddMonoidAlgebra.grade ℂ : ZMod 2 → Submodule ℂ ℂ[ZMod 2])
      (FrobeniusSuperSanity.oddForm ℂ) :=
  FrobeniusSuperSanity.oddForm_isSymmetricFrobeniusSuperalgebra

end QT.Witnesses.RingTheory.Frobenius.Super
