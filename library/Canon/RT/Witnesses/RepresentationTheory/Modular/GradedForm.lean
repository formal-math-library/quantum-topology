import Canon.RepresentationTheory.Modular.GradedForm
import Mathlib.Algebra.MonoidAlgebra.Grading

open DirectSum
open scoped TensorProduct

namespace RT.Witnesses.RepresentationTheory.Modular.GradedForm

/-- `S_k = ℚ[h_α]` for a single simple root, as the monoid algebra `ℚ[ℕ]`. -/
abbrev Sk : Type := AddMonoidAlgebra ℚ ℕ

/-- The family of generators: the single element `h_α = X` of `S_k`. -/
noncomputable def hα : Fin 1 → Sk := fun _ => AddMonoidAlgebra.single 1 1

/-- The `(Y × ℤ)`-degree, `Y = ℤ`: `h_α ^ n` has `Y`-degree `0` and `ℤ`-degree `2 n`. -/
def deg : ℕ →+ ℤ × ℤ :=
  (AddMonoidHom.inr ℤ ℤ).comp ((2 : ℤ) • (Nat.castAddMonoidHom ℤ))

/-- The `(ℤ × ℤ)`-grading of `S_k` by `deg`, as additive subgroups. -/
noncomputable def grading (d : ℤ × ℤ) : AddSubgroup Sk :=
  (AddMonoidAlgebra.gradeBy ℚ deg d).toAddSubgroup

instance gradingGradedMonoid : SetLike.GradedMonoid grading where
  one_mem := SetLike.GradedOne.one_mem (A := AddMonoidAlgebra.gradeBy ℚ deg)
  mul_mem _ _ _ _ ha hb :=
    SetLike.GradedMul.mul_mem (A := AddMonoidAlgebra.gradeBy ℚ deg) ha hb

noncomputable instance gradingDecomposition : Decomposition grading :=
  DirectSum.IsInternal.chooseDecomposition _ (AddMonoidAlgebra.gradeBy.isInternal deg)

noncomputable instance gradingGradedRing : GradedRing grading where

/-- `Ŝ_k = ℚ[[h_α]]`, the completion of `S_k` at `(h_α)`. -/
abbrev SkHat : Type := AdicCompletion.AtFamily Sk hα

/-- The `Y`-grading (`Y = ℤ`) of `Ŝ_k`: everything in `Y`-degree `0`. -/
noncomputable def gradingHat (y : ℤ) : AddSubgroup SkHat := if y = 0 then ⊤ else ⊥

theorem gradingHat_zero : gradingHat 0 = ⊤ := if_pos rfl

theorem gradingHat_ne {y : ℤ} (hy : y ≠ 0) : gradingHat y = ⊥ := if_neg hy

/-- The decomposition map of `gradingHat`: `x ↦ x` in degree `0`. -/
noncomputable def gradingHatDecompose : SkHat →+ ⨁ y, gradingHat y :=
  (DirectSum.of (fun y => gradingHat y) 0).comp
    ((AddMonoidHom.id SkHat).codRestrict (gradingHat 0) fun x => by
      rw [gradingHat_zero]; exact AddSubgroup.mem_top x)

theorem gradingHatDecompose_comp :
    gradingHatDecompose.comp (DirectSum.coeAddMonoidHom gradingHat) = AddMonoidHom.id _ := by
  refine DirectSum.addHom_ext fun i v => ?_
  simp only [AddMonoidHom.comp_apply, DirectSum.coeAddMonoidHom_of, AddMonoidHom.id_apply]
  by_cases hi : i = 0
  · subst hi; rfl
  · have hv : v = 0 := Subtype.ext <| by
      have h : ((v : SkHat) ∈ gradingHat i) = ((v : SkHat) ∈ (⊥ : AddSubgroup SkHat)) :=
        congrArg (fun H => (v : SkHat) ∈ H) (gradingHat_ne hi)
      exact (AddSubgroup.mem_bot).1 (h ▸ v.2)
    subst hv
    rw [map_zero, ZeroMemClass.coe_zero, map_zero]

noncomputable instance gradingHatDecomposition : Decomposition gradingHat where
  decompose' := gradingHatDecompose
  left_inv _ := DirectSum.coeAddMonoidHom_of _ _ _
  right_inv y := DFunLike.congr_fun gradingHatDecompose_comp y

/-- A homogeneous element of `S_k` of nonzero `Y`-degree vanishes. -/
theorem eq_zero_of_mem_grading {y : ℤ} {i : ℤ} (hy : y ≠ 0) {m : Sk} (hm : m ∈ grading (y, i)) :
    m = 0 := by
  rw [← AddMonoidAlgebra.coeff_eq_zero, ← Finsupp.support_eq_empty,
    Finset.eq_empty_iff_forall_notMem]
  intro n hn
  have := (AddMonoidAlgebra.mem_gradeBy_iff ℚ (⇑deg) (y, i) m).1 hm hn
  simp [deg] at this
  exact hy this.1.symm

/-- The regular `(Y × ℤ)`-graded `S_k`-module `S_k` is a graded form of the `Y`-graded
`Ŝ_k`-module `Ŝ_k`, through the completion map `S_k → Ŝ_k`: its `Ŝ_k`-linear extension is the
isomorphism `Ŝ_k ⊗_{S_k} S_k ≅ Ŝ_k`.
Catalogue: rt-def-graded-form-y-graded-module. -/
noncomputable def regular :
    Module.GradedForm hα grading Sk grading SkHat gradingHat where
  toLinearMap := Algebra.linearMap Sk SkHat
  map_grading d m hm := by
    obtain ⟨y, i⟩ := d
    by_cases hy : y = 0
    · subst hy
      show _ ∈ gradingHat 0
      rw [gradingHat_zero]
      exact AddSubgroup.mem_top _
    · rw [eq_zero_of_mem_grading hy hm, map_zero]
      exact zero_mem _
  bijective := by
    convert (TensorProduct.rid Sk SkHat).bijective using 1
    funext t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul a s =>
      rw [LinearMap.liftBaseChange_tmul, TensorProduct.rid_tmul]
      simp [Algebra.smul_def, mul_comm]
    | add t u ht hu => rw [map_add, map_add, ht, hu]

end RT.Witnesses.RepresentationTheory.Modular.GradedForm
