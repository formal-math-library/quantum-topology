import Canon.RepresentationTheory.Categorification.TwoKacMoody.QuantumGroup
import Mathlib.Algebra.MonoidAlgebra.Grading

universe u

namespace QT.Witnesses.RepresentationTheory.Categorification.TwoKacMoody.QuantumGroup

/-- The degree grading `R_n = ℚ·T^n` of `ℚ[T^{±1}] = AddMonoidAlgebra ℚ ℤ`, as additive
subgroups. -/
noncomputable abbrev laurentGrading (n : ℤ) : AddSubgroup (AddMonoidAlgebra ℚ ℤ) :=
  (AddMonoidAlgebra.grade ℚ n : Submodule ℚ (AddMonoidAlgebra ℚ ℤ)).toAddSubgroup

theorem laurentGrading_isInternal : DirectSum.IsInternal laurentGrading :=
  DirectSum.Decomposition.isInternal (AddMonoidAlgebra.grade ℚ : ℤ → Submodule ℚ _)

instance laurentGradedMonoid : SetLike.GradedMonoid laurentGrading where
  one_mem := SetLike.GradedOne.one_mem (A := (AddMonoidAlgebra.grade ℚ : ℤ → Submodule ℚ _))
  mul_mem := fun _ _ _ _ ha hb =>
    SetLike.GradedMul.mul_mem (A := (AddMonoidAlgebra.grade ℚ : ℤ → Submodule ℚ _)) ha hb

/-- `ℚ[T^{±1}]` as a `ℤ`-graded ring. -/
noncomputable instance laurentGradedRing : GradedRing laurentGrading :=
  { laurentGradedMonoid, laurentGrading_isInternal.chooseDecomposition with }

/-- The regular graded right module `R_R` over a graded ring `R`: `M_n = R_n`, and
`M_j · R_i ⊆ M_{j+i}` is `R_j R_i ⊆ R_{j+i}`. -/
def regularModule {R : Type u} [Ring R] (𝒜 : ℤ → AddSubgroup R) [GradedRing 𝒜] :
    GradedRing.RightModule 𝒜 where
  carrier := R
  grading := 𝒜
  isInternal := DirectSum.Decomposition.isInternal 𝒜
  smul_mem := fun ha hm => by
    rw [op_smul_eq_mul]
    exact SetLike.GradedMul.mul_mem hm ha

/-- The regular graded right module of the Laurent polynomial ring `ℚ[T^{±1}]` graded by
degree; its class is the generator `[R]` of `K₀`, with `[R(i)] = q^i [R]`.
See more: Webster, *Knot invariants and higher representation theory*, p. 6, Notation (prose). -/
noncomputable def laurentRegularModule : GradedRing.RightModule laurentGrading :=
  regularModule laurentGrading

/-- The grading of `laurentRegularModule` is `R_n = ℚ·T^n`. -/
theorem laurentRegularModule_grading : laurentRegularModule.grading = laurentGrading := rfl

/-- The grading is non-trivial: `T ∈ R_1`, `T ≠ 0`. -/
theorem laurentGrading_one_nontrivial :
    ∃ m : AddMonoidAlgebra ℚ ℤ, m ≠ 0 ∧ m ∈ laurentGrading 1 :=
  ⟨AddMonoidAlgebra.single 1 1, AddMonoidAlgebra.single_ne_zero.mpr one_ne_zero,
    AddMonoidAlgebra.single_mem_grade 1 (1 : ℚ)⟩

end QT.Witnesses.RepresentationTheory.Categorification.TwoKacMoody.QuantumGroup
