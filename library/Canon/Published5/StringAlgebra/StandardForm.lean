import Canon.Lemmas.Published5.StringAlgebra

/-!
# The standard form of a string algebra

## Main definitions

* `Published5.PointedGraph.standardForm`: the standard form of a string algebra on its completed
  strings.
-/

open UniformSpace
open scoped ComplexOrder InnerProductSpace

noncomputable section

namespace Published5.PointedGraph

open PathSystem VonNeumannAlgebra

variable (L : PointedGraph)

theorem existsUnique_involution : ∃! J : L.paths.Space ≃ₗᵢ⋆[ℂ] L.paths.Space,
    ∀ a : L.Strings, J (vector a) = vector (dagger a) :=
  ⟨L.isCyclicSeparating.standardForm.J, conjugation_vector, fun J h =>
    LinearIsometryEquiv.ext fun v => Completion.induction_on v
      (isClosed_eq J.continuous L.isCyclicSeparating.standardForm.J.continuous)
      fun a => (h a).trans (conjugation_vector a).symm⟩

/-- The involution of the completed strings: a combination of strings is sent to its adjoint. -/
def involution : L.paths.Space ≃ₗᵢ⋆[ℂ] L.paths.Space :=
  Classical.choose L.existsUnique_involution

theorem involution_eq : L.involution = L.isCyclicSeparating.standardForm.J :=
  L.existsUnique_involution.unique (Classical.choose_spec L.existsUnique_involution).1
    conjugation_vector

theorem existsUnique_right :
    ∃! f : L.stringAlgebra.toStarSubalgebra →⋆ₐ[ℂ] (L.paths.Space →L[ℂ] L.paths.Space)ᵐᵒᵖ,
      ∀ y v, (f y).unop v = L.involution ((star y).1 (L.involution v)) := by
  rw [involution_eq]
  exact ⟨L.isCyclicSeparating.standardForm.right, L.isCyclicSeparating.standardForm.right_apply,
    fun f h => DFunLike.ext _ _ fun y => MulOpposite.unop_injective <|
      ContinuousLinearMap.ext fun v =>
        (h y v).trans (L.isCyclicSeparating.standardForm.right_apply y v).symm⟩

/-- Multiplication of the completed strings from the right: `v` times `y` is `(y* v*)*`. -/
def rightAction :
    L.stringAlgebra.toStarSubalgebra →⋆ₐ[ℂ] (L.paths.Space →L[ℂ] L.paths.Space)ᵐᵒᵖ :=
  Classical.choose L.existsUnique_right

theorem rightAction_eq : L.rightAction = L.isCyclicSeparating.standardForm.right :=
  L.existsUnique_right.unique (Classical.choose_spec L.existsUnique_right).1 <| by
    rw [involution_eq]
    exact L.isCyclicSeparating.standardForm.right_apply

/-- The standard form of the string algebra on the completed strings: the string algebra acts by
multiplication from the left and from the right, the involution sends strings to their adjoints, and
the cone is the closure of the positive elements. -/
def standardForm : StandardForm L.stringAlgebra where
  space := L.paths.Space
  rep := L.stringAlgebra.toStarSubalgebra.subtype
  rep_injective := L.isCyclicSeparating.standardForm.rep_injective
  rep_normal := L.isCyclicSeparating.standardForm.rep_normal
  mem_range_rep := L.isCyclicSeparating.standardForm.mem_range_rep
  J := L.involution
  J_J := by
    rw [involution_eq]
    exact L.isCyclicSeparating.standardForm.J_J
  cone := closure {v | ∃ x ∈ L.stringAlgebra, 0 ≤ x ∧ x L.vacuum = v}
  cone_eq := by
    rw [closure_positive_eq]
    exact L.isCyclicSeparating.standardForm.cone_eq
  right := L.rightAction
  right_apply := (Classical.choose_spec L.existsUnique_right).1
  right_normal := by
    rw [rightAction_eq]
    exact L.isCyclicSeparating.standardForm.right_normal
  mem_commutant := by
    rw [rightAction_eq]
    exact L.isCyclicSeparating.standardForm.mem_commutant
  right_of_mem_center := by
    rw [rightAction_eq]
    exact L.isCyclicSeparating.standardForm.right_of_mem_center
  J_of_mem_cone := by
    rw [closure_positive_eq, involution_eq]
    exact L.isCyclicSeparating.standardForm.J_of_mem_cone
  mul_right_mem_cone := by
    rw [closure_positive_eq, rightAction_eq]
    exact L.isCyclicSeparating.standardForm.mul_right_mem_cone

end Published5.PointedGraph
