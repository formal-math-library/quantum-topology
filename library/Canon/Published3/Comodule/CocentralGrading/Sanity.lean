import Canon.Published3.Comodule.CocentralGrading
import Canon.QuantumGroup.OqSL.CenterGrading

/-!
# Tests for the gradings by cocentral maps

Comodules over a group algebra are graded vector spaces: the identity of the group algebra is
cocentral, the line with the coaction `c ↦ c ⊗ a` has degree `a`, and every degree occurs. The
restriction of functions from the quantum group `SL_n` to the centre gives the grading of its
comodules by `ℤ/n`.
-/

namespace Published3

open TensorProduct Coalgebra CategoryTheory

universe u w

namespace CocentralGradingTest

variable {k : Type u} [Field k] {Γ : Type w} [Group Γ]

/-- The identity of a group algebra is cocentral. -/
theorem isCocentral_id :
    IsCocentral (BialgHom.id k (MonoidAlgebra k Γ)).toCoalgHom := by
  refine congrArg (_ ∘ₗ ·) (MonoidAlgebra.lhom_ext' fun a => ?_)
  ext
  simp

/-- The line with the coaction `c ↦ c ⊗ a` has degree `a`. -/
theorem component_degreeLine (a : Γ)
    (h : IsCocentral (BialgHom.id k (MonoidAlgebra k Γ)).toCoalgHom) :
    (cocentralGrading (BialgHom.id k (MonoidAlgebra k Γ)) h).component a
      (FDComod.degreeLine k a) :=
  fun _ => rfl

/-- All degrees occur. -/
theorem isFaithful_id :
    (cocentralGrading (BialgHom.id k (MonoidAlgebra k Γ)) isCocentral_id).IsFaithful := fun a =>
  ⟨FDComod.degreeLine k a, component_degreeLine a _, fun h => one_ne_zero (α := k)
    (LinearMap.congr_fun (congrArg FDComod.Hom.toLinearMap (h.eq_of_src (𝟙 _) 0)) (1 : k))⟩

/-- The restriction of functions from the quantum group `SL_n` to the centre gives the grading by
`ℤ/n`. -/
theorem cocentralGrading_centerMap (q : kˣ) (n : ℕ) [NeZero n] :
    cocentralGrading (QuantumGroup.OqSL.centerMap q n) (QuantumGroup.OqSL.centerMap_cocentral q n) =
      QuantumGroup.OqSL.centerGrading q n :=
  rfl

end CocentralGradingTest

end Published3
