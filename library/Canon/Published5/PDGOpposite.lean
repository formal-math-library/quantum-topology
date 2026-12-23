/-
Opposite p-DG algebras.
-/
import Canon.Algebra.PDG.Module
import Canon.Lemmas.Soergel.Internal
import Mathlib.Algebra.Algebra.Opposite

/-!
# The opposite of a p-DG algebra

The opposite of a p-DG algebra is a p-DG algebra with the same differential.  Right modules over an
algebra are left modules over its opposite.

## Main definitions

* `Published5.PDG.opposite A`: the opposite of a p-DG algebra.
-/

noncomputable section

open MulOpposite

namespace Published5.PDG

open _root_.PDG

universe u

variable {k : Type u} [CommRing k] {p : ℕ} {δ : ℤ}

/-- The opposite of a p-DG algebra: the same graded module and differential, with the
multiplication in the other order.

See more: khovanov-qi-approach-categorification-some p.20
See more: qi-hopfological-algebra p.37 -/
def opposite (A : Alg k p δ) : Alg k p δ where
  carrier := A.carrierᵐᵒᵖ
  grading i := (A.grading i).map (opLinearEquiv k).toLinearMap
  d := (opLinearEquiv k).conjRingEquiv A.d
  isPDGAlgebra :=
    { graded :=
        { one_mem := ⟨1, A.isPDGAlgebra.graded.one_mem, rfl⟩
          mul_mem := by
            rintro i j _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
            exact ⟨b * a, add_comm i j ▸ A.isPDGAlgebra.graded.mul_mem hb ha, rfl⟩ }
      isInternal := Soergel.Internal.isInternal_map _ A.isPDGAlgebra.isInternal _
        (opLinearEquiv k).surjective fun i a ha => by
          rw [LinearMap.mem_ker, LinearEquiv.coe_coe, LinearEquiv.map_eq_zero_iff] at ha
          rw [ha, map_zero]
          exact zero_mem _
      leibniz := fun a b => congrArg op
        ((A.isPDGAlgebra.leibniz b.unop a.unop).trans (add_comm _ _))
      map_mem := by
        rintro i _ ⟨a, ha, rfl⟩
        exact ⟨A.d a, A.isPDGAlgebra.map_mem i a ha, rfl⟩
      pow_eq_zero := by rw [← map_pow, A.isPDGAlgebra.pow_eq_zero, map_zero] }

end Published5.PDG
