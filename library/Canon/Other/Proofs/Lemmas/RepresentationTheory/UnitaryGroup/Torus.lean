import Canon.Other.Proofs.Lemmas.LinearAlgebra.UnitaryDiagonal
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# The diagonal torus of the unitary group

The diagonal unitary matrices, compactness and second countability of the unitary group, and
conjugation of every element into the torus.

## Main definitions

* `Canon.UnitaryGroup.torus`

## Main results

* `Canon.UnitaryGroup.exists_conj_torus`
-/

open Matrix

namespace Canon.UnitaryGroup

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The diagonal unitary matrices. -/
def torus : (ι → Circle) →* unitaryGroup ι ℂ where
  toFun x := ⟨diagonal fun i => (x i : ℂ), mem_unitaryGroup_iff'.2 (by
    rw [star_eq_conjTranspose, diagonal_conjTranspose, diagonal_mul_diagonal, ← diagonal_one]
    congr 1
    funext i
    rw [Pi.star_apply, Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Circle.normSq_coe,
      Complex.ofReal_one])⟩
  map_one' := Subtype.ext (by simp)
  map_mul' x y := Subtype.ext (by simp [diagonal_mul_diagonal])

@[simp]
theorem coe_torus (x : ι → Circle) :
    (torus x : Matrix ι ι ℂ) = diagonal fun i => (x i : ℂ) :=
  rfl

theorem continuous_torus : Continuous (torus : (ι → Circle) → unitaryGroup ι ℂ) :=
  Continuous.subtype_mk (Continuous.matrix_diagonal
    (continuous_pi fun i => continuous_subtype_val.comp (continuous_apply i))) _

instance : CompactSpace (unitaryGroup ι ℂ) := by
  refine isCompact_iff_compactSpace.1 ?_
  refine (isCompact_univ_pi fun _ : ι => isCompact_univ_pi fun _ : ι =>
    isCompact_closedBall (0 : ℂ) 1).of_isClosed_subset ?_ fun g hg i _ j _ => ?_
  · rw [show (unitaryGroup ι ℂ : Set (Matrix ι ι ℂ)) = {g | g * star g = 1} by
      ext g
      exact mem_unitaryGroup_iff]
    exact isClosed_eq (continuous_id.matrix_mul continuous_star) continuous_const
  · exact mem_closedBall_zero_iff.2 (entry_norm_bound_of_unitary hg i j)

instance : SecondCountableTopology (unitaryGroup ι ℂ) :=
  have : SecondCountableTopology (Matrix ι ι ℂ) :=
    inferInstanceAs (SecondCountableTopology (ι → ι → ℂ))
  TopologicalSpace.Subtype.secondCountableTopology _

/-- Every unitary matrix is conjugate into the torus. -/
theorem exists_conj_torus (g : unitaryGroup ι ℂ) : ∃ u x, g = u * torus x * u⁻¹ := by
  obtain ⟨U, d, h⟩ := exists_unitary_diagonal g.2
  exact ⟨U, d, Subtype.ext h⟩

end Canon.UnitaryGroup
