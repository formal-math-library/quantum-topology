/-
Tests for coordinate super vector spaces.
-/
import Canon.Published2.SuperLinear.Coordinates
import Canon.LinearAlgebra.SuperVectorSpace.Homogeneous
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition

/-!
# Tests for coordinate super vector spaces

The degree of a basis vector, the span and the dimension of a homogeneous part, the line with one
even and one odd coordinate, a vector that is not homogeneous, and the purely even case.
-/

namespace Published2.SuperLinear.CoordinatesSanity

variable {ι : Type*}

/-- Value. Over a non-trivial ring the basis vector at `a` lies in the part of degree `i` exactly
when `a` has degree `i`. -/
theorem single_mem_iff [DecidableEq ι] {R : Type*} [CommRing R] [Nontrivial R] (ε : ι → ZMod 2)
    (a : ι) (i : ZMod 2) : Pi.single a (1 : R) ∈ coordinatePart R ε i ↔ ε a = i := by
  refine ⟨fun h => by_contra fun ha => ?_, fun h b hb => ?_⟩
  · have h1 : (Pi.single a (1 : R) : ι → R) a = 0 := h a ha
    rw [Pi.single_eq_same] at h1
    exact one_ne_zero h1
  · have hba : b ≠ a := fun hba => hb (by rw [hba, h])
    exact Pi.single_eq_of_ne hba _

/-- Property. For a finite index set the part of degree `i` is the span of the basis vectors of
degree `i`. -/
theorem coordinatePart_eq_span [DecidableEq ι] [Fintype ι] {R : Type*} [CommRing R]
    (ε : ι → ZMod 2) (i : ZMod 2) :
    coordinatePart R ε i =
      Submodule.span R ((fun a => Pi.single a (1 : R)) '' {a | ε a = i}) := by
  refine le_antisymm (fun v hv => ?_) (Submodule.span_le.2 ?_)
  · have h : v = ∑ a, v a • Pi.single a (1 : R) := by
      funext b
      simp [Finset.sum_apply, Pi.single_apply]
    rw [h]
    refine Submodule.sum_mem _ fun a _ => ?_
    by_cases ha : ε a = i
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, ha, rfl⟩)
    · rw [hv a ha, zero_smul]
      exact Submodule.zero_mem _
  · rintro _ ⟨a, ha, rfl⟩ b hb
    have hba : b ≠ a := fun hba => hb (by rw [hba, ha])
    exact Pi.single_eq_of_ne hba _

/-- Property. When all degrees are zero every vector is even. -/
theorem coordinatePart_zero {R : Type*} [CommRing R] :
    coordinatePart R (fun _ : ι => 0) 0 = ⊤ :=
  Submodule.eq_top_iff'.2 fun _ _ h => absurd rfl h

/-- Example. In `ℚ^(1|1)` the first basis vector is even and the second is odd. -/
theorem mem_part_plane :
    ![1, 0] ∈ (coordinateSpace ℚ ![0, 1]).part 0 ∧
      ![0, 1] ∈ (coordinateSpace ℚ ![0, 1]).part 1 := by
  constructor <;> intro a ha <;> fin_cases a <;> simp_all

/-- Non-example. In `ℚ^(1|1)` the sum of the two basis vectors is not homogeneous. -/
theorem not_isHomogeneous_plane : ¬ (coordinateSpace ℚ ![0, 1]).IsHomogeneous ![1, 1] := by
  rintro (h | h)
  · exact one_ne_zero (h 1 (by decide))
  · exact one_ne_zero (h 0 (by decide))

/-- Value. The part of degree `i` of a coordinate super vector space has as its dimension the
number of indices of degree `i`. -/
theorem finrank_part [Fintype ι] (K : Type*) [Field K] (ε : ι → ZMod 2) (i : ZMod 2) :
    Module.finrank K ((coordinateSpace K ε).part i) = Fintype.card {a // ε a = i} := by
  let e : (coordinateSpace K ε).part i ≃ₗ[K] ({a // ε a = i} → K) :=
    { toFun := fun v a => v.1 a
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun w => ⟨fun a => if h : ε a = i then w ⟨a, h⟩ else 0, fun a ha => dif_neg ha⟩
      left_inv := fun v => Subtype.ext (funext fun a => by
        by_cases h : ε a = i
        · exact dif_pos h
        · exact (dif_neg h).trans (v.2 a h).symm)
      right_inv := fun w => funext fun a => dif_pos a.2 }
  rw [e.finrank_eq, Module.finrank_fintype_fun_eq_card]

end Published2.SuperLinear.CoordinatesSanity
