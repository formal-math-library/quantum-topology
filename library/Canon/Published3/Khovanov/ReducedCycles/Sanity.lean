/-
Tests for the cycles of the reduced Khovanov complex.
-/
import Canon.Published3.Khovanov.ReducedCycles
import Canon.Khovanov.Reduced.Sanity
import Canon.Lemmas.Khovanov.Transverse.OrientedCycle

/-!
# Tests for `Published3.Khovanov.reducedCycles`

The reduced Khovanov homology is the quotient of these cycles by the boundaries, and boundaries are
cycles.  For the closures of the braids `σ₁` and `σ₁⁻¹` on two strands, the diagrams of the unknot
with one crossing, the basis chains that are cycles are listed with their bidegrees.
-/

namespace Published3.Khovanov.ReducedCyclesSanity

open Diagram KhovanovB KhovanovB.ReducedSanity

universe u

variable (R : Type u) [CommRing R] (D : PD) (o : D.Orientation) (p : D.Edge) (i j : ℤ)

/-- Value. The cycles of bidegree `(i, j)` are the chains with differential zero on the enhanced
states whose height is `i + n₋` and whose degree, without the marked circle, is
`j - n₊ + 2 n₋`. -/
theorem mem_reducedCycles_iff (z : ReducedState D p → R) :
    z ∈ reducedCycles R D o p i j ↔ reducedDifferential R D p z = 0 ∧
      ∀ x, z x ≠ 0 → x.1.height - nNeg D o = i ∧
        x.1.qDegree - 1 + nPos D o - 2 * nNeg D o = j := by
  unfold reducedCycles
  rw [Submodule.mem_inf, LinearMap.mem_ker]
  refine and_congr_right fun _ => forall_congr' fun x => imp_congr_right fun _ => ?_
  unfold nNeg nPos
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

/-- Property. Every element of the reduced Khovanov homology of bidegree `(i, j)` is the class of
one of these cycles, and a cycle has class zero exactly when it is the boundary of a chain of the
same degree one step lower. -/
theorem exists_class_reducedCycles :
    ∃ cl : reducedCycles R D o p i j →ₗ[R] reducedHomology R D o p i j,
      Function.Surjective cl ∧ ∀ z, cl z = 0 ↔
        ∃ c ∈ reducedPiece R D p (i + nNeg D o - 1) (j - nPos D o + 2 * nNeg D o),
          reducedDifferential R D p c = z :=
  ⟨ReducedSanity.cycleClass R D o p i j, cycleClass_surjective R D o p i j,
    cycleClass_eq_zero_iff R D o p i j⟩

/-- Property. For a planar diagram the boundary of a chain of homological degree `i - 1` and quantum
degree `j` is a cycle of bidegree `(i, j)`. -/
theorem reducedDifferential_mem_reducedCycles (hD : D.IsPlanar) (c : ReducedState D p → R)
    (hc : c ∈ reducedPiece R D p (i + nNeg D o - 1) (j - nPos D o + 2 * nNeg D o)) :
    reducedDifferential R D p c ∈ reducedCycles R D o p i j :=
  (cycleClass_boundary R hD o p i j c hc).1

/-- A basis chain is a cycle of bidegree `(i, j)` when no coefficient of its differential is
non-zero and its state has this bidegree. -/
theorem single_mem_reducedCycles_iff (x : ReducedState D p) :
    (Pi.single x 1 : ReducedState D p → ℤ) ∈ reducedCycles ℤ D o p i j ↔
      (∀ y, reducedIncidence D p x y = 0) ∧ x.1.height - nNeg D o = i ∧
        x.1.qDegree - 1 + nPos D o - 2 * nNeg D o = j := by
  rw [mem_reducedCycles_iff]
  refine and_congr ⟨fun h y => ?_, fun h => funext fun y => ?_⟩
    ⟨fun h => h x (by rw [Pi.single_eq_same]; exact one_ne_zero), fun h y hy => ?_⟩
  · simpa [reducedDifferential_apply, Pi.single_apply] using congrFun h y
  · simp [reducedDifferential_apply, Pi.single_apply, h]
  · obtain rfl : y = x := by
      by_contra hne
      exact hy (Pi.single_eq_of_ne hne _)
    exact h

/-- Value. The closure of `σ₁` on two strands has two circles at the 0-smoothing. The basis chain
with the marked circle labelled `1` and the other one labelled `x` is a cycle of bidegree `(0, 0)`,
and no other basis chain is. -/
theorem single_mem_reducedCycles_sigma :
    ∀ x : ReducedState (Braid.closureDiagram (n := 2) [(0, true)])
      (PD.edgeOf _ ((0 : Fin 1), (0 : ZMod 4))),
      (Pi.single x 1 : _ → ℤ) ∈ reducedCycles ℤ _ (Braid.closureOrientation _) _ 0 0 ↔
        x.1.state (0 : Fin 1) = false ∧ ∃ C, x.1.label C = true := by
  simp only [single_mem_reducedCycles_iff]
  decide +kernel

/-- Non-example. On the closure of `σ₁` the two circles of the 0-smoothing, both labelled `1`, give
a chain of bidegree `(0, 2)` with differential not zero, so that no basis chain is a cycle of this
bidegree. -/
theorem single_not_mem_reducedCycles_sigma :
    ∀ x : ReducedState (Braid.closureDiagram (n := 2) [(0, true)])
      (PD.edgeOf _ ((0 : Fin 1), (0 : ZMod 4))),
      (Pi.single x 1 : _ → ℤ) ∉ reducedCycles ℤ _ (Braid.closureOrientation _) _ 0 2 := by
  simp only [single_mem_reducedCycles_iff]
  decide +kernel

/-- Value. The closure of `σ₁⁻¹` on two strands has two circles at the 1-smoothing. The basis chain
with both of them labelled `1` is a cycle of bidegree `(0, 0)`, and no other basis chain is. -/
theorem single_mem_reducedCycles_sigma_inverse :
    ∀ x : ReducedState (Braid.closureDiagram (n := 2) [(0, false)])
      (PD.edgeOf _ ((0 : Fin 1), (0 : ZMod 4))),
      (Pi.single x 1 : _ → ℤ) ∈ reducedCycles ℤ _ (Braid.closureOrientation _) _ 0 0 ↔
        x.1.state (0 : Fin 1) = true ∧ ∀ C, x.1.label C = false := by
  simp only [single_mem_reducedCycles_iff]
  decide +kernel

end Published3.Khovanov.ReducedCyclesSanity
