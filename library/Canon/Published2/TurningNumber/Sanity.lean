import Canon.Lemmas.KnotResurgence.FigureEightCusp
import Canon.Published2.CuspWeights
import Canon.Published2.TurningNumber
import Canon.SpineCalculus.NeumannZagier

/-!
# Tests for the turning numbers of a loop on the cusps
-/

namespace Published2.TurningNumber.Sanity

open TuraevViro GluedTetrahedra Equiv

variable {M : Type*} [TopologicalSpace M] {T : GluedTetrahedra M} (L : T.CuspLoop)

/-- The coefficient of a parameter in the completeness equation of the loop is the sum of the
turning numbers around the four corners on the edges with this parameter. -/
theorem sum_turningNumber (t : T.Tet) (j : Fin 3) :
    ∑ π : Perm (Fin 4) with Perm.sign π = 1 ∧ (leadingEdge π).parameterIndex = j,
      turningNumber L t (π 0) (π 1) = L.cornerCount t j := by
  classical
  simp only [turningNumber, CuspLoop.cornerCount]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases ht : (L.step i).1 = t
  · simp only [ht, true_and]
    generalize (L.step i).2 = π
    revert π j
    decide +kernel
  · simp [ht]

/-- The flux of the loop through the sides of the triangles. -/
theorem sideFlux_turningNumber (t : T.Tet) (a b : Fin 4) :
    T.sideFlux (turningNumber L) t a b = -SpineCalculus.loopFlux L t a b := by
  classical
  simp only [sideFlux, turningNumber, SpineCalculus.loopFlux, SpineCalculus.exitSide,
    SpineCalculus.entrySide, ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib, Prod.mk.injEq]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases ht : (L.step i).1 = t
  · simp only [ht, true_and]
    generalize (L.step i).2 = π
    revert π a b
    decide +kernel
  · simp [ht]

/-- The turning numbers of a loop are the weights of a cycle on the cusps. -/
theorem turningNumber_mem_closedWeights : turningNumber L ∈ CuspWeights.closedWeights T := by
  refine ⟨fun t a ↦ Finset.sum_eq_zero fun i _ ↦ if_neg ?_,
    fun t a c h ↦ Finset.sum_eq_zero fun i _ ↦ if_neg ?_, ?_⟩
  · rintro ⟨-, h₀, h₁⟩
    exact absurd ((L.step i).2.injective (h₀.trans h₁.symm)) (by decide)
  · rintro ⟨rfl, rfl, -⟩
    exact h (L.ideal_step i)
  · have h : T.sideFlux (turningNumber L) = -SpineCalculus.loopFlux L := by
      ext t a b
      exact sideFlux_turningNumber L t a b
    rw [h]
    exact neg_mem (SpineCalculus.loopFlux_mem_peripheralCycles L)

/-- A loop on the cusp of the figure-eight knot complement that crosses two triangles. It turns
clockwise around a corner of the one and anticlockwise around a corner of the other. -/
theorem turningNumber_shortLoop (t : Bool) (a c : Fin 4) :
    turningNumber FigureEightCusp.shortLoop t a c =
      if (t, a, c) = (false, 0, 1) then -1 else if (t, a, c) = (true, 2, 0) then 1 else 0 := by
  simp only [turningNumber]
  rw [Fin.sum_univ_two]
  revert t a c
  simp +decide

/-- The anticlockwise circle around the end of an edge turns once around each corner there. -/
theorem turningNumber_linkingLoop :
    turningNumber (FigureEightCusp.linkingLoop true) false 0 1 = 1 := by
  simp only [turningNumber]
  rw [Fin.sum_univ_six]
  simp +decide

end Published2.TurningNumber.Sanity
