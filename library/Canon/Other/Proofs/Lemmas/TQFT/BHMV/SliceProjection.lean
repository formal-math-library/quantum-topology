import Canon.Other.Proofs.Lemmas.LinearAlgebra.EigenTrace
import Canon.Other.Proofs.Lemmas.Skein.ThreadedSkein
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.CurveAnnihilation
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.PetalSliceSide

/-!
# The projection onto the slice of a coloured point

Lagrange's polynomial of a colour at the values of the loops is killed by the difference to that
value on what the colour one below the order kills. So the product of these polynomials in the two
curves that define a slice takes traces to traces on the slice.

## Main results

* `Canon.BHMVPlanar.aeval_sub_mul_basis_eq_zero`, `Canon.BHMVPlanar.eval_basis_loopEigen`: the
  polynomial of a colour;
* `Canon.BHMVPlanar.trace_mul_aeval_basis_petalSlice`: the trace on the slice.
-/

noncomputable section

open Polynomial Finset
open scoped Manifold ContDiff

namespace Canon.BHMVPlanar

open StandardSurface HandlebodyProfile RegularFunction
open Skein.Encircling (loopEigen)

variable {K : Type*} [Field K] {A : Kˣ} {g r j : ℕ}

/-- Lagrange's polynomial of a colour is one at the value of that colour. -/
theorem eval_basis_loopEigen (hA : IsPrimitiveRoot A (4 * r)) (hj : j < r - 1) :
    (Lagrange.basis (range (r - 1)) (loopEigen A) j).eval (loopEigen A j) = 1 :=
  Lagrange.eval_basis_self (Skein.injOn_loopEigen hA) (mem_range.2 hj)

/-- In the operator of a curve Lagrange's polynomial of a colour has values in the eigenspace of
the value of that colour. -/
theorem aeval_sub_mul_basis_eq_zero (hA : IsPrimitiveRoot A (4 * r)) (hr : 2 ≤ r)
    (hrr : (r : K) ≠ 0) (hj : j < r - 1) (γ : SimpleClosedCurve (𝓡 2) (Surface g)) :
    aeval (bhmvRepresentation K A (StandardCollar.isBoundaryCollar g)
      (SkeinAlgebra.mk (StandardCollar.orientation g) K A γ.flatLift))
      ((X - C (loopEigen A j)) * Lagrange.basis (range (r - 1)) (loopEigen A) j) = 0 := by
  refine Skein.aeval_eq_zero_of_eval_loopEigen hA (by omega) (fun i hi => ?_)
    (aeval_flatLift_colour_eq_zero hA hr hrr γ)
  rcases eq_or_ne i j with rfl | h
  · simp
  · rw [eval_mul, Lagrange.eval_basis_of_ne h.symm (mem_range.2 hi), mul_zero]

/-- The two curves of a slice commute. -/
theorem commute_petalSlice_curves :
    Commute (bhmvRepresentation K A (StandardCollar.isBoundaryCollar (g + 1))
        (SkeinAlgebra.mk _ K A (chordCurve (g + 1) g.succ_pos).flatLift))
      (bhmvRepresentation K A (StandardCollar.isBoundaryCollar (g + 1))
        (SkeinAlgebra.mk _ K A (arcCurve (g + 1) true g.succ_pos).flatLift)) :=
  (commute_mk_flatLift _ K A (Set.disjoint_left.2 fun p hp hp' => by
    rw [range_chordCurve, chordAbscissa_zero] at hp
    have hp : incl p 0 = 9 / 2 := hp
    have h : incl p 0 = holeAbscissa 0 := ((range_arcBand_zero g.succ_pos true).subset hp').1
    norm_num [holeAbscissa] at h
    linarith)).map _

/-- An endomorphism that keeps the slice has on it the trace of its product with the two
polynomials of the colours in the curves of the slice. -/
theorem trace_mul_aeval_basis_petalSlice [FiniteDimensional K (bhmvStateSpace K A [g + 1])]
    (hA : IsPrimitiveRoot A (4 * r)) (hr : 2 ≤ r) (hrr : (r : K) ≠ 0) (hj : j + 1 < r)
    (U : Module.End K (bhmvStateSpace K A [g + 1]))
    (hU : ∀ v ∈ petalSlice A g j, U v ∈ petalSlice A g j) :
    LinearMap.trace K (bhmvStateSpace K A [g + 1]) (U *
        (aeval (bhmvRepresentation K A (StandardCollar.isBoundaryCollar (g + 1))
            (SkeinAlgebra.mk _ K A (chordCurve (g + 1) g.succ_pos).flatLift))
            (Lagrange.basis (range (r - 1)) (loopEigen A) j) *
          aeval (bhmvRepresentation K A (StandardCollar.isBoundaryCollar (g + 1))
            (SkeinAlgebra.mk _ K A (arcCurve (g + 1) true g.succ_pos).flatLift))
            (Lagrange.basis (range (r - 1)) (loopEigen A) (j / 2)))) =
      LinearMap.trace K (petalSlice A g j) (U.restrict hU) :=
  LinearMap.trace_mul_aeval_mul_aeval _ _ commute_petalSlice_curves
    (aeval_sub_mul_basis_eq_zero hA hr hrr (by omega) _) (eval_basis_loopEigen hA (by omega))
    (aeval_sub_mul_basis_eq_zero hA hr hrr (by omega) _) (eval_basis_loopEigen hA (by omega)) U hU

end Canon.BHMVPlanar

end
