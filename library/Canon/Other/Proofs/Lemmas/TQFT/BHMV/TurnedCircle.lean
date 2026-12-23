import Canon.Other.Proofs.Lemmas.Skein.Torus.PuncturedSymmetry
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.LongitudeTwist.Circle
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.SymmetryOperator
import Canon.Other.Proofs.Lemmas.TQFT.StandardSurface.HoleCircle

/-!
# The circle round the second hole carried by a half turn

The half turn of the holes after the first carries the operator of the inner circle round the
second hole to that of the circle round the last of them, which adds the longitudes of that hole.

## Main results

* `Canon.BHMVPlanar.adds_turnedCircle`
-/

noncomputable section

open Set
open scoped Manifold ContDiff

namespace Canon.BHMVPlanar

open StandardSurface HandlebodyProfile RegularFunction

variable {R : Type*} [CommRing R] {A : Rˣ} {g i : ℕ}

/-- The circle round the second hole, carried by the half turn of the holes after the first, adds
the longitudes of the last of these holes. -/
theorem adds_turnedCircle (hi : i + 2 ≤ g) :
    (longitudeKind (genera := [g]) 0
        (⟨i + 1, show i + 1 < g by omega⟩ : Fin [g][((0 : Fin [g].length) : ℕ)])).Adds
      (((holesTurnSymmetry g (show 1 < i + 2 by omega) hi 1).stateEquiv R A).toLinearMap *
        bhmvRepresentation R A (StandardCollar.isBoundaryCollar g) (SkeinAlgebra.mk _ R A
          ((isAnnularBand_holeRing (show 1 < g by omega)).parallel (-(1 / 2))).flatLift) *
        ((holesTurnSymmetry g (show 1 < i + 2 by
            omega) hi 1).stateEquiv R A).symm.toLinearMap) := by
  set S := holesTurnSymmetry g (show 1 < i + 2 by omega) hi 1
  have hS : IsOrientationPreserving (StandardCollar.orientation g) (StandardCollar.orientation g)
      S.surfaceDiffeo := isOrientationPreserving_holesTurnDiffeo _ _ hi 1
  set γ := (isAnnularBand_holeRing (show 1 < g by omega)).parallel (-(1 / 2))
  set δ := (isAnnularBand_holeRing (show i + 1 < g by omega)).parallel (-(1 / 2))
  have himg : S.surfaceDiffeo '' γ.range = δ.range := by
    rw [SimpleClosedCurve.range, ← range_comp]
    refine (congrArg range (funext fun t => holesTurnDiffeo_holeRing hi t)).trans ?_
    exact (Equiv.addRight (1 / 2 : ℝ)).surjective.range_comp fun t =>
      holeRing g (i + 1) (t, -(1 / 2))
  have h := S.stateEquiv_mul_bhmvRepresentation (R := R) (A := A) hS
    (SkeinAlgebra.mk _ R A γ.flatLift)
  rw [SkeinAlgebra.map_mk_flatLift_of_range_eq A S.surfaceDiffeo.contMDiff
    S.surfaceDiffeo.injective hS γ δ himg] at h
  rw [h, mul_assoc, show (S.stateEquiv R A).toLinearMap * (S.stateEquiv R A).symm.toLinearMap = 1
    from LinearMap.ext fun v => (S.stateEquiv R A).apply_symm_apply v, mul_one]
  exact adds_flatLift_circle (show i + 1 < g by omega)
    (fun L => isTQFTOperator_bhmvRepresentation R A _ L) (range_parallel_holeRing (show i + 1 < g by
        omega))

end Canon.BHMVPlanar

end
