/-
The complement of the figure-eight knot as a certified gluing.
-/
import Canon.Bridge.Proofs.Hyperbolic.FigureEightTable
import Canon.Bridge.Proofs.Knot.Sphere
import Canon.Knot.FigureEight
import Canon.Lemmas.Braid.ClosedBraid.FigureEight
import Canon.VolumeConjecture.KashaevExpansion.Proofs.ChernSimons.FigureEightGluing
import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.ComplementCertificate
import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.HolonomyCertificate

/-!
# The complement of the figure-eight knot as a certified gluing

The table of two tetrahedra of the standard figure eight is that of the gluing data of
`VolumeConjecture.Expansion.FourOne`, and the closure diagram of `σ₀⁻¹ σ₁ σ₀⁻¹ σ₁` has a
certified representation onto the group of the pairings.  So the figure-eight knot is treated as
the other small knots are, without the arithmetic description of its group.

## Main definitions

* `VolumeConjecture.Expansion.FourOne.word`: the word.
* `VolumeConjecture.Expansion.FourOne.holonomyData`: the representation.

## Main results

* `VolumeConjecture.Expansion.FourOne.holonomyData_isValid`
* `VolumeConjecture.Expansion.FourOne.isClosure_word`
* `VolumeConjecture.Expansion.FourOne.nonempty_homeomorph_gluing`
-/

noncomputable section

open scoped Manifold Real
open Set Complex

namespace VolumeConjecture.Expansion.FourOne

/-- The word `σ₀⁻¹ σ₁ σ₀⁻¹ σ₁`, of which the figure-eight knot is a closure. -/
def word : List (Fin (3 - 1) × Bool) :=
  [(0, false), (1, true), (0, false), (1, true)]

/-- The figure-eight knot is a closure of the word. -/
theorem isClosure_word :
    Braid.IsClosure (Braid.BraidGroup.mk 3 (FreeGroup.mk word)) Knot.figureEight :=
  Braid.ClosedBraid.isClosure_mk_figureEightWord_inv

/-- The representation of the diagram in the pairings, with its cusp frame. -/
def holonomyData : HolonomyData 2 (Canon.BraidWord.closureDiagram word) where
  arcWord x := ![
    ![[(0, 0), (1, 0)], [(0, 0)], [(0, 1), (1, 0)], [(0, 0)]],
    ![[(0, 0)], [(0, 1)], [(0, 0), (1, 0)], [(0, 1)]],
    ![[(0, 1)], [(0, 1), (1, 0)], [(0, 0)], [(0, 1), (1, 0)]],
    ![[(0, 1), (1, 0)], [(0, 0), (1, 0)], [(0, 1)], [(0, 0), (1, 0)]]] x.1 x.2
  pairWord := (![
    ![[((0, 1), true)], [((1, 1), true)], [], [((0, 1), true), ((0, 2), false)]],
    ![[((0, 1), false), ((0, 0), true)], [((0, 1), false)], [((1, 1), false)], []]] :
    Fin 2 → Fin 4 → List ((Fin 4 × Fin 4) × Bool))
  start := ((1 : Fin 4), true)
  period := 8
  frame := ⟨1, [-1], [], [], [1]⟩
  shiftDen := 1
  shift := [2, -4]

/-- The data pass the tests. -/
theorem holonomyData_isValid : holonomyData.isValid gluingData = true := by
  decide +kernel

/-- The table of the two tetrahedra is that of the data. -/
theorem matchesTable_figureEightTable :
    gluingData.matchesTable Hyperbolic.figureEightTable = true := by
  decide +kernel

/-- The complement of the figure-eight knot is the glued space of the data. -/
theorem nonempty_homeomorph_gluing :
    Nonempty (↥Knot.figureEight.toSphere.complement ≃ₜ Quot gluing.Glue) := by
  have him : Canon.KnotExample.eightKnot.image = Knot.figureEight.toPeriodOne.image := by
    refine iUnion_congr fun i => congrArg range (funext fun t => ?_)
    show Canon.KnotExample.eightCurve t = Knot.figureEightCurve (2 * Real.pi * t)
    simp only [Canon.KnotExample.eightCurve, Canon.KnotExample.eightRadius, Knot.figureEightCurve]
    ring_nf
  have hsph : Knot.figureEight.toSphere.carrier = Canon.KnotExample.eightKnot.sphereImage := by
    rw [← Knot.Link.sphereImage_toPeriodOne, Canon.Link.sphereImage, Canon.Link.sphereImage, him]
  obtain ⟨e⟩ := Hyperbolic.nonempty_eightKnot_compl_homeomorph_space
  obtain ⟨d⟩ := GluingData.nonempty_homeomorph_space matchesTable_figureEightTable
    (exp (π * I / 3))
  exact ⟨(Homeomorph.setCongr (by rw [← hsph]; rfl)).trans (e.trans d)⟩

end VolumeConjecture.Expansion.FourOne

end
