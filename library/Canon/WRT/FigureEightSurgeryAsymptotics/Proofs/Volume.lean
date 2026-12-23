import Canon.Bridge.Proofs.Hyperbolic.Knot
import Canon.Bridge.Proofs.Manifold.Orientable
import Canon.WRT.FigureEightSurgeryAsymptotics.Proofs.FilledHolonomy
import Canon.WRT.FigureEightSurgeryAsymptotics.Proofs.Volume.CellVolume
import Canon.WRT.FigureEightSurgeryAsymptotics.Proofs.Volume.Covolume

/-!
# The volume of the hyperbolic surgeries on the figure-eight knot

The covolume of the holonomy of the completed structure is the sum of the measures of the two
deformed tetrahedra, hence the sum of the Bloch–Wigner values of their shapes, and this sum is the
real part of the critical value of the potential.

## Main results

* `WRT.FigureEightAsymptotics.toReal_volume_eq_re_potential`
-/

noncomputable section

open scoped Manifold ContDiff

namespace WRT.FigureEightAsymptotics

open Canon Canon.UpperHalfSpace3 Canon.UpperHalfSpace3.FigureEight

universe u

variable {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {p : ℤ}
  {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {oM : Manifold.Orientation (𝓡 3) M} {α β : ℂ}

/-- The volume of the surgery with slope `p` is the real part of the critical value of the
potential. -/
theorem toReal_volume_eq_re_potential (hK : K.IsotopicB Knot.figureEight.toSphere)
    (hM : Kirby.IsSurgery ⟨K, fun _ => p⟩ M oM) (hp : 5 ≤ |p|) (h : IsSaddle p α β) :
    (Hyperbolic.volume M).toReal = (potential p α β).re := by
  obtain ⟨v, hv, he, hpot⟩ := h.exists_re_potential_eq_shapes hp
  obtain ⟨D, H₀, k, T, u, hE, hkey, hhol, hcov⟩ :=
    exists_isDevelopedEnds_covolume (p := -p) hv (by simpa using he)
  obtain ⟨N, _, hcpt, ⟨e⟩, hN⟩ := exists_isDehnFilling_cuspTorus hK hM
  have hU : IsUniformizingGroup D.holonomy.range M :=
    (isUniformizingGroup_range_of_isDehnFilling _ hN hE hkey).congr e
  obtain ⟨s, -, hs⟩ := hU.exists_isFundamentalDomain
  obtain ⟨hnn, hcells⟩ := hyperbolicMeasure_cells_ofStrip hv
  obtain ⟨φ⟩ := hU.nonempty_homeomorph
  have := hU.properlyDiscontinuous
  have : T2Space (MulAction.orbitRel.Quotient D.holonomy.range UpperHalfSpace3) :=
    t2Space_of_properlyDiscontinuousSMul_of_t2Space
  have : T2Space M := φ.symm.t2Space
  have := e.compactSpace
  have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) M
  rw [Hyperbolic.toReal_volume_of_hasHyperbolicVolume
    (Bridge.isOrientableManifold_of_isOrientableB ⟨oM⟩)
    ⟨hnn, _, hU, s, hs, (hcov s hs).trans hcells⟩, hpot]

end WRT.FigureEightAsymptotics

end
