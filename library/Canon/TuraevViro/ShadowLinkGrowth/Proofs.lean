/-
The Turaev–Viro volume conjecture for fundamental shadow link complements: proof.
-/
import Canon.Lemmas.TopManifold.Basic
import Canon.Lemmas.Topology.FundamentalShadowLink.ModelSpace
import Canon.TuraevViro.ShadowLinkGrowth.Proofs.Assembly
import Canon.TuraevViro.ShadowLinkGrowth.Proofs.CellHomeomorph
import Canon.TuraevViro.ShadowLinkGrowth.Proofs.ExteriorComplement
import Canon.TuraevViro.ShadowLinkGrowth.Proofs.ExteriorInterior
import Canon.TuraevViro.ShadowLinkGrowth.Proofs.ExteriorManifold
import Canon.TuraevViro.ShadowLinkGrowth.Proofs.ExteriorOrientation
import Canon.TuraevViro.ShadowLinkGrowth.Proofs.Independence
import Canon.TuraevViro.ShadowLinkGrowth.Proofs.OctahedralStateSum
import Canon.TuraevViro.ShadowLinkGrowth.Proofs.ShadowLinkVolume
import Canon.TuraevViro.ShadowLinkGrowth.Proofs.ShadowSumGrowth
import Canon.TuraevViro.ShadowLinkGrowth.Proofs.TetraSum
import Canon.TuraevViro.ShadowLinkGrowth.Statements

/-!
# The Turaev–Viro volume conjecture for fundamental shadow links: proof

The exterior is modelled by truncated octahedra, homeomorphic to the complement of open tubes
around the link, and carries the octahedral triangulation.  Its
`SO(3)` state sum is a power of the vertex factor times the sum over the colours of the components
of the squares of the tetrahedral coefficients at the vertices, and every triangulation of a
manifold with the same interior has the same state sum.  That sum grows with rate `2 c v₈`, the
volume of the complement.

* `TuraevViro.tendsto_log_invariant_fundamentalShadowLink_proved`
-/

open scoped Manifold Real Topology

open Filter

namespace TuraevViro

/-- **Turaev–Viro volume conjecture for fundamental shadow link complements.**

Route: the hyperbolic structure and the volume, which Belletti, Detcherry, Kalfagianni and Yang take
from Costantino and Thurston, are `FundamentalShadowLink.volume_compl_link`. Their upper bound for
the quantum `6j`-symbols is `TuraevViro.ShadowLink.norm_tetraSquare_le`, their value at the colours
next to `r/2` is `TuraevViro.ShadowLink.le_norm_tetraSquare_middle`, and the growth of the sum over
the colourings of the link is `TuraevViro.ShadowLink.tendsto_log_norm_shadowSum`. Departure: the
complement is not presented by surgery and no Reshetikhin–Turaev invariant is used, so neither their
formula for the invariants of the link nor the one for the state sum by these invariants. Instead
the state sum of the octahedral triangulation of the exterior
(`TuraevViro.ShadowLink.turaevViroSO3_octahedralTriangulation`) is evaluated with the fusion
algebra of loops about the punctures of the three-punctured spheres, whose eigenfunctions are
symmetric by a link of two theta graphs in `PSU(2)_k`
(`TuraevViro.ShadowLink.octahedralSum_eq_pow_mul_shadowSum`); the independence of the triangulation
is by four-move chains with marked vertices
(`TuraevViro.GluedTetrahedra.turaevViroSO3_eq_of_interior_homeomorph`). -/
theorem tendsto_log_invariant_fundamentalShadowLink_proved {c : ℕ} (D : FundamentalShadowLink c) :
    Hyperbolic.volume ↥D.linkᶜ < ⊤ ∧
      (∃ (M : Type) (_ : TopologicalSpace M),
        Manifold3.IsExterior D.link M ∧ CompactSpace M ∧ Nonempty (TopManifold.Orientation 3 M) ∧
          Manifold3.HasToroidalBoundary M ∧ (TopManifold.boundary 3 M).Nonempty ∧
          Nonempty (GluedTetrahedra M)) ∧
      ∀ (M : Type) [TopologicalSpace M],
        Manifold3.IsExterior D.link M → ∀ T : GluedTetrahedra M,
          (∀ᶠ r : ℕ in atTop ⊓ 𝓟 {r : ℕ | Odd r},
              T.invariant r (Units.mk0 (Complex.exp (π * Complex.I / r))
                (Complex.exp_ne_zero _)) ≠ 0) ∧
            Tendsto
              (fun r : ℕ => 2 * π / r * Real.log ‖T.invariant r
                (Units.mk0 (Complex.exp (π * Complex.I / r)) (Complex.exp_ne_zero _))‖)
              (atTop ⊓ 𝓟 {r : ℕ | Odd r}) (𝓝 (Hyperbolic.volume ↥D.linkᶜ).toReal) := by
  classical
  let := D.cellChartedSpace
  have := D.finite_components
  let : Fintype (ConnectedComponents D.link) := Fintype.ofFinite _
  obtain ⟨e₀⟩ : Nonempty (↥(TopManifold.boundary 3 D.CellSpace)ᶜ ≃ₜ ↥D.linkᶜ) :=
    ⟨(Homeomorph.setCongr (congrArg compl D.boundary_cellSpace)).trans
      (FundamentalShadowLink.interiorHomeomorph D)⟩
  have := D.t2Space_cellSpace
  have := D.compactSpace_cellSpace
  refine ⟨D.volume_compl_link ▸ ENNReal.ofReal_lt_top,
    ⟨D.CellSpace, _, D.isExterior_cellSpace, D.compactSpace_cellSpace,
      D.nonempty_orientation_cellSpace,
      D.isExterior_cellSpace.hasToroidalBoundary D.isClosedManifold_space,
      D.nonempty_boundary_cellSpace,
      ⟨ShadowLink.cellTriangulation D⟩⟩, ?_⟩
  intro M _ hM T
  obtain ⟨e⟩ := hM.nonempty_interior_homeomorph D.isClosedManifold_space
  have := D.compactSpace_space
  have := hM.compactSpace
  obtain ⟨-, _, ⟨_⟩⟩ := TopManifold.isTopologicalManifold_iff_nonempty_chartedSpace.1
    (hM.isTopologicalManifold D.isClosedManifold_space)
  have := FundamentalShadowLink.connectedSpace_linkCompl D
  have : ConnectedSpace ↥(TopManifold.boundary 3 D.CellSpace)ᶜ :=
    e₀.symm.surjective.connectedSpace e₀.symm.continuous
  obtain ⟨hne, hlim⟩ := ShadowLink.tendsto_log_norm_shadowSum D
  have hvol : 0 ≤ 2 * (c : ℝ) * UpperHalfSpace.volRegularIdealOctahedron := by
    rw [UpperHalfSpace.volRegularIdealOctahedron_eq]
    have := Hyperbolic.lobachevsky_nonneg (x := π / 4) (by positivity) (by linarith [Real.pi_pos])
    positivity
  rw [D.volume_compl_link, ENNReal.toReal_ofReal hvol]
  refine ShadowLink.tendsto_log_invariant_of_so3 T c _
    (fun r => ShadowLink.shadowSum r (QuantumGroup.turaevViroRoot r) D) (fun r ho h3 => ?_) hne hlim
  have hp := ShadowLink.isPrimitiveRoot_levelRoot h3
  have hq : ShadowLink.levelRoot r ^ 2 = QuantumGroup.turaevViroRoot r := by
    refine Units.ext ?_
    simp only [ShadowLink.levelRoot, QuantumGroup.turaevViroRoot, Units.val_pow_eq_pow_val,
      Units.val_mk0, ← Complex.exp_nat_mul, Complex.expPrimitiveRoot]
    congr 1
    push_cast
    ring
  rw [GluedTetrahedra.turaevViroSO3_eq_of_interior_homeomorph ⟨e.trans e₀.symm⟩ T
      (ShadowLink.cellTriangulation D) ho h3 _ hp,
    show (ShadowLink.cellTriangulation D).turaevViroSO3 r (ShadowLink.levelRoot r) = _ from
      ShadowLink.turaevViroSO3_octahedralTriangulation r D (by omega) _, ← hq]
  have hr2 : IsPrimitiveRoot (((ShadowLink.levelRoot r ^ 2 : ℂˣ) : ℂ) ^ 2) r := by
    rw [← Units.val_pow_eq_pow_val, IsPrimitiveRoot.coe_units_iff]
    exact (hp.pow (by omega) rfl).pow_of_coprime 2 ((Nat.coprime_two_left).2 ho)
  exact ShadowLink.octahedralSum_eq_pow_mul_shadowSum ho h3 hr2 D

end TuraevViro
