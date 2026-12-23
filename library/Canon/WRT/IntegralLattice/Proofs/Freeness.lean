/-
The integral lattice of a connected surface with banded points is free and full.
-/
import Canon.Bridge.Proofs.GilmerMasbaum.ColourMaps
import Canon.Bridge.Proofs.GilmerMasbaum.CutModel
import Canon.Bridge.Proofs.GilmerMasbaum.PointAssembly
import Canon.Bridge.Proofs.GilmerMasbaum.PointNets.StandardDuals
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.PairUnique
import Canon.Other.Proofs.Lemmas.TQFT.StandardSurface.Classification
import Canon.WRT.IntegralLattice.Statements

/-!
# Freeness of the integral lattices

A connected surface with banded points is a standard surface of some genus `g`.  The fillings of
all colourings of the points with loops map, through lollipops at the points, into the space of the
standard surface of genus `g + n` without points, of at most as many dimensions as there are
coloured paths, and the paths with legs give dual systems of fillings and tests of every
colouring.  So these systems are bases with integral coordinates up to one scalar, and the lattice
is free and full.

## Main results

* `WRT.exists_basis_lattice_proved`
-/

open scoped Manifold ContDiff
open BordismB Set Module

noncomputable section

namespace WRT

open PointStateSpace PointFilling BandedPoints

/-- **The lattice of a connected surface with banded points is free and full.**

Route: Gilmer and Masbaum show that a graph-like family generates the lattice, whose rank is the
dimension of `V_p`.  They cite that coloured graphs are a basis of `V_p`, which is
`WRT.PointStateSpace.exists_dual_standard` (systems of fillings and tests, dual up to units of
`ℤ[ζ, 1/h]`, so bases), and that the values on connected closed manifolds are integral (Murakami,
Masbaum and Roberts), which is `KirbyColour.exists_eq_eta_mul_of_isExtendedValue`.  Departure: no
basis over `O_p` is written down, so their generators of the lattice in one manifold, the lemmas on
the three-ball and on lollipops and the count of the index in the dual lattice are not used.  In
their place the lattice is squeezed between powers of `h` in the coordinates of the dual systems,
hence free (`WRT.exists_basis_lattice_of_colourings`).  The surface is a standard one
(`Canon.StandardSurface.exists_diffeomorph_standardSurface`); the fillings of all colourings of the
points map into the space of BHMV (`Canon.exists_bhmv_tqft_proved`) of genus `g + n` without points
(`WRT.PointFilling.exists_colourMaps`), whose dimension is at most the number of coloured paths
(`GilmerMasbaum.finrank_bhmvSpace_cutSurface_le`). -/
theorem exists_basis_lattice_proved (p : ℕ) (hp : p.Prime) (hp₅ : 5 ≤ p) (A : ℂˣ)
    (hA : IsPrimitiveRoot (A : ℂ) (2 * p)) (S : ExtendedSurface)
    [ConnectedSpace S.surface.carrier] (P : BandedPoints S)
    (hP : ∀ i, Even (P.colour i) ∧ P.colour i + 3 ≤ p) :
    ∃ (n : ℕ) (b : Module.Basis (Fin n) ℂ (PointStateSpace p A P)),
      Submodule.span (integralRing p A) (range b) = connectedLattice p A P ∧
        Submodule.span (coefficientField p A) (range b) = rationalForm p A P := by
  obtain ⟨m, rfl⟩ := hp.odd_of_ne_two (by omega)
  have : Fact (2 * m + 1).Prime := ⟨hp⟩
  have hm : 1 ≤ m := by omega
  choose θ hθ using fun W =>
    ((Canon.exists_bhmv_tqft_proved _ (by omega) A hA).1 W).exists
  have : ConnectedSpace S.surface.toOther.reverse.carrier :=
    inferInstanceAs (ConnectedSpace S.surface.carrier)
  obtain ⟨g, e, he⟩ :=
    Canon.StandardSurface.exists_diffeomorph_standardSurface S.surface.toOther.reverse
  obtain ⟨_, hfr⟩ :=
    GilmerMasbaum.finrank_bhmvSpace_cutSurface_le (m := m) hm hA hθ (g + P.count)
  obtain ⟨Λ, act, hact, hΛ⟩ := exists_colourMaps hm hA hθ P g e he
  rw [show connectedLattice _ A P = _ from (lattice_eq_span_connected (2 * m + 1) A P).symm]
  exact exists_basis_lattice_of_colourings hA hm P hP g hfr Λ act hact hΛ
    fun c hc => exists_dual_standard hA hm e he P c hc

end WRT

end
