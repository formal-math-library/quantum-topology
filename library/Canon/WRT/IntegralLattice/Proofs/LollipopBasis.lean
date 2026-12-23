/-
The lollipop-tree bases of the integral lattices.
-/
import Canon.Bridge.Proofs.GilmerMasbaum.LollipopStates.Main
import Canon.Lemmas.WRT.PointStateSpace.ConnectedLattice
import Canon.WRT.IntegralLattice.Statements

/-!
# The lollipop-tree bases of the lattices

The coloured graphs of a lollipop tree have exactly one skein each, and the tree has a standard
model in the standard handlebody, where the vectors of the graph-like elements are rescaled
vectors of coloured trees and so a basis of the lattice, which on the connected boundary of a
handlebody is spanned by the connected manifolds.

## Main results

* `WRT.exists_lollipopBasis_proved`.
-/

open scoped Manifold ContDiff
open BordismB Set

noncomputable section

namespace WRT

open PointStateSpace

/-- **The lollipop-tree basis of the lattice.**

Route: freely homotopic curve systems have the same skein class (`WRT.homotopyInvariant`), so an
admissibly coloured banded graph has exactly one skein element
(`Skein.HomotopyInvariant.existsUnique_isColouredSkein`). The tree is moved onto a drawing below a
row of holes (`WRT.hasStandardModel_of_isLollipopTree`), and the interior of the handlebody onto the
standard one, which carries the lattice to the span of the links coloured by powers of `v`
(`WRT.exists_handlebodyTransfer`, the source's proposition on `v`-graphs). There the rescaled
graph-like vectors of trees are a basis (`Canon.BHMVPlanar.exists_treeBasis_vLattice`). Departures:
they lie in the span by a top lemma in the Temperley–Lieb category
(`Canon.BHMVPlanar.exists_mem_vLattice_sub_graphVector`) instead of the source's 3-ball lemma and
its division of eyeglasses and tripods. They span it by an integral pairing with mirrored probes
(`Canon.BHMVPlanar.exists_graphBasis_of_petalVectors`), with juxtaposition for odd levels
(`Canon.BHMVPlanar.exists_juxtapose`), instead of its lollipop lemma, the basis of the dual lattice
and the index count. The pairing is integral as brackets of `v`-coloured links are
(`Canon.Skein.SpaceBracket.threadValue_pow_vColour_mem`), not by the integrality of the invariants
of closed manifolds. Other trees differ from combs by changes invertible over the ring
(`Canon.BHMVPlanar.exists_treeGraphBasis`). The boundary of the handlebody is connected, so the
lattice is the span of the connected manifolds (`WRT.PointStateSpace.lattice_eq_span_connected`). -/
theorem exists_lollipopBasis_proved (p : ℕ) (hp : p.Prime) (hp₅ : 5 ≤ p) (A : ℂˣ)
    (hA : IsPrimitiveRoot (A : ℂ) (2 * p)) (g : ℕ) (hg : 1 ≤ g)
    (F : Type) [TopologicalSpace F] [T2Space F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
    [IsManifold (𝓡 2) ∞ F] (o : Manifold.Orientation (𝓡 2) F)
    {nV nE : ℕ} (G : Skein.StripGraph F nV nE) (loop : Fin g → Fin nE)
    (hG : IsLollipopTree G loop)
    (hc : ∀ v, (Finset.univ.filter fun h : Fin nE × Bool => G.ends h.1 h.2 = v).card ≠ 1)
    (S E : ExtendedSurface) [IsEmpty E.surface.carrier] (H : ExtendedBordismB E S)
    (hH : Nonempty (H.toBordismB.carrier ≃ₜ Manifold3.handlebody g))
    (ι : F × ℝ → H.toBordismB.carrier)
    (hι : IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡∂ (2 + 1)) ∞ ι)
    (hι' : Function.Injective ι)
    (hιo : (Skein.thickenedOrientation o).Preserves H.toBordismB.orientation ι)
    (hιr : range ι = ((𝓡∂ (2 + 1)).boundary H.toBordismB.carrier)ᶜ) :
    (∀ σ ∈ lollipopColourings G loop p, ∃! x, IsGraphLikeElement G loop o A σ x) ∧
      ∃ Φ : Skein.SkeinModule H.toBordismB.orientation ℂ A →ₗ[ℂ]
          PointStateSpace p A (BandedPoints.empty S), IsSkeinVectorMap H Φ ∧
        ∀ x : lollipopColourings G loop p →
            Skein.SkeinModule (Skein.thickenedOrientation o) ℂ A,
          (∀ σ : lollipopColourings G loop p, IsGraphLikeElement G loop o A σ (x σ)) →
          ∃ b : Module.Basis (lollipopColourings G loop p) (integralRing p A)
              (connectedLattice p A (BandedPoints.empty S)),
            ∀ σ : lollipopColourings G loop p,
              (b σ : PointStateSpace p A (BandedPoints.empty S)) =
                Φ (Skein.SkeinModule.map (Skein.thickenedOrientation o)
                  H.toBordismB.orientation ℂ A ι (x σ)) := by
  obtain ⟨m, rfl⟩ : ∃ m, p = 2 * m + 1 := (hp.odd_of_ne_two (by omega))
  have : Fact (2 * m + 1).Prime := ⟨hp⟩
  set δ : ℂ := -((A : ℂ) ^ 2 + (↑A⁻¹ : ℂ) ^ 2) with hδ
  have hδ0 : δ ≠ 0 := by
    obtain ⟨-, -, hu, -⟩ :=
      Canon.BHMVPlanar.qInt_chebyshevS_gramMatrix_ne_zero (m := m) (by omega) hA hδ
    simpa using hu 1 le_rfl (by omega)
  let X : Canon.WeightedBordism Canon.ExtendedSurface.empty S.toOther :=
    ⟨H.toBordismB.toOther.withEmptySource, H.weight⟩
  have hX : Canon.IsHandlebody g X.bordism.carrier := H.toBordismB.isHandlebody_toOther hH
  have : ConnectedSpace S.surface.carrier :=
    (X.bordism.connectedSpace_of_isHandlebody hX : ConnectedSpace S.toOther.surface.carrier)
  have hlat : connectedLattice (2 * m + 1) A (BandedPoints.empty S) =
      lattice (2 * m + 1) A (BandedPoints.empty S) :=
    (lattice_eq_span_connected _ A _).symm
  have hG' : IsClosedLollipopTree G loop := hG.closed hc
  have hmodel : HasStandardModel G loop o A m δ hδ0 :=
    hasStandardModel_of_isLollipopTree hG' (by omega) hA hδ hδ0
  rw [hlat]
  exact exists_lollipopBasis_of_standardModel (by omega) hA hδ hδ0 hG' hmodel S E H hH ι hι hι' hιo
    hιr

end WRT

end
