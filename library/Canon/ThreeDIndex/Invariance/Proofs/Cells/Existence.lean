/-
Cusp data and equivariant layouts for a manifold with torus boundary.
-/
import Canon.Bridge.Proofs.Hyperbolic.CuspData
import Canon.Lemmas.Brouwer.InvarianceOfDimension
import Canon.Lemmas.SpineCalculus.EpsteinPenner.EqualVolume
import Canon.Hyperbolic.SimplexSign
import Canon.Manifold3.BoundaryTori
import Canon.ThreeDIndex.Invariance.Proofs.Cells.Layouts
import Canon.ThreeDIndex.Invariance.Proofs.Cells.Steps
import Canon.ThreeDIndex.Invariance.Proofs.CompactCore
import Canon.ThreeDIndex.Invariance.Proofs.Filling.Moved

/-!
# The data from which subordinate triangulations are built

The interior of a compact manifold with non-empty boundary is not compact, so an oriented structure
of finite volume on it has cusps and a system of neighbourhoods of equal volume; its cells carry
equivariant layouts.

## Main results

* `SpineCalculus.exists_equalVolume_cusps`: the cusp data.
* `SpineCalculus.exists_equivariant_layout`: the layouts.
-/

noncomputable section

open Set Hyperbolic Hyperbolic.SiteCells Hyperbolic.CompleteStructure
open SpineCalculus.EpsteinPenner
open scoped Manifold MatrixGroups OnePoint Classical

namespace SpineCalculus

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]

/-- The interior of a connected manifold with boundary tori is not compact. -/
theorem not_compactSpace_interior [T2Space M] [ConnectedSpace M] {r : ℕ} (hr : 0 < r)
    (T : Manifold3.BoundaryTori M r) (hne : Nonempty ↥((𝓡∂ 3).interior M)) :
    ¬ CompactSpace ↥((𝓡∂ 3).interior M) := fun hc => by
  have hclosed : IsClosed ((𝓡∂ 3).interior M) := (isCompact_iff_compactSpace.2 hc).isClosed
  have hopen : IsOpen ((𝓡∂ 3).interior M) := Brouwer.isOpen_manifoldInterior _
  rcases isClopen_iff.1 ⟨hclosed, hopen⟩ with he | he
  · obtain ⟨x, hx⟩ := hne
    rw [he] at hx
    exact hx
  · have hb : T.torus ⟨0, hr⟩ (1, 1) ∈ (𝓡∂ 3).boundary M :=
      T.iUnion_range ▸ mem_iUnion.2 ⟨_, mem_range_self _⟩
    rw [← ModelWithCorners.compl_interior, he] at hb
    exact hb (mem_univ _)

/-- **An oriented structure of finite volume has cusps of equal volume.** -/
theorem exists_equalVolume_cusps [T2Space M] [ConnectedSpace M] {r : ℕ} (hr : 0 < r)
    (T : Manifold3.BoundaryTori M r) (S : CompleteStructure ↥((𝓡∂ 3).interior M))
    (hS : S.IsOriented) (hvol : S.volume < ⊤) :
    ∃ (k : ℕ) (g : Fin k → SL(2, ℂ)) (m l : Fin k → S.Γ) (a b : Fin k → ℂ),
      0 < k ∧ S.IsEqualVolumeSystem g ∧ S.IsCuspCoordinates m l g a b := by
  obtain ⟨k, ⟨c⟩⟩ := S.exists_cuspBasis_of_le hS hvol
  have hk : 0 < k := pos_of_cuspBasis c
    (not_compactSpace_interior hr T ⟨S.proj (UpperHalfSpace.mk 0 1 one_pos)⟩)
  obtain ⟨g, hg⟩ := exists_isEqualVolumeSystem c
  obtain ⟨m, l, a, b, h⟩ := exists_isCuspCoordinates hg
  exact ⟨k, g, m, l, a, b, hk, hg, h⟩

variable {X : Type*} [TopologicalSpace X] {S : CompleteStructure X} {k : ℕ}
  {g : Fin k → SL(2, ℂ)} {hΓ : S.Γ ≤ orientationPreserving} {m l : Fin k → S.Γ}
  {a b : Fin k → ℂ} (h : S.IsCuspCoordinates m l g a b) (hk : 0 < k)

/-- **Every equivariant choice of quadruple triangulations is filled by an equivariant layout.** -/
theorem exists_equivariant_layout {R : Space → Finset (Fin 4 → CuspSite hΓ g)}
    (hR : IsQuadrupleChoice h hk R) :
    ∃ L : Filling.Layout (CuspSite hΓ g), Filling.IsLayout (cuspSites (hΓ := hΓ) hk h) L ∧
      L.IsEquivariant (cuspSiteAction (hΓ := hΓ) hk h) ∧
      ∀ A, L.tri A = (R (Filling.centre (cuspSites (hΓ := hΓ) hk h) A)).image
        fun t => Finset.univ.image t := by
  obtain ⟨L, hL, htri, hmove, htwo⟩ := exists_layout h hk R hR.isTriangulation hR.smul
  exact ⟨L, hL, ⟨hmove, htwo, fun γ => det_congruence_pos _⟩, htri⟩

end SpineCalculus
