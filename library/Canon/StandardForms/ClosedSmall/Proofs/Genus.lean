/-
A component of a closed two-sided surface in a closed orientable 3-manifold has positive genus
unless it is a sphere.
-/
import Canon.Bridge.Proofs.Heegaard.Smoothing
import Canon.Bridge.Proofs.Waldhausen.SurfaceGenus
import Canon.Lemmas.Surface.DiscType
import Canon.Manifold3.Small.Proofs.Surface
import Canon.Surface.Basic

/-!
# The genus of a two-sided surface in a closed orientable 3-manifold

A two-sided surface in an orientable 3-manifold is orientable.  When it is closed and connected it
is smoothable, so it is a standard surface of some genus, and the genus is positive unless the
surface is a sphere.

## Main results

* `StandardForms.ClosedSmall.exists_isOfType`: a closed connected orientable surface has a type.
* `StandardForms.ClosedSmall.exists_one_le_isOfType_component`: the genus of a component that is
  no sphere.
-/

open Set Metric Topology
open scoped Manifold ContDiff

noncomputable section

namespace StandardForms.ClosedSmall

/-- A compact connected orientable topological surface without boundary is a surface of some
genus. -/
theorem exists_isOfType {S : Type} [TopologicalSpace S] [CompactSpace S] [ConnectedSpace S]
    (h : Canon.IsOrientableManifold 2 S) (hb : Canon.manifoldBoundary 2 S = ∅) :
    ∃ g, Surface.IsOfType S g 0 0 := by
  have := h.1.t2Space
  obtain ⟨cs, hcs⟩ := Canon.exists_chartedSpace_isManifold_of_surface
    (Canon.manifoldBoundary_eq_empty_iff.1 hb)
  have : IsManifold (𝓡 2) 1 S := IsManifold.of_le (n := ∞) (by simp)
  obtain ⟨o⟩ := h.isSmoothlyOrientable
  let T : Canon.ClosedOrientedManifold 2 := { carrier := S, orientation := o }
  have : ConnectedSpace T.carrier := inferInstanceAs (ConnectedSpace S)
  obtain ⟨g, e, -⟩ := Canon.StandardSurface.exists_diffeomorph_standardSurface T
  obtain ⟨j⟩ := Surface.nonempty_homeomorph_closedModel_standard g
  exact ⟨g, Surface.isOfType_of_homeomorph_standard (e.toHomeomorph.trans j)⟩

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [T2Space M] [CompactSpace M] {S : Set M}

/-- In a closed orientable 3-manifold a component of a smooth two-sided surface is orientable and
has no boundary, so it has a genus, which is positive unless the component is a sphere. -/
theorem exists_one_le_isOfType_component (hS : Canon.IsSmoothTwoSidedSurface S)
    (hor : Canon.IsOrientableManifold 3 M) (hbd : (𝓡∂ 3).boundary M = ∅) {x : M} (hx : x ∈ S)
    (hsph : ¬ Nonempty (connectedComponentIn S x ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) :
    ∃ g, 1 ≤ g ∧ Surface.IsOfType (connectedComponentIn S x) g 0 0 := by
  set C := connectedComponentIn S x
  have hC := hS.component x
  have : CompactSpace C := isCompact_iff_compactSpace.1 hC.1.isCompact
  have : ConnectedSpace C := isConnected_iff_connectedSpace.1
    ⟨⟨x, mem_connectedComponentIn hx⟩, isPreconnected_connectedComponentIn⟩
  have hCor : Canon.IsOrientableManifold 2 C := by
    obtain ⟨c, hc, -⟩ := hC.isTwoSided
    have : Nonempty (C × ℝ) := inferInstance
    exact Canon.isOrientableManifold_two_of_prod_real hC.isProperlyEmbeddedSurface.isSurface
      (hor.of_isOpenEmbedding (hc.comp ((Homeomorph.refl C).prodCongr
        (orderIsoIooNegOneOne ℝ).toHomeomorph).isOpenEmbedding))
  have hCbd : Canon.manifoldBoundary 2 C = ∅ := image_eq_empty.1
    (hC.isProperlyEmbeddedSurface.boundary_eq.trans
      (by rw [Canon.manifoldBoundary_eq_boundary, hbd, inter_empty]))
  obtain ⟨g, hg⟩ := exists_isOfType hCor hCbd
  refine ⟨g, Nat.one_le_iff_ne_zero.2 ?_, hg⟩
  rintro rfl
  obtain ⟨D, P, -, -, -, hP, ⟨e⟩⟩ := id hg
  obtain rfl := Finset.card_eq_zero.1 hP
  exact hsph ⟨(e.trans ((Homeomorph.setCongr (by simp)).trans (Homeomorph.Set.univ _))).trans
    (Homeomorph.setCongr Surface.standard_zero_eq_sphere)⟩

end StandardForms.ClosedSmall
