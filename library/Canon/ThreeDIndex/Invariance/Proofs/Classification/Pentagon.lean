/-
The pentagon step links the triangulations laid out on its two sides.
-/
import Canon.ThreeDIndex.Invariance.Proofs.Classification.PentagonFilling
import Canon.ThreeDIndex.Invariance.Proofs.Classification.SameChoice

/-!
# The pentagon step

Triangulations laid out by two layouts that differ on one orbit of 2-cells by the two ways around
a pentagon fill the cells at infinity with lists that differ there by two flat tetrahedra against
three.  So they are connected by a 2–3 move and are linked.

## Main results

* `SpineCalculus.linksPentagon`: the pentagon step links.
-/

noncomputable section

open Hyperbolic Hyperbolic.CompleteStructure Hyperbolic.SiteCells TuraevViro
  TuraevViro.GluedTetrahedra
open SpineCalculus.EpsteinPenner SpineCalculus.PolygonFlips
open scoped Manifold MatrixGroups OnePoint Classical

namespace SpineCalculus

variable {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanHalfSpace 3) M] {r : ℕ} {S : CompleteStructure ↥((𝓡∂ 3).interior M)}
  {k : ℕ} {g : Fin k → SL(2, ℂ)} {m l : Fin k → S.Γ} {a b : Fin k → ℂ}

/-- **The pentagon step links.** -/
theorem linksPentagon (hS : S.IsOriented) (hM : Nonempty (Manifold3.BoundaryTori M r))
    (hg : S.IsEqualVolumeSystem g) (h : S.IsCuspCoordinates m l g a b) (hk : 0 < k)
    {R : Space → Finset (Fin 4 → CuspSite hS g)} :
    LinksPentagon M hS h hk R := by
  intro L L' hL hL' F₀ hF₀ hoff A B C D E p q hp e e' T v T₁ v₁ hT hT₁
  let _ := cuspAction hS
  obtain ⟨list, list', tr, pre, post, L₁, L₂, pre', post', M₁, M₂, M₃, x₁, x₂, x₃, x₄, x₅, hfill⟩ :=
    hT.exists_isPentagonFilling hT₁ hg hL hL' hF₀ hoff hp e e'
  obtain ⟨hcusp, heff, -⟩ := properties_of_isSubordinate hS hM (hT.isRealised.isSubordinate hg)
  obtain ⟨hcusp₁, heff₁, -⟩ :=
    properties_of_isSubordinate hS hM (hT₁.isRealised.isSubordinate hg)
  exact hfill.isIndexLinked hM (fun γ p q hne hp hq => eq_one_of_smul_cusp_eq hS h hk hne hp hq)
    hcusp hcusp₁ hT.isRealised.isOrientedIdeal hT₁.isRealised.isOrientedIdeal heff heff₁
    ((isLiftDevelopment_cuspDevelopment hS v hT.isRealised.hasIdealVertices
      hT.isRealised.isParabolicFixedPoint).isFaithful hS h hM hT.isRealised.isOrientedIdeal)
    ((isLiftDevelopment_cuspDevelopment hS v₁ hT₁.isRealised.hasIdealVertices
      hT₁.isRealised.isParabolicFixedPoint).isFaithful hS h hM hT₁.isRealised.isOrientedIdeal)
    Subtype.val (fun Q _ hQ => isPositiveTetrahedron_of_mem_cuspSolid _ _ hQ)
    fun Q _ hQ => isPositiveTetrahedron_of_mem_cuspSolid _ _ hQ

end SpineCalculus

end
