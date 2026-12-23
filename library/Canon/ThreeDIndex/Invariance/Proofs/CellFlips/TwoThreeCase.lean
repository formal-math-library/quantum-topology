/-
A flip between two and three simplices is realised by linked triangulations.
-/
import Canon.ThreeDIndex.Invariance.Proofs.CellFlips.Cases
import Canon.ThreeDIndex.Invariance.Proofs.CellFlips.Linked
import Canon.ThreeDIndex.Invariance.Proofs.CellFlips.TwoThreeStep
import Canon.ThreeDIndex.Invariance.Proofs.Classification.NodeModel

/-!
# A flip between two and three simplices

The layout of a choice and the layout with the same flips of the choice after the flip are
unfolded by two triangulations, whose models differ by the substitution of the flip, so the
realisations are linked.

## Main results

* `SpineCalculus.exists_isIndexLinked_twoThree`
-/

noncomputable section

open Hyperbolic Hyperbolic.CompleteStructure Hyperbolic.SiteCells TuraevViro
  TuraevViro.GluedTetrahedra
open SpineCalculus.EpsteinPenner
open scoped Manifold MatrixGroups OnePoint Classical

namespace SpineCalculus

attribute [local instance 2000] decEqPoint

variable {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanHalfSpace 3) M] {S : CompleteStructure ↥((𝓡∂ 3).interior M)}
  {k : ℕ} {g : Fin k → SL(2, ℂ)} (hS : S.IsOriented) {m l : Fin k → S.Γ} {a b : Fin k → ℂ}
  {r : ℕ} (hM : Nonempty (Manifold3.BoundaryTori M r)) (hg : S.IsEqualVolumeSystem g)
  (h : S.IsCuspCoordinates m l g a b) (hk : 0 < k)

include hM hg

/-- **A flip between two and three simplices in one orbit of cells is realised by linked
triangulations.** -/
theorem exists_isIndexLinked_twoThree
    (R R' : Space → Finset (Fin 4 → CuspSite hS g)) (hR : IsQuadrupleChoice h hk R)
    (hR' : IsQuadrupleChoice h hk R') (A : Finset (CuspSite hS g))
    (hA : Filling.IsCellSet (cuspSites (hΓ := hS) hk h) A)
    (hf : CellFlips.IsTwoThree (cuspSites (hΓ := hS) hk h).site
      ((R (Filling.centre (cuspSites (hΓ := hS) hk h) A)).image fun t => Finset.univ.image t)
      ((R' (Filling.centre (cuspSites (hΓ := hS) hk h) A)).image fun t => Finset.univ.image t))
    (hoff : ∀ y, IsVertex (cuspSites (hΓ := hS) hk h) y →
      (∀ γ : S.Γ, (cuspSiteAction (hΓ := hS) hk h).rep γ
        (Filling.centre (cuspSites (hΓ := hS) hk h) A) ≠ y) → R' y = R y) :
    ∃ (T : GluedTetrahedra M) (v : _) (T₁ : GluedTetrahedra M) (v₁ : _)
      (hT : IsRealised h hk R T v) (hT₁ : IsRealised h hk R' T₁ v₁),
      letI := cuspAction hS
      IsIndexLinked (cuspShift hS h) hT.development hT₁.development := by
  obtain ⟨L, hL⟩ := hR.exists_isChoiceLayout
  have hstep := hL.isTriStep hR' hA hoff
  have hL' := hL.retriangulate_twoThree hR hR' hA hoff (.inl hf)
  obtain ⟨p, c, hs, μ, γ, hμ, hrel, hγ⟩ :=
    hstep.exists_isSolidStep (by rwa [hL.tri_eq A hA])
  obtain ⟨Q⟩ := hL.isEquivariant.nonempty_orbitData hL.isLayout
  obtain ⟨Q'⟩ := hL'.isEquivariant.nonempty_orbitData hL'.isLayout
  obtain ⟨T, e, v, hor, H⟩ := exists_unfolding hM hL Q
  obtain ⟨T₁, e₁, v₁, hor₁, H₁⟩ := exists_unfolding hM hL' Q'
  have hT := (H.isLaidOut hL hg hR hor).isRealised
  have hT₁ := (H₁.isLaidOut hL' hg hR' hor₁).isRealised
  refine ⟨T, v, T₁, v₁, hT, hT₁, (H.isIndexLinked_iff H₁ hT hT₁).2 ?_⟩
  obtain ⟨-, heff, -⟩ := properties_of_isSubordinate hS hM (hT.isSubordinate hg)
  obtain ⟨-, heff₁, -⟩ := properties_of_isSubordinate hS hM (hT₁.isSubordinate hg)
  refine hs.isIndexLinked hL.isLayout hL.isEquivariant hL'.isLayout hL'.isEquivariant hμ hrel hγ
    (H.isNodeModel_development hL.isLayout hL.isEquivariant) ?_
    (H₁.isNodeModel_development hL'.isLayout hL'.isEquivariant) ?_ hM
    (fun δ p q hpq => eq_one_of_smul_site_eq hS h hk hpq) hor hor₁ heff heff₁
    (H.isFaithful_development hM hT)
  · intro t ht
    obtain ⟨⟨B, s⟩, hs'⟩ := Sum.isLeft_iff.1 ht
    exact H.coneDet_development hs'
  · intro t ht
    obtain ⟨⟨B, s⟩, hs'⟩ := Sum.isLeft_iff.1 ht
    exact H₁.coneDet_development hs'

end SpineCalculus

end
