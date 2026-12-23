/-
A flip under two apexes is realised by linked triangulations.
-/
import Canon.ThreeDIndex.Invariance.Proofs.CellFlips.Cases
import Canon.ThreeDIndex.Invariance.Proofs.CellFlips.InteriorStep
import Canon.ThreeDIndex.Invariance.Proofs.CellFlips.IntermediateEfficient
import Canon.ThreeDIndex.Invariance.Proofs.CellFlips.Linked
import Canon.ThreeDIndex.Invariance.Proofs.Classification.NodeModel

/-!
# A flip under two apexes

The 2–3 move on the two simplices under one apex before the flip, and the one on the two simplices
under the other apex after it, lead to one system with a flat member over the quadrilateral.  The
two developed moves are 1-efficient models of it, so one is a renumbering of the other, and the
realisations before and after the flip are linked through them.

## Main results

* `SpineCalculus.exists_isIndexLinked_interior`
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

/-- **A flip of a flat quadrilateral under two apexes in one orbit of cells is realised by linked
triangulations.** -/
theorem exists_isIndexLinked_interior
    (R R' : Space → Finset (Fin 4 → CuspSite hS g)) (hR : IsQuadrupleChoice h hk R)
    (hR' : IsQuadrupleChoice h hk R') (A : Finset (CuspSite hS g))
    (hA : Filling.IsCellSet (cuspSites (hΓ := hS) hk h) A) (q : Fin 4 → CuspSite hS g)
    (x x' : CuspSite hS g) (ψ : Space →ₗ[ℝ] ℝ)
    (hψ : ∀ i, ψ ((cuspSites (hΓ := hS) hk h).site (q i)) = 0)
    (hp : 0 < ψ ((cuspSites (hΓ := hS) hk h).site x))
    (hn : ψ ((cuspSites (hΓ := hS) hk h).site x') < 0)
    (hf : CellFlips.IsTwoTwo (cuspSites (hΓ := hS) hk h).site A q {x, x'}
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
  have hL' := hL.retriangulate_interior hR hR' hA hoff hψ hp hn hf
  rw [← hL.tri_eq A hA] at hf
  obtain ⟨tri₁, hs, hs', ⟨μ, γ, hμ, hrel, hγ⟩, μ', γ', hμ', hrel', hγ'⟩ :=
    CellFlips.exists_interiorStep hL.isLayout hL.isEquivariant (hL.isTriStep hR' hA hoff) (hψ := hψ)
      (hpos := hp) (hneg := hn) hf
  obtain ⟨Q⟩ := hL.isEquivariant.nonempty_orbitData hL.isLayout
  obtain ⟨Q'⟩ := hL'.isEquivariant.nonempty_orbitData hL'.isLayout
  obtain ⟨T, e, v, hor, H⟩ := exists_unfolding hM hL Q
  obtain ⟨T', e', v', hor', H'⟩ := exists_unfolding hM hL' Q'
  have hT := (H.isLaidOut hL hg hR hor).isRealised
  have hT' := (H'.isLaidOut hL' hg hR' hor').isRealised
  refine ⟨T, v, T', v', hT, hT', (H.isIndexLinked_iff H' hT hT').2 ?_⟩
  obtain ⟨-, heff, -⟩ := properties_of_isSubordinate hS hM (hT.isSubordinate hg)
  obtain ⟨-, heff', -⟩ := properties_of_isSubordinate hS hM (hT'.isSubordinate hg)
  have hpos : ∀ t, (Q.node (H.tetEquiv t)).isLeft →
      0 < coneDet ((cuspSites (hΓ := hS) hk h).site ∘ H.development.vertex t) := fun t ht => by
    obtain ⟨⟨B, s⟩, e⟩ := Sum.isLeft_iff.1 ht
    exact H.coneDet_development e
  have hpos' : ∀ t, (Q'.node (H'.tetEquiv t)).isLeft →
      0 < coneDet ((cuspSites (hΓ := hS) hk h).site ∘ H'.development.vertex t) := fun t ht => by
    obtain ⟨⟨B, s⟩, e⟩ := Sum.isLeft_iff.1 ht
    exact H'.coneDet_development e
  have hfree : ∀ (δ : S.Γ) (p p' : CuspSite hS g), p ≠ p' → δ • p = p → δ • p' = p' → δ = 1 :=
    fun δ p p' hne => eq_one_of_smul_site_eq hS h hk hne
  have hdet := hL.isEquivariant.det_pos
  obtain ⟨T₁, D₁, node₁, hor₁, hD₁, hpos₁, hlink⟩ :=
    (hs.isValid hL.isLayout hL.isEquivariant).exists_development (A := Fin k → ℂ) (r := r)
      (cuspSiteAction (hΓ := hS) hk h) hdet
      (CellFlips.isNodeSystem_layout hL.isLayout hL.isEquivariant)
      (H.isNodeModel_development hL.isLayout hL.isEquivariant) hor
      (fun j => ⟨hs.cell, hs.mem_tri j⟩) (fun _ => rfl) hs.card hs.pole_ne hs.notMem hs.mate_old
      (hs.moveNode_old_ne (cuspSiteAction (hΓ := hS) hk h))
      (fun u => u.isLeft) (CellFlips.IsSolidNode S.Γ A q) CellFlips.isLeft_of_moveNode hpos
      (fun _ _ _ hu => hu.1) rfl
      hμ hrel fun y hy hnew => hγ y hy fun he => hnew.2 1 (by
        rw [Filling.moveNode_one, ← he]
        rfl)
  obtain ⟨T₂, D₂, node₂, hor₂, hD₂, hpos₂, hlink'⟩ :=
    (hs'.isValid hL'.isLayout hL'.isEquivariant).exists_development (A := Fin k → ℂ) (r := r)
      (cuspSiteAction (hΓ := hS) hk h) hdet
      (CellFlips.isNodeSystem_layout hL'.isLayout hL'.isEquivariant)
      (H'.isNodeModel_development hL'.isLayout hL'.isEquivariant) hor'
      (fun j => ⟨hs'.cell, hs'.mem_tri j⟩) (fun _ => rfl) hs'.card hs'.pole_ne hs'.notMem
      hs'.mate_old (hs'.moveNode_old_ne (cuspSiteAction (hΓ := hS) hk h))
      (fun u => u.isLeft) (CellFlips.IsSolidNode S.Γ A q) CellFlips.isLeft_of_moveNode hpos'
      (fun _ _ _ hu => hu.1) rfl
      hμ' hrel' fun y hy hnew => hγ' y hy fun he => hnew.2 1 (by
        rw [Filling.moveNode_one, ← he]
        rfl)
  have hxx : x ≠ x' := fun e => (hp.trans (e ▸ hn)).false
  have hR₁ := CellFlips.isNodeSystem_intermediate hL.isLayout hL.isEquivariant hL'.isLayout hf hxx
    hs
  have heff₁ := CellFlips.isOneEfficient_intermediate hM hg hR hL hL'.isLayout
    hf hxx hs hor₁ hD₁ hpos₁
  have heff₂ := CellFlips.isOneEfficient_intermediate hM hg hR hL hL'.isLayout
    hf hxx hs hor₂ hD₂ hpos₂
  obtain ⟨-, hmatch⟩ := CellFlips.isOneEfficient_and_isIndexLinked_of_isNodeModel
    (ζ := siteShift hS h) hM hfree hR₁ hD₁ hD₂ hor₁ hor₂ heff₂ (CellFlips.IsSolidNode S.Γ A q)
    CellFlips.isSolidNode_of_move (fun w => 0 < coneDet ((cuspSites (hΓ := hS) hk h).site ∘ w))
    (fun _ σ => CellFlips.sign_eq_one_of_coneDet_pos σ)
    (fun δ _ => CellFlips.coneDet_smul_pos (cuspSiteAction (hΓ := hS) hk h) hdet δ) hpos₁ hpos₂
    fun u hu => CellFlips.exists_reach_intermediate hL.isLayout hL.isEquivariant hL'.isLayout
      hf hxx hs hu
  obtain ⟨hlink₁, hf₁⟩ := hlink _ hM hfree heff heff₁ (H.isFaithful_development hM hT)
  obtain ⟨hlink₂, -⟩ := hlink' _ hM hfree heff' heff₂ (H'.isFaithful_development hM hT')
  exact (hlink₁.trans (hmatch hf₁)).trans hlink₂.symm

end SpineCalculus

end
