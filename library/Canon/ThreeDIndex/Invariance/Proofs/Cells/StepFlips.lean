/-
A step changes the simplices of one cell by one flip.
-/
import Canon.ThreeDIndex.Invariance.Proofs.CellFlips.Chain
import Canon.ThreeDIndex.Invariance.Proofs.Cells.Steps
import Canon.ThreeDIndex.Invariance.Proofs.Cells.TwoCells

/-!
# Steps as flips of sites

In the cell changed by a step the sets of sites of the simplices stay, or change by one flip of
triangulated cones.

## Main results

* `SpineCalculus.IsCellStep.exists_flip`: the flip.
-/

noncomputable section

open Set Hyperbolic Hyperbolic.SiteCells Hyperbolic.CompleteStructure Function
open SpineCalculus.EpsteinPenner
open scoped MatrixGroups OnePoint Classical

namespace SpineCalculus

-- equality of points is decided as in the files on regular triangulations
attribute [local instance 2000] decEqPoint

variable {X : Type*} [TopologicalSpace X] {S : CompleteStructure X} {k : ℕ}
  {g : Fin k → SL(2, ℂ)} {hΓ : S.Γ ≤ orientationPreserving} {m l : Fin k → S.Γ}
  {a b : Fin k → ℂ} {h : S.IsCuspCoordinates m l g a b} {hk : 0 < k}
  {R R' : Space → Finset (Fin 4 → CuspSite hΓ g)}

/-- **A step is one flip of sets of sites** in a cell, whose orbit holds all changes. -/
theorem IsCellStep.exists_flip (hstep : IsCellStep h hk R R') (hR : IsQuadrupleChoice h hk R)
    (hR' : IsQuadrupleChoice h hk R') :
    ∃ A, Filling.IsCellSet (cuspSites (hΓ := hΓ) hk h) A ∧
      ((R' (Filling.centre (cuspSites (hΓ := hΓ) hk h) A)).image (fun t => Finset.univ.image t) =
          (R (Filling.centre (cuspSites (hΓ := hΓ) hk h) A)).image (fun t => Finset.univ.image t) ∨
        CellFlips.IsCellStep (cuspSites (hΓ := hΓ) hk h).site A
          ((R (Filling.centre (cuspSites (hΓ := hΓ) hk h) A)).image fun t => Finset.univ.image t)
          ((R' (Filling.centre (cuspSites (hΓ := hΓ) hk h) A)).image
            fun t => Finset.univ.image t)) ∧
      ∀ y, IsVertex (cuspSites (hΓ := hΓ) hk h) y →
        (∀ γ : S.Γ, (cuspSiteAction (hΓ := hΓ) hk h).rep γ
          (Filling.centre (cuspSites (hΓ := hΓ) hk h) A) ≠ y) → R' y = R y := by
  obtain ⟨x, hx, hoff, hchange⟩ := hstep
  have hA : Filling.IsCellSet (cuspSites (hΓ := hΓ) hk h) hx.1.finite_contact.toFinset :=
    ⟨x, hx, (Finite.coe_toFinset _).symm⟩
  set A := hx.1.finite_contact.toFinset with hAdef
  have hc : Filling.centre (cuspSites (hΓ := hΓ) hk h) A = x :=
    (hA.eq_centre fun v hv => mem_contact.1 ((Finite.mem_toFinset _).1 hv)).symm
  refine ⟨A, hA, ?_, fun y hy => hc.symm ▸ hoff y hy⟩
  rw [hc]
  have hconf : cellConfiguration h hk hx = A.image sitePoint :=
    Finset.coe_injective (by simp [cellConfiguration, hAdef])
  have hsub : ∀ r : Finset (Fin 4 → CuspSite hΓ g),
      IsQuadrupleTriangulation h hk x r → ∀ t ∈ r, Finset.univ.image t ⊆ A := by
    intro r hr t ht v hv
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hv
    exact (Finite.mem_toFinset _).2 (hr.mem t ht i)
  have hind : ∀ r : Finset (Fin 4 → CuspSite hΓ g), IsQuadrupleTriangulation h hk x r →
      (quadruplePoints r).image (Regular.IsConeOver.indices A sitePoint) =
        r.image fun t => Finset.univ.image t := by
    intro r hr
    rw [quadruplePoints, Finset.image_image]
    refine Finset.image_congr fun t ht => ?_
    have e : Finset.univ.image (fun i => sitePoint (t i)) =
        (Finset.univ.image t).image sitePoint := by ext p; simp
    rw [Function.comp_apply, e]
    exact CellFlips.indices_image (sitePoint_injective h).injOn (hsub r hr t ht)
  have hr := hR.isTriangulation x hx
  have hr' := hR'.isTriangulation x hx
  rw [← hind _ hr, ← hind _ hr']
  rcases hchange with he | hs
  · exact Or.inl (by rw [he])
  rw [hconf] at hs
  have htop : affineSpan ℝ (A.image sitePoint : Set (Fin 3 → ℝ)) = ⊤ :=
    hconf ▸ affineSpan_cellConfiguration h hk hx
  have hn : ∀ G, Regular.IsBasisIn (A.image sitePoint) G → G.card = 4 := fun G hG => by
    have h' := hG.indep.affineSpan_eq_top_iff_card_eq_finrank_add_one.1
      (by rw [Subtype.range_coe, hG.span, htop])
    simpa using h'
  rcases hs.eq_or_flip (isConvexPosition_image_sitePoint h A) hn with he | hflip
  · exact Or.inl (by rw [he])
  have hC := isConeOver_sitePoint (hΓ := hΓ) h
  have hpts : ∀ r : Finset (Fin 4 → CuspSite hΓ g), IsQuadrupleTriangulation h hk x r →
      ∀ F ∈ quadruplePoints r, F ⊆ A.image sitePoint := by
    intro r hr F hF
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hF
    intro p hp
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hp
    exact Finset.mem_image_of_mem _
      (hsub r hr t ht (Finset.mem_image_of_mem t (Finset.mem_univ i)))
  refine Or.inr ?_
  rcases hflip with hf | hf | hf
  · exact Or.inl
      (CellFlips.isTwoThree_of_twoThreeFlip hC (subset_univ _) (hpts _ hr) (hpts _ hr') hf)
  · exact Or.inr (Or.inl
      (CellFlips.isTwoThree_of_twoThreeFlip hC (subset_univ _) (hpts _ hr') (hpts _ hr) hf))
  · exact Or.inr (Or.inr
      (CellFlips.exists_isTwoTwo_of_twoTwoFlip hC (subset_univ _) (hpts _ hr) (hpts _ hr') hf))

end SpineCalculus
