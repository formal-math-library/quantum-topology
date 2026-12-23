/-
Realisations with given flip lists on the 2-cells.
-/
import Canon.ThreeDIndex.Invariance.Proofs.Classification
import Canon.ThreeDIndex.Invariance.Proofs.Filling.Relist

/-!
# Realisations of layouts

A triangulation is laid out by an equivariant layout of a choice when it realises the choice and
has on every 2-cell a bridge whose tetrahedra have, in order, the vertices of the flips of the
layout.  One triangulation may be laid out by several layouts: two flips of disjoint parts may be
taken in either order.

## Main definitions

* `SpineCalculus.Filling.Layout.stageList`: the triangulations of a 2-cell in a layout.
* `SpineCalculus.IsChoiceLayout`: an equivariant layout of a choice.
* `SpineCalculus.IsLaidOut`: a triangulation is laid out by a layout.

## Main results

* `SpineCalculus.IsQuadrupleChoice.exists_isChoiceLayout`: every choice has a layout.
-/

noncomputable section

open Hyperbolic Hyperbolic.CompleteStructure Hyperbolic.SiteCells TuraevViro
  TuraevViro.GluedTetrahedra
open SpineCalculus.EpsteinPenner
open scoped Manifold MatrixGroups OnePoint Classical

namespace SpineCalculus

/-- The triangulations of a 2-cell in a layout, in the order of the flips. -/
def Filling.Layout.stageList {ι : Type*} (L : Filling.Layout ι) (F : Finset ι) :
    List (Finset (Finset ι)) :=
  (List.range (L.len F + 1)).map (L.stage F)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  {S : CompleteStructure ↥((𝓡∂ 3).interior M)} {k : ℕ}
  {g : Fin k → SL(2, ℂ)} {hS : S.IsOriented} {m l : Fin k → S.Γ} {a b : Fin k → ℂ}
  (h : S.IsCuspCoordinates m l g a b) (hk : 0 < k)

/-- An equivariant layout of the cells whose triangulations are the simplices of the choice. -/
structure IsChoiceLayout (R : Space → Finset (Fin 4 → CuspSite hS g))
    (L : Filling.Layout (CuspSite hS g)) : Prop where
  isLayout : Filling.IsLayout (cuspSites (hΓ := hS) hk h) L
  isEquivariant : L.IsEquivariant (cuspSiteAction (hΓ := hS) hk h)
  tri_eq : ∀ A, Filling.IsCellSet (cuspSites (hΓ := hS) hk h) A →
    L.tri A = (R (Filling.centre (cuspSites (hΓ := hS) hk h) A)).image
      fun t => Finset.univ.image t

/-- The triangulation with the ideal vertices `v` is laid out by the layout `L` of the choice `R`:
it realises `R` and each 2-cell has a bridge, from the cell below to the cell above, with the
vertex sets of the flips. -/
structure IsLaidOut (R : Space → Finset (Fin 4 → CuspSite hS g))
    (L : Filling.Layout (CuspSite hS g)) (T : GluedTetrahedra M)
    (v : T.Lift S → Fin 4 → OnePoint ℂ) : Prop where
  isRealised : IsRealised h hk R T v
  bridge : ∀ F, Filling.IsTwoCell (cuspSites (hΓ := hS) hk h) F →
    ∃ list : List (T.Lift S),
      IsBridge v (cuspPoint hS g '' L.below F) (cuspPoint hS g '' L.above F) list ∧
        list.map (fun Λ => Set.range (v Λ)) = (List.range (L.len F)).map
          fun j => cuspPoint hS g '' Filling.quadSet (L.flip F j)

variable {h hk}

/-- **Every choice has an equivariant layout.** -/
theorem IsQuadrupleChoice.exists_isChoiceLayout {R : Space → Finset (Fin 4 → CuspSite hS g)}
    (hR : IsQuadrupleChoice h hk R) : ∃ L, IsChoiceLayout h hk R L := by
  obtain ⟨L, hL, htri, hmove, heq⟩ := exists_layout h hk R hR.isTriangulation hR.smul
  exact ⟨L, hL, ⟨hmove, heq, fun γ => det_congruence_pos _⟩, fun A _ => htri A⟩

end SpineCalculus

end
