/-
The virtual link of a link in Euclidean 3-space.
-/
import Canon.Lemmas.Diagram.ExistsDiagram
import Canon.Lemmas.GaussDiagram.PlaneReidemeister
import Canon.Virtual.VirtualLink

/-!
# Classical links as virtual links

A link in `ℝ³` has plane diagrams, and each of them has a Gauss diagram.  Any two of these Gauss
diagrams are joined by Reidemeister moves, so together they determine one virtual link.

## Main definitions

* `Published2.VirtualLink.ofLink L`: the virtual link of the link `L` in `ℝ³`.
-/

open scoped Manifold
open Diagram

namespace Published2.VirtualLink

variable {n : ℕ}

/-- The **virtual link of a classical link** `L` in `ℝ³`: the class, under renumberings and
Reidemeister moves, of the Gauss diagram of a plane diagram of `L`.  It does not matter which plane
diagram is taken.

See more: cdm-vassiliev-book p.35
Convention: a link with `n` components gives a virtual link with `n` components; the source has `n = 1`. -/
def ofLink (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n) :
    Virtual.VirtualLink n where
  diagrams := {G' | ∃ (D : PlaneDiagram n) (G : GaussDiagramB n),
    D.IsDiagramOf L ∧ D.HasGaussDiagram G ∧ G.VirtualEquiv G'}
  nonempty := by
    obtain ⟨D, hD⟩ := L.exists_isDiagramOf
    obtain ⟨G, hG⟩ := D.exists_gaussDiagram fun i s _ _ => D.localWrithe (D i s) = 1
    exact ⟨G, D, G, hD, hG, Relation.EqvGen.refl G⟩
  mem_iff := by
    rintro A ⟨D, G, ⟨L₁, h₁, hD⟩, hG, hA⟩ B
    refine ⟨?_, fun hB => ⟨D, G, ⟨L₁, h₁, hD⟩, hG, hA.trans _ _ _ hB⟩⟩
    rintro ⟨D', G', ⟨L₂, h₂, hD'⟩, hG', hB⟩
    have h := (realizableEquiv_of_isotopic (h₁.symm.trans h₂) hD hD' hG hG').2.2
    exact (hA.symm _ _).trans _ _ _ ((h.mono fun _ _ h => h.2.2).trans _ _ _ hB)

end Published2.VirtualLink
