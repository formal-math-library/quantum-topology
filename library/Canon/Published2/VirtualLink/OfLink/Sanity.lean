/-
Tests for the virtual link of a link in Euclidean 3-space.
-/
import Canon.Lemmas.Diagram.PlaneNatural
import Canon.Lemmas.Knot.FlatLink
import Canon.Published2.VirtualLink.GaussDiagram.Sanity
import Canon.Published2.VirtualLink.OfLink

/-!
# Tests for the virtual links of classical links

The virtual link of a link is represented by the Gauss diagram of each of its plane diagrams, and it
does not change when the link is moved or its components are renumbered.  The trivial links are
represented by diagrams without arrows, some link by the diagram of the Hopf link, and no link by
that of the virtual Hopf link.
-/

namespace Published2.VirtualLinkSanity

open Published2.VirtualLink GaussDiagramB Diagram
open scoped Manifold

variable {n : ℕ}

/-- Value. The Gauss diagram of any plane diagram of a link represents the virtual link. -/
theorem ofLink_eq_ofGaussDiagram
    {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
    {D : PlaneDiagram n} (hD : D.IsDiagramOf L) {G : GaussDiagramB n} (hG : D.HasGaussDiagram G) :
    ofLink L = ofGaussDiagram G :=
  ((ofGaussDiagram_eq_iff_mem G (ofLink L)).2 ⟨D, G, hD, hG, VirtualEquiv.refl G⟩).symm

/-- Property. Isotopic links have the same virtual link. -/
theorem ofLink_eq_of_isotopicB
    {L L' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
    (h : L.IsotopicB L') : ofLink L = ofLink L' := by
  obtain ⟨G, D, G', ⟨L₁, h₁, hD⟩, hG', -⟩ := (ofLink L').nonempty
  exact (ofLink_eq_ofGaussDiagram ⟨L₁, h.trans h₁, hD⟩ hG').trans
    (ofLink_eq_ofGaussDiagram ⟨L₁, h₁, hD⟩ hG').symm

/-- Property. The numbering of the components does not matter. -/
theorem ofLink_reindex
    (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
    (σ : Equiv.Perm (Fin n)) : ofLink (L.reindex σ) = ofLink L := by
  obtain ⟨G, D, G', hD, hG', -⟩ := (ofLink L).nonempty
  have h := hasGaussDiagram_reindex (G' := G'.renumber σ.symm) hG' σ.symm (Equiv.refl _)
    (fun i => (cycle_map_id _).trans (circle_renumber_apply G' σ.symm i).symm) fun _ => rfl
  rw [ofLink_eq_ofGaussDiagram hD hG', ofLink_eq_ofGaussDiagram (hD.reindex σ) h,
    ofGaussDiagram_eq_iff]
  exact VirtualEquiv.symm (iso_renumber G' σ.symm).virtualEquiv

/-- Example. The trivial link with `n` components is represented by the diagrams without arrows on
`n` circles. -/
theorem ofLink_unlink (G : GaussDiagramB n) (h : G.arrows = 0) :
    ofLink (Knot.unlink n) = ofGaussDiagram G := by
  obtain ⟨D, hD, hc⟩ := Knot.exists_isDiagramOf_unlink_crossingNumber_eq_zero n
  exact ofLink_eq_ofGaussDiagram hD ((PlaneDiagram.hasGaussDiagram_iff_arrows_eq_zero D
    (D.crossingNumber_eq_zero_iff.1 hc) G).2 h)

/-- Example. The diagram of two circles that pass once over each other represents a classical link,
the Hopf link. -/
theorem exists_ofLink_eq_clasp :
    ∃ L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 2,
      ofLink L = ofGaussDiagram (claspDiagram 1 1) := by
  obtain ⟨D, -, -, -, h, -⟩ := PlaneDiagram.exists_hasGaussDiagram_clasp
  obtain ⟨L, hL⟩ := D.exists_isDiagramOf
  exact ⟨L, ofLink_eq_ofGaussDiagram hL h⟩

/-- Example. Some classical link with two components, the Hopf link, has another virtual link than
the trivial one. -/
theorem exists_ofLink_ne_unlink :
    ∃ L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 2,
      ofLink L ≠ ofLink (Knot.unlink 2) := by
  obtain ⟨L, hL⟩ := exists_ofLink_eq_clasp
  refine ⟨L, fun e => not_virtualEquiv_clasp_unlink 1 ?_⟩
  rw [← ofGaussDiagram_eq_iff, ← hL, e, ofLink_unlink unlinkDiagram rfl]

/-- Non-example. The virtual Hopf link is not the virtual link of any classical link. -/
theorem ofLink_ne_virtualHopf
    (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 2) (s : ℤˣ) :
    ofLink L ≠ ofGaussDiagram (virtualHopfDiagram s) := by
  intro h
  obtain ⟨G, D, G', hD, hG', -⟩ := (ofLink L).nonempty
  refine not_isRealizable_of_mem s G' ?_ ⟨D, hG'⟩
  rw [← h, ofLink_eq_ofGaussDiagram hD hG']
  exact self_mem_diagrams G'

end Published2.VirtualLinkSanity
