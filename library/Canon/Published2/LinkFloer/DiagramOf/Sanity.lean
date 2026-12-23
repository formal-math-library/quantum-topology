/-
Tests for Heegaard diagrams of an oriented link in a three-manifold.
-/
import Canon.Lemmas.FloerAnalysis.Diagram.CliffordPointed
import Canon.Lemmas.Links2.LinkFloer.DiagramsOfLinks
import Canon.Manifold3.LinkDiagram.Sanity
import Canon.Published2.LinkFloer.Diagram.Sanity
import Canon.Published2.LinkFloer.DiagramOf
import Canon.Published2.LinkFloer.Dual.Sanity

/-!
# Tests for diagrams of a link in a three-manifold

* The labels: the components of the link are those of the diagram, and the label of a pair of
  basepoints is the component through them.  So the diagram of an unlink is not one of a knot.
* The other notions: a diagram of a link is a pointed diagram of the manifold, and for a link with
  one component the notion is that of a diagram of a knot.
* Examples: every grid presentation of a link in the three-sphere gives a diagram of the link on a
  torus, and so does every embedded diagram that is compatible with a link; the round unknot.
* The dual of a diagram of a link is a diagram of the reversed link in the manifold with the
  opposite orientation.
-/

namespace Published2.LinkFloer.DiagramOfSanity

open Set FloerAnalysis HeegaardFloer

open scoped Manifold ContDiff Real

variable {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {D : LinkDiagram} {l : ℕ}
  {L : Knot.Link (𝓡 3) M l} {c : Fin D.k → Fin l}

/-- The components of the link are those that the diagram presents, and the label of a pair of
basepoints is the component of both of them. -/
theorem exists_equiv (h : D.IsLinkDiagramOf o L c) :
    ∃ e : D.Component ≃ Fin l, ∀ i, e (D.componentOfW i) = c i ∧ e (D.componentOfZ i) = c i := by
  obtain ⟨H₁, H₂, ι, h₁, h₂, hc⟩ := h
  obtain ⟨e, hw, hz⟩ := D.exists_component_equiv_of_embedding h₁ h₂
  refine ⟨e, fun i => ⟨?_, ?_⟩⟩
  · obtain ⟨⟨s, hs⟩, t, ht⟩ := And.intro (hw i) (hc i).1
    exact (L.injective (hs.trans ht.symm)).1
  · obtain ⟨⟨s, hs⟩, t, ht⟩ := And.intro (hz i) (hc i).2
    exact (L.injective (hs.trans ht.symm)).1

/-- A diagram of a link is a pointed diagram of the three-manifold. -/
theorem isDiagramOf (h : D.IsLinkDiagramOf o L c) : D.toPointedDiagram.IsDiagramOf o := by
  obtain ⟨H₁, H₂, ι, h, -⟩ := h
  exact ⟨H₁, H₂, ι, h⟩

/-- A diagram of a link with one component is a diagram of a knot. -/
theorem isLinkDiagramOf_iff_isKnotDiagramOf {K : Knot.Link (𝓡 3) M 1} {c : Fin D.k → Fin 1} :
    D.IsLinkDiagramOf o K c ↔ D.toPointedDiagram.IsKnotDiagramOf o D.z K := by
  refine exists₃_congr fun H₁ H₂ ι => and_congr_right fun _ => ?_
  rw [← Manifold3.isLinkDiagram_iff_isKnotDiagram]
  refine ⟨And.left, fun h => ⟨h, fun i => ?_⟩⟩
  obtain ⟨⟨j, t, ht⟩, j', t', ht'⟩ := (h.mem_carrier i).imp Knot.Link.mem_carrier.1
    Knot.Link.mem_carrier.1
  exact ⟨⟨t, Subsingleton.elim j (c i) ▸ ht⟩, t', Subsingleton.elim j' (c i) ▸ ht'⟩

/-- A Heegaard diagram that is embedded in a three-manifold as one compatible with a link is a
diagram of the link, once the basepoints of the second kind are numbered in the right way. -/
theorem exists_isLinkDiagramOf_renumber {H₁ H₂ : Set M} {ι : D.Surface → M}
    (h : IsComplexHeegaardDiagram o D.genus D.k H₁ H₂
      (fun i => ι ∘ D.lower (Fin.cast D.genus_add_k_sub_one i))
      (fun i => ι ∘ D.upper (Fin.cast D.genus_add_k_sub_one i)) (ι ∘ D.w) ι)
    (hL : Manifold3.IsLinkDiagram D.genus D.k H₁ H₂
      (fun i => ι ∘ D.lower (Fin.cast D.genus_add_k_sub_one i))
      (fun i => ι ∘ D.upper (Fin.cast D.genus_add_k_sub_one i)) (ι ∘ D.w) (ι ∘ D.z) L) :
    ∃ (σ : Equiv.Perm (Fin D.k)) (c : Fin D.k → Fin l), (D.renumber σ).IsLinkDiagramOf o L c := by
  obtain ⟨σ, hσ⟩ := D.exists_renumber
  have hL' := isLinkDiagram_comp hL σ
  obtain ⟨e, hw, hz⟩ := (D.renumber σ).exists_component_equiv_of_embedding h hL'
  exact ⟨σ, fun i => e ((D.renumber σ).componentOfW i), H₁, H₂, ι, h, hL',
    fun i => ⟨hw i, by simpa only [hσ i] using hz i⟩⟩

/-- Example. A grid presentation with `n` columns of an oriented link in the three-sphere gives a
diagram of the link on a torus with `n` pairs of basepoints. -/
theorem exists_isLinkDiagramOf_of_presentsAt {n : ℕ} (hn : n ≠ 0) {G : Grid.Diagram n}
    {start : Fin l → Fin n} {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) l}
    (hK : G.PresentsAt start K) : ∃ (D : LinkDiagram) (c : Fin D.k → Fin l),
      D.genus = 1 ∧ D.k = n ∧ D.IsLinkDiagramOf (Manifold.sphereOrientation 3) K c := by
  obtain ⟨D, H₁, H₂, ι, hg, hk, h, hL⟩ := LinkDiagram.exists_embedding_of_presentsAt hn hK
  obtain ⟨σ, c, hc⟩ := exists_isLinkDiagramOf_renumber h hL
  exact ⟨D.renumber σ, c, hg, hk, hc⟩

/-- Example. The diagram with a meridian and a longitude of a torus is one of the round unknot. -/
theorem isLinkDiagramOf_torusUnknot : DiagramSanity.torusUnknot.IsLinkDiagramOf
    (Manifold.sphereOrientation 3) Knot.cliffordUnknot fun _ => 0 :=
  isLinkDiagramOf_iff_isKnotDiagramOf.2 ⟨CliffordDiagram.lowerBody, CliffordDiagram.upperBody,
    CliffordDiagram.inclusion, CliffordDiagram.isComplexHeegaardDiagram,
    CliffordDiagram.isKnotDiagram⟩

/-- Non-example. The diagram of the unlink with two components on the sphere is not a diagram of a
knot, in any three-manifold. -/
theorem not_isLinkDiagramOf_unlink (K : Knot.Link (𝓡 3) M 1) (c : Fin Sphere.unlink.k → Fin 1) :
    ¬ Sphere.unlink.IsLinkDiagramOf o K c := fun h => by
  obtain ⟨e, -⟩ := exists_equiv h
  have h₂ := DiagramSanity.card_component_unlink
  rw [Nat.card_congr e, Nat.card_fin] at h₂
  exact absurd h₂ (by norm_num)

/-- The dual of a diagram of a link is a diagram of the reversed link in the manifold with the
opposite orientation. -/
theorem dual (h : D.IsLinkDiagramOf o L c) : D.dual.IsLinkDiagramOf (-o) L.reverse c := by
  obtain ⟨H₁, H₂, ι, h, hL, hc⟩ := h
  obtain ⟨h', hL'⟩ := DualSanity.isLinkDiagram_dual h hL
  refine ⟨H₂, H₁, ι, h', hL', fun i => ?_⟩
  obtain ⟨⟨s, hs⟩, t, ht⟩ := hc i
  exact ⟨⟨-s, (congrArg _ (neg_neg s)).trans hs⟩, -t, (congrArg _ (neg_neg t)).trans ht⟩

end Published2.LinkFloer.DiagramOfSanity
