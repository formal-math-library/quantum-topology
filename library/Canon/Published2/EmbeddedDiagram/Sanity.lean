import Canon.HeegaardFloer.Holomorphic.HeegaardSurface.Sanity
import Canon.Lemmas.Links2.HeegaardDiagram.EmbeddedDiscs
import Canon.Lemmas.Links2.ThreeManifold.CliffordDiscs
import Canon.Lemmas.Links3.Heegaard.ReversedLink
import Canon.Manifold3.LinkDiagram.Sanity
import Canon.Published2.EmbeddedDiagram

/-!
# Tests for embedded Heegaard diagrams of links

The meridian and the longitude of the Clifford torus form an embedded diagram of the round unknot in
the three-sphere that leaves the lower solid torus at the second basepoint. The same diagram is none
of the reversed knot, and none for the opposite orientation of the sphere.

Without the link and the second basepoints, an embedded diagram of a link is an embedded diagram of
the manifold, `Published2.HeegaardDiagram.EmbeddedDiagram`.
-/

namespace Published2.EmbeddedDiagramTests

open Set hiding inclusion
open Metric FloerAnalysis FloerAnalysis.CliffordDiagram CliffordDiscs BoundingDiscs EmbeddedDiagram
open scoped Manifold ContDiff

section General

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {D : PointedDiagram}
  {z : Fin D.k → D.Surface} {H₁ H₂ : Set M} {l : ℕ} {K : Knot.Link (𝓡 3) M l} {ι : D.Surface → M}

/-- Property. The link leaves the first handlebody at the second basepoints, so it crosses the
surface, the boundary of this handlebody, positively there. -/
theorem IsEmbeddedDiagram.exists_leaves (h : IsEmbeddedDiagram o D z H₁ H₂ K ι) (i : Fin D.k) :
    ∃ c s, K c s = ι (z i) ∧
      ∃ ε > 0, ∀ u ∈ Ioo 0 ε, K c (s - u) ∈ H₁ \ H₂ ∧ K c (s + u) ∈ H₂ \ H₁ := by
  obtain ⟨c, d, s, t, ε, hε, hs, -, hu⟩ := h.isLinkDiagram.crosses i
  have hH : ∀ x, x ∈ H₁ ∪ H₂ :=
    fun x => h.isSurface.isHeegaardSplitting.union_eq_univ.superset (mem_univ x)
  exact ⟨c, s, hs, ε, hε, fun u hu' => ⟨⟨(hH _).resolve_right (hu u hu').1, (hu u hu').1⟩,
    (hH _).resolve_left (hu u hu').2.1, (hu u hu').2.1⟩⟩

/-- Property. A lower circle bounds a disc in the first handlebody that does not meet the link. -/
theorem IsEmbeddedDiagram.exists_disc (h : IsEmbeddedDiagram o D z H₁ H₂ K ι) (i : Fin D.d) :
    ∃ Δ ⊆ H₁, Manifold3.IsSmoothDisc Δ (range (ι ∘ D.lower i)) ∧ Disjoint Δ K.carrier := by
  obtain ⟨Δ, hΔ, -⟩ := h.lower
  have hc : range (ι ∘ D.lower i) ⊆ H₁ ∩ H₂ :=
    h.isSurface.range_eq ▸ range_comp_subset_range (D.lower i) ι
  refine ⟨Δ i, fun x hx => ?_, (hΔ i).1, disjoint_left.2 fun x hx hK => ?_⟩ <;>
    by_cases hx' : x ∈ range (ι ∘ D.lower i)
  · exact (hc hx').1
  · exact ((hΔ i).2 ⟨hx, hx'⟩).1
  · have hx'' : x ∈ Manifold3.circleSet fun j => ι ∘ D.lower (Fin.cast D.genus_add_k_sub_one j) :=
      mem_iUnion.2 ⟨Fin.cast D.genus_add_k_sub_one.symm i, hx'⟩
    obtain ⟨m, rfl⟩ | ⟨m, rfl⟩ := h.isLinkDiagram.carrier_inter.subset ⟨hK, hc hx'⟩
    exacts [(h.isLinkDiagram.isPointed.1.basepoint_mem m).2 (.inl hx''),
      (h.isLinkDiagram.isPointed.2.basepoint_mem m).2 (.inl hx'')]
  · exact ((hΔ i).2 ⟨hx, hx'⟩).2 (.inr hK)

/-- Agreement with the embedded diagrams of a three-manifold: without the link and its second
basepoints, an embedded diagram of a link is one of the manifold. -/
theorem IsEmbeddedDiagram.exists_diagram_of_manifold (h : IsEmbeddedDiagram o D z H₁ H₂ K ι) :
    ∃ E : Published2.HeegaardDiagram.EmbeddedDiagram o, E.lowerBody = H₁ ∧ E.upperBody = H₂ ∧
      (⟨E.toPointedDiagram, E.inclusion⟩ : Σ D : PointedDiagram, D.Surface → M) = ⟨D, ι⟩ :=
  h.exists_embeddedDiagram

/-- An embedded diagram of an oriented link is none of the reversed link. -/
theorem IsEmbeddedDiagram.not_reverse (h : IsEmbeddedDiagram o D z H₁ H₂ K ι) :
    ¬ IsEmbeddedDiagram o D z H₁ H₂ K.reverse ι := fun h' => by
  obtain ⟨c, d, s, t, ε, hε, hs, -, hu⟩ :=
    h.isLinkDiagram.crosses ⟨0, h.isLinkDiagram.isPointed.1.basepoint_pos⟩
  obtain ⟨c', d', s', t', ε', hε', hs', -, hu'⟩ :=
    h'.isLinkDiagram.crosses ⟨0, h.isLinkDiagram.isPointed.1.basepoint_pos⟩
  obtain ⟨rfl, m, hm⟩ := K.injective (hs.trans hs'.symm)
  have hδ : 0 < min ε ε' / 2 := by positivity
  have h1 := (hu (min ε ε' / 2) ⟨hδ, by linarith [min_le_left ε ε']⟩).2.1
  have h2 := (hu' (min ε ε' / 2) ⟨hδ, by linarith [min_le_right ε ε']⟩).1
  have h3 : K.reverse c (s' - min ε ε' / 2) = K c (s + min ε ε' / 2) := by
    rw [← (K.periodic c).sub_int_mul_eq m]
    refine congrArg (K c) (?_ : -(s' - min ε ε' / 2) = _)
    have hm' : s - -s' = m * (2 * Real.pi) := hm
    linarith
  rw [h3] at h2
  have h4 : K c (s + min ε ε' / 2) ∈ H₁ ∪ H₂ :=
    h.isSurface.isHeegaardSplitting.union_eq_univ.superset trivial
  exact h4.elim h1 h2

end General

/-- The meridian and the longitude of the Clifford torus with two basepoints are an embedded diagram
of the round unknot, oriented so that it leaves the lower solid torus at the second basepoint. -/
theorem isEmbeddedDiagram_clifford :
    IsEmbeddedDiagram (Manifold.sphereOrientation 3) diagram (fun _ => zPoint) lowerBody upperBody
      Knot.cliffordUnknot.reverse inclusion := by
  have hL : ∀ x ∈ Knot.cliffordUnknot.reverse.carrier,
      x ∉ meridian '' closedBall 0 1 ∧ x ∉ longitude '' closedBall 0 1 := fun x hx =>
    notMem_carrier (Knot.cliffordUnknot.carrier_reverse ▸ hx)
  exact ⟨isComplexHeegaardDiagram.complexStructure,
    Manifold3.isLinkDiagram_reverse_iff.2 (Manifold3.isLinkDiagram_iff_isKnotDiagram.2
      isKnotDiagram),
    boundDisjointDiscsIn_lower fun x hx => ⟨(meridian_subset hx).1,
      fun h => h.elim (meridian_subset hx).2 fun h => (hL x h).1 hx.1⟩,
    boundDisjointDiscsIn_upper fun x hx => ⟨(longitude_subset hx).1,
      fun h => h.elim (longitude_subset hx).2 fun h => (hL x h).2 hx.1⟩⟩

/-- For the opposite orientation of the sphere the same map makes the diagram no embedded diagram of
any knot: its torus is not oriented as the boundary of the lower solid torus. -/
theorem not_isEmbeddedDiagram_neg {z : Fin diagram.k → diagram.Surface} {l : ℕ}
    (K : Knot.Link (𝓡 3) Sphere l) :
    ¬ IsEmbeddedDiagram (-Manifold.sphereOrientation 3) diagram z lowerBody upperBody K inclusion :=
  fun h => by
  have h1 := isComplexHeegaardDiagram
  obtain ⟨ε, hε⟩ := h1.exists_crossing 0 0 (Circle.exp Real.pi) (Circle.exp Real.pi) rfl
  exact h1.complexStructure.not_neg_orientation (c := diagram.lower 0) (c' := diagram.upper 0)
    ((HeegaardFloer.velocity_angleTorus_fst _ _).trans_ne one_ne_zero)
    ((HeegaardFloer.velocity_angleTorus_snd _ _).trans_ne Complex.I_ne_zero) hε h.isSurface

/-- The Clifford diagram is no embedded diagram of the round unknot that leaves the lower solid
torus at the basepoint of the diagram. -/
theorem not_isEmbeddedDiagram_cliffordUnknot :
    ¬ IsEmbeddedDiagram (Manifold.sphereOrientation 3) diagram (fun _ => zPoint) lowerBody upperBody
      Knot.cliffordUnknot inclusion := fun h =>
  IsEmbeddedDiagram.not_reverse h isEmbeddedDiagram_clifford

end Published2.EmbeddedDiagramTests
