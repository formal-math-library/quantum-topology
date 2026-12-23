import Canon.Lemmas.Checks.TemperleyLieb.DrawnArcs
import Canon.Published2.TemperleyLieb.PlanarTangle
import Canon.TemperleyLieb.Compose
import Canon.TemperleyLieb.SmoothDiagram.Sanity

/-!
# Tests for the planar tangles of a Temperley–Lieb diagram

* Every 1-manifold embedded in the square is a planar tangle of exactly one diagram, with exactly
  one number of circles; every diagram has a planar tangle; isotopies keep both.
* Two vertical strands, a cup below a cap and a strand beside a circle are examples.
* A planar tangle is cut into its components, which are compact, connected and pairwise disjoint; a
  component has two boundary points, which the diagram pairs, or none.
-/

namespace Published2.PlanarTangleTests

open Set TemperleyLiebB _root_.TemperleyLieb Published2.TemperleyLieb
open TemperleyLieb.SmoothDiagramSanity Checks.DrawnArcs

variable {m n : ℕ} {D D' : Diagram m n} {c c' : ℕ} {C C' : Set (ℝ × ℝ)}

private theorem endPoint_eq_mark (x : Fin m ⊕ Fin n) : endPoint x = mark x := by
  cases x <;> rfl

/-- The boundary points lie in one component if and only if the diagram pairs them. -/
theorem mem_component_iff (h : IsPlanarTangle D c C) (x y : Fin m ⊕ Fin n) :
    endPoint y ∈ connectedComponentIn C (endPoint x) ↔ y = x ∨ y = D.1 x := by
  obtain ⟨E, hE, -⟩ := existsUnique_diagram h.1
  have hD : D = E := Subtype.ext (funext fun z => by
    have h1 := h.2.2 z
    rw [endPoint_eq_mark, endPoint_eq_mark] at h1
    exact ((hE z _).1 h1).resolve_left (D.2.2.1 z))
  rw [endPoint_eq_mark, endPoint_eq_mark, hD]
  exact hE x y

/-- A 1-manifold is a planar tangle of at most one diagram, with at most one number of circles. -/
theorem unique (h : IsPlanarTangle D c C) (h' : IsPlanarTangle D' c' C) : D = D' ∧ c = c' :=
  ⟨Subtype.ext (funext fun x =>
    ((mem_component_iff h' x _).1 (h.2.2 x)).resolve_left (D.2.2.1 x)), h.2.1.symm.trans h'.2.1⟩

/-- **Every embedded 1-manifold is a planar tangle** of some diagram. -/
theorem exists_diagram (h : IsEmbeddedDiagram m n C) :
    ∃ (D : Diagram m n) (c : ℕ), IsPlanarTangle D c C := by
  obtain ⟨D, hD, -⟩ := existsUnique_diagram h
  refine ⟨D, _, h, rfl, fun x => ?_⟩
  rw [endPoint_eq_mark, endPoint_eq_mark]
  exact (hD x _).2 (Or.inr rfl)

/-- **Every diagram has a planar tangle** without circles. -/
theorem exists_isPlanarTangle (D : Diagram m n) : ∃ C, IsPlanarTangle D 0 C := by
  obtain ⟨a, arc, h, hf⟩ := exists_joins D.2
  refine ⟨_, ⟨a, 0, arc, _, h, rfl⟩, h.ncard_circleComponents, fun x => ?_⟩
  rw [endPoint_eq_mark, endPoint_eq_mark]
  exact (mark_mem_component_iff h hf x _).2 (Or.inr rfl)

/-- An isotopy changes neither the diagram nor the number of circles. -/
theorem isPlanarTangle_of_isIsotopic (h : IsPlanarTangle D c C) (hi : IsIsotopic m n C C')
    (hC' : IsEmbeddedDiagram m n C') : IsPlanarTangle D c C' := by
  obtain ⟨P, -, hP⟩ := exists_surjective m n
  have hD := hP C h.1
  have hD' := hP C' hC'
  rw [show SmoothDiagram.mk C h.1 = SmoothDiagram.mk C' hC' from Quot.sound hi] at hD
  refine ⟨hC', hi.ncard_circleComponents_eq ▸ h.2.1, fun x => ?_⟩
  have h1 := h.2.2 x
  rw [endPoint_eq_mark, endPoint_eq_mark] at h1 ⊢
  exact (hD' x _).2 ((hD x _).1 h1)

/-- Without its circles a planar tangle is one of the same diagram. -/
theorem isPlanarTangle_arcPart (h : IsPlanarTangle D c C) : IsPlanarTangle D 0 (arcPart m n C) := by
  obtain ⟨⟨a, k, arc, circle, hp, rfl⟩, hc, hD⟩ := h
  rw [hp.arcPart_picture]
  refine ⟨⟨a, 0, arc, _, hp.arcsOnly, rfl⟩, hp.arcsOnly.ncard_circleComponents, fun x => ?_⟩
  obtain ⟨f, hf⟩ := exists_joins_of_isParametrisation hp
  have h1 := hD x
  rw [endPoint_eq_mark, endPoint_eq_mark] at h1 ⊢
  exact (mark_mem_component_iff hp.arcsOnly hf x _).2 ((mark_mem_component_iff hp hf x _).1 h1)

/-- The components are compact, connected and pairwise disjoint. -/
theorem isCompact_component (h : IsPlanarTangle D c C) {p : ℝ × ℝ} (hp : p ∈ C) (q : ℝ × ℝ) :
    IsCompact (connectedComponentIn C p) ∧ IsConnected (connectedComponentIn C p) ∧
      (connectedComponentIn C p = connectedComponentIn C q ∨
        Disjoint (connectedComponentIn C p) (connectedComponentIn C q)) := by
  refine ⟨?_, isConnected_connectedComponentIn_iff.2 hp, ?_⟩
  · obtain ⟨⟨a, k, arc, circle, hC, rfl⟩, -⟩ := h
    have : CompactSpace (picture arc circle) := isCompact_iff_compactSpace.1
      ((isCompact_iUnion fun i => isCompact_Icc.image (hC.1 i).1.continuous).union
        (isCompact_iUnion hC.isCompact_range))
    rw [connectedComponentIn_eq_image hp]
    exact isClosed_connectedComponent.isCompact.image continuous_subtype_val
  · by_cases hd : Disjoint (connectedComponentIn C p) (connectedComponentIn C q)
    · exact Or.inr hd
    · obtain ⟨x, hx, hx'⟩ := not_disjoint_iff.1 hd
      exact Or.inl ((connectedComponentIn_eq hx).trans (connectedComponentIn_eq hx').symm)

private theorem endPoint_eq_pairPoint (x : Fin 2 ⊕ Fin 2) : endPoint x = pairPoint x := by
  rcases x with i | i <;> simp [endPoint, pairPoint] <;> norm_num

/-- Two vertical strands are a planar tangle of the identity diagram. -/
theorem isPlanarTangle_twoStrands : IsPlanarTangle (Diagram.id 2) 0
    (picture ![strand (1 / 3), strand (2 / 3)] (Fin.elim0 : Fin 0 → ℝ → ℝ × ℝ)) := by
  refine ⟨⟨2, 0, _, _, isParametrisation_twoStrands, rfl⟩,
    isParametrisation_twoStrands.ncard_circleComponents, fun x => ?_⟩
  rw [endPoint_eq_pairPoint, endPoint_eq_pairPoint]
  exact (joins_eq_pairing x _).1.2 (Or.inr rfl)

/-- A cup below a cap is a planar tangle of the generator of the Temperley–Lieb algebra. -/
theorem isPlanarTangle_cupCap : IsPlanarTangle (Diagram.cupCap 0 Nat.one_lt_two : Diagram 2 2) 0
    (picture ![cup, cap] (Fin.elim0 : Fin 0 → ℝ → ℝ × ℝ)) := by
  refine ⟨⟨2, 0, _, _, isParametrisation_cupCap, rfl⟩,
    isParametrisation_cupCap.ncard_circleComponents, fun x => ?_⟩
  rw [endPoint_eq_pairPoint, endPoint_eq_pairPoint]
  exact (joins_eq_pairing x _).2.2 (Or.inr rfl)

/-- Two vertical strands are not a planar tangle of the generator. -/
theorem not_isPlanarTangle_twoStrands : ¬ IsPlanarTangle
    (Diagram.cupCap 0 Nat.one_lt_two : Diagram 2 2) 0
    (picture ![strand (1 / 3), strand (2 / 3)] (Fin.elim0 : Fin 0 → ℝ → ℝ × ℝ)) := fun h =>
  absurd (unique h isPlanarTangle_twoStrands).1 (by decide)

/-- A vertical strand beside a circle is a planar tangle of the identity diagram with one circle. -/
theorem isPlanarTangle_strand_circle : IsPlanarTangle (Diagram.id 1) 1
    (picture (fun _ : Fin 1 => strand (1 / 2)) fun _ : Fin 1 => roundCircle (1 / 8)) := by
  refine ⟨⟨1, 1, _, _, isParametrisation_strand_circle, rfl⟩,
    isParametrisation_strand_circle.ncard_circleComponents, fun x => ?_⟩
  rw [endPoint_eq_mark, endPoint_eq_mark]
  refine (mark_mem_component_iff isParametrisation_strand_circle (f := idPartner 1) (fun y => ?_)
    x _).2 (Or.inr rfl)
  rcases y with i | i <;> refine ⟨0, ?_⟩ <;>
    norm_num [mark, strand, idPartner, Subsingleton.elim i 0, pair_comm]

/-- The empty set is a planar tangle without circles only. -/
theorem isPlanarTangle_empty_iff (D : Diagram 0 0) (c : ℕ) : IsPlanarTangle D c ∅ ↔ c = 0 := by
  have h : picture (Fin.elim0 : Fin 0 → ℝ → ℝ × ℝ) (Fin.elim0 : Fin 0 → ℝ → ℝ × ℝ) = ∅ := by
    simp [picture]
  refine ⟨fun h => by simpa [circleComponents] using h.2.1.symm, ?_⟩
  rintro rfl
  exact ⟨⟨0, 0, _, _, isParametrisation_empty, h⟩, by simp [circleComponents], fun x =>
    x.elim Fin.elim0 Fin.elim0⟩

end Published2.PlanarTangleTests
