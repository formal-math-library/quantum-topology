/-
Tests for the plane diagram of a sublink.
-/
import Canon.Published.LinkDiagram.Subdiagram
import Canon.Diagram.Projection
import Canon.Lemmas.Diagram.CurveFamilies
import Canon.Lemmas.Diagram.PlaneCrossings
import Canon.Lemmas.Knot.Isotopy

/-!
# Tests for diagrams of sublinks

* A diagram of a link gives a diagram of each sublink.
* The crossings are those of the diagram through which two kept branches pass, with the same
  branch over and the same sign.
* All components give the diagram itself, renumbered components the renumbered diagram, and the
  components chosen in two steps the diagram of those chosen at once.
* Two circles that cross twice: each circle alone has no crossing and no overcrossing.
-/

namespace Published.LinkDiagram

namespace SubdiagramSanity

open Diagram
open scoped Manifold ContDiff

variable {l m n : ℕ}

/-- The components of the diagram of a sublink are the chosen components, with their parameters. -/
theorem subdiagram_apply (D : PlaneDiagram n) (f : Fin m ↪ Fin n) (j : Fin m) (t : ℝ) :
    subdiagram D f j t = D (f j) t := rfl

/-- The same point of the kept circles is the same point of all circles. -/
theorem sameParam_iff (f : Fin m ↪ Fin n) {i j : Fin m} {s t : ℝ} :
    SameParam (f i) (f j) s t ↔ SameParam i j s t := by
  simp only [SameParam, f.injective.eq_iff]

/-- Property. Where two kept branches cross, the same branch passes over as in the whole diagram. -/
theorem isOver_subdiagram_iff (D : PlaneDiagram n) (f : Fin m ↪ Fin n) {i j : Fin m} {s t : ℝ}
    (h : D (f i) s = D (f j) t) (hne : ¬ SameParam i j s t) :
    (subdiagram D f).IsOver i s ↔ D.IsOver (f i) s :=
  ⟨fun h' => h'.1, fun h' => ⟨h', j, t, h, hne⟩⟩

/-- Property. A point is a crossing of the diagram of a sublink when two different points of the
kept circles have this image. -/
theorem mem_crossings_subdiagram_iff (D : PlaneDiagram n) (f : Fin m ↪ Fin n)
    (p : EuclideanSpace ℝ (Fin 2)) :
    p ∈ (subdiagram D f).crossings ↔
      ∃ i j s t, D (f i) s = p ∧ D (f j) t = p ∧ ¬ SameParam (f i) (f j) s t := by
  simp only [sameParam_iff]
  rfl

/-- Property. The crossings of the diagram of a sublink are crossings of the whole diagram. -/
theorem crossings_subdiagram_subset (D : PlaneDiagram n) (f : Fin m ↪ Fin n) :
    (subdiagram D f).crossings ⊆ D.crossings := by
  intro p hp
  obtain ⟨i, j, s, t, h⟩ := (mem_crossings_subdiagram_iff D f p).1 hp
  exact ⟨f i, f j, s, t, h⟩

/-- Property. The crossings of the diagram of a sublink have the same signs as in the whole
diagram. -/
theorem localWrithe_subdiagram (D : PlaneDiagram n) (f : Fin m ↪ Fin n)
    {p : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ (subdiagram D f).crossings) :
    (subdiagram D f).localWrithe p = D.localWrithe p := by
  obtain ⟨i, j, s, t, rfl, h, hne, ho, -⟩ := (subdiagram D f).exists_over_of_mem_crossings hp
  rw [(subdiagram D f).localWrithe_of_over h.symm hne ho]
  exact (D.localWrithe_of_over (i := f i) (j := f j) h.symm
    (fun h' => hne ((sameParam_iff f).1 h')) ho.1).symm

/-- Property. If a diagram is the projection of a link, the diagram of the sublink is the
projection of the sublink. -/
theorem isProjectionOf_subdiagram {D : PlaneDiagram n}
    {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
    (h : D.IsProjectionOf L) (f : Fin m ↪ Fin n) :
    (subdiagram D f).IsProjectionOf (L.sublink f) :=
  ⟨fun i t => h.1 (f i) t, fun _ _ _ _ h1 hne => (isOver_subdiagram_iff D f h1 hne).trans
    (h.2 _ _ _ _ h1 fun h2 => hne ((sameParam_iff f).1 h2))⟩

/-- Property. A diagram of a link gives a diagram of each of its sublinks. -/
theorem isDiagramOf_subdiagram {D : PlaneDiagram n}
    {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
    (h : D.IsDiagramOf L) (f : Fin m ↪ Fin n) :
    (subdiagram D f).IsDiagramOf (L.sublink f) := by
  obtain ⟨L', hL, hD⟩ := h
  exact ⟨L'.sublink f, hL.sublink f, isProjectionOf_subdiagram hD f⟩

/-- Property. The diagram of all components, renumbered, is the renumbered diagram. -/
theorem subdiagram_perm (D : PlaneDiagram n) (σ : Equiv.Perm (Fin n)) :
    subdiagram D σ.toEmbedding = D.reindex σ :=
  PlaneDiagram.ext (fun _ _ => rfl) fun j s =>
    ⟨fun h => h.1, fun h => ⟨h, D.isOver_crossing_reindex σ j s h⟩⟩

/-- Property. The diagram of all components is the diagram itself. -/
theorem subdiagram_refl (D : PlaneDiagram n) :
    subdiagram D (Function.Embedding.refl (Fin n)) = D :=
  PlaneDiagram.ext (fun _ _ => rfl) fun _ _ => ⟨fun h => h.1, fun h => ⟨h, D.isOver_crossing h⟩⟩

/-- Property. Components chosen in two steps. -/
theorem subdiagram_subdiagram (D : PlaneDiagram n) (f : Fin m ↪ Fin n) (g : Fin l ↪ Fin m) :
    subdiagram (subdiagram D f) g = subdiagram D (g.trans f) :=
  PlaneDiagram.ext (fun _ _ => rfl) fun j s =>
    ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, by
      obtain ⟨k, t, h1, h2⟩ := h.2
      exact ⟨g k, t, h1, fun h3 => h2 ((sameParam_iff g).1 h3)⟩⟩, h.2⟩⟩

/-! ### Two linked circles -/

/-- The circles with centres `(0, 0)` and `(1, 0)`, of which the second passes over the first at
the upper crossing and under it at the lower one: a diagram of the Hopf link. -/
noncomputable def hopf : PlaneDiagram 2 where
  toFun := PlaneCurve.crossedCircles
  contDiff' := PlaneCurve.contDiff_crossedCircles
  periodic' := PlaneCurve.periodic_crossedCircles
  deriv_ne_zero' := PlaneCurve.deriv_crossedCircles_ne_zero
  transversal' := PlaneCurve.transversal_crossedCircles
  no_triple' := PlaneCurve.no_triple_crossedCircles
  IsOver := PlaneCurve.crossedOver 1
  isOver_periodic' := PlaneCurve.crossedOver_periodic 1
  isOver_crossing' := PlaneCurve.crossedOver_crossing 1
  isOver_xor' := PlaneCurve.crossedOver_xor one_ne_zero

/-- Example. The Hopf diagram has a crossing where the second circle passes over the first, but the
second circle alone has no crossing and no overcrossing. -/
theorem subdiagram_hopf (f : Fin 1 ↪ Fin 2) :
    hopf.crossings.Nonempty ∧ (subdiagram hopf f).crossings = ∅ ∧
      ∀ i s, ¬ (subdiagram hopf f).IsOver i s := by
  have h0 : (subdiagram hopf f).crossings = ∅ := by
    refine Set.eq_empty_of_forall_notMem fun p hp => ?_
    obtain ⟨i, j, s, t, rfl, h, hne⟩ := hp
    obtain rfl := Subsingleton.elim i j
    exact hne ⟨rfl, PlaneCurve.crossedCircles_injective (f i) h.symm⟩
  refine ⟨⟨_, (PlaneCurve.crossedCircles_double_iff _).2 (Or.inl rfl)⟩, h0, fun i s h => ?_⟩
  exact (subdiagram hopf f).not_over_of_crossings_eq_empty h0 i s h

end SubdiagramSanity

end Published.LinkDiagram
