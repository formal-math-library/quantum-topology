/-
Tests for stabilisations of link diagrams near a basepoint.
-/
import Canon.FloerAnalysis.Moves.Sanity
import Canon.Lemmas.Links2.LinkFloer.DiffeomorphicDiagrams
import Canon.Lemmas.Links2.LinkFloer.SplitBasepoint
import Canon.Lemmas.Links2.LinkFloer.StabilisedComponents
import Canon.Published2.LinkFloer.Stabilisation

/-!
# Tests for stabilisations of link diagrams near a basepoint

* Every basepoint `z i` of a link diagram is split by a new pair of circles. The order of the two
  points into which it is split matters.
* The stabilised diagram has the old basepoints except `z i`, and three new ones; its underlying
  pointed diagram is a free stabilisation.
* A stabilisation has one basepoint of each kind and one circle of each kind more, and the same
  genus; no diagram is a stabilisation of itself.
* The links of a diagram and of its stabilisation have equally many components. The new basepoints
  lie on the component of the basepoint that is split. -/

namespace Published2.LinkFloer.StabilisationSanity

open Set Matrix FloerAnalysis Published2.FreeStabilisation

variable {D D' : LinkDiagram} {i : Fin D.k} {P : NewPair D.toPointedDiagram} {x y : D.Surface}

/-- Example. Every basepoint `z i` of a link diagram is split by a new pair of circles, which meet
in two points. -/
theorem exists_splitsBasepoint (D : LinkDiagram) (i : Fin D.k) :
    ∃ (P : NewPair D.toPointedDiagram) (x y : D.Surface),
      (range P.lower ∩ range P.upper).ncard = 2 ∧ SplitsBasepoint D i P x y := by
  obtain ⟨P, x, y, h2, h⟩ := Published2.Links.exists_splitBasepoint D i
  exact ⟨P, x, y, h2, h2, h⟩

/-- Property. The two points into which a basepoint is split cannot be exchanged. -/
theorem not_splitsBasepoint_swap (h : SplitsBasepoint D i P x y) : ¬ SplitsBasepoint D i P y x :=
  fun h' => h.2.2.2.2 (Or.inr h'.2.2.1.1)

/-- Property. The basepoints of the first kind remain, and a new one is added. -/
theorem range_w_diagram (h : SplitsBasepoint D i P x y) :
    range h.diagram.w = insert P.w (range D.w) :=
  range_cons P.w D.w

/-- Property. The basepoint `z i` is replaced by two basepoints. -/
theorem range_z_diagram (h : SplitsBasepoint D i P x y) :
    range h.diagram.z = {x, y} ∪ D.z '' {i}ᶜ := by
  have h1 : h.diagram.z i.succ = y := by simp [SplitsBasepoint.diagram]
  have h2 : ∀ m, m ≠ i → h.diagram.z m.succ = D.z m := fun m hm => by
    simp [SplitsBasepoint.diagram, hm]
  ext q
  constructor
  · rintro ⟨m, rfl⟩
    cases m using Fin.cases with
    | zero => exact Or.inl (Or.inl rfl)
    | succ m =>
      by_cases hm : m = i
      · exact Or.inl (Or.inr (hm ▸ h1))
      · exact Or.inr ⟨m, hm, (h2 m hm).symm⟩
  · rintro ((hq | hq) | ⟨m, hm, rfl⟩)
    exacts [⟨(0 : Fin (D.k + 1)), hq.symm⟩, ⟨i.succ, h1.trans hq.symm⟩, ⟨m.succ, h2 m hm⟩]

/-- Property. The underlying pointed diagram of the stabilised diagram is a free stabilisation. -/
theorem isFreeStabilisation (h : SplitsBasepoint D i P x y) :
    IsFreeStabilisation D.toPointedDiagram h.diagram.toPointedDiagram := by
  obtain ⟨φ, hφ, hsub, hdis⟩ := h.2.1
  refine ⟨P, ⟨h.1, φ, hφ, fun q hq => hsub ?_, hdis.mono_right subset_union_left⟩,
    PointedDiagram.areDiffeomorphic_self _ _⟩
  obtain rfl | hq | hq := hq
  exacts [Or.inl (Or.inl (Or.inl rfl)), Or.inl (Or.inr hq), Or.inr hq]

/-- Property. The stabilised diagram is a stabilisation. -/
theorem isBasepointStabilisation_diagram (h : SplitsBasepoint D i P x y) :
    IsBasepointStabilisation D h.diagram :=
  ⟨i, P, x, y, h, PointedDiagram.areDiffeomorphic_self _ _⟩

/-- Property. A stabilisation has one basepoint of each kind more, one circle of each kind more and
the same genus. -/
theorem card_eq_of_isBasepointStabilisation (h : IsBasepointStabilisation D D') :
    D'.k = D.k + 1 ∧ D'.d = D.d + 1 ∧ D'.genus = D.genus := by
  obtain ⟨i, P, x, y, h, h'⟩ := h
  exact PointedDiagram.AreDiffeomorphic.card_eq _ _ _ _ h'

/-- Property. No diagram is a stabilisation of itself. -/
theorem not_isBasepointStabilisation_self : ¬ IsBasepointStabilisation D D := fun h =>
  D.k.succ_ne_self (card_eq_of_isBasepointStabilisation h).1.symm

/-- Property. The new basepoint of the first kind and the two points into which `z i` is split lie
on the same component of the link. -/
theorem component_eq (h : SplitsBasepoint D i P x y) :
    h.diagram.componentOfW (0 : Fin (D.k + 1)) = h.diagram.componentOfZ i.succ ∧
      h.diagram.componentOfZ (0 : Fin (D.k + 1)) = h.diagram.componentOfZ i.succ :=
  h.component_eq

/-- Property. The link of the stabilised diagram has as many components as that of the old one. -/
theorem nonempty_component_equiv (h : SplitsBasepoint D i P x y) :
    Nonempty (h.diagram.Component ≃ D.Component) :=
  h.nonempty_component_equiv

/-- Property. A stabilisation presents a link with equally many components. -/
theorem nonempty_component_equiv_of_isBasepointStabilisation (h : IsBasepointStabilisation D D') :
    Nonempty (D'.Component ≃ D.Component) := by
  obtain ⟨i, P, x, y, h, h'⟩ := h
  obtain ⟨e⟩ := LinkDiagram.nonempty_component_equiv h'
  obtain ⟨f⟩ := h.nonempty_component_equiv
  exact ⟨e.symm.trans f⟩

end Published2.LinkFloer.StabilisationSanity
