/-
Tests of diagrams of coloured links.
-/
import Canon.Published3.Diagram.ColouredDiagram
import Canon.Diagram.Linking
import Canon.Diagram.NumberedDiagram
import Canon.Lemmas.Diagram.ComponentEquiv
import Canon.Lemmas.Diagram.ExistsCode
import Canon.Lemmas.Diagram.KinkedUnlink
import Canon.Lemmas.Diagram.PlaneTrefoil
import Canon.Lemmas.Diagram.PresentsLinking
import Canon.Lemmas.Diagram.PresentsNatural
import Canon.Lemmas.Knot.HopfWithCircleLinking
import Canon.Lemmas.Knot.LinkingNumber
import Canon.Lemmas.Knot.SphereEquivalence

/-!
# Tests of diagrams of coloured links

Every coloured link has coloured diagrams, and every diagram of a link takes the colours of the
link.  A coloured diagram determines how many components have a colour and how components with two
given colours are linked, so the colours of a link cannot be exchanged on its diagram.
-/

namespace Published3.ColouredDiagramSanity

open scoped Manifold

variable {n : ℕ} {C C' : Type*} {P : Diagram.PD} {o : P.Orientation} {χ : P.Component → C}
  {L L' : ColouredLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n C}
  {K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}

/-- An oriented code can be coloured as a diagram of a coloured link exactly when it is a diagram
of the link without its colours. -/
theorem exists_colours_iff : (∃ χ, IsColouredDiagramOf P o χ L) ↔ P.IsDiagramOf o L.link := by
  refine ⟨fun ⟨_, D, comp, par, e, hD, hm, _⟩ => ⟨D, ⟨comp, par, hm⟩, hD⟩, ?_⟩
  rintro ⟨D, ⟨comp, par, hm⟩, hD⟩
  obtain ⟨e, he⟩ := hm.exists_componentEquiv
  exact ⟨fun a => L.colour (e a), D, comp, par, e, hD, hm, he, fun _ => rfl⟩

/-- Every coloured link has a coloured diagram. -/
theorem exists_isColouredDiagramOf
    (L : ColouredLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n C) :
    ∃ (P : Diagram.PD) (o : P.Orientation) (χ : P.Component → C), IsColouredDiagramOf P o χ L := by
  obtain ⟨P, o, h⟩ := Diagram.PD.exists_isDiagramOf_link L.link
  exact ⟨P, o, exists_colours_iff.2 h⟩

/-- A diagram of a link all of whose components have the colour `c` is a diagram of the link without
its colours with the colour `c` on every component.  In particular a knot with the colour `c` is
drawn by its diagrams with the colour `c`. -/
theorem iff_of_colour_eq {c : C} (hL : ∀ i, L.colour i = c) :
    IsColouredDiagramOf P o χ L ↔ P.IsDiagramOf o L.link ∧ ∀ a, χ a = c := by
  refine ⟨fun h => ⟨exists_colours_iff.1 ⟨χ, h⟩, ?_⟩, fun ⟨h, hχ⟩ => ?_⟩
  · obtain ⟨D, comp, par, e, hD, hm, he, hc⟩ := h
    exact fun a => (hc a).trans (hL _)
  · obtain ⟨χ', D, comp, par, e, hD, hm, he, hc⟩ := exists_colours_iff.2 h
    exact ⟨D, comp, par, e, hD, hm, he, fun a => (hχ a).trans (hL _).symm⟩

/-- Every colouring of a diagram of a link makes it a coloured diagram of the link, for some colours
of the components of the link. -/
theorem exists_colour_iff :
    (∃ c : Fin n → C, IsColouredDiagramOf P o χ ⟨K, c⟩) ↔ P.IsDiagramOf o K := by
  refine ⟨fun ⟨_, h⟩ => exists_colours_iff.1 ⟨_, h⟩, ?_⟩
  rintro ⟨D, ⟨comp, par, hm⟩, hD⟩
  obtain ⟨e, he⟩ := hm.exists_componentEquiv
  exact ⟨χ ∘ e.symm, D, comp, par, e, hD, hm, he, fun a => by simp⟩

/-- **Numbered diagrams.**  A coloured diagram of a link is a diagram of the link in the 3-sphere
whose components are numbered by those of the link so that every component has its colour. -/
theorem iff_isNumberedDiagramOfSphere :
    IsColouredDiagramOf P o χ L ↔ ∃ e : P.Component ≃ Fin n,
      P.IsNumberedDiagramOfSphere o L.link.toSphere e ∧ ∀ a, χ a = L.colour (e a) := by
  constructor
  · rintro ⟨D, comp, par, e, hD, hm, he, hχ⟩
    exact ⟨e, ⟨L.link, D, comp, par, .refl _, hD, hm, he⟩, hχ⟩
  · rintro ⟨e, ⟨L', D, comp, par, hL, hD, hm, he⟩, hχ⟩
    exact ⟨D, comp, par, e, hD.of_isotopic (Knot.Link.isotopic_toSphere_iff.1 hL).symm, hm, he, hχ⟩

/-- Value: the round circle with the colour `c` is drawn by a single curve without crossings with
the colour `c`, and not by one with another colour. -/
theorem unknot_iff (hP : P.numCrossings = 0) (hl : P.loops = 1) (c d : C) :
    IsColouredDiagramOf P o (fun _ => d) ⟨Knot.unknot, fun _ => c⟩ ↔ d = c := by
  rw [iff_of_colour_eq fun _ => rfl]
  exact ⟨fun h => h.2 (Diagram.PD.loopComponent P (Fin.cast hl.symm 0)),
    fun h => ⟨(Diagram.PD.presents_of_numCrossings_eq_zero P o Diagram.Example.roundPlane hP hl
      Diagram.Example.roundPlane_crossings).isDiagramOf
        Diagram.Example.roundPlane_isProjectionOf_unknot, fun _ => h⟩⟩

/-- A coloured diagram of a link is one of every isotopic link with the same colours. -/
theorem of_isotopic (h : IsColouredDiagramOf P o χ L) (hL : L.link.IsotopicB L'.link)
    (hc : L.colour = L'.colour) : IsColouredDiagramOf P o χ L' := by
  obtain ⟨D, comp, par, e, hD, hm, he, hχ⟩ := h
  exact ⟨D, comp, par, e, hD.of_isotopic hL, hm, he, fun a => (hχ a).trans (congrFun hc _)⟩

/-- When the colours of a link are renamed, those of its diagrams are renamed alike. -/
theorem map (f : C → C') (h : IsColouredDiagramOf P o χ L) :
    IsColouredDiagramOf P o (f ∘ χ) ⟨L.link, f ∘ L.colour⟩ := by
  obtain ⟨D, comp, par, e, hD, hm, he, hχ⟩ := h
  exact ⟨D, comp, par, e, hD, hm, he, fun a => congrArg f (hχ a)⟩

/-- As many components of a coloured diagram have the colour `c` as components of the link. -/
theorem card_colour (h : IsColouredDiagramOf P o χ L) (c : C) :
    Nat.card {a // χ a = c} = Nat.card {i // L.colour i = c} := by
  obtain ⟨D, comp, par, e, -, -, -, hχ⟩ := h
  exact Nat.card_congr (e.subtypeEquiv fun a => by rw [hχ])

/-- The colours and the linking numbers of the components of a coloured diagram are those of the
components of the link: if one component of the diagram has the colour `c`, another one the colour
`d`, and their linking number is `m`, then the link has two such components. -/
theorem exists_linkingNumber_eq (h : IsColouredDiagramOf P o χ L) {a b : P.Component}
    (hab : a ≠ b) : ∃ i j, i ≠ j ∧ L.colour i = χ a ∧ L.colour j = χ b ∧
      L.link.linkingNumber i j = P.linking o a b := by
  classical
  obtain ⟨D, comp, par, e, ⟨L', hL', hp⟩, hm, he, hχ⟩ := h
  refine ⟨e a, e b, e.injective.ne hab, (hχ a).symm, (hχ b).symm, ?_⟩
  rw [hL'.linkingNumber_eq, ← hm.sum_sign_over_eq hp (e.injective.ne hab), Diagram.PD.linking]
  refine Finset.sum_congr (Finset.filter_congr fun c _ => ?_) fun _ _ => rfl
  rw [← he, ← he, e.apply_eq_iff_eq, e.apply_eq_iff_eq, Diagram.PD.overComponent,
    Diagram.PD.underComponent]

/-- Only the colours of the components count, not their numbers: a coloured diagram of a link is one
of the link with its components numbered differently and with the same colours. -/
theorem reindex (h : IsColouredDiagramOf P o χ L) (σ : Equiv.Perm (Fin n)) :
    IsColouredDiagramOf P o χ ⟨L.link.reindex σ, L.colour ∘ σ⟩ := by
  obtain ⟨D, comp, par, e, hD, hm, he, hχ⟩ := h
  refine ⟨D.reindex σ, σ.symm ∘ comp, par, e.trans σ.symm, hD.reindex σ, hm.reindex σ,
    fun d => congrArg σ.symm (he d), fun a => ?_⟩
  simp [hχ]

/-- The colours cannot be exchanged: in the link of two linked circles and a distant one, let the
two linked circles be red and the distant one blue.  A coloured diagram of this link is not one of
the same link in which the second and the third circle have exchanged their colours. -/
theorem not_exchanged {χ : P.Component → Bool}
    (h : IsColouredDiagramOf P o χ ⟨Knot.hopfWithCircle, ![true, true, false]⟩) :
    ¬ IsColouredDiagramOf P o χ ⟨Knot.hopfWithCircle, ![true, false, true]⟩ := by
  intro h'
  obtain ⟨a, b, hab, ha, hb⟩ : ∃ a b, a ≠ b ∧ χ a = true ∧ χ b = true := by
    obtain ⟨_, _, _, e, -, -, -, hχ⟩ := h
    exact ⟨e.symm 0, e.symm 1, e.symm.injective.ne (by decide), by simp [hχ], by simp [hχ]⟩
  obtain ⟨i, j, hij, hi, hj, h₁⟩ := exists_linkingNumber_eq h hab
  obtain ⟨i', j', hij', hi', hj', h₂⟩ := exists_linkingNumber_eq h' hab
  have h0 : Knot.hopfWithCircle.linkingNumber i j = -1 := by
    have : i = 0 ∧ j = 1 ∨ i = 1 ∧ j = 0 := by
      fin_cases i <;> fin_cases j <;> simp_all
    rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Knot.linkingNumber_hopfWithCircle_zero_one
    · rw [Knot.Link.linkingNumber_symm]
      exact Knot.linkingNumber_hopfWithCircle_zero_one
  have h1 : Knot.hopfWithCircle.linkingNumber i' j' = 0 := by
    have : i' = 0 ∧ j' = 2 ∨ i' = 2 ∧ j' = 0 := by
      fin_cases i' <;> fin_cases j' <;> simp_all
    rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Knot.linkingNumber_hopfWithCircle_zero_two
    · rw [Knot.Link.linkingNumber_symm]
      exact Knot.linkingNumber_hopfWithCircle_zero_two
  have := h0.symm.trans (h₁.trans (h₂.symm.trans h1))
  norm_num at this

end Published3.ColouredDiagramSanity
