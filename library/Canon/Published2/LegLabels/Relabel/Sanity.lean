import Canon.Lemmas.Jacobi.MixedExamples
import Canon.Published2.JacobiDiagram.Strut.Sanity
import Canon.Published2.LegLabels.Relabel

/-!
# Tests for the relabelling of legs and for labelled struts

Relabelling is functorial and agrees with the change of colours on the classes of diagrams. The
class of `n` struts is the `n`-th power of a strut.
-/

namespace Published2.LegLabels.RelabelSanity

open Jacobi FiniteTypeFoundations

variable {I C Y Y' Y'' V L : Type*}

/-! ### Relabelling -/

/-- The identity map of labels changes nothing. -/
theorem relabel_id (D : MixedDiagram I C Y V L) : relabel id D = D := by
  obtain ⟨G, p, a, b, ha, hb, ha', hb'⟩ := D
  simp [relabel]

/-- Two relabellings in a row are the relabelling along the composite. -/
theorem relabel_relabel (u : Y → Y') (v : Y' → Y'') (D : MixedDiagram I C Y V L) :
    relabel v (relabel u D) = relabel (v ∘ u) D := by
  simp [relabel, Sum.map_map]

/-- A leg with the label `y` gets the label `u y`, and an end on the skeleton stays there. -/
theorem relabel_place (u : Y → Y') (D : MixedDiagram I C Y V L) (l : L) :
    (∀ y, D.place l = Sum.inr y → (relabel u D).place l = Sum.inr (u y)) ∧
      ∀ x, D.place l = Sum.inl x → (relabel u D).place l = Sum.inl x :=
  ⟨fun _ h => congrArg (Sum.map id u) h, fun _ h => congrArg (Sum.map id u) h⟩

/-- The two ends of a chord on an interval stay in their order. -/
theorem relabel_intervalChord :
    (relabel (Y' := Unit) Empty.elim MixedDiagram.intervalChord).alongInterval () = [0, 1] :=
  rfl

/-- Relabelled struts are struts. -/
theorem relabel_struts (n : ℕ) (x y : Y) (u : Y → Y') :
    relabel u (struts n x y) = struts n (u x) (u y) := by
  simp only [relabel, struts, Sum.map_inr, apply_ite u]

/-! ### Diagrams without skeleton -/

/-- The label of a leg of a diagram without skeleton. -/
def label {Y : Type} (D : MixedDiagram Empty Empty Y V L) (l : L) : Y :=
  Sum.elim (Sum.elim Empty.elim Empty.elim) id (D.place l)

/-- On the classes of diagrams without skeleton the relabelling is the change of colours. -/
theorem of_relabel {V L : Type} [Fintype V] [Fintype L] {Y Y' : Type} (u : Y → Y')
    (D : MixedDiagram Empty Empty Y V L) :
    DiagramSpace.of ℚ (relabel u D).toDiagram (label (relabel u D)) =
      DiagramSpace.recolour ℚ u (DiagramSpace.of ℚ D.toDiagram (label D)) := by
  rw [DiagramSpace.recolour_of]
  refine congrArg (DiagramSpace.of ℚ D.toDiagram) (funext fun l => ?_)
  simp only [label, relabel, Function.comp_apply]
  rcases D.place l with (s | s) | y
  exacts [s.elim, s.elim, rfl]

/-! ### Struts -/

/-- Three struts from `0` to `1` have three legs with each of the two labels. -/
theorem card_legs_struts :
    (Finset.univ.filter fun l => (struts 3 (0 : Fin 2) 1).place l = Sum.inr 0).card = 3 ∧
      (Finset.univ.filter fun l => (struts 3 (0 : Fin 2) 1).place l = Sum.inr 1).card = 3 := by
  decide

/-- The class of `n` struts from `x` to `y` is the `n`-th power of the strut from `x` to `y`. -/
theorem of_struts {Y : Type} (n : ℕ) (x y : Y) :
    DiagramSpace.of ℚ (struts n x y).toDiagram (label (struts n x y)) =
      DiagramSpace.strut ℚ x y ^ n :=
  (JacobiDiagram.StrutSanity.of_struts ℚ n _).trans (by simp [label, struts])

end Published2.LegLabels.RelabelSanity
