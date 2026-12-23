/-
Checks on the ribbon graph of a surgery presentation.
-/
import Canon.CGP.SurgeryPresentation
import Canon.Lemmas.RibbonGraph.Diagrams
import Canon.Lemmas.RibbonGraph.RoundAnnulus
import Canon.Published2.RibbonPresentation

/-!
# The ribbon graph of a surgery presentation: checks

Without a link the whole diagram is the ribbon graph.  A framed circle on which surgery is done has
the empty graph.  The ribbons that are not components of the link stay, and the surgery carries the
graph part to the ribbon graph of the manifold.
-/

namespace Published2.RibbonPresentationTest

open CategoryTheory MonoidalCategory RibbonGraphB Published2.RibbonPresentation Set
open scoped Manifold ContDiff

variable {C : Type} [Category.{0} C] [MonoidalCategory C] [RightRigidCategory C] {n : ℕ}
  {A B : Boundary C}

/-- The points of the ribbons of a diagram belong to its figure. -/
private theorem strand_mem_figure (Λ : Diagram A B) (r : Fin Λ.graph.ribbons) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) : (Λ.strand r s, outward (Λ.graph.dir r) • deriv (Λ.strand r) s,
      Λ.framing r s, Λ.colouring.ribbon r) ∈ Λ.figure.1 :=
  ⟨r, s, hs, 1, one_pos, 1, one_pos, 0, by simp⟩

/-- Without a link the whole diagram is the ribbon graph. -/
theorem isGraphPart_self (Λ : Diagram A B) (κ : Fin 0 → Fin Λ.graph.ribbons) :
    IsGraphPart Λ κ Λ := by
  simp [IsGraphPart]

/-- Surgery on the round circle alone has the empty ribbon graph. -/
theorem exists_isGraphPart_roundAnnulus (X : C) (d : Bool) :
    ∃ Λ₀ : Diagram (Boundary.empty : Boundary C) Boundary.empty, Λ₀.graph.ribbons = 0 ∧
      Λ₀.graph.coupons = 0 ∧
        IsGraphPart (Diagram.roundAnnulus X d) (fun _ : Fin 1 => (0 : Fin 1)) Λ₀ := by
  refine ⟨Diagram.void rfl rfl, rfl, rfl, Prod.ext ?_ ?_⟩
  · refine (eq_empty_of_forall_notMem ?_).trans (eq_empty_of_forall_notMem ?_).symm
    · rintro z ⟨r, -⟩
      exact r.elim0
    · rintro z ⟨⟨r, s, -, a, -, b, -, c, rfl⟩, h⟩
      exact h 0 s rfl
  · refine (eq_empty_of_forall_notMem ?_).trans (eq_empty_of_forall_notMem ?_).symm <;>
      rintro w ⟨c, -⟩ <;> exact c.elim0

/-- The round circle is not the graph part when surgery is done on it. -/
theorem not_isGraphPart_roundAnnulus (X : C) (d : Bool) :
    ¬ IsGraphPart (Diagram.roundAnnulus X d) (fun _ : Fin 1 => (0 : Fin 1))
      (Diagram.roundAnnulus X d) := by
  intro h
  have hz := strand_mem_figure (Diagram.roundAnnulus X d) (0 : Fin 1) ⟨le_rfl, zero_le_one⟩
  rw [h] at hz
  exact hz.2 0 0 rfl

/-- A ribbon that is no component of the link stays, with its colour. -/
theorem mem_figure {Λ Λ₀ : Diagram A B} {κ : Fin n → Fin Λ.graph.ribbons}
    (h : IsGraphPart Λ κ Λ₀) (hκ : ∀ i, Λ.graph.annular (κ i) = true) {r : Fin Λ.graph.ribbons}
    (hr : ∀ i, r ≠ κ i) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    ∃ t v, (Λ.strand r s, t, v, Λ.colouring.ribbon r) ∈ Λ₀.figure.1 := by
  rw [h]
  refine ⟨_, _, strand_mem_figure Λ r hs, fun i s' e => hr i ?_⟩
  have hp := (Λ.annular_periodic (κ i) (hκ i)).1
  obtain ⟨u, hu, e'⟩ := hp.exists_mem_Ico₀ one_pos s'
  exact (Λ.strand_injective r (κ i) s u hs ⟨hu.1, hu.2.le⟩ (e.trans e')).1

/-- The surgery carries the graph part of a presentation to the ribbon graph of the manifold. -/
theorem figure_eq_image {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}
    {L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} {Tb : Knot.Tube L}
    {φ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M}
    {Λ Λ₀ : Diagram (Boundary.empty : Boundary C) Boundary.empty}
    {κ : Fin n → Fin Λ.graph.ribbons} {T : InManifold C o}
    (hT : CGP.IsSurgeryPresentation Tb φ Λ κ T) (h : IsGraphPart Λ κ Λ₀) :
    T.figure = Figure.image (𝓡 3) (φ ∘ CGP.sphereChart) Λ₀.figure := by
  rw [h]
  exact hT.2.2.2

end Published2.RibbonPresentationTest
