/-
A closed expression shown by a chart as a graph without free ends.
-/
import Canon.DGGPR.Proofs.Local.BentColumn
import Canon.DGGPR.Proofs.Local.UnionInBordism
import Canon.Lemmas.RibbonDiagram.CouponDiagram

/-!
# Closed expressions as graphs

A chart of a bordism defined about the column turns an expression without ends into a graph of
the bordism without free ends, with the figure of the expression, inside the image of the chart.

## Main results

* `BordismPresentation.ModularFunctor.exists_chartGraph`.
-/

open scoped Manifold ContDiff
open BordismB CategoryTheory MonoidalCategory RibbonGraphB Set
open DGGPR DGGPR.Spanning

noncomputable section

universe v u

namespace BordismPresentation.ModularFunctor

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {S S' : DecoratedSurface C} {W : BordismB S.surface S'.surface}

/-- **A closed expression in a chart is a graph without free ends**, with the figure of its
column and lying in the image of the chart. -/
theorem exists_chartGraph {χ : ℝ × ℝ × ℝ → W.carrier} {U : Set (ℝ × ℝ × ℝ)} (hU : IsOpen U)
    (hcol : column ⊆ U) (hs : ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ χ U) (hi : InjOn χ U)
    (ho : ∀ p ∈ U, (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation).PreservesAt
      W.orientation χ p)
    (E : RibbonDiagramB C FreeMonoidalCategory.unit FreeMonoidalCategory.unit) :
    ∃ K : CobordismGraph (S := S.unmarked) (S' := S'.unmarked) W,
      K.figure = Figure.image (𝓡∂ (2 + 1)) χ (columnFigure E) ∧
        ∀ h, ∀ p ∈ K.nhd, ∃ c ∈ U, K.chart h p = χ c := by
  obtain ⟨D, hD⟩ := RibbonDiagramB.isDrawn E
  have hcube : ∀ {p : ℝ × ℝ × ℝ}, p ∈ openCube → p ∈ U := fun {p} hp =>
    hcol ⟨⟨Ioo_subset_Icc_self hp.1.1, Ioo_subset_Icc_self hp.1.2⟩, by linarith [hp.2.1],
      by linarith [hp.2.2]⟩
  have hopen : ∀ {p}, p ∈ D.support → p ∈ openCube := fun hp => by
    rcases DGGPR.mem_openCube_or_face D hp with h | ⟨top, a, ha, -⟩
    · exact h
    · cases top <;> exact ha.elim
  let K : CobordismGraph (S := S.unmarked) (S' := S'.unmarked) W :=
    { bottom := RibbonDiagramB.boundary
        (FreeMonoidalCategory.unit : FreeMonoidalCategory (C × Bool))
      top := RibbonDiagramB.boundary (FreeMonoidalCategory.unit : FreeMonoidalCategory (C × Bool))
      diagram := D
      nhd := U
      chart := fun _ => χ
      isOpen_nhd := hU
      support_subset_nhd := fun p hp => hcube hp.2
      contMDiffOn_chart := fun _ => hs
      injOn_chart := fun _ => hi
      preservesAt_chart := fun _ => ho
      bottom_end := fun a ha => ha.elim
      marks_bottom := fun p hp => hp.elim
      top_end := fun a ha => ha.elim
      marks_top := fun p hp => hp.elim }
  have hne : U.Nonempty := ⟨(1 / 2, 1 / 2, 1 / 2), hcube
    ⟨⟨⟨by norm_num, by norm_num⟩, by norm_num, by norm_num⟩, by norm_num, by norm_num⟩⟩
  have hrows : ∀ T : Set ℝ, rowLines (FreeMonoidalCategory.unit : FreeMonoidalCategory (C × Bool))
      (fun a _ => a) T = ∅ := fun T => eq_empty_iff_forall_notMem.2 fun z hz => by
    obtain ⟨a, ha, -⟩ := mem_rowLines_straight.1 hz
    exact ha
  have hcf : (columnFigure E).1 = D.figure.1 := by
    rw [columnFigure_fst, hrows, empty_union, hD]
  refine ⟨K, Prod.ext (Set.ext fun z => ?_) (Set.ext fun z => ?_),
    fun _ p hp => ⟨p, hp, rfl⟩⟩
  · rw [K.mem_figure_fst_iff]
    constructor
    · rintro ⟨-, w, hw, -, rfl⟩
      exact ⟨w, hcf.ge hw, rfl⟩
    · rintro ⟨w, hw, rfl⟩
      have hw' : w ∈ D.figure.1 := hcf.le hw
      refine ⟨hne, w, hw', hopen ?_, rfl⟩
      obtain ⟨r, s, hs', a, -, b, -, c, rfl⟩ := hw'
      exact D.strand_mem_support r hs'
  · rw [K.mem_figure_snd_iff]
    show (∃ h, ∃ w ∈ D.figure.2, _) ↔ ∃ w ∈ E.figure.2, _
    rw [hD]
    exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨hne, h⟩⟩

end BordismPresentation.ModularFunctor

end
