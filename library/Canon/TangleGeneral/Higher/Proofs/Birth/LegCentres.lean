import Canon.TangleGeneral.Higher.Proofs.Birth.LegWidth

/-!
# The centres of a new leg, at all vectors

The centre of the contraction along the axis is the inflection, read at all vectors, and the
centres of the narrowed rows are the point of the fold there.  Both and the rate are smooth and
natural in the families, as the deformations which use them ask.

## Main results

* `TangleGeneral.Higher.contDiff_legInflection`, `legInflection_pushforward`: the inflection.
* `TangleGeneral.Higher.isSmooth_legCentre`, `legCentre_map`: the centres of the rows.
* `TangleGeneral.Higher.isSmooth_legRate`: the rate.
* `TangleGeneral.Higher.legCentre_gap`: the centres keep the gap from the intervals of the rows.
-/

open CategoryTheory Opposite Set HigherBord HigherTangle
open TangleGeneral.Labels (LabelledSimplex pathStart Labelled)
open TangleGeneral.Continuous (Plane markProj)
open scoped ContDiff

attribute [local instance] RealGrassmannian.topology

noncomputable section

namespace TangleGeneral.Higher

variable {k n : ℕ} {p : Fin (n + 1)} {V X : Type} [TopologicalSpace V] [TopologicalSpace X]
  {π : C(X, Plane k (n + 1))} {d : (Fin (k + (n + 1)) → SimplexCategory)ᵒᵖ}
  {Z : ((Labelled (r := 0) (e := k) (n := n + 1) (pathStart (markProj π V))).obj d).Subcomplex}
  (r : (Z : SSet) ⟶ (Labelled (r := 0) (e := k) (n := n + 1) (pathStart (markProj π V))).obj d)
  (hfold : ∀ {L : SimplexCategoryᵒᵖ} (z : (Z : SSet).obj L),
    Nonempty (FoldStar (LabelledSimplex.toPBordSimplex (r.app L z))))
  (hn : 0 < n)
  (hcharts : ∀ {L : SimplexCategoryᵒᵖ} (z : (Z : SSet).obj L),
    HasMemberCharts (LabelledSimplex.toPBordSimplex (r.app L z)) p)
  (hdown : ∀ ⦃L : SimplexCategoryᵒᵖ⦄ (z : (Z : SSet).obj L) (s : ExtSimplex L.unop.len),
    ∃ Y ∈ Icc ((innerStart r hfold).value z s) ((innerEnd r hfold).value z s),
      deriv (fun W ↦ foldValue (reachedFamily r z).toPBordSimplex (W, s)) Y < 0)

/-- The inflection is smooth at all vectors. -/
theorem contDiff_legInflection {L : SimplexCategoryᵒᵖ} (z : (Z : SSet).obj L) :
    ContDiff ℝ ∞ (pointValue ((legInflection r hfold hn hcharts hdown).value z)) :=
  contDiff_pointValue ((hcharts z).isSmooth_foldInflection hn fun s ↦
    ⟨_, (inflection_spec r hfold hn hcharts hdown z s).2.2⟩)

/-- It commutes with the maps of vertices. -/
theorem legInflection_pushforward {L L' : SimplexCategoryᵒᵖ} (f : L ⟶ L')
    (z : (Z : SSet).obj L) (s : ExtSimplex L'.unop.len) :
    pointValue ((legInflection r hfold hn hcharts hdown).value ((Z : SSet).map f z)) s.1 =
      pointValue ((legInflection r hfold hn hcharts hdown).value z)
        (ExtSimplex.pushforward f.unop.toOrderHom s.1) := by
  rw [show ExtSimplex.pushforward f.unop.toOrderHom s.1 =
    (ExtSimplex.map f.unop.toOrderHom s).1 from rfl, pointValue_val, pointValue_val]
  exact (legInflection r hfold hn hcharts hdown).value_map f z s

/-- The centres of the rows are smooth. -/
theorem isSmooth_legCentre {L : SimplexCategoryᵒᵖ} (z : (Z : SSet).obj L)
    (i : Fin (k + (n + 1))) :
    ExtSimplex.IsSmooth fun s ↦ legCentre r hfold hn hcharts hdown z s i := by
  obtain ⟨G, hG, he⟩ := (hcharts z).isSmooth_foldPoint_inflection hn fun s ↦
    ⟨_, (inflection_spec r hfold hn hcharts hdown z s).2.2⟩
  exact ⟨fun y ↦ G y i, (contDiff_apply ℝ ℝ i).comp hG, fun s ↦ congrFun (he s) i⟩

/-- They commute with the maps of vertices. -/
theorem legCentre_map {L L' : SimplexCategoryᵒᵖ} (f : L ⟶ L') (z : (Z : SSet).obj L)
    (s : ExtSimplex L'.unop.len) :
    legCentre r hfold hn hcharts hdown ((Z : SSet).map f z) s =
      legCentre r hfold hn hcharts hdown z (ExtSimplex.map f.unop.toOrderHom s) := by
  have hσ : reachedFamily r ((Z : SSet).map f z) =
      (reachedFamily r z).spatial f.unop.toOrderHom :=
    ConcreteCategory.congr_hom (r.naturality f) z
  simp only [legCentre, (legInflection r hfold hn hcharts hdown).value_map]
  exact foldPoint_map (σ := (reachedFamily r z).toPBordSimplex) (f := f.unop.toOrderHom)
    (by rw [hσ]; rfl)

/-- The rate is smooth. -/
theorem isSmooth_legRate {L : SimplexCategoryᵒᵖ} (z : (Z : SSet).obj L) :
    ExtSimplex.IsSmooth ((legRate r hfold hn hcharts).value z) :=
  (rateMargins r hfold hn hcharts (legHalfNear r hfold hn hcharts)
    (legHalfNear_pos r hfold hn hcharts)).isSmooth_choice z

/-- **The centres keep the gap** from the intervals of the directions before the last time, on one
side of each and between the outer ones. -/
theorem legCentre_gap {L : SimplexCategoryᵒᵖ} (z : (Z : SSet).obj L) (s : ExtSimplex L.unop.len)
    {i : Fin (k + (n + 1))} (hi : i ≠ Fin.last (k + n)) :
    let c := legCentre r hfold hn hcharts hdown z s i
    let g := (rowGapValue r hfold hn hcharts).value z s
    (((reachedFamily r z).I i).b 0 s + g ≤ c ∧
        c + g ≤ ((reachedFamily r z).I i).a (Fin.last _) s) ∧
      ∀ j, c + g ≤ ((reachedFamily r z).I i).a j s ∨ ((reachedFamily r z).I i).b j s + g ≤ c := by
  intro c g
  obtain ⟨-, -, hlo, hhi⟩ := span_eq r hfold hn z s
  obtain ⟨hinfl, hmem, -⟩ := inflection_spec r hfold hn hcharts hdown z s
  have hX : (legInflection r hfold hn hcharts hdown).value z s ∈
      Icc ((spanStart r hfold hn).value z s) ((spanEnd r hfold hn).value z s) := by
    show foldInflection _ s ∈ _
    rw [hinfl]
    exact ⟨(hlo.trans hmem.1).le, (hmem.2.trans hhi).le⟩
  have hgap : IsRowGap (reachedFamily r z).toPBordSimplex ((spanStart r hfold hn).value z)
      ((spanEnd r hfold hn).value z) s g := (gapMargins r hfold hn hcharts).allows_choice z s
  obtain ⟨h₁, h₂⟩ := hgap.outer (span_subset_foldSet r hfold hn z s) hX hi
  exact ⟨⟨h₁.le, h₂.le⟩, fun j ↦ (hgap.2 _ hX i hi j).imp le_of_lt le_of_lt⟩

end TangleGeneral.Higher
