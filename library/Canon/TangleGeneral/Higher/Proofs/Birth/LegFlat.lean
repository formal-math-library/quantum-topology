import Canon.TangleGeneral.Higher.Proofs.Birth.LegAxisMargins
import Canon.TangleGeneral.Higher.Proofs.Birth.MarkMargins
import Canon.TangleGeneral.Higher.Proofs.Birth.StraightDelta

/-!
# The further margins of the magnification of a new leg

Where the members reached by the first map have charts with their data along the axis in the
condition, second derivative zero is allowed with the marks at the inflections, so magnifications
over which those up to the bound of the straight move are allowed on the segments from these marks
to smooth ones are margins closed upwards.  Together with those of the contraction along the axis
and those of the straight move they are the further margins asked of the flattening of the leg.

## Main definitions

* `TangleGeneral.Higher.legMarkMargins`: the magnifications of moving the marks.
* `TangleGeneral.Higher.legFlat`: **the further margins of a new leg.**

## Main results

* `TangleGeneral.Higher.isUpperSet_legFlat`: they are closed upwards.
* `TangleGeneral.Higher.legFlat_spec`: **what they allow.**
-/

open CategoryTheory Opposite Set HigherBord HigherTangle CobordismGeneral
open TangleGeneral.Labels (LabelledSimplex pathStart Labelled)
open TangleGeneral.Continuous
open scoped ContDiff

attribute [local instance] RealGrassmannian.topology

noncomputable section

-- The third derivative is valued in a space of iterated linear maps, as in Mathlib's default.
set_option maxSynthPendingDepth 3

namespace TangleGeneral.Higher

/-- **Zero is allowed with the mark at a centre** where a chart of the member has its data along
the axis in the condition. -/
theorem mem_markValueSet_foldCentreMark {k n l : ℕ} {p : Fin (n + 1)} {K : Fin (k + (n + 1)) → ℕ}
    {X : Type} [TopologicalSpace X] {π : C(X, Plane k (n + 1))}
    {Q : CriticalData (n + 1) (FramedLabel (k + n) n) → Prop}
    {σ : LabelledSimplex (r := 0) (e := k) (n := n + 1) (pathStart (markProj π (Mark k n))) K l}
    (hn : 1 ≤ n) {s : ExtSimplex l}
    (hform : ∃ dom φ F sh, IsBirthChart (l := 0) p (memberOverPoint σ.M s) dom φ F sh ∧
      HasMemberAxisData p Q (simplexMembers σ s) dom φ F)
    (hc : HasMemberCharts σ.toPBordSimplex p) {ζ : ExtSimplex l → ℝ} (hζ : Continuous ζ)
    (hmem : ∀ t, ζ t ∈ foldSet σ.toPBordSimplex t) :
    (((s, ζ s), 0), foldCentreMark hn hc hζ hmem s) ∈ markValueSet p Q σ.toPBordSimplex := by
  obtain ⟨dom, φ, F, sh, h, hdata⟩ := hform
  have hX := (mem_foldSet_iff hn h).1 (hmem s)
  obtain ⟨z, hz⟩ : ∃ z, (simplexMembers σ s).label
      ((0 : ℕ → ℝ), φ (Pi.single p (ζ s), pointParam)) = some z :=
    ⟨_, label_simplexMembers_of_mem σ ((mem_union_simplexMembers_iff σ).2
      ⟨rfl, (h.mem_iff _ (ExtSimplex.vertex 0)).2 ⟨_, hX, rfl⟩⟩)⟩
  exact mem_markValueSet_zero (W₀ := univ) isOpen_univ (by simpa using h) hX
    (value_label_foldCentre hn hc hζ hmem h hX hz ▸ hdata _ hX z hz)

variable {k n : ℕ} {p : Fin (n + 1)} {X : Type} [TopologicalSpace X]
  {π : C(X, Plane k (n + 1))} {d : (Fin (k + (n + 1)) → SimplexCategory)ᵒᵖ}
  {Z : ((Labelled (r := 0) (e := k) (n := n + 1)
    (pathStart (markProj π (Mark k n)))).obj d).Subcomplex}
  (r : (Z : SSet) ⟶
    (Labelled (r := 0) (e := k) (n := n + 1) (pathStart (markProj π (Mark k n)))).obj d)
  (hfold : ∀ {L : SimplexCategoryᵒᵖ} (z : (Z : SSet).obj L),
    Nonempty (FoldStar (LabelledSimplex.toPBordSimplex (r.app L z))))
  (hn : 0 < n)
  (hcharts : ∀ {L : SimplexCategoryᵒᵖ} (z : (Z : SSet).obj L),
    HasMemberCharts (LabelledSimplex.toPBordSimplex (r.app L z)) p)
  (hdown : ∀ ⦃L : SimplexCategoryᵒᵖ⦄ (z : (Z : SSet).obj L) (s : ExtSimplex L.unop.len),
    ∃ Y ∈ Icc ((innerStart r hfold).value z s) ((innerEnd r hfold).value z s),
      deriv (fun W ↦ foldValue (reachedFamily r z).toPBordSimplex (W, s)) Y < 0)
  {Q : CriticalData (n + 1) (FramedLabel (k + n) n) → Prop} (hQ : IsOpenCondition Q)
  (hform : ∀ {L : SimplexCategoryᵒᵖ} (z : (Z : SSet).obj L) (s : ExtSimplex L.unop.len),
    ∃ dom φ F sh,
      IsBirthChart (l := 0) p (memberOverPoint (reachedFamily r z).M s) dom φ F sh ∧
      HasMemberAxisData p Q (simplexMembers (reachedFamily r z) s) dom φ F)

/-- The inflection lies in the fold. -/
theorem legInflection_mem_foldSet ⦃L : SimplexCategoryᵒᵖ⦄ (z : (Z : SSet).obj L)
    (s : ExtSimplex L.unop.len) :
    (legInflection r hfold hn hcharts hdown).value z s ∈
      foldSet (reachedFamily r z).toPBordSimplex s := by
  obtain ⟨e, -, h⟩ := inflection_spec r hfold hn hcharts hdown z s
  exact (e ▸ h.1 : foldInflection _ s ∈ _)

include hform in
/-- Zero is allowed with the marks at the inflections. -/
theorem legInflection_mem_markValueSet ⦃L : SimplexCategoryᵒᵖ⦄ (z : (Z : SSet).obj L)
    (s : ExtSimplex L.unop.len) :
    (((s, (legInflection r hfold hn hcharts hdown).value z s), 0),
      foldCentreMark hn (hcharts z) ((legInflection r hfold hn hcharts hdown).value z).continuous
        (legInflection_mem_foldSet r hfold hn hcharts hdown z) s) ∈
      markValueSet p Q (reachedFamily r z).toPBordSimplex :=
  mem_markValueSet_foldCentreMark hn (hform z s) _ _ _

/-- **The magnifications of moving the marks at the inflections**: with them second derivatives up
to the bound of the straight move are allowed on the way to smooth marks. -/
def legMarkMargins : SmoothMargins (Z : SSet) ℝ :=
  segmentMargins hn (fun _ z ↦ reachedFamily r z)
    (fun _ _ f z ↦ ConcreteCategory.congr_hom (r.naturality f) z) (fun _ z ↦ hcharts z)
    (legInflection r hfold hn hcharts hdown).value
    (legInflection r hfold hn hcharts hdown).value_map
    (legInflection_mem_foldSet r hfold hn hcharts hdown) hQ
    (legInflection_mem_markValueSet r hfold hn hcharts hdown hform)
    (legStraightBound r hfold hn hcharts hdown)

variable (straight : SmoothMargins (Z : SSet) ℝ)
  (hstraight : ∀ ⦃L⦄ (z : (Z : SSet).obj L) s, IsUpperSet {Λ | straight.Allows z s Λ})

/-- **The further margins of a new leg**: those of the contraction along the axis, of moving the
marks and of the straight move. -/
def legFlat : SmoothMargins (Z : SSet) ℝ :=
  ((legAxisMargins r hfold hn hcharts hdown hQ hform).andAbove
      (legMarkMargins r hfold hn hcharts hdown hQ hform)
      (fun _ z s ↦ isUpperSet_legAxisMargins r hfold hn hcharts hdown hQ hform z s)
      fun _ _ _ ↦ isUpperSet_segmentMargins _ _ _ _ _ _ _ _ _ _).andAbove straight
    (fun _ z s ↦ isUpperSet_andAbove _ _ _ _ z s) hstraight

/-- **They are closed upwards.** -/
theorem isUpperSet_legFlat ⦃L : SimplexCategoryᵒᵖ⦄ (z : (Z : SSet).obj L)
    (s : ExtSimplex L.unop.len) :
    IsUpperSet {Λ | (legFlat r hfold hn hcharts hdown hQ hform straight hstraight).Allows z s Λ} :=
  isUpperSet_andAbove _ _ _ _ z s

/-- **What they allow**: what the contraction along the axis asks, what moving the marks asks and
what the straight move asks. -/
theorem legFlat_spec ⦃L : SimplexCategoryᵒᵖ⦄ (z : (Z : SSet).obj L) (s : ExtSimplex L.unop.len)
    (Λ : ℝ) (hΛ : (legFlat r hfold hn hcharts hdown hQ hform straight hstraight).Allows z s Λ) :
    (legAxisMargins r hfold hn hcharts hdown hQ hform).Allows z s Λ ∧
      (legMarkMargins r hfold hn hcharts hdown hQ hform).Allows z s Λ ∧
      straight.Allows z s Λ :=
  ⟨hΛ.1.1, hΛ.1.2, hΛ.2⟩

end TangleGeneral.Higher
