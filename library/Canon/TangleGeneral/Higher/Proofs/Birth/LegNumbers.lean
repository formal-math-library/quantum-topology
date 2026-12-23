import Canon.TangleGeneral.Higher.Proofs.Birth.AcrossMargin
import Canon.TangleGeneral.Higher.Proofs.Birth.CrossMargin
import Canon.TangleGeneral.Higher.Proofs.Birth.LegSetting
import Canon.TangleGeneral.Higher.Proofs.Birth.NaturalMargins
import Canon.TangleGeneral.Higher.Proofs.Birth.RowGap

/-!
# The numbers of a new leg

On the families reached by a first map one natural choice is made of the numbers of a new leg, in
their order: the gap kept by the axis from the intervals, the bound of the horizontal coordinates,
the size of rows and last time near the axis, the rate of the narrowed rows with the size of the
rows to keep and the variation left to the axis, and the flattening.  The size keeps the
horizontal coordinates within the bound, has steep sides and no vertical vector; the flattening is
steep on rows and sides, brings the last time within the size and meets any further margins closed
upwards.

## Main definitions

* `TangleGeneral.Higher.gapMargins`, `rateMargins`: the gaps and rates, as margins.
* `TangleGeneral.Higher.legEps`, `legNear`, `legRate`, `legRowSize`, `legVariation`: the numbers
  before the flattening.
* `TangleGeneral.Higher.flatteningMargins`, `legFlattening`: the flattening.

## Main results

* `TangleGeneral.Higher.legNear_spec`: what the size gives.
* `TangleGeneral.Higher.legRate_spec`: the narrowed rows are near and keep their size.
* `TangleGeneral.Higher.legFlattening_spec`: what the flattening gives.
-/

open CategoryTheory Opposite Set HigherBord HigherTangle
open TangleGeneral.Generation.OpenCurve (simplexPoint simplexPoint_val contDiff_simplexPoint_val)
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

/-- **The gaps kept over the span, as margins.** -/
def gapMargins : SmoothMargins (Z : SSet) ℝ where
  Allows _ z s g := IsRowGap (reachedFamily r z).toPBordSimplex ((spanStart r hfold hn).value z)
    ((spanEnd r hfold hn).value z) s g
  map_iff L L' f z s g := by
    rw [show reachedFamily r ((Z : SSet).map f z) =
      (reachedFamily r z).spatial f.unop.toOrderHom from
        ConcreteCategory.congr_hom (r.naturality f) z]
    exact isRowGap_map (σ := (reachedFamily r z).toPBordSimplex) rfl rfl
      ((spanStart r hfold hn).value_map f z s) ((spanEnd r hfold hn).value_map f z s)
  isOpen _ z := isOpen_setOf_isRowGap hn (hcharts z) ((spanStart r hfold hn).value z).continuous
    ((spanEnd r hfold hn).value z).continuous (span_subset_foldSet r hfold hn z)
    (spanStart_le_spanEnd r hfold hn z)
  convex _ _ _ := convex_setOf_isRowGap
  exists_allows _ z _ := exists_isRowGap hn (hcharts z) ((spanStart r hfold hn).value z).continuous
    ((spanEnd r hfold hn).value z).continuous (span_subset_foldSet r hfold hn z)
    (spanStart_le_spanEnd r hfold hn z)

/-- The chosen gap. -/
def rowGapValue : NaturalFunction (Z : SSet) :=
  NaturalFunction.choice (gapMargins r hfold hn hcharts)

/-- It is positive. -/
theorem rowGapValue_pos ⦃L : SimplexCategoryᵒᵖ⦄ (z : (Z : SSet).obj L)
    (s : ExtSimplex L.unop.len) : 0 < (rowGapValue r hfold hn hcharts).value z s :=
  ((gapMargins r hfold hn hcharts).allows_choice z s).1

/-- **The rates small against the chosen gap and a bound, as margins.** -/
def rateMargins (ρ : NaturalFunction (Z : SSet))
    (hρ : ∀ ⦃L⦄ (z : (Z : SSet).obj L) s, 0 < ρ.value z s) : SmoothMargins (Z : SSet) ℝ where
  Allows _ z s R := IsRowRate p (reachedFamily r z).I ((rowGapValue r hfold hn hcharts).value z s)
    (ρ.value z s) s R
  map_iff L L' f z s R := by
    rw [show reachedFamily r ((Z : SSet).map f z) =
      (reachedFamily r z).spatial f.unop.toOrderHom from
        ConcreteCategory.congr_hom (r.naturality f) z,
      (rowGapValue r hfold hn hcharts).value_map, ρ.value_map]
    rfl
  isOpen _ z := isOpen_setOf_isRowRate ((rowGapValue r hfold hn hcharts).value z).continuous
    (ρ.value z).continuous
  convex _ _ _ := convex_setOf_isRowRate
  exists_allows _ z s := exists_isRowRate (rowGapValue_pos r hfold hn hcharts z s) (hρ z s)

/-- The chosen rate. -/
def rowRateValue (ρ : NaturalFunction (Z : SSet))
    (hρ : ∀ ⦃L⦄ (z : (Z : SSet).obj L) s, 0 < ρ.value z s) : NaturalFunction (Z : SSet) :=
  NaturalFunction.choice (rateMargins r hfold hn hcharts ρ hρ)

/-- The bound of the horizontal coordinates from those of the axis: a quarter of the gap. -/
def legEps : NaturalFunction (Z : SSet) :=
  NaturalFunction.map₂ (fun g _ ↦ g / 4) (continuous_fst.div_const 4)
    (rowGapValue r hfold hn hcharts) (rowGapValue r hfold hn hcharts)

/-- It is positive. -/
theorem legEps_pos ⦃L : SimplexCategoryᵒᵖ⦄ (z : (Z : SSet).obj L) (s : ExtSimplex L.unop.len) :
    0 < (legEps r hfold hn hcharts).value z s :=
  div_pos (rowGapValue_pos r hfold hn hcharts z s) (by norm_num)

/-- The span of the setting lies in the fold. -/
theorem uIcc_legSetting_subset ⦃L : SimplexCategoryᵒᵖ⦄ (z : (Z : SSet).obj L)
    (s : ExtSimplex L.unop.len) :
    uIcc ((legSetting r hfold hn hcharts).lo.value z s)
        ((legSetting r hfold hn hcharts).hi.value z s) ⊆
      foldSet ((legSetting r hfold hn hcharts).family z) s :=
  (uIcc_of_le (spanStart_le_spanEnd r hfold hn z s)).trans_subset
    (span_subset_foldSet r hfold hn z s)

/-- The size of rows and last time near the axis: the smallest of the chosen sizes with no
vertical vector, narrow across and steep on the sides. -/
def legNear : NaturalFunction (Z : SSet) :=
  NaturalFunction.map₂ min (continuous_fst.min continuous_snd)
    (NaturalFunction.choice ((legSetting r hfold hn hcharts).nearMargins hn))
    (NaturalFunction.map₂ min (continuous_fst.min continuous_snd)
      (NaturalFunction.choice ((legSetting r hfold hn hcharts).crossMargins
        (legEps r hfold hn hcharts) hn (uIcc_legSetting_subset r hfold hn hcharts)
        (legEps_pos r hfold hn hcharts)))
      (NaturalFunction.choice ((legSetting r hfold hn hcharts).sideMargins
        (legEps r hfold hn hcharts) (legEps_pos r hfold hn hcharts))))

/-- **What the size gives.** -/
theorem legNear_spec ⦃L : SimplexCategoryᵒᵖ⦄ (z : (Z : SSet).obj L) (s : ExtSimplex L.unop.len) :
    let S := legSetting r hfold hn hcharts
    let ρ := (legNear r hfold hn hcharts).value z s
    0 < ρ ∧ IsFreeNearAxis p (S.family z) (S.core z) s ρ ∧
      IsCrossNarrow p (S.family z) (S.core z) s (S.lo.value z s) (S.hi.value z s)
        ((legEps r hfold hn hcharts).value z s) ρ ∧
      S.HasSides (legEps r hfold hn hcharts) z s ρ := by
  set S := legSetting r hfold hn hcharts
  intro S' ρ
  obtain ⟨ha, hfree⟩ := (S.nearMargins hn).allows_choice z s
  have hc := (S.crossMargins (legEps r hfold hn hcharts) hn (uIcc_legSetting_subset r hfold hn
    hcharts) (legEps_pos r hfold hn hcharts)).allows_choice z s
  have hs := (S.sideMargins (legEps r hfold hn hcharts)
    (legEps_pos r hfold hn hcharts)).allows_choice z s
  have hρ : 0 < ρ := lt_min ha (lt_min hc.1 hs.1)
  exact ⟨hρ, hfree.anti (min_le_left _ _),
    hc.anti hρ ((min_le_right _ _).trans (min_le_left _ _)),
    SteepSetting.HasSides.anti hs hρ ((min_le_right _ _).trans (min_le_right _ _))⟩

/-- Half the size, which bounds the narrowed rows. -/
def legHalfNear : NaturalFunction (Z : SSet) :=
  NaturalFunction.map₂ (fun ρ _ ↦ ρ / 2) (continuous_fst.div_const 2)
    (legNear r hfold hn hcharts) (legNear r hfold hn hcharts)

/-- It is positive. -/
theorem legHalfNear_pos ⦃L : SimplexCategoryᵒᵖ⦄ (z : (Z : SSet).obj L)
    (s : ExtSimplex L.unop.len) : 0 < (legHalfNear r hfold hn hcharts).value z s :=
  half_pos (legNear_spec r hfold hn hcharts z s).1

/-- The rate of the narrowed rows. -/
def legRate : NaturalFunction (Z : SSet) :=
  rowRateValue r hfold hn hcharts (legHalfNear r hfold hn hcharts)
    (legHalfNear_pos r hfold hn hcharts)

/-- The size of the rows to keep: half the narrowed gap. -/
def legRowSize : NaturalFunction (Z : SSet) :=
  NaturalFunction.map₂ (fun R g ↦ R * g / 2) (continuous_mul.div_const 2)
    (legRate r hfold hn hcharts) (rowGapValue r hfold hn hcharts)

/-- The variation left to the axis: at most a quarter of the narrowed gap and half the size. -/
def legVariation : NaturalFunction (Z : SSet) :=
  NaturalFunction.map₂ min (continuous_fst.min continuous_snd)
    (NaturalFunction.map₂ (fun R g ↦ R * g / 4) (continuous_mul.div_const 4)
      (legRate r hfold hn hcharts) (rowGapValue r hfold hn hcharts))
    (legHalfNear r hfold hn hcharts)

/-- **The narrowed rows are near and keep their size**: with the variation they are within the
size, and the variation and the size to keep are within the narrowed gap. -/
theorem legRate_spec ⦃L : SimplexCategoryᵒᵖ⦄ (z : (Z : SSet).obj L) (s : ExtSimplex L.unop.len) :
    let R := (legRate r hfold hn hcharts).value z s
    let g := (rowGapValue r hfold hn hcharts).value z s
    let δ := (legRowSize r hfold hn hcharts).value z s
    let e := (legVariation r hfold hn hcharts).value z s
    R ∈ Ioo (0 : ℝ) 1 ∧ 0 < δ ∧ 0 < e ∧ e + δ ≤ R * g ∧ e ≤ g / 4 ∧
      ∀ i, IsNarrowRow k n p i → R * (((reachedFamily r z).I i).b (Fin.last _) s -
        ((reachedFamily r z).I i).a 0 s) + e < (legNear r hfold hn hcharts).value z s := by
  intro R g δ e
  have hg : 0 < g := rowGapValue_pos r hfold hn hcharts z s
  obtain ⟨hR, hlen⟩ : IsRowRate p (reachedFamily r z).I g
      ((legHalfNear r hfold hn hcharts).value z s) s R :=
    (rateMargins r hfold hn hcharts (legHalfNear r hfold hn hcharts)
      (legHalfNear_pos r hfold hn hcharts)).allows_choice z s
  have he₁ : e ≤ R * g / 4 := min_le_left _ _
  have he₂ : e ≤ (legNear r hfold hn hcharts).value z s / 2 := min_le_right _ _
  have hRg : 0 < R * g := mul_pos hR.1 hg
  refine ⟨hR, half_pos hRg,
    lt_min (div_pos hRg (by norm_num)) (legHalfNear_pos r hfold hn hcharts z s),
    ?_, ?_, fun i hi ↦ ?_⟩
  · have : δ = R * g / 2 := rfl
    linarith
  · nlinarith [hR.2]
  · have : R * _ < (legNear r hfold hn hcharts).value z s / 2 :=
      (hlen i hi).trans_le (min_le_right _ _)
    linarith

/-- Twice the width over the size: a flattening above it brings the last time within half of
the size. -/
def legLeast : NaturalFunction (Z : SSet) where
  value _ z := ⟨fun s ↦ 2 * (legSetting r hfold hn hcharts).width.value z s /
      (legNear r hfold hn hcharts).value z s,
    (continuous_const.mul ((legSetting r hfold hn hcharts).width.value z).continuous).div
      ((legNear r hfold hn hcharts).value z).continuous
      fun s ↦ (legNear_spec r hfold hn hcharts z s).1.ne'⟩
  value_map _ _ f z s :=
    congrArg₂ (fun a b ↦ 2 * a / b) ((legSetting r hfold hn hcharts).width.value_map f z s)
      ((legNear r hfold hn hcharts).value_map f z s)

/-- The margins of the flattening asked by the numbers alone. -/
def steepFlatMargins : SmoothMargins (Z : SSet) ℝ :=
  ((legSetting r hfold hn hcharts).steepMargins (legEps r hfold hn hcharts)
    (legRowSize r hfold hn hcharts) (legNear r hfold hn hcharts)
    (fun _ z s ↦ (legRate_spec r hfold hn hcharts z s).2.1)
    fun _ z s ↦ (legNear_spec r hfold hn hcharts z s).2.2.2).andAbove
      (aboveMargins (legLeast r hfold hn hcharts))
      (fun _ z s ↦ (legSetting r hfold hn hcharts).isUpperSet_hasSteep _ _ _ z s)
      fun _ z s ↦ isUpperSet_aboveMargins _ z s

variable (flat : SmoothMargins (Z : SSet) ℝ)
  (hflat : ∀ ⦃L⦄ (z : (Z : SSet).obj L) s, IsUpperSet {Λ | flat.Allows z s Λ})

/-- **The margins of the flattening**, with further ones closed upwards. -/
def flatteningMargins : SmoothMargins (Z : SSet) ℝ :=
  (steepFlatMargins r hfold hn hcharts).andAbove flat
    (fun _ z s ↦ isUpperSet_andAbove _ _ _ _ z s) hflat

/-- **The flattening**, read at all vectors. -/
def legFlattening {L : SimplexCategoryᵒᵖ} (z : (Z : SSet).obj L)
    (y : Fin (L.unop.len + 1) → ℝ) : ℝ :=
  (flatteningMargins r hfold hn hcharts flat hflat).choice z (simplexPoint y)

/-- It is smooth. -/
theorem contDiff_legFlattening {L : SimplexCategoryᵒᵖ} (z : (Z : SSet).obj L) :
    ContDiff ℝ ∞ (legFlattening r hfold hn hcharts flat hflat z) := by
  obtain ⟨G, hG, he⟩ := (flatteningMargins r hfold hn hcharts flat hflat).isSmooth_choice z
  rw [show legFlattening r hfold hn hcharts flat hflat z = fun y ↦ G (simplexPoint y).1 from
    funext fun y ↦ (he _).symm]
  exact hG.comp contDiff_simplexPoint_val

/-- It is natural. -/
theorem legFlattening_map {L L' : SimplexCategoryᵒᵖ} (f : L ⟶ L') (z : (Z : SSet).obj L)
    (s : ExtSimplex L'.unop.len) :
    legFlattening r hfold hn hcharts flat hflat ((Z : SSet).map f z) s.1 =
      legFlattening r hfold hn hcharts flat hflat z (ExtSimplex.map f.unop.toOrderHom s).1 := by
  simp only [legFlattening, simplexPoint_val]
  exact (flatteningMargins r hfold hn hcharts flat hflat).choice_map f z s

/-- **What the flattening gives**: it is positive, steep on rows and sides, brings the last time
within half the size and has the further margins. -/
theorem legFlattening_spec {L : SimplexCategoryᵒᵖ} (z : (Z : SSet).obj L)
    (y : Fin (L.unop.len + 1) → ℝ) :
    let S := legSetting r hfold hn hcharts
    let s := simplexPoint y
    let Λ := legFlattening r hfold hn hcharts flat hflat z y
    0 < Λ ∧
      S.HasSteep (legEps r hfold hn hcharts) (legRowSize r hfold hn hcharts)
        (legNear r hfold hn hcharts) z s Λ ∧
      2 * S.width.value z s < (1 + Λ) * (legNear r hfold hn hcharts).value z s ∧
      flat.Allows z s Λ := by
  intro S s Λ
  obtain ⟨⟨hsteep, hleast⟩, hf⟩ :
      (S.HasSteep (legEps r hfold hn hcharts) (legRowSize r hfold hn hcharts)
        (legNear r hfold hn hcharts) z s Λ ∧
          (legLeast r hfold hn hcharts).value z s < Λ) ∧ flat.Allows z s Λ :=
    (flatteningMargins r hfold hn hcharts flat hflat).allows_choice z s
  have hρ := (legNear_spec r hfold hn hcharts z s).1
  obtain ⟨W₀, dom, φ, F, sh, -, -, -, hrows, -⟩ := id hsteep
  refine ⟨hrows.1, hsteep, ?_, hf⟩
  have := (div_lt_iff₀ hρ).1 hleast
  nlinarith

end TangleGeneral.Higher
