import Canon.TangleGeneral.Higher.Proofs.Birth.LegCentres
import Canon.TangleGeneral.Higher.Proofs.Birth.LegFlat
import Canon.TangleGeneral.Higher.Proofs.Birth.MarkLeg

/-!
# The marks of a shrunk new leg

Over the inflections the marks of the first families go straight to natural smooth marks near them.
Carried by the shears of flattening and shrinking these are natural smooth marks of the shrunk
families, and where the magnification has the margins of moving the marks the shrunk members allow
on the way to them the second derivatives up to the bound.

## Main definitions

* `TangleGeneral.Higher.legMark`: **the carried marks.**

## Main results

* `TangleGeneral.Higher.legMark_map`, `TangleGeneral.Higher.isSmooth_legMark`: they are natural
  and smooth.
* `TangleGeneral.Higher.legAxisBound_le_legStraightBound`: the bounds compared.
* `TangleGeneral.Higher.hasSegmentValues_shrinkImage`: **they are allowed on the way.**
-/

open CategoryTheory Opposite Set Filter HigherBord HigherTangle CobordismGeneral
open TangleGeneral.Generation.OpenCurve (simplexPoint_val)
open TangleGeneral.Labels (LabelledSimplex pathStart Labelled)
open TangleGeneral.Continuous
open scoped ContDiff Topology

attribute [local instance] RealGrassmannian.topology

noncomputable section

-- The third derivative is valued in a space of iterated linear maps, as in Mathlib's default.
set_option maxSynthPendingDepth 3

namespace TangleGeneral.Higher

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

/-- The bound of the contraction along the axis is within that of the straight move. -/
theorem legAxisBound_le_legStraightBound {L : SimplexCategoryᵒᵖ} (z : (Z : SSet).obj L)
    (s : ExtSimplex L.unop.len) :
    (legAxisBound r hfold hn hcharts hdown).value z s ≤
      (legStraightBound r hfold hn hcharts hdown).value z s := by
  show 24 * levelReach (lastTwoIntervals (reachedFamily r z).I) s.1 /
      (legWidth r hfold hn hcharts hdown).value z s ^ 2 ≤ straightBound _ _
  let W := (legWidth r hfold hn hcharts hdown).value z s
  let D := levelReach (lastTwoIntervals (reachedFamily r z).I) s.1
  have hW : 0 < W := ((legWidthMargins r hfold hn hcharts hdown).allows_choice z s).1
  have hD : 0 < D := (isShrinkRoom_legWidth r hfold hn hcharts hdown z).reach_pos s.1
  calc 24 * D / W ^ 2 = 24 * D / W ^ 3 * W := by field_simp
    _ ≤ straightBound D W := mul_le_mul (le_add_of_nonneg_right (by norm_num))
          (by linarith) hW.le (by positivity)

variable {ι : Type*} [Finite ι] {g : ι → Matrix (Fin (k + n)) (Fin (k + n)) ℝ} {j : ℕ}
  (hformP : ∀ {L : SimplexCategoryᵒᵖ} (z : (Z : SSet).obj L) (s : ExtSimplex L.unop.len),
    ∃ dom φ F sh,
      IsBirthChart (l := 0) p (memberOverPoint (reachedFamily r z).M s) dom φ F sh ∧
      HasMemberAxisData p (IsPairClass g j) (simplexMembers (reachedFamily r z) s) dom φ F)

/-- The smooth marks near those at the inflections. -/
def legCentreMark {L : SimplexCategoryᵒᵖ} (z : (Z : SSet).obj L) :
    C(ExtSimplex L.unop.len, Mark k n) :=
  centreSmoothMark (fam := fun _ z ↦ reachedFamily r z)
    (hfam := fun _ _ f z ↦ ConcreteCategory.congr_hom (r.naturality f) z) (hn := hn)
    (hcharts := fun _ z ↦ hcharts z)
    (centre := fun _ z ↦ (legInflection r hfold hn hcharts hdown).value z)
    (hcentre := fun _ _ f z s ↦ NaturalFunction.value_map _ f z s)
    (hfold := fun _ z ↦ legInflection_mem_foldSet r hfold hn hcharts hdown z)
    (hQ := isOpenCondition_isPairClass g j)
    (hdata := fun _ z ↦ legInflection_mem_markValueSet r hfold hn hcharts hdown hformP z) z

variable (flat : SmoothMargins (Z : SSet) ℝ)
  (hflat : ∀ ⦃L⦄ (z : (Z : SSet).obj L) s, IsUpperSet {Λ | flat.Allows z s Λ})

/-- The slope of the profile less the shift at the inflection. -/
def legSlope {L : SimplexCategoryᵒᵖ} (z : (Z : SSet).obj L) (s : ExtSimplex L.unop.len) : ℝ :=
  deriv (fun W ↦ (hfold z).some.shiftedLevel
    (legShift r hfold hn hcharts hdown flat hflat z) (W, s.1))
    ((legInflection r hfold hn hcharts hdown).value z s)

/-- It is smooth. -/
theorem isSmooth_legSlope {L : SimplexCategoryᵒᵖ} (z : (Z : SSet).obj L) :
    ExtSimplex.IsSmooth (legSlope r hfold hn hcharts hdown flat hflat z) := by
  have hf := (isShiftRoom_legShift r hfold hn hcharts hdown flat hflat z).contDiff_shiftedLevel
  refine ⟨fun w ↦ fderiv ℝ ((hfold z).some.shiftedLevel
      (legShift r hfold hn hcharts hdown flat hflat z))
        (pointValue ((legInflection r hfold hn hcharts hdown).value z) w, w) (1, 0),
    (((hf.fderiv_right (m := ∞) (by exact_mod_cast le_top)).comp
      ((contDiff_legInflection r hfold hn hcharts hdown z).prodMk contDiff_id)).clm_apply
        contDiff_const), fun s ↦ ?_⟩
  simp only [legSlope, pointValue_val]
  exact (((hf.differentiable (by simp)) _).hasFDerivAt.comp_hasDerivAt _
    ((hasDerivAt_id _).prodMk (hasDerivAt_const _ _))).deriv.symm

/-- It is natural. -/
theorem legSlope_map {L L' : SimplexCategoryᵒᵖ} (f : L ⟶ L') (z : (Z : SSet).obj L)
    (s : ExtSimplex L'.unop.len) :
    legSlope r hfold hn hcharts hdown flat hflat ((Z : SSet).map f z) s =
      legSlope r hfold hn hcharts hdown flat hflat z (ExtSimplex.map f.unop.toOrderHom s) := by
  have hset := (reachedProfile_map r hfold f z s).1
  have hval := (reachedProfile_map r hfold f z s).2.1
  let ζ' := (legInflection r hfold hn hcharts hdown).value ((Z : SSet).map f z) s
  have hev : (fun W ↦ (hfold ((Z : SSet).map f z)).some.shiftedLevel
        (legShift r hfold hn hcharts hdown flat hflat ((Z : SSet).map f z)) (W, s.1)) =ᶠ[𝓝 ζ']
      fun W ↦ (hfold z).some.shiftedLevel (legShift r hfold hn hcharts hdown flat hflat z)
        (W, (ExtSimplex.map f.unop.toOrderHom s).1) := by
    have hopen := ((hcharts ((Z : SSet).map f z)).isOpen_foldSet hn).preimage
      (Continuous.prodMk_left s)
    refine eventually_of_mem (hopen.mem_nhds
      (legInflection_mem_foldSet r hfold hn hcharts hdown ((Z : SSet).map f z) s)) fun W hW ↦ ?_
    have hW' : W ∈ (reachedProfile r hfold ((Z : SSet).map f z)).foldSet s :=
      (hfold ((Z : SSet).map f z)).some.mem_foldSet_iff_profile.1 hW
    simp only [FoldStar.shiftedLevel, profileFunction, simplexPoint_val,
      legShift_map r hfold hn hcharts hdown flat hflat f z s hW']
    exact congrArg (· - _) (hval W (hset ▸ hW'))
  exact hev.deriv_eq.trans (congrArg _
    ((legInflection r hfold hn hcharts hdown).value_map f z s))

/-- **The marks of the shrunk leg**: those near the inflections carried by the shears. -/
def legMark {L : SimplexCategoryᵒᵖ} (z : (Z : SSet).obj L) :
    C(ExtSimplex L.unop.len, Mark k n) where
  toFun s := (legCentreMark r hfold hn hcharts hdown hformP z s).pushMatrix
    (flattenShear (legMagnification r hfold hn hcharts hdown flat hflat z s.1)
      (legSlope r hfold hn hcharts hdown flat hflat z s))
  continuous_toFun := by
    obtain ⟨hΛ, hpos⟩ := legMagnification_contDiff_pos r hfold hn hcharts hdown flat hflat z
    obtain ⟨hcov, hprod, hw⟩ := isSmooth_centreSmoothMark (fam := fun _ z ↦ reachedFamily r z)
      (hfam := fun _ _ f z ↦ ConcreteCategory.congr_hom (r.naturality f) z) (hn := hn)
      (hcharts := fun _ z ↦ hcharts z)
      (centre := fun _ z ↦ (legInflection r hfold hn hcharts hdown).value z)
      (hcentre := fun _ _ f z s ↦ NaturalFunction.value_map _ f z s)
      (hfold := fun _ z ↦ legInflection_mem_foldSet r hfold hn hcharts hdown z)
      (hQ := isOpenCondition_isPairClass g j)
      (hdata := fun _ z ↦ legInflection_mem_markValueSet r hfold hn hcharts hdown hformP z) z
    obtain ⟨h₁, h₂⟩ := isSmooth_pushMatrix_flattenShear hn (fun s ↦ (hpos s.1).le)
      ⟨_, hΛ, fun _ ↦ rfl⟩ (isSmooth_legSlope r hfold hn hcharts hdown flat hflat z) hcov hprod
    exact (continuous_pi fun a ↦ continuous_pi fun c ↦ (h₁ a c).continuous).prodMk
      ((Continuous.subtype_mk (continuous_matrix fun a c ↦ (h₂ a c).continuous) _).prodMk
        (continuous_pi fun a ↦ (hw a).continuous))

/-- **They are smooth.** -/
theorem isSmooth_legMark {L : SimplexCategoryᵒᵖ} (z : (Z : SSet).obj L) :
    let b := legMark r hfold hn hcharts hdown hformP flat hflat z
    (∀ a c, ExtSimplex.IsSmooth fun s ↦ (b s).1 a c) ∧
      (∀ a c, ExtSimplex.IsSmooth fun s ↦ (b s).2.1.1 a c) ∧
        ∀ a, ExtSimplex.IsSmooth fun s ↦ (b s).2.2 a := by
  obtain ⟨hcov, hprod, hw⟩ := isSmooth_centreSmoothMark (fam := fun _ z ↦ reachedFamily r z)
    (hfam := fun _ _ f z ↦ ConcreteCategory.congr_hom (r.naturality f) z) (hn := hn)
    (hcharts := fun _ z ↦ hcharts z)
    (centre := fun _ z ↦ (legInflection r hfold hn hcharts hdown).value z)
    (hcentre := fun _ _ f z s ↦ NaturalFunction.value_map _ f z s)
    (hfold := fun _ z ↦ legInflection_mem_foldSet r hfold hn hcharts hdown z)
    (hQ := isOpenCondition_isPairClass g j)
    (hdata := fun _ z ↦ legInflection_mem_markValueSet r hfold hn hcharts hdown hformP z) z
  obtain ⟨hΛ, hpos⟩ := legMagnification_contDiff_pos r hfold hn hcharts hdown flat hflat z
  exact ⟨(isSmooth_pushMatrix_flattenShear hn (fun s ↦ (hpos s.1).le) ⟨_, hΛ, fun _ ↦ rfl⟩
      (isSmooth_legSlope r hfold hn hcharts hdown flat hflat z) hcov hprod).1,
    (isSmooth_pushMatrix_flattenShear hn (fun s ↦ (hpos s.1).le) ⟨_, hΛ, fun _ ↦ rfl⟩
      (isSmooth_legSlope r hfold hn hcharts hdown flat hflat z) hcov hprod).2, hw⟩

/-- **They are natural.** -/
theorem legMark_map {L L' : SimplexCategoryᵒᵖ} (f : L ⟶ L') (z : (Z : SSet).obj L)
    (s : ExtSimplex L'.unop.len) :
    legMark r hfold hn hcharts hdown hformP flat hflat ((Z : SSet).map f z) s =
      legMark r hfold hn hcharts hdown hformP flat hflat z
        (ExtSimplex.map f.unop.toOrderHom s) := by
  show (legCentreMark r hfold hn hcharts hdown hformP ((Z : SSet).map f z) s).pushMatrix _ = _
  rw [legMagnification_map, legSlope_map]
  exact congrArg (Mark.pushMatrix _) (centreSmoothMark_map _ _ _ _ _ _ _ _ _ f z s)

/-- **Where the magnification has the margins of moving the marks, the shrunk members allow on
the way to them** the second derivatives up to the bound of the contraction along the axis. -/
theorem hasSegmentValues_shrinkImage
    (hle : ∀ ⦃L⦄ (z : (Z : SSet).obj L) s Λ, flat.Allows z s Λ →
      (legMarkMargins r hfold hn hcharts hdown (isOpenCondition_isPairClass g j) hformP).Allows
        z s Λ)
    {L : SimplexCategoryᵒᵖ} (z : (Z : SSet).obj L) (s : ExtSimplex L.unop.len) :
    HasSegmentValues p (IsPairClass g j)
      (shrinkImage r hfold hn hcharts hdown flat hflat (markTwistAction k n) (fun _ ↦ 1) z) s
      ((legInflection r hfold hn hcharts hdown).value z s)
      (legMark r hfold hn hcharts hdown hformP flat hflat z s)
      ((legAxisBound r hfold hn hcharts hdown).value z s) := by
  obtain ⟨-, -, -, hall⟩ := legMagnification_spec r hfold hn hcharts hdown flat hflat z s.1
  rw [simplexPoint_val] at hall
  have e : legMark r hfold hn hcharts hdown hformP flat hflat z s =
      (legCentreMark r hfold hn hcharts hdown hformP z s).pushMatrix
        (flattenShear (Generation.vertexRamp (fun _ ↦ 1) s.1 *
            legMagnification r hfold hn hcharts hdown flat hflat z s.1)
          (legSlope r hfold hn hcharts hdown flat hflat z s)) := by
    rw [Generation.vertexRamp_one, one_mul]
    rfl
  rw [e]
  refine hasSegmentValues_flattenSqueezed _ _ hn _ _ _ _
    ((legInflection r hfold hn hcharts hdown).value z).continuous
    (legInflection_mem_foldSet r hfold hn hcharts hdown z)
    (μ' := legCentreMark r hfold hn hcharts hdown hformP z) fun a ha ↦ ?_
  simp only [Generation.vertexRamp_one, one_mul]
  exact mem_segmentValueSet_of_segmentMargins _ _ _ _ _ _ _ _ _ _ (hle z s _ hall)
    (ha.trans (legAxisBound_le_legStraightBound r hfold hn hcharts hdown z s))

end TangleGeneral.Higher

end
