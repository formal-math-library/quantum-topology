import Canon.TangleGeneral.Higher.Proofs.Birth.BirthSlopeAt
import Canon.TangleGeneral.Higher.Proofs.Birth.LegFlat

/-!
# The magnifications of the straight move of a new leg

With the smooth marks at the inflections of the families reached by the first map of a new leg the
data there are allowed and smooth, natural in the simplices, and the slopes of all the matrices of
the class allow their forms.  So they give frames of straight moves over which zero is allowed, and
the magnifications with which second derivatives up to the bound of the move are allowed are
margins closed upwards.

## Main definitions

* `TangleGeneral.Higher.legBirthData`: the data at the inflections.
* `TangleGeneral.Higher.legBaseFrame`: their frames, with centre zero and the standard profile.
* `TangleGeneral.Higher.legStraightMargins`: **the magnifications.**

## Main results

* `TangleGeneral.Higher.isStraightFrame_legBirthData`: the frames are those of straight moves.
* `TangleGeneral.Higher.isUpperSet_legStraightMargins`: the margins are closed upwards.
* `TangleGeneral.Higher.mem_boundSet_of_legStraightMargins`: **what they allow.**
-/

open CategoryTheory Opposite Set HigherBord HigherTangle CobordismGeneral
open CobordismLow.Sites (pairProfile)
open TangleGeneral.Generation.OpenCurve (simplexPoint simplexPoint_val)
open TangleGeneral.Labels (LabelledSimplex pathStart Labelled)
open TangleGeneral.Continuous
open scoped ContDiff

attribute [local instance] RealGrassmannian.topology

noncomputable section

-- The third derivative is valued in a space of iterated linear maps, as in Mathlib's default.
set_option maxSynthPendingDepth 3

namespace TangleGeneral.Higher

/-- The standard profile has one inflection, at zero. -/
theorem isInflectedProfile_pairProfile : IsInflectedProfile (pairProfile 0) 0 := by
  rw [show pairProfile 0 = inflectionCubic 0 0 (-(3 * (1 - 2 * 0)) / 2) from
    funext fun W ↦ (inflectionCubic_zero 0 W).symm]
  exact (isInflectedProfile_inflectionCubic _ _ _).1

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
  {ι : Type*} [Fintype ι] {g : ι → Matrix (Fin (k + n)) (Fin (k + n)) ℝ}
  (hform : ∀ {L : SimplexCategoryᵒᵖ} (z : (Z : SSet).obj L) (s : ExtSimplex L.unop.len),
    ∃ dom φ F sh,
      IsBirthChart (l := 0) p (memberOverPoint (reachedFamily r z).M s) dom φ F sh ∧
      HasMemberAxisData p (IsPairClass g p) (simplexMembers (reachedFamily r z) s) dom φ F)

/-- **The data at the inflections**, with the smooth marks. -/
def legBirthData ⦃L : SimplexCategoryᵒᵖ⦄ (z : (Z : SSet).obj L) :
    ExtSimplex L.unop.len → BirthPoint k n :=
  foldBirthPoint p (reachedFamily r z).toPBordSimplex
    (centreSmoothMark hn (fun _ z ↦ reachedFamily r z)
      (fun _ _ f z ↦ ConcreteCategory.congr_hom (r.naturality f) z) (fun _ z ↦ hcharts z)
      (legInflection r hfold hn hcharts hdown).value
      (legInflection r hfold hn hcharts hdown).value_map
      (legInflection_mem_foldSet r hfold hn hcharts hdown) (isOpenCondition_isPairClass g p)
      (legInflection_mem_markValueSet r hfold hn hcharts hdown hform) z)

/-- **They pull back.** -/
theorem legBirthData_map ⦃L L' : SimplexCategoryᵒᵖ⦄ (f : L ⟶ L') (z : (Z : SSet).obj L)
    (s : ExtSimplex L'.unop.len) :
    legBirthData r hfold hn hcharts hdown hform ((Z : SSet).map f z) s =
      legBirthData r hfold hn hcharts hdown hform z (ExtSimplex.map f.unop.toOrderHom s) := by
  have hσ : reachedFamily r ((Z : SSet).map f z) =
      (reachedFamily r z).spatial f.unop.toOrderHom :=
    ConcreteCategory.congr_hom (r.naturality f) z
  exact foldBirthPoint_map (σ := (reachedFamily r z).toPBordSimplex) (f := f.unop.toOrderHom)
    (by rw [hσ]; rfl) (fun t ↦ by rw [hσ]; rfl) (centreSmoothMark_map _ _ _ _ _ _ _ _ _ f z s)

/-- **They are smooth.** -/
theorem isSmoothFamily_legBirthData ⦃L : SimplexCategoryᵒᵖ⦄ (z : (Z : SSet).obj L) :
    BirthPoint.IsSmoothFamily (legBirthData r hfold hn hcharts hdown hform z) := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := isSmooth_foldBirthPoint (p := p)
    (σ := (reachedFamily r z).toPBordSimplex) hn (hcharts z)
    (fun s ↦ ⟨_, (inflection_spec r hfold hn hcharts hdown z s).2.2⟩)
    (centreSmoothMark hn (fun _ z ↦ reachedFamily r z)
      (fun _ _ f z ↦ ConcreteCategory.congr_hom (r.naturality f) z) (fun _ z ↦ hcharts z)
      (legInflection r hfold hn hcharts hdown).value
      (legInflection r hfold hn hcharts hdown).value_map
      (legInflection_mem_foldSet r hfold hn hcharts hdown) (isOpenCondition_isPairClass g p)
      (legInflection_mem_markValueSet r hfold hn hcharts hdown hform) z)
  obtain ⟨h₅, h₆, h₇⟩ := isSmooth_centreSmoothMark hn (fun _ z ↦ reachedFamily r z)
    (fun _ _ f z ↦ ConcreteCategory.congr_hom (r.naturality f) z) (fun _ z ↦ hcharts z)
    (legInflection r hfold hn hcharts hdown).value
    (legInflection r hfold hn hcharts hdown).value_map
    (legInflection_mem_foldSet r hfold hn hcharts hdown) (isOpenCondition_isPairClass g p)
    (legInflection_mem_markValueSet r hfold hn hcharts hdown hform) z
  exact ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩

variable {a₀ : ι} (hg : g a₀ = 1) {ax : Fin (k + n)} (hax : (ax : ℕ) + 1 = k + n)
  (hi : (p : ℕ) + 1 ≤ n)

/-- **The marks there are allowed.** -/
theorem legBirthData_mem_markValueSet ⦃L : SimplexCategoryᵒᵖ⦄ (z : (Z : SSet).obj L)
    (s : ExtSimplex L.unop.len) :
    (((s, foldInflection (reachedFamily r z).toPBordSimplex s), 0),
      (legBirthData r hfold hn hcharts hdown hform z s).mark) ∈
      markValueSet p (IsPairClass g p) (reachedFamily r z).toPBordSimplex := by
  have h := mem_markValueSet_of_mem_segmentValueSet (t := 1) (c' := 0)
    (mem_segmentValueSet_centre hn (fun _ z ↦ reachedFamily r z)
      (fun _ _ f z ↦ ConcreteCategory.congr_hom (r.naturality f) z) (fun _ z ↦ hcharts z)
      (legInflection r hfold hn hcharts hdown).value
      (legInflection r hfold hn hcharts hdown).value_map
      (legInflection_mem_foldSet r hfold hn hcharts hdown) (isOpenCondition_isPairClass g p)
      (legInflection_mem_markValueSet r hfold hn hcharts hdown hform) z s) left_mem_uIcc
  rw [lineMark_of_one_le _ _ le_rfl] at h
  exact h

include hg hax in
/-- **They are allowed**, and the slopes of all the matrices allow their forms. -/
theorem isAllowed_legBirthData ⦃L : SimplexCategoryᵒᵖ⦄ (z : (Z : SSet).obj L)
    (s : ExtSimplex L.unop.len) :
    let D := legBirthData r hfold hn hcharts hdown hform z s
    D.IsAllowed ax hi ∧ ∀ a, IsSlopeForm (D.slopeAt ax hi (g a)) (D.rowsRead ax hi)
      (D.formRead ax hi) ∧
        0 < Matrix.mulVec (D.slopeAt ax hi (g a)) (D.axisRead ax hi) (Fin.last (p : ℕ)) := by
  have hex : ∀ s, ∃ W, IsFoldInflection (reachedFamily r z).toPBordSimplex s W := fun s ↦
    ⟨_, (inflection_spec r hfold hn hcharts hdown z s).2.2⟩
  have hclass := legBirthData_mem_markValueSet r hfold hn hcharts hdown hform z s
  exact ⟨isAllowed_foldBirthPoint hn (hcharts z) hex hg hax hi hclass,
    slopeAt_foldBirthPoint hn (hcharts z) hex hg hax hi hclass⟩

/-- **Their frames**, with centre zero and the standard profile: the second derivatives they allow
do not depend on these two. -/
def legBaseFrame ⦃L : SimplexCategoryᵒᵖ⦄ (z : (Z : SSet).obj L) :
    StraightFrame k n (p : ℕ) L.unop.len :=
  birthFrame ax hi (legBirthData r hfold hn hcharts hdown hform z)
    (birthSlopeAt ax hi (legBirthData r hfold hn hcharts hdown hform z) g) (fun _ ↦ 0)
    fun q ↦ pairProfile 0 q.1

include hg hax in
/-- **With centres and profiles they are frames of straight moves.** -/
theorem isStraightFrame_legBirthData ⦃L : SimplexCategoryᵒᵖ⦄ (z : (Z : SSet).obj L)
    {c : (Fin (L.unop.len + 1) → ℝ) → Fin (k + n) → ℝ} (hc : ContDiff ℝ ∞ c)
    {μ : ℝ × (Fin (L.unop.len + 1) → ℝ) → ℝ} (hμ : ContDiff ℝ ∞ μ)
    (hinf : ∀ u, ∃ x₀, IsInflectedProfile (fun W ↦ μ (W, u)) x₀) :
    IsStraightFrame (birthSlopeAt ax hi (legBirthData r hfold hn hcharts hdown hform z) g)
      (birthFrame ax hi (legBirthData r hfold hn hcharts hdown hform z)
        (birthSlopeAt ax hi (legBirthData r hfold hn hcharts hdown hform z) g) c μ) :=
  isStraightFrame_birthSlopeAt (isSmoothFamily_legBirthData r hfold hn hcharts hdown hform z)
    (fun s ↦ (isAllowed_legBirthData r hfold hn hcharts hdown hform hg hax hi z s).1)
    (fun s ↦ (isAllowed_legBirthData r hfold hn hcharts hdown hform hg hax hi z s).2) hc hμ hinf

include hg hax in
/-- The base frames are frames of straight moves. -/
theorem isStraightFrame_legBaseFrame ⦃L : SimplexCategoryᵒᵖ⦄ (z : (Z : SSet).obj L) :
    IsStraightFrame (birthSlopeAt ax hi (legBirthData r hfold hn hcharts hdown hform z) g)
      (legBaseFrame r hfold hn hcharts hdown hform (ax := ax) hi z) :=
  isStraightFrame_legBirthData r hfold hn hcharts hdown hform hg hax hi z contDiff_const
    (by unfold pairProfile; fun_prop) fun _ ↦ ⟨0, isInflectedProfile_pairProfile⟩

/-- **The magnifications of the straight move**: over their forms second derivatives up to its
bound are allowed. -/
def legStraightMargins : SmoothMargins (Z : SSet) ℝ :=
  straightMargins (g := g) (ax := ax) (legBaseFrame r hfold hn hcharts hdown hform (ax := ax) hi)
    (fun _ z s ↦ (legBirthData r hfold hn hcharts hdown hform z s).covectorRead ax hi)
    (fun _ z s ↦ (legBirthData r hfold hn hcharts hdown hform z s).mark.2.2)
    (fun _ z ↦ isStraightFrame_legBaseFrame r hfold hn hcharts hdown hform hg hax hi z)
    (fun _ z ↦ continuous_pi fun a ↦ continuous_pi fun b ↦ by
      have hs := isSmoothFamily_legBirthData r hfold hn hcharts hdown hform z
      have hall := fun s ↦
        (isAllowed_legBirthData r hfold hn hcharts hdown hform hg hax hi z s).1
      have h := (hs.contDiff_covectorRead (fun s ↦ (hall s).isUnit_timed)
        (fun s ↦ (hall s).posDef) a b).continuous.comp
          (continuous_subtype_val : Continuous fun s : ExtSimplex _ ↦ s.1)
      simpa [Function.comp_def, simplexPoint_val] using h)
    (fun _ z ↦ continuous_pi fun a ↦
      ((isSmoothFamily_legBirthData r hfold hn hcharts hdown hform z).weight a).continuous)
    (fun _ _ f z s ↦ by
      have e := legBirthData_map r hfold hn hcharts hdown hform f z s
      refine ⟨birthFrame_fixed_congr ?_ (funext fun a ↦ ?_) rfl fun _ ↦ rfl, ?_, ?_⟩
      · rw [simplexPoint_val, simplexPoint_val, e]
      · rw [birthSlopeAt, birthSlopeAt, simplexPoint_val, simplexPoint_val, e]
      all_goals simp only [e])
    (fun _ z s ↦ mem_boundSet_zero_birthSlopeAt hg
      (isAllowed_legBirthData r hfold hn hcharts hdown hform hg hax hi z s).1 hax
      (isStraightFrame_legBaseFrame r hfold hn hcharts hdown hform hg hax hi z))
    (legStraightBound r hfold hn hcharts hdown)

/-- **They are closed upwards.** -/
theorem isUpperSet_legStraightMargins ⦃L : SimplexCategoryᵒᵖ⦄ (z : (Z : SSet).obj L)
    (s : ExtSimplex L.unop.len) :
    IsUpperSet {Λ |
      (legStraightMargins r hfold hn hcharts hdown hform hg hax hi).Allows z s Λ} :=
  isUpperSet_straightMargins _ _ _ _ _ _ _ _ _ z s

/-- **What they allow**, for frames of the data with any centres and profiles. -/
theorem mem_boundSet_of_legStraightMargins {L : SimplexCategoryᵒᵖ} {z : (Z : SSet).obj L}
    {s : ExtSimplex L.unop.len} {Λ b : ℝ}
    (hΛ : (legStraightMargins r hfold hn hcharts hdown hform hg hax hi).Allows z s Λ)
    (hb : |b| ≤ (legStraightBound r hfold hn hcharts hdown).value z s)
    (c : (Fin (L.unop.len + 1) → ℝ) → Fin (k + n) → ℝ)
    (μ : ℝ × (Fin (L.unop.len + 1) → ℝ) → ℝ) :
    let D := legBirthData r hfold hn hcharts hdown hform z
    (s, b / (1 + Λ)) ∈ (birthFrame ax hi D (birthSlopeAt ax hi D g) c μ).boundSet ax g
      (fun s ↦ (D s).covectorRead ax hi) fun s ↦ (D s).mark.2.2 :=
  mem_boundSet_of_straightMargins _ _ _ _ _ _ _ _ _ hΛ hb

end TangleGeneral.Higher
