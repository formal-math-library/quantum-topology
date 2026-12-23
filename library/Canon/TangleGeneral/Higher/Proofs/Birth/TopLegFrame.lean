import Canon.TangleGeneral.Higher.Proofs.Birth.LegStraightMargins
import Canon.TangleGeneral.Higher.Proofs.Birth.TopBirthFrame
import Canon.TangleGeneral.Higher.Proofs.Birth.TopFoldFrame

/-!
# The straight move of a new leg at the top axis

At the top axis the data at the inflections of a new leg, with the smooth marks, restrict to top
births allowed by the slopes of all the matrices.  So they give frames of straight moves with the
row without time at its factor, natural in the simplices, over which zero is allowed, and the
magnifications with which second derivatives up to the bound of the move are allowed are margins
closed upwards.

## Main definitions

* `TangleGeneral.Higher.topLegBaseFrame`: the frames, with centre zero and the standard profile.
* `TangleGeneral.Higher.topLegStraightMargins`: **the magnifications.**

## Main results

* `TangleGeneral.Higher.isStraightFrame_topLegBirthData`: the frames are those of straight moves.
* `TangleGeneral.Higher.isUpperSet_topLegStraightMargins`: the margins are closed upwards.
* `TangleGeneral.Higher.mem_boundSet_of_topLegStraightMargins`: **what they allow.**
-/

open CategoryTheory Opposite Set HigherBord HigherTangle CobordismGeneral
open CobordismLow.Sites (pairProfile)
open TangleGeneral.Generation.OpenCurve (simplexPoint simplexPoint_val)
open TangleGeneral.Labels (LabelledSimplex pathStart Labelled)
open TangleGeneral.Continuous
open scoped ContDiff Matrix

attribute [local instance] RealGrassmannian.topology

noncomputable section

-- The third derivative is valued in a space of iterated linear maps, as in Mathlib's default.
set_option maxSynthPendingDepth 3

namespace TangleGeneral.Higher

variable {k j : ℕ} {p : Fin (j + 1 + 1)} {X : Type} [TopologicalSpace X]
  {π : C(X, Plane k (j + 1 + 1))} {d : (Fin (k + (j + 1 + 1)) → SimplexCategory)ᵒᵖ}
  {Z : ((Labelled (r := 0) (e := k) (n := j + 1 + 1)
    (pathStart (markProj π (Mark k (j + 1))))).obj d).Subcomplex}
  (r : (Z : SSet) ⟶
    (Labelled (r := 0) (e := k) (n := j + 1 + 1) (pathStart (markProj π (Mark k (j + 1))))).obj d)
  (hfold : ∀ {L : SimplexCategoryᵒᵖ} (z : (Z : SSet).obj L),
    Nonempty (FoldStar (LabelledSimplex.toPBordSimplex (r.app L z))))
  (hn : 0 < j + 1)
  (hcharts : ∀ {L : SimplexCategoryᵒᵖ} (z : (Z : SSet).obj L),
    HasMemberCharts (LabelledSimplex.toPBordSimplex (r.app L z)) p)
  (hdown : ∀ ⦃L : SimplexCategoryᵒᵖ⦄ (z : (Z : SSet).obj L) (s : ExtSimplex L.unop.len),
    ∃ Y ∈ Icc ((innerStart r hfold).value z s) ((innerEnd r hfold).value z s),
      deriv (fun W ↦ foldValue (reachedFamily r z).toPBordSimplex (W, s)) Y < 0)
  {ι : Type*} [Fintype ι] {g : ι → Matrix (Fin (k + (j + 1))) (Fin (k + (j + 1))) ℝ}
  (hform : ∀ {L : SimplexCategoryᵒᵖ} (z : (Z : SSet).obj L) (s : ExtSimplex L.unop.len),
    ∃ dom φ F sh,
      IsBirthChart (l := 0) p (memberOverPoint (reachedFamily r z).M s) dom φ F sh ∧
      HasMemberAxisData p (IsPairClass g p) (simplexMembers (reachedFamily r z) s) dom φ F)
  (hp : (p : ℕ) = j + 1) {a₀ : ι} (hg : g a₀ = 1) {ax : Fin (k + (j + 1))}
  (hax : (ax : ℕ) + 1 = k + (j + 1))

include hp hg hax in
/-- **They are those of top births**, allowed by the slopes of all the matrices. -/
theorem exists_topRestriction_legBirthData ⦃L : SimplexCategoryᵒᵖ⦄ (z : (Z : SSet).obj L)
    (s : ExtSimplex L.unop.len) :
    let D := legBirthData r hfold hn hcharts hdown hform z s
    ∃ E B v, D.IsTopRestriction ax E B v ∧ ∀ a,
      (∀ x, x ≠ 0 → x ⬝ᵥ (Eᵀ * D.form * E) *ᵥ x ≤ 0 → (B *ᵥ x) 0 = 0 →
        0 < ∑ b : Fin (j + 1),
          ((D.weightedSlope le_rfl (g a) * E) *ᵥ x) b * (B *ᵥ x) b.succ) ∧
      0 < ((D.weightedSlope le_rfl (g a) * E) *ᵥ v) (Fin.last j) :=
  exists_topRestriction_foldBirthPoint (hcharts z)
    (fun s ↦ ⟨_, (inflection_spec r hfold hn hcharts hdown z s).2.2⟩) hp hg hax
    (legBirthData_mem_markValueSet r hfold hn hcharts hdown hform z s)

include hp hg hax in
/-- Their fields are aligned. -/
theorem isTopAllowed_legBirthData ⦃L : SimplexCategoryᵒᵖ⦄ (z : (Z : SSet).obj L)
    (s : ExtSimplex L.unop.len) :
    (legBirthData r hfold hn hcharts hdown hform z s).IsTopAllowed ax :=
  let ⟨_, _, _, h, _⟩ :=
    exists_topRestriction_legBirthData r hfold hn hcharts hdown hform hp hg hax z s
  h.isTopAllowed

include hp hg hax in
/-- **With centres and profiles they give frames of straight moves.** -/
theorem isStraightFrame_topLegBirthData ⦃L : SimplexCategoryᵒᵖ⦄ (z : (Z : SSet).obj L)
    {c : (Fin (L.unop.len + 1) → ℝ) → Fin (k + (j + 1)) → ℝ} (hc : ContDiff ℝ ∞ c)
    {μ : ℝ × (Fin (L.unop.len + 1) → ℝ) → ℝ} (hμ : ContDiff ℝ ∞ μ)
    (hinf : ∀ u, ∃ x₀, IsInflectedProfile (fun W ↦ μ (W, u)) x₀) :
    IsStraightFrame (topBirthSlopeAt ax (legBirthData r hfold hn hcharts hdown hform z) g)
      (topBirthFrame ax (legBirthData r hfold hn hcharts hdown hform z)
        (topBirthSlopeAt ax (legBirthData r hfold hn hcharts hdown hform z) g) c μ) :=
  isStraightFrame_topBirthFrame (isSmoothFamily_legBirthData r hfold hn hcharts hdown hform z)
    (exists_topRestriction_legBirthData r hfold hn hcharts hdown hform hp hg hax z) hc hμ hinf

/-- **Their frames**, with centre zero and the standard profile: the second derivatives they allow
do not depend on these two. -/
def topLegBaseFrame ⦃L : SimplexCategoryᵒᵖ⦄ (z : (Z : SSet).obj L) :
    StraightFrame k (j + 1) (j + 1) L.unop.len :=
  topBirthFrame ax (legBirthData r hfold hn hcharts hdown hform z)
    (topBirthSlopeAt ax (legBirthData r hfold hn hcharts hdown hform z) g) (fun _ ↦ 0)
    fun q ↦ pairProfile 0 q.1

include hp hg hax in
/-- The base frames are frames of straight moves. -/
theorem isStraightFrame_topLegBaseFrame ⦃L : SimplexCategoryᵒᵖ⦄ (z : (Z : SSet).obj L) :
    IsStraightFrame (topBirthSlopeAt ax (legBirthData r hfold hn hcharts hdown hform z) g)
      (topLegBaseFrame r hfold hn hcharts hdown hform (ax := ax) z) :=
  isStraightFrame_topLegBirthData r hfold hn hcharts hdown hform hp hg hax z contDiff_const
    (by unfold pairProfile; fun_prop) fun _ ↦ ⟨0, isInflectedProfile_pairProfile⟩

/-- **The magnifications of the straight move at the top**: over their forms second derivatives
up to its bound are allowed. -/
def topLegStraightMargins : SmoothMargins (Z : SSet) ℝ :=
  straightMargins (g := g) (ax := ax) (topLegBaseFrame r hfold hn hcharts hdown hform (ax := ax))
    (fun _ z s ↦ (legBirthData r hfold hn hcharts hdown hform z s).covectorRead ax le_rfl)
    (fun _ z s ↦ (legBirthData r hfold hn hcharts hdown hform z s).mark.2.2)
    (fun _ z ↦ isStraightFrame_topLegBaseFrame r hfold hn hcharts hdown hform hp hg hax z)
    (fun _ z ↦ continuous_pi fun a ↦ continuous_pi fun b ↦ by
      have hs := isSmoothFamily_legBirthData r hfold hn hcharts hdown hform z
      have hall := fun s ↦
        isTopAllowed_legBirthData r hfold hn hcharts hdown hform hp hg hax z s
      have h := (hs.contDiff_covectorRead (fun s ↦ (hall s).isUnit_timed)
        (fun s ↦ (hall s).posDef) a b).continuous.comp
          (continuous_subtype_val : Continuous fun s : ExtSimplex _ ↦ s.1)
      simpa [Function.comp_def, simplexPoint_val] using h)
    (fun _ z ↦ continuous_pi fun a ↦
      ((isSmoothFamily_legBirthData r hfold hn hcharts hdown hform z).weight a).continuous)
    (fun _ _ f z s ↦ by
      have e := legBirthData_map r hfold hn hcharts hdown hform f z s
      refine ⟨topBirthFrame_fixed_congr ?_ rfl fun _ ↦ rfl, ?_, ?_⟩
      · rw [simplexPoint_val, simplexPoint_val, e]
      all_goals simp only [e])
    (fun _ z s ↦ mem_boundSet_zero_topBirthFrame hg
      (isTopAllowed_legBirthData r hfold hn hcharts hdown hform hp hg hax z s) hax
      (isStraightFrame_topLegBaseFrame r hfold hn hcharts hdown hform hp hg hax z))
    (legStraightBound r hfold hn hcharts hdown)

/-- **They are closed upwards.** -/
theorem isUpperSet_topLegStraightMargins ⦃L : SimplexCategoryᵒᵖ⦄ (z : (Z : SSet).obj L)
    (s : ExtSimplex L.unop.len) :
    IsUpperSet {Λ |
      (topLegStraightMargins r hfold hn hcharts hdown hform hp hg hax).Allows z s Λ} :=
  isUpperSet_straightMargins _ _ _ _ _ _ _ _ _ z s

/-- **What they allow**, for frames of the data with any centres and profiles. -/
theorem mem_boundSet_of_topLegStraightMargins {L : SimplexCategoryᵒᵖ} {z : (Z : SSet).obj L}
    {s : ExtSimplex L.unop.len} {Λ b : ℝ}
    (hΛ : (topLegStraightMargins r hfold hn hcharts hdown hform hp hg hax).Allows z s Λ)
    (hb : |b| ≤ (legStraightBound r hfold hn hcharts hdown).value z s)
    (c : (Fin (L.unop.len + 1) → ℝ) → Fin (k + (j + 1)) → ℝ)
    (μ : ℝ × (Fin (L.unop.len + 1) → ℝ) → ℝ) :
    let D := legBirthData r hfold hn hcharts hdown hform z
    (s, b / (1 + Λ)) ∈ (topBirthFrame ax D (topBirthSlopeAt ax D g) c μ).boundSet ax g
      (fun s ↦ (D s).covectorRead ax le_rfl) fun s ↦ (D s).mark.2.2 :=
  mem_boundSet_of_straightMargins _ _ _ _ _ _ _ _ _ hΛ hb

end TangleGeneral.Higher
