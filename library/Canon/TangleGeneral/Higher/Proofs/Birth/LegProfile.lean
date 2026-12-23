import Canon.TangleGeneral.Higher.Proofs.Birth.ShrinkStage
import Canon.TangleGeneral.Higher.Proofs.Birth.StraightDelta

/-!
# The profile of the straight move of a new leg

The moved profile of the shrink at the full magnification is a cubic, so straight moves of a new
leg start from this cubic, with no extension from a window.  It is smooth at all vectors, has the
inflection of the families, leaves the reach outside the width and takes it no further than the
bound of the second derivatives over the times at which the move takes values between the levels.

## Main results

* `TangleGeneral.Higher.contDiff_legProfile`, `isInflectedProfile_legProfile`: the profile.
* `TangleGeneral.Higher.shiftedProfile_legShift`: **the moved profile at the full magnification.**
* `TangleGeneral.Higher.abs_le_legStraightBound`: **the second derivatives of its straight move.**
-/

open CategoryTheory Opposite Set HigherBord HigherTangle
open CobordismGeneral.Generation (StarProfile)
open TangleGeneral (spanInflection)
open TangleGeneral.Generation.OpenCurve (simplexPoint_val)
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
  {L : SimplexCategoryᵒᵖ} (z : (Z : SSet).obj L)

/-- **It is smooth** at all vectors. -/
theorem contDiff_legProfile : ContDiff ℝ ∞ (legProfile r hfold hn hcharts hdown z) := by
  have h := (isShrinkRoom_legWidth r hfold hn hcharts hdown z).contDiff_shrunkProfile.comp
    (contDiff_fst.prodMk (contDiff_snd.prodMk (contDiff_const (c := (1 : ℝ)))))
  convert h using 1
  funext q
  simp [legProfile, shrunkProfile]

/-- **It has the inflection of the fold**, with a negative slope there. -/
theorem isInflectedProfile_legProfile (w : Fin (L.unop.len + 1) → ℝ) :
    let x₀ := spanInflection (profileFunction (reachedProfile r hfold z)) w
    IsInflectedProfile (fun Y ↦ legProfile r hfold hn hcharts hdown z (Y, w)) x₀ ∧
      deriv (fun Y ↦ legProfile r hfold hn hcharts hdown z (Y, w)) x₀ < 0 :=
  ⟨(isShrinkRoom_legWidth r hfold hn hcharts hdown z).isInflectedProfile_shrinkEnd w,
    ((isShrinkRoom_legWidth r hfold hn hcharts hdown z).deriv_inflection_neg w).2⟩

/-- Its value at the inflection is that of the families. -/
theorem legProfile_inflection (w : Fin (L.unop.len + 1) → ℝ) :
    let g := profileFunction (reachedProfile r hfold z)
    legProfile r hfold hn hcharts hdown z (spanInflection g w, w) = g (spanInflection g w, w) := by
  simp [legProfile, shrinkEnd, steepCubic]

/-- Its third derivative is that of the cubic of the width. -/
theorem iteratedDeriv_three_legProfile (s : ExtSimplex L.unop.len) (Y : ℝ) :
    iteratedDeriv 3 (fun W ↦ legProfile r hfold hn hcharts hdown z (W, s.1)) Y =
      24 * levelReach (lastTwoIntervals (reachedFamily r z).I) s.1 /
        (legWidth r hfold hn hcharts hdown).value z s ^ 3 := by
  simp only [legProfile, shrinkEnd, iteratedDeriv_three_steepCubic, pointValue_val]

/-- It has left the reach outside the width. -/
theorem legProfile_outside {s : ExtSimplex L.unop.len} {Y : ℝ} :
    let g := profileFunction (reachedProfile r hfold z)
    let x₀ := spanInflection g s.1
    let D := levelReach (lastTwoIntervals (reachedFamily r z).I) s.1
    (legWidth r hfold hn hcharts hdown).value z s ≤ |Y - x₀| →
      (Y ≤ x₀ ∧ legProfile r hfold hn hcharts hdown z (Y, s.1) ≤ g (x₀, s.1) - D) ∨
        (x₀ ≤ Y ∧ g (x₀, s.1) + D ≤ legProfile r hfold hn hcharts hdown z (Y, s.1)) := by
  intro g x₀ D hY
  rw [← pointValue_val ((legWidth r hfold hn hcharts hdown).value z) s] at hY
  have h := isShrinkRoom_legWidth r hfold hn hcharts hdown z
  exact (steepCubic_outside (v := g (x₀, s.1)) (h.width_pos s.1) (h.reach_pos s.1)
    (h.gap_pos s.1) hY).1

variable (flat : SmoothMargins (Z : SSet) ℝ)
  (hflat : ∀ ⦃L⦄ (z : (Z : SSet).obj L) s, IsUpperSet {Λ | flat.Allows z s Λ})

/-- The moved profile of the shift at the full magnification is the cubic. -/
theorem shiftedProfile_legShift (s : ExtSimplex L.unop.len) :
    (hfold z).some.shiftedProfile (legShift r hfold hn hcharts hdown flat hflat z)
        (legMagnification r hfold hn hcharts hdown flat hflat z s.1) s =
      fun Y ↦ legProfile r hfold hn hcharts hdown z (Y, s.1) := by
  have hΛ := (legMagnification_contDiff_pos r hfold hn hcharts hdown flat hflat z).2 s.1
  rw [legShift, FoldStar.shiftedProfile_shrinkShift, div_self hΛ.ne']
  funext Y
  simp [shrunkStarProfile, shrunkProfile, legProfile, legGap]

/-- **The second derivatives of the straight move from the cubic are within the bound** where its
values are between the outer levels. -/
theorem abs_le_legStraightBound (s : ExtSimplex L.unop.len) {t Y c : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (hY : (1 - t) * legProfile r hfold hn hcharts hdown z (Y, s.1) +
        t * modelProfile (legProfile r hfold hn hcharts hdown z) (Y, s.1) ∈
      Ioo ((lastTwoIntervals (reachedFamily r z).I).lo 1 0 s)
        ((lastTwoIntervals (reachedFamily r z).I).hi 1 (Fin.last _) s))
    (hc : c ∈ uIcc 0 (deriv (deriv fun W ↦
      (1 - t) * legProfile r hfold hn hcharts hdown z (W, s.1) +
      t * modelProfile (legProfile r hfold hn hcharts hdown z) (W, s.1)) Y)) :
    |c| ≤ (legStraightBound r hfold hn hcharts hdown).value z s := by
  have h := isShrinkRoom_legWidth r hfold hn hcharts hdown z
  have hW := (legWidth_pos_contDiff r hfold hn hcharts hdown z).1 s.1
  rw [pointValue_val] at hW
  obtain ⟨h₁, h₂⟩ := inflection_mem_levels (reachedProfile r hfold z) _ _ (hfold z).some.isSmooth
    ((reachedFamily r z).I (Fin.last (k + n))).smooth_a
    ((reachedFamily r z).I (Fin.last (k + n))).smooth_b h s.1
  simp only [pointValue_val] at h₁ h₂
  have hval := legProfile_inflection r hfold hn hcharts hdown z s.1
  have hthird := iteratedDeriv_three_legProfile r hfold hn hcharts hdown z s
  refine abs_le_straightBound (D := levelReach (lastTwoIntervals (reachedFamily r z).I) s.1)
    (W := (legWidth r hfold hn hcharts hdown).value z s)
    (isInflectedProfile_legProfile r hfold hn hcharts hdown z s.1).1 (h.reach_pos s.1).le hW.le
    (fun Z ↦ ((hthird Z).le.trans (le_add_of_nonneg_right (by norm_num))))
    (fun Z hZ ↦ ?_) ht ?_ hc
  · rw [hval]
    exact legProfile_outside r hfold hn hcharts hdown z hZ
  · rw [hval]
    constructor <;> simp only [levelReach, pointValue_val] <;> linarith [hY.1, hY.2]

end TangleGeneral.Higher
