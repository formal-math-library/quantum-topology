import Canon.TangleGeneral.Higher.Proofs.Birth.LegProfile
import Canon.TangleGeneral.Higher.Proofs.Birth.TopFrameData
import Canon.TangleGeneral.Higher.Proofs.Birth.TopLegFrame

/-!
# The second derivatives along the straight move of a new leg

Where a point of the axis of a straight move from the cubic of a new leg is in boxes within the
outer levels of the reached families, the profile there is between these levels, so its second
derivatives are within the bound of the move.  At the top axis, with a magnification allowed by
the margins, they are then allowed for the data.

## Main results

* `TangleGeneral.Higher.abs_le_legStraightBound_of_mem_boxFamily`: **the bound along the axis.**
* `TangleGeneral.Higher.mem_boundSet_topInflectionFrame_of_mem_boxFamily`: **at the top axis.**
-/

open CategoryTheory Opposite Set HigherBord HigherTangle
open TangleGeneral.Generation.OpenCurve (simplexPoint)
open TangleGeneral.Labels (LabelledSimplex pathStart Labelled)
open TangleGeneral.Continuous

attribute [local instance] RealGrassmannian.topology

noncomputable section

-- The third derivative is valued in a space of iterated linear maps, as in Mathlib's default.
set_option maxSynthPendingDepth 3

namespace TangleGeneral.Higher

section Profile

variable {k n i : ℕ} {p : Fin (n + 1)} {V X : Type} [TopologicalSpace V] [TopologicalSpace X]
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

/-- **The second derivatives of the profiles from the cubic to its model are within the bound**
over the points of the axes in boxes within the outer levels. -/
theorem abs_le_legStraightBound_of_mem_boxFamily {F : StraightFrame k n i L.unop.len}
    (hprofile : F.profile = legProfile r hfold hn hcharts hdown z)
    (hmodel : F.model = modelProfile (legProfile r hfold hn hcharts hdown z))
    {kk : Fin (k + (n + 1)) → ℕ} {J : ∀ a, IntSimplex (kk a) L.unop.len}
    {s : ExtSimplex L.unop.len} {ax : Fin (k + n)} {τ Y c : ℝ}
    (hlo : (lastTwoIntervals (reachedFamily r z).I).lo 1 0 s ≤ (J (Fin.last _)).a 0 s)
    (hhi : (J (Fin.last _)).b (Fin.last _) s ≤
      (lastTwoIntervals (reachedFamily r z).I).hi 1 (Fin.last _) s)
    (hY : (F.axisPoint ax τ Y s.1, s) ∈ boxFamily J)
    (hc : c ∈ uIcc 0 (deriv (deriv fun W ↦ F.profileAt τ W s.1) Y)) :
    |c| ≤ (legStraightBound r hfold hn hcharts hdown).value z s := by
  obtain ⟨h₁, h₂⟩ := hY (Fin.last (k + n))
  have e : F.axisPoint ax τ Y s.1 (Fin.last (k + n)) = F.profileAt τ Y s.1 :=
    Fin.snoc_last (α := fun _ : Fin (k + n + 1) ↦ ℝ) _ _
  simp only [e, StraightFrame.profileAt, hprofile, hmodel] at h₁ h₂ hc
  exact abs_le_legStraightBound r hfold hn hcharts hdown z s (pieceClock_mem 2 τ)
    ⟨hlo.trans_lt h₁, h₂.trans_le hhi⟩ hc

end Profile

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
  {ι : Type} [Fintype ι] {g : ι → Matrix (Fin (k + (j + 1))) (Fin (k + (j + 1))) ℝ}
  (hform : ∀ {L : SimplexCategoryᵒᵖ} (z : (Z : SSet).obj L) (s : ExtSimplex L.unop.len),
    ∃ dom φ F sh,
      IsBirthChart (l := 0) p (memberOverPoint (reachedFamily r z).M s) dom φ F sh ∧
      HasMemberAxisData p (IsPairClass g p) (simplexMembers (reachedFamily r z) s) dom φ F)
  (hp : (p : ℕ) = j + 1) {a₀ : ι} (hg : g a₀ = 1) {ax : Fin (k + (j + 1))}
  (hax : (ax : ℕ) + 1 = k + (j + 1))

/-- **At the top axis the second derivatives of the straight move are allowed for the data**: this
is the hypothesis of the straight move staying, for a magnification allowed by the margins. -/
theorem mem_boundSet_topInflectionFrame_of_mem_boxFamily {L : SimplexCategoryᵒᵖ}
    (z : (Z : SSet).obj L) {K : Fin (k + (j + 1 + 1)) → ℕ}
    (σ : PBordSimplex 0 (j + 1 + 1) (k + (j + 1 + 1)) K L.unop.len)
    {μ : ExtSimplex L.unop.len → ℝ} {s : ExtSimplex L.unop.len} {Λ : ℝ}
    (hΛ : (topLegStraightMargins r hfold hn hcharts hdown hform hp hg hax).Allows z s Λ)
    (hμ : μ s = 1 + Λ) {kk : Fin (k + (j + 1 + 1)) → ℕ}
    {J : ∀ a, IntSimplex (kk a) L.unop.len}
    (hlo : (lastTwoIntervals (reachedFamily r z).I).lo 1 0 s ≤ (J (Fin.last _)).a 0 s)
    (hhi : (J (Fin.last _)).b (Fin.last _) s ≤
      (lastTwoIntervals (reachedFamily r z).I).hi 1 (Fin.last _) s) {τ Y c : ℝ} :
    let D := legBirthData r hfold hn hcharts hdown hform z
    let P := legProfile r hfold hn hcharts hdown z
    let F := topInflectionFrame ax g σ D P μ
    (F.axisPoint ax τ Y s.1, s) ∈ boxFamily J →
      c ∈ uIcc 0 (deriv (deriv fun W ↦ F.profileAt τ W s.1) Y) →
        (s, c / μ s) ∈ (topBirthFrame ax D (topBirthSlopeAt ax D g) F.centre P).boundSet ax g
          (fun s ↦ (D s).covectorRead ax le_rfl) fun s ↦ (D s).mark.2.2 := by
  intro D P F hY hc
  rw [hμ]
  exact mem_boundSet_of_topLegStraightMargins r hfold hn hcharts hdown hform hp hg hax hΛ
    (abs_le_legStraightBound_of_mem_boxFamily r hfold hn hcharts hdown z (F := F) rfl rfl hlo hhi
      hY hc) _ _

end TangleGeneral.Higher
