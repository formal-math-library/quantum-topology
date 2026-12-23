import Canon.CobordismLow.DimensionTwo.Proofs.Sites.Birth.Star
import Canon.TangleGeneral.Higher.Proofs.Birth.FoldCurve
import Canon.TangleGeneral.Higher.Proofs.Birth.StarMember

/-!
# Stars read in a chart of a member

The points of the fold of a member with an aligned birth chart are those of its axis, with the
profile as value.  So the member is a star when the profile takes each middle of an interval of the
last time once over the axis in the domain, rising.  In particular it is one when over the
intervals of the two last directions the profile is a star fold and the axis over it lies in the
domain.

## Main results

* `TangleGeneral.Higher.isStarMember_of_memberChart`: the middles read on the profile.
* `TangleGeneral.Higher.isStarMember_of_isStarFold`: **star folds give stars.**
-/

open Set Filter Canon.Bordism HigherBord HigherTangle
open CobordismGeneral (axisRestriction)
open CobordismLow.Sites (IsStarFold spanFold)
open TangleGeneral.Labels (LabelledSimplex pathStart)
open TangleGeneral.Continuous
open scoped ContDiff

attribute [local instance] RealGrassmannian.topology

noncomputable section

-- The forms are valued in a space of linear maps, as in Mathlib's default.
set_option maxSynthPendingDepth 3

namespace TangleGeneral.Higher

variable {k n l : ℕ} {p : Fin (n + 1)} {K : Fin (k + (n + 1)) → ℕ} {X : Type} [TopologicalSpace X]
  {π : C(X, Plane k (n + 1))}
  (σ : LabelledSimplex (r := 0) (e := k) (n := n + 1) (pathStart π) K l)
  {s : ExtSimplex l} {dom : Set ((Fin (n + 1) → ℝ) × (Fin 1 → ℝ))}
  {φ : (Fin (n + 1) → ℝ) × (Fin 1 → ℝ) → Fin (k + (n + 1)) → ℝ}
  {F : (Fin (n + 1) → ℝ) × (Fin 1 → ℝ) → ℝ} {sh : ℝ × (Fin 1 → ℝ) → Fin (n + 1) → ℝ}
  (hn : 1 ≤ n) (hc : HasMemberCharts σ.toPBordSimplex p)
  (h : IsBirthChart p (memberOverPoint σ.toPBordSimplex.M s) dom φ F sh)
include hn hc h

/-- **The middles read on the profile.** -/
theorem isStarMember_of_memberChart
    (hj : ∀ j, let v := ((σ.toPBordSimplex.I (Fin.last (k + n))).a j s +
        (σ.toPBordSimplex.I (Fin.last (k + n))).b j s) / 2
      let o := (ExtSimplex.vertex 0 : ExtSimplex 0).1
      (∃! Y, (Pi.single p Y, o) ∈ dom ∧ axisRestriction (fun y ↦ F (y, o)) p Y = v) ∧
        ∀ Y, (Pi.single p Y, o) ∈ dom → axisRestriction (fun y ↦ F (y, o)) p Y = v →
          0 < deriv (axisRestriction (fun y ↦ F (y, o)) p) Y) :
    IsStarMember (simplexMembers σ s) := by
  refine (isStarMember_simplexMembers_iff σ σ.toPBordSimplex
    (inter_eq_left.2 fun x hx ↦ σ.toPBordSimplex.subset_box x hx).symm (fun _ _ _ ↦ le_rfl)
    (fun _ _ _ ↦ le_rfl) (fun _ _ ↦ rfl) hn hc s).2 ((hc.isStarAt_iff_centre hn).2 fun j ↦ ?_)
  obtain ⟨⟨Y, ⟨hY, hYv⟩, huniq⟩, hrise⟩ := hj j
  refine ⟨⟨Y, ⟨(mem_foldSet_iff hn h).2 hY,
    (foldValue_eq hn h ((mem_foldSet_iff hn h).2 hY)).trans hYv⟩,
    fun Z ⟨hZ, hZv⟩ ↦ huniq Z ⟨(mem_foldSet_iff hn h).1 hZ,
      (foldValue_eq hn h hZ).symm.trans hZv⟩⟩, fun Z hZ hZv ↦ ?_⟩
  rw [(foldValue_eventuallyEq h hZ hn).deriv_eq]
  exact hrise Z ((mem_foldSet_iff hn h).1 hZ) ((foldValue_eq hn h hZ).symm.trans hZv)

/-- **Star folds give stars**: of the profile over the intervals of the two last directions, with
the axis over it the part of the axis in the domain. -/
theorem isStarMember_of_isStarFold {μ : ℝ × ExtSimplex l → ℝ}
    (hμ : IsStarFold (lastTwoIntervals σ.toPBordSimplex.I) μ
      (spanFold (lastTwoIntervals σ.toPBordSimplex.I) μ))
    (hF : ∀ Y, axisRestriction (fun y ↦ F (y, (ExtSimplex.vertex 0 : ExtSimplex 0).1)) p Y =
      μ (Y, s))
    (hdom : ∀ Y, (Pi.single p Y, (ExtSimplex.vertex 0 : ExtSimplex 0).1) ∈ dom ↔
      Y ∈ spanFold (lastTwoIntervals σ.toPBordSimplex.I) μ s) :
    IsStarMember (simplexMembers σ s) := by
  refine isStarMember_of_memberChart σ hn hc h fun j ↦ ?_
  set T := σ.toPBordSimplex.I (Fin.last (k + n))
  have hv : (T.a j s + T.b j s) / 2 ∈ Ioo ((lastTwoIntervals σ.toPBordSimplex.I).lo 1 j s)
      ((lastTwoIntervals σ.toPBordSimplex.I).hi 1 j s) := by
    have := T.lt j s
    show _ ∈ Ioo (T.a j s) (T.b j s)
    constructor <;> linarith
  simp only [hF, hdom, funext hF]
  obtain ⟨Y, hY, hYv⟩ := hμ.exists_level s j _ hv
  exact ⟨⟨Y, ⟨hY, hYv⟩, fun Z hZ ↦ hμ.unique s j _ hv Z hZ.1 Y hY hZ.2 hYv⟩,
    fun Z hZ hZv ↦ hμ.rise s j _ hv Z hZ hZv⟩

end TangleGeneral.Higher
