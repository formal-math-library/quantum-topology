import Canon.TangleGeneral.Generation.Proofs.CentredStep.Class
import Mathlib.Topology.Order.IntermediateValue

/-!
# Members which are one arc through their new point

A member of a family is one arc through its new point when it has no other horizontal point and
the part at the heights of any interval around that of the point is connected.  So both legs are
monotone and the member has nothing else.  Smaller boxes which keep the point keep this: such a
member cannot cross the intervals of the directions of space.

## Main definitions

* `TangleGeneral.Generation.memberSet`: the points of one member.
* `TangleGeneral.Generation.IsArcMember`: the property.
* `TangleGeneral.Generation.oneMinimum`, `oneMaximum`: the classes of the steps to the minima and
  to the maxima.

## Main results

* `TangleGeneral.Generation.isMemberCondition_isArcMember`: smaller boxes keep it.
* `TangleGeneral.Generation.isCentredStep_oneMinimum`, `isCentredStep_oneMaximum`.
-/

open CategoryTheory Set HigherBord HigherTangle
open TangleGeneral.Local (Sub)

noncomputable section

namespace TangleGeneral.Generation

variable {k l m : ℕ} {kk kk' : Fin (k + 1) → ℕ} {P₀ : PointCondition k}

/-- The points of the member over a parameter. -/
def memberSet (σ : MarkedSimplex kk l) (s : ExtSimplex l) : Set (Fin (k + 1) → ℝ) :=
  {y | ((0 : Fin 0 → ℝ), y, s) ∈ σ.M}

/-- **Each member is one arc through its new point.** -/
structure IsArcMember (P₀ : PointCondition k) (σ : MarkedSimplex kk l) : Prop where
  /-- The horizontal points are new. -/
  isNewPoint_of_isHorizontal : ∀ x ∈ σ.M, IsHorizontal σ.M x → IsNewPoint P₀ σ x
  /-- The part of a member at heights around that of the new point is connected. -/
  isPreconnected : ∀ (s : ExtSimplex l) (J : Set ℝ), J.OrdConnected →
    (∃ y : Fin (k + 1) → ℝ,
      IsNewPoint P₀ σ ((0 : Fin 0 → ℝ), y, s) ∧ y (Fin.last k) ∈ J) →
    _root_.IsPreconnected {y ∈ memberSet σ s | y (Fin.last k) ∈ J}

/-- Pulling back keeps arcs. -/
theorem IsArcMember.spatial (hP₀ : IsExactCondition P₀) {σ : MarkedSimplex kk l}
    (h : IsArcMember P₀ σ) (f : Fin (m + 1) → Fin (l + 1)) : IsArcMember P₀ (σ.spatial f) where
  isNewPoint_of_isHorizontal x hx hh :=
    (isNewPoint_spatial_iff hP₀ σ f x).2 (h.isNewPoint_of_isHorizontal _ hx
      ((isHorizontal_preimage_iff σ.toPBordSimplex f hx).1 hh))
  isPreconnected s J hJ := fun ⟨y, hy, hyJ⟩ ↦ h.isPreconnected (ExtSimplex.map f s) J hJ
    ⟨y, (isNewPoint_spatial_iff hP₀ σ f _).1 hy, hyJ⟩

/-- A member which is one arc stays in the gaps of its new point in the directions of space. -/
theorem IsArcMember.mem_Ioo {σ : MarkedSimplex kk l} (h : IsArcMember P₀ σ) {s : ExtSimplex l}
    {c y : Fin (k + 1) → ℝ} (hc : IsNewPoint P₀ σ ((0 : Fin 0 → ℝ), c, s))
    (hy : y ∈ memberSet σ s) (i : Fin k) {j j' : Fin (kk i.castSucc + 1)}
    (hj : (σ.I i.castSucc).a j s < c i.castSucc) (hj' : c i.castSucc < (σ.I i.castSucc).b j' s) :
    y i.castSucc ∈ Ioo ((σ.I i.castSucc).a j s) ((σ.I i.castSucc).b j' s) := by
  have hconn := (h.isPreconnected s univ ordConnected_univ ⟨c, hc, trivial⟩).image
    (fun z : Fin (k + 1) → ℝ ↦ z i.castSucc) (continuous_apply _).continuousOn
  have hmem : ∀ z ∈ memberSet σ s, z i.castSucc ∈
      (fun z : Fin (k + 1) → ℝ ↦ z i.castSucc) '' {z ∈ memberSet σ s | z (Fin.last k) ∈ univ} :=
    fun z hz ↦ ⟨z, ⟨hz, trivial⟩, rfl⟩
  have hoff : ∀ t ∈ (fun z : Fin (k + 1) → ℝ ↦ z i.castSucc) ''
      {z ∈ memberSet σ s | z (Fin.last k) ∈ univ}, ∀ j₀,
      ¬ ((σ.I i.castSucc).a j₀ s ≤ t ∧ t ≤ (σ.I i.castSucc).b j₀ s) := by
    rintro _ ⟨z, ⟨hz, -⟩, rfl⟩ j₀
    exact not_mem_interval_castSucc σ.toPBordSimplex hz i j₀
  refine ⟨not_le.1 fun hle ↦ ?_, not_le.1 fun hle ↦ ?_⟩
  · exact hoff _ (hconn.ordConnected.out (hmem y hy) (hmem c hc.1) ⟨hle, hj.le⟩) j
      ⟨le_rfl, ((σ.I i.castSucc).lt j s).le⟩
  · exact hoff _ (hconn.ordConnected.out (hmem c hc.1) (hmem y hy) ⟨hj'.le, hle⟩) j'
      ⟨((σ.I i.castSucc).lt j' s).le, le_rfl⟩

/-- Smaller boxes which keep the new point keep arcs. -/
theorem IsArcMember.reindex (hP₀ : IsExactCondition P₀) {σ : MarkedSimplex kk l}
    (h : IsArcMember P₀ σ) (g : ∀ i : Fin (k + 1), Fin (kk' i + 1) →o Fin (kk i + 1)) :
    IsArcMember P₀ (σ.reindex g) where
  isNewPoint_of_isHorizontal x hx hh :=
    (isNewPoint_reindex_iff hP₀ σ g x).2 ⟨hx.2,
      h.isNewPoint_of_isHorizontal x hx.1 ((isHorizontal_inter_iff _ hx.2).1 hh)⟩
  isPreconnected s J hJ := by
    rintro ⟨c, hc, hcJ⟩
    obtain ⟨hcb, hcσ⟩ := (isNewPoint_reindex_iff hP₀ σ g _).1 hc
    set a := (σ.I (Fin.last k)).a (g (Fin.last k) 0) s
    set b := (σ.I (Fin.last k)).b (g (Fin.last k) (Fin.last _)) s
    have e : {y ∈ memberSet (σ.reindex g) s | y (Fin.last k) ∈ J} =
        {y ∈ memberSet σ s | y (Fin.last k) ∈ J ∩ Ioo a b} := by
      ext y
      refine ⟨fun ⟨hy, hyJ⟩ ↦ ⟨hy.1, hyJ, hy.2 (Fin.last k)⟩,
        fun ⟨hy, hyJ, hyb⟩ ↦ ⟨⟨hy, fun i ↦ ?_⟩, hyJ⟩⟩
      induction i using Fin.lastCases with
      | last => exact hyb
      | cast i => exact h.mem_Ioo hcσ hy i (hcb i.castSucc).1 (hcb i.castSucc).2
    rw [e]
    exact h.isPreconnected s _ (hJ.inter ordConnected_Ioo)
      ⟨c, hcσ, hcJ, hcb (Fin.last k)⟩

/-- **Being one arc is a member condition.** -/
theorem isMemberCondition_isArcMember (hP₀ : IsExactCondition P₀) :
    IsMemberCondition P₀ (fun σ ↦ IsArcMember P₀ σ) :=
  ⟨fun _ f _ h ↦ h.spatial hP₀ f, fun _ g _ h _ ↦ h.reindex hP₀ g⟩

/-- The curves which are regular or one minimum with its arc in each member. -/
abbrev oneMinimum (k : ℕ) : Sub (Marked k) :=
  onePointSub isExactCondition_noPoint (isLocalCondition_minimumPoint (k := k))
    (isMemberCondition_isArcMember isExactCondition_noPoint)

/-- The curves with only minima, or one marked maximum with its arc in each member. -/
abbrev oneMaximum (k : ℕ) : Sub (Marked k) :=
  onePointSub isExactCondition_minimumPoint (isLocalCondition_extremumPoint (k := k))
    (isMemberCondition_isArcMember isExactCondition_minimumPoint)

/-- One minimum in each member is a centred step over the regular curves. -/
theorem isCentredStep_oneMinimum (k : ℕ) :
    IsCentredStep isExactCondition_noPoint (oneMinimum k) :=
  isCentredStep_onePointSub _ _ _ (regularCurves_le_minimaCurves k)

/-- One maximum in each member is a centred step over the minima. -/
theorem isCentredStep_oneMaximum (k : ℕ) :
    IsCentredStep isExactCondition_minimumPoint (oneMaximum k) :=
  isCentredStep_onePointSub _ _ _ (minimaCurves_le_maximaCurves k)

end TangleGeneral.Generation
