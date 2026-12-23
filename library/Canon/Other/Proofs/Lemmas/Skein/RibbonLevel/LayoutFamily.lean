import Canon.Other.Proofs.Lemmas.Skein.RibbonLevel.EventShape
import Mathlib.Topology.Order.IntermediateValue

/-!
# Continuous families of layouts

In a continuous family of layouts a segment that does not become horizontal keeps its direction up
or down, and its places and framings at heights depend continuously on the time; what happens at a
vertex or coupon stays while no segment there becomes horizontal.

## Main definitions

* `Canon.Skein.RibbonLevel.Layout.IsFamily`: continuous families with fixed ends.
-/

noncomputable section

open Set

namespace Canon.Skein.RibbonLevel

universe u v

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}
  {S : Shape κ Coupon}

namespace Layout

/-- A continuous family of layouts with fixed levels at the bottom and the top. -/
structure IsFamily (L : ℝ → Layout S) : Prop where
  continuous_vertex : ∀ v, Continuous fun t => (L t).vertex v
  continuous_coupon : ∀ c, Continuous fun t => (L t).coupon c
  bottom_eq : ∀ t, (L t).bottom = (L 0).bottom
  top_eq : ∀ t, (L t).top = (L 0).top

/-- A single layout is a family. -/
theorem isFamily_const (L : Layout S) : IsFamily fun _ => L :=
  ⟨fun _ => continuous_const, fun _ => continuous_const, fun _ => rfl, fun _ => rfl⟩

/-- A family run through in another continuous way is one. -/
theorem IsFamily.comp {L : ℝ → Layout S} (hF : IsFamily L) {φ : ℝ → ℝ} (hφ : Continuous φ) :
    IsFamily fun t => L (φ t) :=
  ⟨fun v => (hF.continuous_vertex v).comp hφ, fun c => (hF.continuous_coupon c).comp hφ,
    fun _ => (hF.bottom_eq _).trans (hF.bottom_eq (φ 0)).symm,
    fun _ => (hF.top_eq _).trans (hF.top_eq (φ 0)).symm⟩

variable {L : ℝ → Layout S} (hF : IsFamily L)
include hF

@[fun_prop]
theorem IsFamily.continuous_pos (n : S.Node) : Continuous fun t => (L t).pos n := by
  rcases n with v | c | i | j
  · exact (hF.continuous_vertex v).fst
  · exact hF.continuous_coupon c
  · simp only [pos, hF.bottom_eq]
    exact continuous_const
  · simp only [pos, hF.top_eq]
    exact continuous_const

theorem IsFamily.continuous_stopFrame (a : Stop S.label S.numBottom S.numTop) :
    Continuous fun t => (L t).stopFrame a := by
  rcases a with p | i | j
  · exact continuous_const
  · simp only [stopFrame, hF.bottom_eq]
    exact continuous_const
  · simp only [stopFrame, hF.top_eq]
    exact continuous_const

theorem IsFamily.continuous_frame (k : Fin S.numSegments) (b : Bool) :
    Continuous fun t => (L t).frame k b := by
  cases b
  · rcases h : S.tail k with v | a <;> simp only [frame, h, Sum.elim_inl, Sum.elim_inr]
    exacts [(hF.continuous_vertex v).snd, hF.continuous_stopFrame a.1]
  · rcases h : S.head k with v | a <;> simp only [frame, h, Sum.elim_inl, Sum.elim_inr]
    exacts [(hF.continuous_vertex v).snd, hF.continuous_stopFrame a.1]

theorem IsFamily.continuous_dir (k : Fin S.numSegments) : Continuous fun t => (L t).dir k := by
  unfold dir
  exact (hF.continuous_pos _).sub (hF.continuous_pos _)

theorem IsFamily.continuous_height (a : S.EventNode) : Continuous fun t => (L t).height a := by
  simp only [height_eq]
  exact (PiLp.continuous_apply 2 _ 1).comp (hF.continuous_pos _)

section Segment

variable {k : Fin S.numSegments} (hk : ∀ t, (L t).dir k 1 ≠ 0)
include hk

/-- A segment keeps its direction up or down. -/
theorem IsFamily.dir_pos_iff (t : ℝ) : 0 < (L t).dir k 1 ↔ 0 < (L 0).dir k 1 := by
  have hc : Continuous fun t => (L t).dir k 1 :=
    (PiLp.continuous_apply 2 _ 1).comp (hF.continuous_dir k)
  constructor <;> intro h <;> by_contra hn <;> push Not at hn
  · obtain ⟨s, -, hs'⟩ := intermediate_value_uIcc (a := (0 : ℝ)) (b := t) hc.continuousOn
      (Icc_subset_uIcc ⟨hn, h.le⟩ : (0 : ℝ) ∈ _)
    exact hk s hs'
  · obtain ⟨s, -, hs'⟩ := intermediate_value_uIcc (a := t) (b := (0 : ℝ)) hc.continuousOn
      (Icc_subset_uIcc ⟨hn, h.le⟩ : (0 : ℝ) ∈ _)
    exact hk s hs'

/-- The end of a segment stays. -/
theorem IsFamily.segmentEnd_eq (t : ℝ) : (L t).segmentEnd k = (L 0).segmentEnd k := by
  simp only [segmentEnd, hF.dir_pos_iff hk t]

theorem IsFamily.continuous_slope : Continuous fun t => slope ((L t).dir k) := by
  unfold slope
  exact (((PiLp.continuous_apply 2 _ 1).comp (hF.continuous_dir k)).inv₀ fun t => hk t).smul
    (continuous_planeCoords.comp (hF.continuous_dir k))

/-- Places and framings of a segment depend continuously on the time and the heights. -/
theorem IsFamily.continuous_levelPoint {X : Type*} [TopologicalSpace X]
    {τ h h' : X → ℝ} (hτ : Continuous τ) (hh : Continuous h) (hh' : Continuous h') :
    Continuous fun x => (L (τ x)).levelPoint k (h x) (h' x) := by
  have hd : Continuous fun x => (L (τ x)).dir k := (hF.continuous_dir k).comp hτ
  have hd₁ : Continuous fun x => (L (τ x)).dir k 1 := (PiLp.continuous_apply 2 _ 1).comp hd
  have hp : Continuous fun x => (L (τ x)).pos (S.node k false) := (hF.continuous_pos _).comp hτ
  have hf₀ : Continuous fun x => (L (τ x)).frame k false := (hF.continuous_frame k false).comp hτ
  have hf₁ : Continuous fun x => (L (τ x)).frame k true := (hF.continuous_frame k true).comp hτ
  have hpar : ∀ {g : X → ℝ}, Continuous g → Continuous fun x => (L (τ x)).paramAt k (g x) :=
    fun hg => (hg.sub ((PiLp.continuous_apply 2 _ 1).comp hp)).div hd₁ fun x => hk _
  have hfr : Continuous fun x => (L (τ x)).frameAt k ((L (τ x)).paramAt k (h' x)) := by
    unfold frameAt
    exact ((continuous_const.sub (hpar hh')).smul hf₀).add ((hpar hh').smul hf₁)
  unfold levelPoint point horizontalPart
  exact (continuous_planeCoords.comp (hp.add ((hpar hh).smul hd))).prodMk
    ((continuous_planeCoords.comp hfr).sub
      ((((PiLp.continuous_apply 2 _ 1).comp hfr).div hd₁ fun x => hk _).smul
        (continuous_planeCoords.comp hd)))

end Segment

/-- What happens at a vertex or coupon stays while no segment there is horizontal. -/
theorem IsFamily.eventAt_eq {a : S.EventNode} (ha : ∀ t, (L t).IsSloped a) (t : ℝ) :
    (L t).eventAt a = (L 0).eventAt a := by
  rcases a with v | c
  · simp only [eventAt,
      hF.dir_pos_iff (fun t => ha t _ true (S.node_segmentAt v true)) t,
      hF.dir_pos_iff (fun t => ha t _ false (S.node_segmentAt v false)) t]
  · rfl

end Layout

end Canon.Skein.RibbonLevel

end
