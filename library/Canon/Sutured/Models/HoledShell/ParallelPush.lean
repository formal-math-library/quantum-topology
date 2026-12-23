/-
An isotopy of the holed shell's diagrams that is no handleslide.
-/
import Canon.Lemmas.Manifold3.HandleslideDegree
import Canon.Lemmas.Sutured.DiagramCircles
import Canon.Sutured.Models.HoledShell.Handleslide

/-!
# A parallel push on the holed shell

Growing the round circle of radius `1/4` to the radius `1/3` is an isotopy of diagrams and no
handleslide, although the old and the new circle are disjoint: seen from the hole, neither of
them winds, while the circle about the hole winds once, so the three bound no pair of pants.

## Main results

* `Sutured.HoledShell.isIsotopy_pushed`, `Sutured.HoledShell.not_isHandleslide_pushed`.
-/

open scoped Manifold ContDiff Topology
open Set

noncomputable section

namespace Sutured.HoledShell

open Shell (graphCircle)

/-- The radius `1/3` is within range. -/
theorem abs_neg_log_three : 21 / 20 ≤ |(-Real.log 3)| ∧ |(-Real.log 3)| ≤ 3 / 2 := by
  rw [abs_neg]
  exact abs_log_three

/-- The diagram with the round circle of radius `1/3`. -/
def pushedDiagram : BalancedDiagram sutures := diagram (-Real.log 3) abs_neg_log_three

/-- The level of the round circle during the push. -/
def pushLevel (t : unitInterval) : ℝ := -((1 - (t : ℝ)) * Real.log 4 + (t : ℝ) * Real.log 3)

theorem pushLevel_bound (t : unitInterval) :
    21 / 20 ≤ |pushLevel t| ∧ |pushLevel t| ≤ 3 / 2 := by
  have h3 := abs_log_three
  have h4 := abs_neg_log_four
  rw [abs_neg, abs_of_pos (Real.log_pos (by norm_num : (1 : ℝ) < 4))] at h4
  rw [abs_of_pos (Real.log_pos (by norm_num : (1 : ℝ) < 3))] at h3
  have hl : Real.log 3 ≤ Real.log 4 := Real.log_le_log (by norm_num) (by norm_num)
  rw [pushLevel, abs_neg, abs_of_nonneg]
  · constructor <;> nlinarith [t.2.1, t.2.2]
  · nlinarith [t.2.1, t.2.2, Real.log_pos (by norm_num : (1 : ℝ) < 3)]

/-- The round lower circle does not wind about the hole. -/
theorem re_one_sub_pos {b : ℝ} (hb : b < 0) (u : Circle) :
    0 < ((1 : ℂ) - circleMap (lowerTwist b) 0 u).re := by
  have h := Complex.re_le_norm (circleMap (lowerTwist b) 0 u)
  have hn : ‖circleMap (lowerTwist b) 0 u‖ = Real.exp b := by
    simp [circleMap, lowerTwist, Shell.norm_graphCircle]
  have := Real.exp_lt_one_iff.2 hb
  simp only [Complex.sub_re, Complex.one_re]
  linarith

theorem lowerInM_congr {b b' : ℝ} (h : b = b') (hb : 21 / 20 ≤ |b| ∧ |b| ≤ 3 / 2)
    (hb' : 21 / 20 ≤ |b'| ∧ |b'| ≤ 3 / 2) :
    (diagram b hb).lowerInM = (diagram b' hb').lowerInM := by
  subst h
  rfl

/-- The lower circles depend continuously on the level. -/
theorem continuous_pushCircle (i : Fin 2) :
    Continuous fun p : unitInterval × Circle =>
      circleMap (lowerTwist (pushLevel p.1)) i p.2 := by
  fin_cases i
  · simp only [circleMap, lowerTwist, graphCircle, pushLevel, Fin.zero_eta, Matrix.cons_val_zero]
    fun_prop
  · exact ((contMDiff_circleMap (lowerTwist 0) 1).continuous.comp continuous_snd).congr
      fun p => by simp [circleMap, lowerTwist]

/-- Growing the round circle from radius `1/4` to `1/3` is an isotopy. -/
theorem isIsotopy_pushed : BalancedDiagram.IsIsotopy smallDiagram pushedDiagram := by
  have h0 : pushLevel 0 = -Real.log 4 := by simp [pushLevel]
  have h1 : pushLevel 1 = -Real.log 3 := by simp [pushLevel]
  refine ⟨rfl, rfl, ?_, ⟨fun i p => smallDiagram.upperInM i p.2,
    fun i => (smallDiagram.isEmbedding.continuous.comp
      (smallDiagram.upper_isSmoothEmbedding i).isEmbedding.continuous).comp continuous_snd,
    fun _ => rfl, fun _ => rfl, fun _ => ⟨fun i => ⟨smallDiagram.isEmbedding.comp
      (smallDiagram.upper_isSmoothEmbedding i).isEmbedding, ?_⟩, fun i j hij => ?_⟩⟩⟩
  · refine ⟨fun i p => (diagram (pushLevel p.1) (pushLevel_bound p.1)).lowerInM i p.2,
      fun i => ?_, fun i => ?_, fun i => ?_, fun t => ⟨fun i => ⟨?_, ?_⟩, fun i j hij => ?_⟩⟩
    · exact contMDiff_inclusion.continuous.comp
        (Continuous.subtype_mk (continuous_pushCircle i) _)
    · exact congrArg range (congrFun (lowerInM_congr h0 (pushLevel_bound 0) abs_neg_log_four) (i : Fin 2))
    · exact congrArg range (congrFun (lowerInM_congr h1 (pushLevel_bound 1) abs_neg_log_three) (i : Fin 2))
    · exact isEmbedding_inclusion.comp
        ((diagram _ (pushLevel_bound t)).lower_isSmoothEmbedding i).isEmbedding
    · rintro _ ⟨u, rfl⟩
      exact ⟨mem_range_self _, notMem_empty _⟩
    · refine disjoint_left.2 ?_
      rintro _ ⟨u, rfl⟩ ⟨v, hv⟩
      exact disjoint_left.1 ((diagram _ (pushLevel_bound t)).lower_pairwise_disjoint
        (i := (i : Fin 2)) (j := (j : Fin 2)) hij) (mem_range_self u)
        ⟨v, isEmbedding_inclusion.injective hv⟩
  · rintro _ ⟨u, rfl⟩
    exact ⟨mem_range_self _, notMem_empty _⟩
  · show Disjoint (range (smallDiagram.inclusion ∘ smallDiagram.upper i))
      (range (smallDiagram.inclusion ∘ smallDiagram.upper j))
    rw [range_comp, range_comp, disjoint_image_iff smallDiagram.isEmbedding.injective]
    exact smallDiagram.upper_pairwise_disjoint hij

/-- The round circles of radii `1/4` and `1/3` are disjoint. -/
theorem disjoint_lowerInM_pushed :
    Disjoint (range (smallDiagram.lowerInM (0 : Fin 2)))
      (range (pushedDiagram.lowerInM (0 : Fin 2))) := by
  rw [Set.disjoint_left]
  rintro _ ⟨u, rfl⟩ ⟨v, hv⟩
  have h : circleMap (lowerTwist (-Real.log 3)) 0 v = circleMap (lowerTwist (-Real.log 4)) 0 u :=
    congrArg Subtype.val (isEmbedding_inclusion.injective hv)
  have h' := congrArg norm h
  simp [circleMap, lowerTwist, Shell.norm_graphCircle, Real.exp_neg, Real.exp_log] at h'

/-- The push leaves the circle about the hole in place. -/
theorem range_lowerInM_pushed (l : Fin 2) (hl : l ≠ 0) :
    range (pushedDiagram.lowerInM l) = range (smallDiagram.lowerInM l) := by
  have key : ∀ k : Fin 2, k ≠ 0 → k = 1 := by decide
  obtain rfl := key l hl
  exact congrArg range (funext fun u => congrArg inclusion (Subtype.ext rfl))

/-- The direction from a point of the surface to the centre of the hole. -/
def holeDirection : HoledShell → Circle :=
  Function.extend inclusion (fun w : Plane => Circle.direction ((1 : ℂ) - w)
    (sub_ne_zero.2 fun h => by have := w.2.2; rw [← h] at this; norm_num at this)) fun _ => 1

theorem continuousOn_holeDirection : ContinuousOn holeDirection (range inclusion) := by
  rw [continuousOn_iff_continuous_domRestrict]
  set e := isEmbedding_inclusion.toHomeomorph
  refine ((Circle.continuous_direction (G := fun w : Plane => (1 : ℂ) - w) (by fun_prop)
    fun w => sub_ne_zero.2 fun h => by
      have := w.2.2; rw [← h] at this; norm_num at this).comp e.symm.continuous).congr ?_
  rintro ⟨_, w, rfl⟩
  rw [Function.comp_apply, domRestrict_apply, holeDirection, isEmbedding_inclusion.injective.extend_apply]
  congr 2; exact congrArg Subtype.val (e.symm_apply_apply w)

theorem holeDirection_lowerInM {b : ℝ} (hb : 21 / 20 ≤ |b| ∧ |b| ≤ 3 / 2) (i : Fin 2) (u : Circle) :
    ∃ h0, holeDirection (inclusion (lowerCircle hb i u)) =
      Circle.direction ((1 : ℂ) - circleMap (lowerTwist b) i u) h0 :=
  ⟨_, isEmbedding_inclusion.injective.extend_apply _ _ _⟩

/-- Seen from the hole, a small round circle does not wind. -/
theorem exists_degree_zero_round {b : ℝ} (hb : 21 / 20 ≤ |b| ∧ |b| ≤ 3 / 2) (hneg : b < 0) :
    ∃ a : C(Circle, Circle), (∀ u, a u = holeDirection (inclusion (lowerCircle hb 0 u))) ∧
      Circle.degree a = 0 := by
  have hc : Continuous fun u => (1 : ℂ) - circleMap (lowerTwist b) 0 u :=
    continuous_const.sub (contMDiff_circleMap _ 0).continuous
  have h0 : ∀ u, (1 : ℂ) - circleMap (lowerTwist b) 0 u ≠ 0 := fun u h0 => by
    have := re_one_sub_pos hneg u
    rw [h0] at this
    exact lt_irrefl _ this
  refine ⟨_, fun u => ?_, Circle.degree_direction_eq_zero_of_re_pos hc h0 (re_one_sub_pos hneg)⟩
  obtain ⟨h0', he⟩ := holeDirection_lowerInM hb 0 u
  exact he.symm

/-- Seen from the hole, the circle about it winds once. -/
theorem holeDirection_hole {b : ℝ} (hb : 21 / 20 ≤ |b| ∧ |b| ≤ 3 / 2) (u : Circle) :
    holeDirection (inclusion (lowerCircle hb 1 u)) = (-1 : Circle) * u := by
  obtain ⟨h0, he⟩ := holeDirection_lowerInM hb 1 u
  refine he.trans (Circle.direction_eq_of_eq_mul h0 (by norm_num : (0 : ℝ) < 1 / 4) ?_)
  simp [circleMap, lowerTwist, graphCircle, Complex.real_smul]

theorem isEmbedding_lowerInM {b : ℝ} (hb : 21 / 20 ≤ |b| ∧ |b| ≤ 3 / 2) (i : Fin 2) :
    Topology.IsEmbedding ((diagram b hb).lowerInM i) :=
  isEmbedding_inclusion.comp ((diagram _ hb).lower_isSmoothEmbedding i).isEmbedding

/-- A parallel push is no handleslide. -/
theorem not_isHandleslide_pushed :
    ¬ BalancedDiagram.IsHandleslide smallDiagram pushedDiagram := by
  have hne : range (pushedDiagram.lowerInM (0 : Fin 2)) ≠
      range (smallDiagram.lowerInM (0 : Fin 2)) := fun h =>
    disjoint_left.1 disjoint_lowerInM_pushed (mem_range_self 1) (h ▸ mem_range_self 1)
  rintro ⟨_, -, ⟨h, -⟩ | ⟨-, h⟩⟩
  swap
  · exact hne (h (0 : Fin 2))
  obtain ⟨i, j, hij, hl, hrel⟩ := h.exists_units_degree (isEmbedding_lowerInM abs_neg_log_four)
    (isEmbedding_lowerInM abs_neg_log_three) (φ := holeDirection)
    (continuousOn_holeDirection.mono sdiff_subset)
  have hj : j = (0 : Fin 2) := by
    by_contra hj
    exact hne (hl (0 : Fin 2) (Ne.symm hj))
  subst hj
  have key : ∀ k : Fin 2, k ≠ 0 → k = 1 := by decide
  have hi : i = (1 : Fin 2) := key i hij
  subst hi
  obtain ⟨a₂, h₂, d₂⟩ := exists_degree_zero_round abs_neg_log_four
    (neg_neg_of_pos (Real.log_pos (by norm_num)))
  obtain ⟨a₃, h₃, d₃⟩ := exists_degree_zero_round abs_neg_log_three
    (neg_neg_of_pos (Real.log_pos (by norm_num)))
  obtain ⟨ε₁, ε₂, ε₃, hsum⟩ := hrel (Homeomorph.mulLeft (-1 : Circle) : C(Circle, Circle)) a₂ a₃
    (fun u => (holeDirection_hole abs_neg_log_four u).symm) h₂ h₃
  rw [d₂, d₃, mul_zero, mul_zero, add_zero, add_zero] at hsum
  rcases Circle.degree_homeomorph (Homeomorph.mulLeft (-1 : Circle)) with hs | hs <;>
    rw [hs] at hsum <;> simp at hsum

end Sutured.HoledShell
