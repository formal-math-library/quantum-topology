/-
The loop of the folded disc is a trivial arc of the marked disc.
-/
import Canon.Lemmas.Skein.MullerAlgebra
import Canon.Skein.Muller.Witnesses.MarkedLoop

/-!
# The loop of the folded disc bounds a disc

The closed disc with the marked point `(-1, 0)` on its boundary circle and a marked point at its
centre is cut into one folded ideal triangle, and its boundary circle, pushed into the disc, is
the loop `Skein.MarkedLoop.loop` around the centre.  The centre is a marked point in the interior
of the surface: no tangle ends over it, and the skein module of the marked disc does not see it.
So the loop is a trivial arc: the cone from the marked point of the circle over the loop, taken
at the heights of the loop, is a disc bounded by the loop and by the vertical segment between its
two ends, and the class of the loop in the skein module is zero.

## Main definitions and statements

* `Skein.MarkedLoop.cone`: the cone from the marked point of the circle over the loop.
* `Skein.MarkedLoop.isContractibleArcUnion_loopTangle`: the loop, at heights further apart than
  its width, is the union of the empty tangle and a trivial arc.
* `Skein.MarkedLoop.mk_loopTangle`: its class in the skein module of the marked disc is zero.
-/

open scoped Manifold ContDiff Topology
open Manifold Set

noncomputable section

namespace Skein

namespace MarkedLoop

open Surface Surface.FoldedDisc Real
open Skein.MarkedDisc (clamp clamp_mem clamp_of_mem)

/-- The point of the plane at the fraction `p.2` of the segment from the marked point `(-1, 0)`
of the circle to the point of the loop at the parameter `p.1`, both clamped to `[0, 1]`. -/
def coneCurve (p : ℝ × ℝ) : EuclideanSpace ℝ (Fin 2) :=
  (1 - clamp p.2) • loopCurve 0 + clamp p.2 • loopCurve (clamp p.1)

/-- The segment from the marked point of the circle to a point of the loop lies in the closed
unit disc. -/
theorem norm_coneCurve_le (p : ℝ × ℝ) : ‖coneCurve p‖ ≤ 1 := by
  have hu := clamp_mem p.2
  have h0 : ‖loopCurve 0‖ ≤ 1 := norm_loopCurve_le ⟨le_rfl, zero_le_one⟩
  have h1 : ‖loopCurve (clamp p.1)‖ ≤ 1 := norm_loopCurve_le (clamp_mem p.1)
  calc ‖coneCurve p‖ ≤ ‖(1 - clamp p.2) • loopCurve 0‖ + ‖clamp p.2 • loopCurve (clamp p.1)‖ :=
        norm_add_le _ _
    _ = (1 - clamp p.2) * ‖loopCurve 0‖ + clamp p.2 * ‖loopCurve (clamp p.1)‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith [hu.2]),
          Real.norm_of_nonneg hu.1]
    _ ≤ (1 - clamp p.2) * 1 + clamp p.2 * 1 := by
        gcongr
        · linarith [hu.2]
        · exact hu.1
    _ = 1 := by ring

/-- The cone from the marked point of the circle over the loop, in the disc. -/
def cone (p : ℝ × ℝ) : ClosedBall 2 :=
  ClosedBall.mk (coneCurve p) (norm_coneCurve_le p)

/-- Clamping a parameter to `[0, 1]` is continuous. -/
theorem continuous_clamp : Continuous clamp :=
  continuous_const.max (continuous_id.min continuous_const)

/-- The cone is continuous. -/
theorem continuous_cone : Continuous cone := by
  refine ClosedBall.isEmbedding_val.continuous_iff.2 ?_
  change Continuous coneCurve
  unfold coneCurve
  have h1 : Continuous fun p : ℝ × ℝ => clamp p.2 := continuous_clamp.comp continuous_snd
  have h2 : Continuous fun p : ℝ × ℝ => loopCurve (clamp p.1) :=
    contDiff_loopCurve.continuous.comp (continuous_clamp.comp continuous_fst)
  exact ((continuous_const.sub h1).smul continuous_const).add (h1.smul h2)

/-- The loop ends where it starts, as a curve of the plane. -/
theorem loopCurve_one_eq : loopCurve 1 = loopCurve 0 := by
  rw [← loop_val ⟨zero_le_one, le_rfl⟩, ← loop_val ⟨le_rfl, zero_le_one⟩, loop_one_eq]

/-- **The loop of the folded disc bounds a disc.**  The centre of the disc is a marked point in
the interior of the surface, where no tangle ends; the cone from the marked point of the circle
over the loop, at the heights of the loop, is a disc bounded by the loop and the vertical
segment between its two ends. -/
theorem isContractibleArcUnion_loopTangle (h₀ h₁ : ℝ) (hh : 2 < |h₀ - h₁|) :
    (StatedTangle.empty (𝓡∂ 2) ((opens : Set (ClosedBall 2))ᶜ) Unit).IsContractibleArcUnion
      (loopTangle h₀ h₁ hh) := by
  have hne : h₁ - h₀ ≠ 0 := by
    intro h
    have : h₀ - h₁ = 0 := by linarith
    rw [this, abs_zero] at hh
    linarith
  refine ⟨0, 1, fun i => i.elim0,
    fun _ => verticalBand loop (fun t => h₀ + (h₁ - h₀) * t) 1,
    fun _ b => bif b then () else (), 0,
    fun p => (cone p, h₀ + (h₁ - h₀) * p.1),
    isTangleParam_loop h₀ h₁ hh, rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine Prod.ext ?_ (funext fun l => ?_)
    · change (∅ : Set _) = _
      rw [bandSystemSet_fin_zero_one, sdiff_self]
    · change (∅ : Set _) = bandEnds _ _ l \ _
      symm
      rw [sdiff_eq_empty]
      rintro p ⟨j, s, hs, ⟨-, rfl⟩ | ⟨-, rfl⟩⟩
      · exact ⟨(0, s), ⟨⟨le_rfl, zero_le_one⟩, hs⟩, rfl⟩
      · exact ⟨(1, s), ⟨⟨zero_le_one, le_rfl⟩, hs⟩, rfl⟩
  · exact (continuous_cone.prodMk (by fun_prop)).continuousOn
  · intro t ht
    refine ⟨Prod.ext (ClosedBall.ext ?_) (by simp [verticalBand]), ?_⟩
    · change coneCurve (t, 1) = (loop t).val
      rw [loop_val ht]
      simp [coneCurve, clamp_of_mem ht, clamp_of_mem (t := 1) ⟨zero_le_one, le_rfl⟩]
    · rw [compl_opens]
      have e : cone (t, 0) = loop 0 := by
        refine ClosedBall.ext ?_
        change coneCurve (t, 0) = (loop 0).val
        rw [loop_val ⟨le_rfl, zero_le_one⟩]
        simp [coneCurve, clamp_of_mem (t := 0) ⟨le_rfl, zero_le_one⟩]
      change cone (t, 0) ∈ marks
      rw [e]
      exact loop_zero_mem_marks
  · intro u hu
    constructor
    · refine Prod.ext (ClosedBall.ext ?_) (by simp [verticalBand])
      change coneCurve (0, u) = (loop 0).val
      rw [loop_val ⟨le_rfl, zero_le_one⟩]
      simp only [coneCurve, clamp_of_mem hu, clamp_of_mem (t := 0) ⟨le_rfl, zero_le_one⟩]
      rw [← add_smul]
      simp
    · refine Prod.ext (ClosedBall.ext ?_) (by simp [verticalBand])
      change coneCurve (1, u) = (loop 1).val
      rw [loop_val ⟨zero_le_one, le_rfl⟩]
      simp only [coneCurve, clamp_of_mem hu, clamp_of_mem (t := 1) ⟨zero_le_one, le_rfl⟩]
      rw [loopCurve_one_eq, ← add_smul]
      simp
  · rintro ⟨t, u⟩ ⟨ht, hu⟩ ⟨t', u'⟩ ⟨ht', hu'⟩ h
    have e2 : t = t' := by
      have := congrArg Prod.snd h
      simp only at this
      have h3 : (h₁ - h₀) * (t - t') = 0 := by linarith
      rcases mul_eq_zero.1 h3 with h4 | h4
      · exact absurd h4 hne
      · linarith
    subst e2
    have e1 : coneCurve (t, u) = coneCurve (t, u') := congrArg (fun x : ClosedBall 2 × ℝ => x.1.val) h
    simp only [coneCurve, clamp_of_mem hu, clamp_of_mem hu', clamp_of_mem ht] at e1
    have e3 : (u - u') • (loopCurve t - loopCurve 0) = 0 := by
      have : (u - u') • (loopCurve t - loopCurve 0) =
          ((1 - u) • loopCurve 0 + u • loopCurve t) -
            ((1 - u') • loopCurve 0 + u' • loopCurve t) := by
        module
      rw [this, e1, sub_self]
    rcases smul_eq_zero.1 e3 with h4 | h4
    · left
      have : u = u' := by linarith
      rw [this]
    · right
      refine ⟨rfl, ?_⟩
      rcases eq_of_loopCurve_eq ht ⟨le_rfl, zero_le_one⟩ (sub_eq_zero.1 h4) with h5 | h5 | h5
      · exact Or.inl h5
      · exact Or.inl h5.1
      · exact Or.inr h5.1
  · exact disjoint_bot_right

/-- The class of the loop of the folded disc in the skein module of the marked disc is zero: the
loop is a trivial arc. -/
theorem mk_loopTangle (R : Type*) [CommRing R] (q : Rˣ) (h₀ h₁ : ℝ) (hh : 2 < |h₀ - h₁|) :
    MullerSkein.mk (ClosedBall.orientation 2) ((opens : Set (ClosedBall 2))ᶜ) R q
      (loopTangle h₀ h₁ hh) = 0 :=
  MullerSkein.mk_contractibleArc _ _ _ _ (isContractibleArcUnion_loopTangle h₀ h₁ hh)

end MarkedLoop

end Skein
