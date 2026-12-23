/-
The twist of two classes of curves against a third, read from a chosen line and side.
-/
import Canon.Surface.ConjugacyProblem.Proofs.Twist.Agree

/-!
# Twists of classes of curves

For each class a line over a carrier and an element crossing it are chosen: the line orders its
translates and the element chooses a side.  The twist of two classes which meet the first is the
twist of some lines over them across the chosen line, the second read from the chosen side.  Any
other choice of these lines gives the same number up to a constant, and any other choice of the
first line the same absolute value up to a constant.

## Main definitions

* `NormalSurfaces.Conjugacy.MarkedSurface.frame`: the chosen line and element.
* `NormalSurfaces.Conjugacy.MarkedSurface.twist`: the twist.

## Main results

* `NormalSurfaces.Conjugacy.MarkedSurface.natAbs_lineTwist_sub_twist_le`: signed agreement.
* `NormalSurfaces.Conjugacy.MarkedSurface.natAbs_lineTwist_bounds`: agreement for any line.
-/

noncomputable section

open Set Function Filter Surface Topology Canon
open scoped Manifold ContDiff Pointwise

namespace NormalSurfaces.Conjugacy

variable {G : ℕ} {M : MarkedSurface G} {E : Type} [TopologicalSpace E] {p : E → M.carrier}

/-- Translates cross translates. -/
theorem Crosses.smul {S : Set E} {g : Canon.deckTransformations p} (hc : Crosses S g)
    (d : Canon.deckTransformations p) : Crosses (d • S) (d * g * d⁻¹) := by
  obtain ⟨h₁, h₂, h₃⟩ := hc
  simp only [Crosses, sameEnds_smul, mul_inv_rev, inv_inv]
  exact ⟨by simpa [mul_assoc] using h₁, by simpa [mul_assoc] using h₂,
    fun hs => h₃ (by simpa [mul_assoc] using hs)⟩

variable [SimplyConnectedSpace E] [LocallyPathConnectedSpace E] {L X Y : Line p}
  {g h s : Canon.deckTransformations p} (hp : IsCoveringMap p) (hps : Surjective p)

include hp

/-- One direction of a crossing element ends with any end off the line. -/
theorem exists_dir_sameEnds (hg : Crosses L.range g) (hs : SameEnds L.range s s) :
    ∃ h, (h = g ∨ h = g⁻¹) ∧ SameEnds L.range h s := by
  obtain ⟨o⟩ := M.nonempty_orientation
  obtain ⟨σ, hσ⟩ := exists_isSide o hp L
  obtain ⟨b, hb⟩ := hσ.exists_eventually (g := g) (L.zpow_notMem_of_sameEnds hp hg.1)
    (L.smul_lift_zero_mem hp)
  obtain ⟨b', hb'⟩ := hσ.exists_eventually (g := g⁻¹) (L.zpow_notMem_of_sameEnds hp hg.2.1)
    (L.smul_lift_zero_mem hp)
  obtain ⟨c, hc⟩ := hσ.exists_eventually (g := s) (L.zpow_notMem_of_sameEnds hp hs)
    (L.smul_lift_zero_mem hp)
  have hne : b ≠ b' := fun e => hg.2.2 ((hσ.sameEnds_iff hb hb').2 e)
  by_cases e : b = c
  · exact ⟨g, .inl rfl, (hσ.sameEnds_iff hb hc).2 e⟩
  · refine ⟨g⁻¹, .inr rfl, (hσ.sameEnds_iff hb' hc).2 ?_⟩
    revert hne e
    cases b <;> cases b' <;> cases c <;> simp

include hps

/-- A line over a curve through a point over it. -/
theorem exists_line_mem (a : SimpleClosedCurve (𝓡 2) M.carrier) {u : E} (hu : p u ∈ a.range) :
    ∃ L : Line p, L.curve = a ∧ u ∈ L.range := by
  obtain ⟨t₀, ht₀⟩ := hu
  obtain ⟨A, ⟨hA₀, hA⟩, -⟩ := hp.existsUnique_continuousMap_lifts
    ⟨a.toFun, a.contMDiff_toFun.continuous⟩ t₀ u ht₀.symm
  have hAp : ∀ t, p (A t) = a t := congrFun hA
  obtain ⟨γ, hγ⟩ :=
    (isQuotientCoveringMap_deckTransformations hp hps).apply_eq_iff_mem_orbit.1
    (show p (A (t₀ + 1)) = p (A t₀) by rw [hAp, hAp, a.periodic t₀])
  refine ⟨⟨a, A, γ, hAp, congrFun (hp.eq_of_comp_eq (g₁ := fun t => A (t + 1))
    (g₂ := fun t => γ • A t) (by fun_prop) (γ.1.continuous.comp A.continuous)
    (funext fun t => by
      show p (A (t + 1)) = p (γ • A t)
      rw [show p (γ • A t) = p (A t) from γ.2 _, hAp, hAp, a.periodic t]) t₀ hγ.symm)⟩,
    rfl, t₀, hA₀⟩

namespace MarkedSurface

variable {c x y : M.Curve}

/-- **Lines of crossing classes.** -/
theorem exists_crossing_lines (hcx : M.inter c x ≠ 0) :
    ∃ L X : Line p, M.Carries L.curve c.1 ∧ M.Carries X.curve x.1 ∧
      Crosses L.range X.elt := by
  obtain ⟨o⟩ := M.nonempty_orientation
  obtain ⟨γ, δ, hγ, hδ, ht, hmin, hmin'⟩ := M.exists_minimal_pair c x
  rw [inter_eq_ncard hγ hδ ht hmin] at hcx
  obtain ⟨z, hzγ, hzδ⟩ := nonempty_of_ncard_ne_zero hcx
  obtain ⟨u, rfl⟩ := hps z
  obtain ⟨L, rfl, huL⟩ := exists_line_mem hp hps γ hzγ
  obtain ⟨X, rfl, huX⟩ := exists_line_mem hp hps δ hzδ
  exact ⟨L, X, hγ, hδ,
    ((⟨ht, hmin, hmin', hγ.not_null, hδ.not_null⟩ : InPosition L X).crosses_iff o hp hps).2
      ⟨u, huL, huX⟩⟩

/-- A class which meets that of a line is carried by a line across it. -/
theorem exists_line_crossing (hL : M.Carries L.curve c.1) (hcx : M.inter c x ≠ 0) :
    ∃ X : Line p, M.Carries X.curve x.1 ∧ Crosses L.range X.elt := by
  obtain ⟨o⟩ := M.nonempty_orientation
  obtain ⟨L', X, hL', hX, hc⟩ := exists_crossing_lines hp hps hcx
  obtain ⟨W, hW, -, hWs⟩ := L'.exists_line_of_isHomotopicTo o hp hps hL'.not_null
    (hL.isHomotopicTo hL')
  obtain ⟨d, rfl⟩ := Line.exists_smul_eq hp hps (L := W) hW.symm
  refine ⟨d • X, hX, ?_⟩
  rw [Line.smul_range, Line.smul_elt]
  exact (hc.congr hWs (.inl rfl)).smul d

variable (p) in
/-- The chosen line over a class and an element which crosses it. -/
def frame (c : M.Curve) : Line p × Canon.deckTransformations p :=
  haveI : Nonempty (Line p × Canon.deckTransformations p) := by
    obtain ⟨γ, hγ⟩ := c.2
    obtain ⟨u, hu⟩ := hps (γ 0)
    obtain ⟨L, -, -⟩ := exists_line_mem hp hps γ (u := u) ⟨0, hu.symm⟩
    exact ⟨L, 1⟩
  Classical.epsilon fun q => M.Carries q.1.curve c.1 ∧ Crosses q.1.range q.2

/-- The chosen line carries the class and is crossed, if any class meets it. -/
theorem frame_spec (hcx : M.inter c x ≠ 0) :
    M.Carries (frame p hp hps c).1.curve c.1 ∧
      Crosses (frame p hp hps c).1.range (frame p hp hps c).2 := by
  have : Nonempty (Line p × Canon.deckTransformations p) := ⟨frame p hp hps c⟩
  obtain ⟨L, X, hL, -, hc⟩ := exists_crossing_lines hp hps hcx
  exact Classical.epsilon_spec (p := fun q : Line p × Canon.deckTransformations p =>
    M.Carries q.1.curve c.1 ∧ Crosses q.1.range q.2) ⟨(L, X.elt), hL, hc⟩

/-- The lines and direction from which the twist may be read. -/
def IsReading (c x y : M.Curve) (X Y : Line p) (g : Canon.deckTransformations p) : Prop :=
  M.Carries X.curve x.1 ∧ M.Carries Y.curve y.1 ∧
    Crosses (frame p hp hps c).1.range X.elt ∧ Crosses (frame p hp hps c).1.range Y.elt ∧
    (g = Y.elt ∨ g = Y.elt⁻¹) ∧
    SameEnds (frame p hp hps c).1.range g (frame p hp hps c).2

variable (p) in
/-- **The twist** of the third class against the second along the first. -/
def twist (c x y : M.Curve) : ℤ :=
  Classical.epsilon fun d => ∃ X Y g, IsReading hp hps c x y X Y g ∧
    d = lineTwist (frame p hp hps c).1.elt X.range g

/-- Classes which meet the first have a reading. -/
theorem exists_isReading (hcx : M.inter c x ≠ 0) (hcy : M.inter c y ≠ 0) :
    ∃ X Y g, IsReading hp hps c x y X Y g := by
  obtain ⟨hL, hs⟩ := frame_spec hp hps hcx
  obtain ⟨X, hX, hXc⟩ := exists_line_crossing hp hps hL hcx
  obtain ⟨Y, hY, hYc⟩ := exists_line_crossing hp hps hL hcy
  obtain ⟨g, hg, hgs⟩ := exists_dir_sameEnds hp hYc hs.1
  exact ⟨X, Y, g, hX, hY, hXc, hYc, hg, hgs⟩

/-- **Every reading gives the twist** up to a constant. -/
theorem natAbs_lineTwist_sub_twist_le {z : M.Curve} (hcz : M.inter c z ≠ 0)
    (hr : IsReading hp hps c x y X Y g) :
    (lineTwist (frame p hp hps c).1.elt X.range g - twist p hp hps c x y).natAbs ≤ 8 := by
  obtain ⟨X', Y', g', ⟨hX', hY', hX'c, hY'c, hg', hg's⟩, he⟩ := Classical.epsilon_spec
    (p := fun d => ∃ X Y g, IsReading hp hps c x y X Y g ∧
      d = lineTwist (frame p hp hps c).1.elt X.range g) ⟨_, X, Y, g, hr, rfl⟩
  obtain ⟨hX, hY, hXc, hYc, hg, hgs⟩ := hr
  rw [twist, he]
  exact natAbs_lineTwist_sub_le hp hps (frame_spec hp hps hcz).1.not_null hX.not_null hY.not_null
    (hX'.isHomotopicTo hX) (hY'.isHomotopicTo hY) hXc hX'c hYc hY'c hg hg' (hgs.trans hg's.symm)

/-- **The absolute twist** is read across any line over the first class, up to a constant. -/
theorem natAbs_lineTwist_bounds (hcx : M.inter c x ≠ 0) (hL : M.Carries L.curve c.1)
    (hX : M.Carries X.curve x.1) (hY : M.Carries Y.curve y.1) (hXc : Crosses L.range X.elt)
    (hYc : Crosses L.range Y.elt) (hh : h = Y.elt ∨ h = Y.elt⁻¹) :
    (lineTwist L.elt X.range h).natAbs ≤ (twist p hp hps c x y).natAbs + 9 ∧
      (twist p hp hps c x y).natAbs ≤ (lineTwist L.elt X.range h).natAbs + 9 := by
  obtain ⟨o⟩ := M.nonempty_orientation
  obtain ⟨hL₀, hs⟩ := frame_spec hp hps hcx
  set L₀ := (frame p hp hps c).1 with hL₀def
  obtain ⟨W, hW, hWe, hWs⟩ := L.exists_line_of_isHomotopicTo o hp hps hL.not_null
    (hL₀.isHomotopicTo hL)
  obtain ⟨d, hd⟩ := Line.exists_smul_eq hp hps (L := W) hW.symm
  have hXW := (hXc.congr hWs (.inl rfl)).smul d
  have hYW := (hYc.congr hWs (.inl rfl)).smul d
  rw [← Line.smul_range, hd, ← Line.smul_elt] at hXW hYW
  obtain ⟨g, hg, hgs⟩ := exists_dir_sameEnds hp hYW hs.1
  have key := natAbs_lineTwist_sub_twist_le hp hps hcx
    (X := d • X) (Y := d • Y) ⟨hX, hY, hXW, hYW, hg, hgs⟩
  have hdir : g = d * h * d⁻¹ ∨ g = (d * h * d⁻¹)⁻¹ := by
    rcases hg with rfl | rfl <;> rcases hh with rfl | rfl <;>
      simp [Line.smul_elt, mul_assoc]
  have hmap : lineTwist (d * W.elt * d⁻¹) (d • X).range (d * h * d⁻¹) =
      lineTwist W.elt X.range h := by
    rw [Line.smul_range]
    exact lineTwist_map d.1 (MulAut.conj d).toMonoidHom (fun z u => by
      show d • z • u = (d * z * d⁻¹) • d • u
      rw [smul_smul, smul_smul, inv_mul_cancel_right]) W.elt
  rw [← hL₀def, ← hd, Line.smul_elt] at key
  have hinv := natAbs_lineTwist_inv_add hp hps hL.not_null hX.not_null hY.not_null hXc hYc hh
  rcases hdir with rfl | rfl
  · rw [hmap] at key
    rcases hWe with e | e <;> rw [e] at key <;> omega
  · rw [lineTwist_inv, hmap] at key
    rcases hWe with e | e <;> rw [e] at key <;> omega

end MarkedSurface

end NormalSurfaces.Conjugacy

end
