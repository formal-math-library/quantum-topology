/-
The walls over one curve and the change of side at a crossing.
-/
import Canon.Bridge.Proofs.Surface.CutSystem.Crossings
import Mathlib.Analysis.Calculus.DerivativeTest

/-!
# Walls over a curve

A simple closed curve of an oriented surface has a two-sided family in any covering, its walls
being the components over the curve.  A lift of a transverse curve changes its side of a wall
where it meets it, and so separates two points between which it meets the wall once.

## Main results

* `NormalSurfaces.Conjugacy.exists_wallFamily`: the family and the change of side.
-/

noncomputable section

open Set Function Filter Surface Topology Canon
open scoped Manifold ContDiff Topology

namespace NormalSurfaces.Conjugacy

variable {F : Type} [TopologicalSpace F] [T2Space F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  [IsManifold (𝓡 2) ∞ F] {E : Type} [TopologicalSpace E] [SimplyConnectedSpace E]
  [LocallyPathConnectedSpace E] {p : E → F}

/-- The walls over a curve; a lift of a transverse curve which meets a wall once in an interval
has the ends of the interval on different sides of it. -/
theorem exists_wallFamily (o : ManifoldOrientation (𝓡 2) F) (d : SimpleClosedCurve (𝓡 2) F)
    (hp : IsCoveringMap p) :
    ∃ W : TwoSidedFamily Unit F E, W.proj = p ∧ (∀ i, W.set i = d.range) ∧
      ∀ {c : SimpleClosedCurve (𝓡 2) F}, d.IsTransverse c → ∀ {γ : C(ℝ, E)},
        (∀ t, p (γ t) = c t) → ∀ {D : W.Wall} {a t b : ℝ}, a < t → t < b → γ t ∈ D.1.2 →
          (∀ s ∈ Icc a b, γ s ∈ D.1.2 → s = t) →
            W.configuration.side D (γ a) ≠ W.configuration.side D (γ b) := by
  obtain ⟨e, he, hcore⟩ := exists_annularBand o d
  have hed : (he.parallel 0).range = d.range := congrArg range (funext hcore)
  obtain ⟨W, hWp, hWset, hheight⟩ := exists_twoSidedFamily hp he
  refine ⟨W, hWp, fun i => (hWset i).trans hed,
    fun {c} hdc {γ} hγ {D a t b} hat htb htD honly => ?_⟩
  subst hWp
  have htc : c t ∈ (he.parallel 0).range := by
    rw [← hγ, ← hWset D.1.1]
    exact D.proj_mem htD
  obtain ⟨htr, hy0⟩ := he.mem_range_parallel_iff.1 htc
  have hdc' : (he.parallel 0).IsTransverse c := by
    rwa [show he.parallel 0 = d from SimpleClosedCurve.ext_toFun (funext hcore)]
  set y := fun u => bandHeight e (c u) with hy
  have hd : deriv y t ≠ 0 := (he.isTransverse_parallel_iff c 0).1 hdc' t htr hy0
  -- near the crossing the side is read off the height
  have hsgn : ∀ᶠ s in 𝓝 t,
      W.configuration.side D (γ s) = decide (SignType.sign (y s) = 1) := by
    have h1 := γ.continuous.continuousAt.eventually (D.eventually_sign_sideFun htD)
    have h2 : ∀ᶠ s in 𝓝 t, c s ∈ range e := c.contMDiff_toFun.continuous.continuousAt.eventually
      (he.isOpen_range.mem_nhds htr)
    have h3 : ∀ᶠ s in 𝓝 t, |y s| < 1 :=
      ((he.contDiffAt_height_comp c htr).continuousAt.abs).eventually
        (gt_mem_nhds (by simp [hy0]))
    filter_upwards [h1, h2, h3] with s hs1 hs2 hs3
    obtain ⟨q, hq⟩ := hs2
    have hyq : y s = q.2 := by rw [hy]; dsimp only; rw [← hq, he.bandHeight_apply]
    have hh : TwoSidedLift.height (W.collar D.1.1) (W.proj (γ s)) = y s := by
      rw [hγ, ← hq, hyq]
      exact hheight q (hyq ▸ hs3)
    rw [hh] at hs1
    show decide (0 < D.sideFun (γ s)) = _
    rw [decide_eq_decide, ← hs1, sign_eq_one_iff]
  rcases hd.lt_or_gt with hneg | hpos
  · refine TwoSidedFamily.side_ne_of_flip γ.continuous hat htb honly (b := true) ?_ ?_
    · filter_upwards [hsgn.filter_mono nhdsWithin_le_nhds,
        (eventually_nhdsWithin_sign_eq_of_deriv_neg hneg hy0).filter_mono nhdsWithin_le_nhds,
        self_mem_nhdsWithin] with s hs hs' (hlt : s < t)
      rw [hs, hs']
      simp [hlt]
    · filter_upwards [hsgn.filter_mono nhdsWithin_le_nhds,
        (eventually_nhdsWithin_sign_eq_of_deriv_neg hneg hy0).filter_mono nhdsWithin_le_nhds,
        self_mem_nhdsWithin] with s hs hs' (hlt : t < s)
      rw [hs, hs']
      simp [hlt.le, sign_eq_one_iff]
  · refine TwoSidedFamily.side_ne_of_flip γ.continuous hat htb honly (b := false) ?_ ?_
    · filter_upwards [hsgn.filter_mono nhdsWithin_le_nhds,
        (eventually_nhdsWithin_sign_eq_of_deriv_pos hpos hy0).filter_mono nhdsWithin_le_nhds,
        self_mem_nhdsWithin] with s hs hs' (hlt : s < t)
      rw [hs, hs']
      simp [hlt.le, sign_eq_one_iff]
    · filter_upwards [hsgn.filter_mono nhdsWithin_le_nhds,
        (eventually_nhdsWithin_sign_eq_of_deriv_pos hpos hy0).filter_mono nhdsWithin_le_nhds,
        self_mem_nhdsWithin] with s hs hs' (hlt : t < s)
      rw [hs, hs']
      simp [hlt]

end NormalSurfaces.Conjugacy

end
