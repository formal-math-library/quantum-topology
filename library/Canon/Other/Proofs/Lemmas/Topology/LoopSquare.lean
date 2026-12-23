import Canon.Other.Proofs.Lemmas.Topology.FirstHomologyBasePoint
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.Convex.Contractible

/-!
# Freely homotopic loops in first homology

The two ends of a square whose sides agree are loops with the same class, up to the change of base
point. In particular a loop of a solid torus that turns once has the class of the core.

## Main results

* `Canon.AbelianizedFundamentalGroup.conj_square`
* `Canon.AbelianizedFundamentalGroup.conj_of_turn`
-/

noncomputable section

open scoped Real

namespace Canon.AbelianizedFundamentalGroup

variable {X : Type*} [TopologicalSpace X] {x x' : X}

/-- Two loops at the ends of a square with equal sides correspond under every change of base
point. -/
theorem conj_square (H : C(ℝ × ℝ, X)) (hH : ∀ s, H (s, 0) = H (s, 1)) (p : Path x x)
    (p' : Path x' x') (hp : ∀ t : unitInterval, p t = H (0, t))
    (hp' : ∀ t : unitInterval, p' t = H (1, t)) (a : Path x x') :
    conj a (abelianizedClass (FundamentalGroup.fromPath (.mk p))) =
      abelianizedClass (FundamentalGroup.fromPath (.mk p')) := by
  have h0 : x = H (0, 0) := by simpa using hp 0
  have h1 : x' = H (1, 0) := by simpa using hp' 0
  let side : Path x x' :=
    { toFun := fun s => H ((s : ℝ), 0)
      source' := by simp [← h0]
      target' := by simp [← h1] }
  rw [conj_eq a side]
  refine conj_homologyClass_of_homotopic side ?_
  let seg : ∀ u v : ℝ × ℝ, Path u v := fun u v => Path.segment u v
  let P : Path ((0, 0) : ℝ × ℝ) (1, 1) := (seg (0, 0) (0, 1)).trans (seg (0, 1) (1, 1))
  let Q : Path ((0, 0) : ℝ × ℝ) (1, 1) := (seg (0, 0) (1, 0)).trans (seg (1, 0) (1, 1))
  have h1' : x' = H (1, 1) := h1.trans (hH 1)
  have key : ((P.map H.continuous).cast h0 h1').Homotopic ((Q.map H.continuous).cast h0 h1') :=
    ((SimplyConnectedSpace.paths_homotopic P Q).map H :)
  have eP : (P.map H.continuous).cast h0 h1' = p.trans side := by
    refine Path.ext (funext fun t => ?_)
    simp only [P, seg, Path.cast_coe, Path.map_coe, Function.comp_apply, Path.trans_apply]
    split_ifs with h
    · simp [Path.segment_apply, AffineMap.lineMap_apply, hp]
    · simp [Path.segment_apply, AffineMap.lineMap_apply, side, hH]
  have eQ : (Q.map H.continuous).cast h0 h1' = side.trans p' := by
    refine Path.ext (funext fun t => ?_)
    simp only [Q, seg, Path.cast_coe, Path.map_coe, Function.comp_apply, Path.trans_apply]
    split_ifs with h
    · simp [Path.segment_apply, AffineMap.lineMap_apply, side]
    · simp [Path.segment_apply, AffineMap.lineMap_apply, hp']
  rwa [eP, eQ] at key

/-- A loop of a solid torus that turns once about it has the class of the core. -/
theorem conj_of_turn (T : C(Circle × ℂ, X)) {Θ : ℝ → ℝ} {w : ℝ → ℂ} (hΘ : Continuous Θ)
    (hw : Continuous w) (hΘ1 : Θ 1 = Θ 0 + 2 * π) (hw1 : w 1 = w 0) (p : Path x x)
    (hp : ∀ t : unitInterval, p t = T (Circle.exp (Θ t), w t)) (a : Path x (T (1, 0))) :
    conj a (abelianizedClass (FundamentalGroup.fromPath (.mk p))) =
      abelianizedClass (curveClass (T.comp ⟨fun z => (z, 0), by fun_prop⟩)) := by
  let H : C(ℝ × ℝ, X) := T.comp ⟨fun q => (Circle.exp ((1 - q.1) * Θ q.2 + q.1 * (2 * π * q.2)),
    ((1 - q.1 : ℝ) : ℂ) * w q.2), by fun_prop⟩
  refine conj_square H (fun s => ?_) p (circlePath.map (T.comp ⟨fun z => (z, 0),
    by fun_prop⟩).continuous) (fun t => by simp [H, hp]) (fun t => by simp [H, circlePath]) a
  show T _ = T _
  refine congrArg T (Prod.ext ?_ (by simp [hw1]))
  simp only [ContinuousMap.coe_mk, Circle.exp_eq_exp]
  exact ⟨-1, by rw [hΘ1]; push_cast; ring⟩

end Canon.AbelianizedFundamentalGroup

end
