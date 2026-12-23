/-
The classes of paths in a band about a closed curve.
-/
import Canon.SU2Rep.SymplecticVolume.Proofs.RegionIntegral.PathGeneration
import Canon.Other.Proofs.Lemmas.Manifold.Chartwise.PlanarCapping

/-!
# Paths in a band

In a band the loop along a parallel of the core is the core carried along the segment to it, and
a lift of a point can be moved by whole turns without changing the segment to it from the
parallel.

## Main statements

* `ConjectureProofs.SymplecticVolume.parallel_eq_conj_core`: the parallels.
* `ConjectureProofs.SymplecticVolume.planeClass_heq_of_periodic`: the moved segments.
-/

noncomputable section

open Set Function
open scoped unitInterval

namespace ConjectureProofs.SymplecticVolume

variable {X : Type*} [TopologicalSpace X] (f : C(ℝ × ℝ, X))

/-- The loop along the core of a band. -/
def coreLoop (hper : ∀ t s, f (t + 1, s) = f (t, s)) : Path (f (0, 0)) (f (0, 0)) where
  toFun t := f (t, 0)
  continuous_toFun := f.continuous.comp (by fun_prop)
  source' := by simp
  target' := by simpa using hper 0 0

/-- **A parallel is the core carried to it.** -/
theorem parallel_eq_conj_core (hper : ∀ t s, f (t + 1, s) = f (t, s)) (c : ℝ)
    (L : Path (f (0, c)) (f (0, c))) (hL : ∀ t : I, L t = f ((t : ℝ), c)) :
    Path.Homotopic.Quotient.mk L =
      ((planeClass f (0, c) (0, 0)).trans (.mk (coreLoop f hper))).trans
        (planeClass f (0, c) (0, 0)).symm := by
  have h1 : f (1, c) = f (0, c) := by simpa using hper 0 c
  have h2 : Path.Homotopic.Quotient.mk L =
      (planeClass f (0, c) (1, c)).cast rfl h1.symm := by
    rw [planeClass_eq f (Path.segment ((0, c) : ℝ × ℝ) (1, c)), ← Path.Homotopic.Quotient.mk_cast]
    refine congrArg Path.Homotopic.Quotient.mk (Path.ext (funext fun t => ?_))
    simp [Path.segment, AffineMap.lineMap_apply_module, hL, ← add_mul]
  rw [h2, planeClass_eq f
    (((Path.segment ((0, c) : ℝ × ℝ) (0, 0)).trans (Path.segment (0, 0) (1, 0))).trans
      (Path.segment (1, 0) (1, c))),
    planeClass, ← Path.Homotopic.Quotient.mk_map, ← Path.Homotopic.Quotient.mk_cast,
    ← Path.Homotopic.Quotient.mk_symm, ← Path.Homotopic.Quotient.mk_trans,
    ← Path.Homotopic.Quotient.mk_trans]
  refine congrArg Path.Homotopic.Quotient.mk (Path.ext (funext fun t => ?_))
  have hside : ∀ s : ℝ, f (1, s) = f (0, s) := fun s => by simpa using hper 0 s
  simp only [Path.cast_coe, Path.map_coe, comp_apply, Path.trans_apply]
  split_ifs <;> simp [coreLoop, Path.segment, AffineMap.lineMap_apply_module, hside]

/-- A segment moved by whole turns is the same path. -/
theorem planeClass_heq_of_periodic {a b a' b' : ℝ × ℝ}
    (h : ∀ t : I, f (Path.segment a b t) = f (Path.segment a' b' t)) (ha : f a = f a')
    (hb : f b = f b') : (planeClass f a' b').cast ha hb = planeClass f a b := by
  rw [planeClass, planeClass, ← Path.Homotopic.Quotient.mk_map, ← Path.Homotopic.Quotient.mk_map,
    ← Path.Homotopic.Quotient.mk_cast]
  exact congrArg Path.Homotopic.Quotient.mk (Path.ext (funext fun t => (h t).symm))

end ConjectureProofs.SymplecticVolume

end
