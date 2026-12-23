/-
The stabilization map of collections of little boxes.
-/
import Canon.BoxMap.Basic
import Mathlib.Topology.ContinuousMap.Basic

/-!
# Stabilization of little boxes

A little box `B` of dimension `k` gives the little box `B × [0, 1]` of dimension `k + 1`.

## Main definitions

* `Published5.boxStabilization k s`: the continuous map that does this to all the boxes of a
  collection, from the space `E({B_x}, s)` of dimension `k` to the one of dimension `k + 1`.
-/

namespace Published5

open BoxMap

/-- The box with the corners `(l, b)` and `(u, c)` is the product of the box with the corners `l`
and `u` with the interval `[b, c]`. -/
theorem mem_Icc_snoc_iff {k : ℕ} {l u : Fin k → ℝ} {b c : ℝ} {p : Fin (k + 1) → ℝ} :
    p ∈ Set.Icc (Fin.snoc (α := fun _ => ℝ) l b) (Fin.snoc (α := fun _ => ℝ) u c) ↔
      Fin.init p ∈ Set.Icc l u ∧ p (Fin.last k) ∈ Set.Icc b c := by
  simp only [Set.mem_Icc, Pi.le_def, Fin.forall_fin_succ', Fin.snoc_castSucc, Fin.snoc_last,
    Fin.init]
  tauto

/-- The **stabilization map** from the collections of little boxes of dimension `k` to those of
dimension `k + 1`, for a map `s : A → X` from labels to unit boxes: it sends the collection of the
boxes `B_a` to the collection of their products `B_a × [0, 1]` with the full unit interval, in a
new last coordinate.

See more: may-geometry-iterated-loop-spaces p.21
Convention: the little cubes of the source are open and all lie in one unit cube; here the boxes are closed, so that two boxes in the same unit box do not touch, and each label `a` has its box in the unit box of `s a`. -/
def boxStabilization (k : ℕ) {A X : Type*} (s : A → X) : C(Config k s, Config (k + 1) s) where
  toFun e :=
    { lower := fun a => Fin.snoc (e.lower a) 0
      upper := fun a => Fin.snoc (e.upper a) 1
      lower_lt_upper := fun a => by
        simp [Fin.forall_fin_succ', e.lower_lt_upper a]
      subset_unit := fun a p hp => by
        obtain ⟨h, h'⟩ := mem_Icc_snoc_iff.1 hp
        have h := e.subset_unit a h
        exact ⟨Fin.forall_fin_succ'.2 ⟨h.1, h'.1⟩, Fin.forall_fin_succ'.2 ⟨h.2, h'.2⟩⟩
      disjoint := fun a b hab hs => Set.disjoint_left.2 fun p hp hp' =>
        Set.disjoint_left.1 (e.disjoint a b hab hs) (mem_Icc_snoc_iff.1 hp).1
          (mem_Icc_snoc_iff.1 hp').1 }
  continuous_toFun := by
    have h : Continuous fun e : Config k s => (e.lower, e.upper) := continuous_induced_dom
    have hl (a : A) := (continuous_apply a).comp (continuous_fst.comp h)
    have hu (a : A) := (continuous_apply a).comp (continuous_snd.comp h)
    exact continuous_induced_rng.2 (.prodMk
      (continuous_pi fun a => Continuous.finSnoc (A := fun _ => ℝ) (hl a) continuous_const)
      (continuous_pi fun a => Continuous.finSnoc (A := fun _ => ℝ) (hu a) continuous_const))

end Published5
