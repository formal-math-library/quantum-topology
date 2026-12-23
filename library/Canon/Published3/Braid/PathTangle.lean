/-
The geometric braid of moving points of the disc, as a tangle in the cylinder.
-/
import Canon.Knot.BalancedTangle
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# The geometric braid of moving points

When `n` distinct points move in a disc without meeting, their graphs over the time interval form a
geometric braid, which is a tangle in the cylinder without closed components.

## Main definition

* `Published3.pathTangle`: the geometric braid of `n` moving points of the open unit disc.
-/

open Set
open scoped ContDiff

namespace Published3

open Knot

variable {n : ℕ}

/-- The velocity of the graph of a moving point has the vertical component one. -/
theorem deriv_graph_snd {b : ℝ → ℂ} (hb : ContDiff ℝ ∞ b) (t : ℝ) :
    (deriv (fun t => (b t, t)) t).2 = 1 := by
  rw [((hb.differentiable (by simp) t).hasDerivAt.prodMk (hasDerivAt_id' t)).deriv]

/-- The **geometric braid** of `n` points `b 0, …, b (n - 1)` that move smoothly in the open unit
disc and are distinct at each time `t ∈ [0, 1]`: the tangle in the cylinder over the disc whose
`i`-th arc is the graph `t ↦ (b i t, t)`. It has no closed components.

See more: paris-braid-groups-artin p.4
See more: morton-wassermann-basis-birman-wenzl-algebra p.5
Convention: the points are smooth functions of the time, and only the times from 0 to 1 matter; as for balanced tangles in general, the points at the time 1 need not be those at the time 0. -/
def pathTangle (b : Fin n → ℝ → ℂ) (hb : ∀ i, ContDiff ℝ ∞ (b i))
    (hdisc : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, ‖b i t‖ < 1)
    (hinj : ∀ t ∈ Icc (0 : ℝ) 1, Function.Injective fun i => b i t) : BalancedTangle n 0 where
  arc i t := (b i t, t)
  circle j := j.elim0
  arc_contDiff i := (hb i).prodMk contDiff_id
  circle_contDiff j := j.elim0
  circle_periodic j := j.elim0
  arc_deriv_ne_zero i t _ h :=
    one_ne_zero ((deriv_graph_snd (hb i) t).symm.trans (congrArg Prod.snd h))
  circle_deriv_ne_zero j := j.elim0
  arc_injective i i' t ht t' _ h := by
    obtain rfl : t = t' := congrArg Prod.snd h
    exact ⟨hinj t ht (congrArg Prod.fst h), rfl⟩
  circle_injective j := j.elim0
  arc_ne_circle i j := j.elim0
  arc_mem_openCylinder i t ht := ⟨by simpa using hdisc i t (Ioo_subset_Icc_self ht), ht⟩
  circle_mem_openCylinder j := j.elim0
  arc_zero_mem i := ⟨by simpa using hdisc i 0 (by simp), Or.inl rfl⟩
  arc_one_mem i := ⟨by simpa using hdisc i 1 (by simp), Or.inr rfl⟩
  arc_zero_transverse i h := one_ne_zero ((deriv_graph_snd (hb i) 0).symm.trans h)
  arc_one_transverse i h := one_ne_zero ((deriv_graph_snd (hb i) 1).symm.trans h)
  balanced := by
    have h : {p : Fin n × Bool | (bif p.2 then (1 : ℝ) else 0) = 0} =
        (fun i => (i, false)) '' univ := by
      ext ⟨i, b⟩
      cases b <;> simp
    rw [h, ncard_image_of_injective _ fun a b hab => congrArg Prod.fst hab, ncard_univ,
      Nat.card_fin]

end Published3
