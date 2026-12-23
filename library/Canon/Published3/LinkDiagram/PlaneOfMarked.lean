/-
The plane diagram that a marked diagram in the plane stands for.
-/
import Canon.Diagram.Marked
import Canon.Lemmas.Diagram.MarkedCurves
import Canon.Lemmas.Diagram.PlaneCrossings

/-!
# Marked diagrams in the plane

A marked diagram of a link on an oriented surface tells by a marked corner which branch passes over
at a crossing.  For the plane this file translates it into a plane diagram, in which the upper
branches are given.

## Main definition

* `Published3.planeOfMarked M`: the plane diagram that the marked diagram `M` stands for.
-/

open scoped Manifold ContDiff

namespace Published3

open Diagram

variable {n : ℕ}
  (M : MarkedDiagram 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) n)

/-- The half of a branch that bounds the marked corner depends only on the point of the circles. -/
theorem aheadSign_smul_deriv_congr {i j : Fin n} {s t : ℝ} (h : SameParam i j s t) :
    M.aheadSign i s • deriv (M i) s = M.aheadSign j t • deriv (M j) t := by
  obtain ⟨rfl, k, hk⟩ := h
  have hp : (fun u => M.aheadSign i u • deriv (M i) u).Periodic (2 * Real.pi) := fun u => by
    dsimp only
    rw [MarkedDiagram.aheadSign, M.isAhead_periodic, ← deriv_comp_add_const, funext (M.periodic i)]
    rfl
  rw [show s = t + k * (2 * Real.pi) by linarith]
  exact hp.int_mul k t

/-- The halves of the two branches that bound the marked corner are not parallel. -/
theorem planeDet_aheadSign_ne_zero {i j : Fin n} {s t : ℝ} (h : M i s = M j t)
    (hne : ¬ SameParam i j s t) : planeDet (M.aheadSign i s • deriv (M i) s)
      (M.aheadSign j t • deriv (M j) t) ≠ 0 := by
  have h0 := M.transversal h hne
  rw [mfderiv_curve_apply_one, mfderiv_curve_apply_one] at h0
  have h1 : ∀ k u, M.aheadSign k u ≠ 0 := fun k u => by
    unfold MarkedDiagram.aheadSign
    split_ifs <;> norm_num
  have h2 : planeDet (M.aheadSign i s • deriv (M i) s) (M.aheadSign j t • deriv (M j) t) =
      M.aheadSign i s * M.aheadSign j t * planeDet (deriv (M i) s) (deriv (M j) t) := by
    simp only [planeDet, PiLp.smul_apply, smul_eq_mul]
    ring
  rw [h2]
  exact mul_ne_zero (mul_ne_zero (h1 i s) (h1 j t)) (planeDet_ne_zero_of_linearIndependent h0)

/-- Through a vertex passes one other branch only. -/
theorem exists_planeDet_pos_iff {i j : Fin n} {s t : ℝ} (h : M i s = M j t)
    (hne : ¬ SameParam i j s t) : (∃ k u, M i s = M k u ∧ ¬ SameParam i k s u ∧
      0 < planeDet (M.aheadSign i s • deriv (M i) s) (M.aheadSign k u • deriv (M k) u)) ↔
      0 < planeDet (M.aheadSign i s • deriv (M i) s) (M.aheadSign j t • deriv (M j) t) := by
  refine ⟨fun ⟨k, u, h', hne', hd⟩ => ?_, fun hd => ⟨j, t, h, hne, hd⟩⟩
  rcases M.no_triple h.symm h' with h1 | h1 | h1
  · exact absurd h1.symm hne
  · exact absurd h1 hne'
  · rwa [aheadSign_smul_deriv_congr M h1]

/-- The **plane diagram of a marked diagram** in the plane: the curves are the same, and the branch
that passes over at a vertex is the one that sweeps the marked corner when it is turned
counterclockwise, through less than `π`, onto the other branch.

See more: przytycki-fundamentals-kbsm p.11
See more: przytycki-skein-modules-handbook p.28
Convention: the surface is the plane with its standard orientation; the framed link `g(D)` of the source is the link of this diagram with the blackboard framing. -/
noncomputable def planeOfMarked : PlaneDiagram n where
  toFun := M
  contDiff' i := contMDiff_iff_contDiff.1 (M.contMDiff i)
  periodic' := M.periodic
  deriv_ne_zero' i t h := M.mfderiv_ne_zero' i t
    (ContinuousLinearMap.ext_ring ((mfderiv_curve_apply_one (M i) t).trans h))
  transversal' i j s t h hne := by
    have h' := M.transversal h hne
    rwa [mfderiv_curve_apply_one, mfderiv_curve_apply_one] at h'
  no_triple' _ _ _ _ _ _ := M.no_triple
  IsOver i s := ∃ j t, M i s = M j t ∧ ¬ SameParam i j s t ∧
    0 < planeDet (M.aheadSign i s • deriv (M i) s) (M.aheadSign j t • deriv (M j) t)
  isOver_periodic' i s := by
    have h : SameParam i i (s + 2 * Real.pi) s := ⟨rfl, 1, by simp⟩
    rw [M.periodic i s, aheadSign_smul_deriv_congr M h]
    exact exists_congr fun j => exists_congr fun t => and_congr_right' (and_congr_left' (not_congr
      ⟨h.symm.trans, h.trans⟩))
  isOver_crossing' _ _ := fun ⟨j, t, h, hne, _⟩ => ⟨j, t, h, hne⟩
  isOver_xor' i j s t h hne := by
    rw [exists_planeDet_pos_iff M h hne, exists_planeDet_pos_iff M h.symm fun h' => hne h'.symm,
      planeDet_swap (M.aheadSign i s • deriv (M i) s), not_lt, neg_nonpos]
    exact ⟨le_of_lt, fun h' => h'.lt_of_ne' (planeDet_aheadSign_ne_zero M h hne)⟩

end Published3
