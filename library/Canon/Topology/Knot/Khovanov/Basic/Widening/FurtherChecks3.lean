import Canon.Topology.Knot.Khovanov.Basic
import Mathlib.Analysis.Calculus.Deriv.Shift

namespace Khovanov.PlaneDiagram

variable (D : PlaneDiagram)

/-- At a crossing `x` of `D` presented by the over branch `(i, p)` with velocity `(1, 1)` and the
under branch `(j, q)` with velocity `(-1, 1)`, the unit sign `D.crossingUnit x` of the module
`Canon.Topology.Knot.Khovanov.Basic` is `1`: `det((1, 1), (-1, 1)) = 2 > 0`, and no other
presentation of `x` gives the sign `-1`.
The formulation in terms of velocities is ours; nothing is claimed about Lee's sign figure
(Lee, p. 5).
Catalogue: qt-con-khovanov-chain-complex-of-an-oriented-diagram-with-grading-s. -/
theorem crossingUnit_eq_one_of_velocity (x : D.crossingFinset) {i j : Fin D.n} {p q : ℝ}
    (h : D.IsCrossing x.1 i p j q) (ho : D.velocity i p = (1, 1))
    (hu : D.velocity j q = (-1, 1)) : D.crossingUnit x = 1 := by
  have hvel : ∀ (k : Fin D.n) (s : ℝ) (z : ℤ), D.velocity k (s + z) = D.velocity k s := by
    intro k s z
    have hf : (fun t => (D.toFun k (t + z)).1) = fun t => (D.toFun k t).1 := by
      funext t
      simpa only [mul_one] using congrArg Prod.fst (((D.periodic k).int_mul z) t)
    unfold velocity
    rw [← deriv_comp_add_const, hf]
  have hneg : ¬ D.HasSign x.1 (-1) := by
    rintro ⟨i', p', j', q', ⟨hA', hB', hAB'⟩, hs⟩
    obtain ⟨hA, hB, hAB⟩ := h
    have hov : D.toFun i p = D.toFun i' p' ∧ D.toFun j q = D.toFun j' q' := by
      rcases D.no_triple i j i' p q p' (hA.trans hB.symm) (hA.trans hA'.symm) with e | e | e
      · exact absurd (congrArg Prod.snd e) hAB.ne'
      · refine ⟨e, ?_⟩
        rcases D.no_triple j j' i' q q' p' (hB.trans hB'.symm) (hB.trans hA'.symm) with f | f | f
        · exact f
        · exact absurd (congrArg Prod.snd (f.trans e.symm)) hAB.ne
        · exact absurd (congrArg Prod.snd f) hAB'.ne
      · rcases D.no_triple i i' j' p p' q' (hA.trans hA'.symm) (hA.trans hB'.symm) with f | f | f
        · exact absurd (congrArg Prod.snd (e.trans f.symm)) hAB.ne
        · have h1 := congrArg Prod.snd e
          have h2 := congrArg Prod.snd f
          linarith
        · exact absurd (congrArg Prod.snd f) hAB'.ne'
    obtain ⟨rfl, z, rfl⟩ := D.eq _ _ _ _ hov.1
    obtain ⟨rfl, z', rfl⟩ := D.eq _ _ _ _ hov.2
    have hpos : (0 : ℝ) < 1 * 1 - 1 * -1 := by norm_num
    rw [crossingSign, hvel, hvel, ho, hu, sign_pos hpos] at hs
    exact absurd hs (by decide)
  rw [crossingUnit, if_neg hneg]

end Khovanov.PlaneDiagram
