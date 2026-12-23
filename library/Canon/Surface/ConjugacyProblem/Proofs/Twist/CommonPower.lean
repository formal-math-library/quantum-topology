/-
Lines of which a power of the one transformation keeps the other line.
-/
import Canon.Surface.ConjugacyProblem.Proofs.Bands.Stabiliser
import Canon.Surface.ConjugacyProblem.Proofs.Twist.Ends

/-!
# Lines with a common power

If a power other than the trivial one of the transformation of a line keeps a second line, that
power is a power of the transformation of the second, so the curves under the two lines are
homotopic up to direction.

## Main results

* `NormalSurfaces.Conjugacy.isHomotopicTo_of_zpow_smul_range_eq`
-/

noncomputable section

open Set Function Canon Surface
open scoped Manifold ContDiff Pointwise

namespace NormalSurfaces.Conjugacy

variable {G : ℕ} {M : MarkedSurface G} {E : Type} [TopologicalSpace E] [SimplyConnectedSpace E]
  [LocallyPathConnectedSpace E] {p : E → M.carrier}

omit [LocallyPathConnectedSpace E] in
/-- A transformation that keeps a line is a power of its transformation. -/
theorem exists_zpow_eq_of_smul_range_eq (hp : IsCoveringMap p) (L : Line p)
    {d : Canon.deckTransformations p} (h : d • L.range = L.range) : ∃ m : ℤ, d = L.elt ^ m := by
  obtain ⟨t, ht⟩ : d • L.lift 0 ∈ L.range := h.le (smul_mem_smul_set ⟨0, rfl⟩)
  obtain ⟨m, hm⟩ := L.curve.injective_mod 0 t
    (by rw [← L.proj, ← L.proj, ht]; exact (d.2 _).symm)
  refine ⟨m, eq_of_smul_eq_smul hp (e := L.lift 0) (ht.symm.trans ?_)⟩
  rw [← L.lift_add_int]
  rw [hm]

/-- **Common powers of lines.**  If a non-zero power of the transformation of one line keeps
another, the curves under them are homotopic up to direction. -/
theorem isHomotopicTo_of_zpow_smul_range_eq (hp : IsCoveringMap p) {X Y : Line p}
    (hX : ∀ z, ¬ LoopHomotopic X.curve.toFun fun _ => z)
    (hY : ∀ z, ¬ LoopHomotopic Y.curve.toFun fun _ => z) {j : ℤ} (hj : j ≠ 0)
    (h : X.elt ^ j • Y.range = Y.range) : X.curve.IsHomotopicTo Y.curve := by
  obtain ⟨i, hi⟩ := exists_zpow_eq_of_smul_range_eq hp Y h
  exact (M.isHomotopicTo_of_zpow_eq hp hY hX Y.proj Y.add_one X.proj X.add_one hj hi.symm).symm

end NormalSurfaces.Conjugacy

end
