import Canon.RingTheory.Frobenius.GroupAlgebra
import Mathlib.CategoryTheory.Limits.Shapes.FiniteLimits

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace PathAlgebraWidening

/-- The definition also applies in a case that the source excludes: in the path algebra over `ℤ` of
the walking parallel pair, the identity of `1` acts on
the arrow `left` as a unit, `e_{id_1} e_left = e_left`, and the path algebra has a non-zero
element of square zero (the proof takes `e_left`; `left` does not end where it starts).
See more: Teleman, Five lectures on Topological Field Theory, §3.9, unnumbered, pdf p. 16.
Catalogue: qt-def-path-algebra-groupoid-algebra. -/
theorem pathAlgebraOp_walkingParallelPair_left :
    pathAlgebraOp ℤ (⟨WalkingParallelPair.one, WalkingParallelPair.one, 𝟙 _⟩ :
        Σ x y : WalkingParallelPair, x ⟶ y) *
        pathAlgebraOp ℤ ⟨WalkingParallelPair.zero, WalkingParallelPair.one,
          WalkingParallelPairHom.left⟩ =
      pathAlgebraOp ℤ ⟨WalkingParallelPair.zero, WalkingParallelPair.one,
        WalkingParallelPairHom.left⟩ ∧
    ∃ a : pathAlgebra ℤ WalkingParallelPair, a ≠ 0 ∧ a * a = 0 := by
  let m : Σ x y : WalkingParallelPair, x ⟶ y :=
    ⟨WalkingParallelPair.zero, WalkingParallelPair.one, WalkingParallelPairHom.left⟩
  refine ⟨?_, ⟨pathAlgebraOp ℤ m, Algebra.subset_adjoin (Set.mem_range_self m)⟩, ?_, ?_⟩
  · refine Finsupp.lhom_ext fun n k => ?_
    by_cases hn : n.2.1 = WalkingParallelPair.zero
    · simp [pathAlgebraOp, hn]
    · simp [pathAlgebraOp, hn]
  · intro h
    have h' := LinearMap.congr_fun (congrArg Subtype.val h)
      (Finsupp.single ⟨WalkingParallelPair.zero, WalkingParallelPair.zero, 𝟙 _⟩ 1)
    simp [pathAlgebraOp, m] at h'
  · refine Subtype.ext (Finsupp.lhom_ext fun n k => ?_)
    by_cases hn : n.2.1 = WalkingParallelPair.zero
    · simp [pathAlgebraOp, hn, m]
    · simp [pathAlgebraOp, hn, m]

/-- The assumptions that the declaration drops fail at this instance: the walking parallel pair
is not a groupoid (the arrow `left : 0 ⟶ 1` has no inverse, there being no arrow `1 ⟶ 0`; the
print asks a finite groupoid), and the coefficient ring `ℤ` is not a field (the print takes `ℂ`).
See more: Teleman, Five lectures on Topological Field Theory, §3.9, unnumbered, pdf p. 16.
Catalogue: qt-def-path-algebra-groupoid-algebra. -/
theorem not_isGroupoid_walkingParallelPair_and_not_isField_int :
    ¬ IsGroupoid WalkingParallelPair ∧ ¬ IsField ℤ := by
  refine ⟨fun h => ?_, Int.not_isField⟩
  have hi : IsIso (WalkingParallelPairHom.left :
      WalkingParallelPair.zero ⟶ WalkingParallelPair.one) := h.all_isIso _
  have g : WalkingParallelPair.one ⟶ WalkingParallelPair.zero :=
    inv (WalkingParallelPairHom.left : WalkingParallelPair.zero ⟶ WalkingParallelPair.one)
  cases g

end PathAlgebraWidening
