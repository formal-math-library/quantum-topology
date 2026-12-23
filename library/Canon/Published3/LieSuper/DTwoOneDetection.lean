/-
Elements of Vogel's algebra that only the Lie superalgebras `D(2,1;α)` detect.
-/
import Canon.LieSuper.Classical
import Canon.LieSuper.DiagramTensor

/-!
# Elements of Vogel's algebra detected by `D(2,1;α)` alone

A simple Lie superalgebra with an invariant form detects an element of Vogel's algebra `Λ` when its
character does not vanish on it.  Vogel constructs an element that some of the Lie superalgebras
`D(2,1;α)` detect and that all the other basic simple Lie superalgebras do not detect; multiplied by
the element `t`, on which the characters of the `D(2,1;α)` vanish, or inserted in a suitable closed
diagram, it leads to diagrams which no weight system of a simple Lie superalgebra detects.

## Main definitions

* `Published3.LieSuper.IsDetectedOnlyByDTwoOne K u`: over the field `K`, only Lie superalgebras
  `D(2,1;α)` detect the element `u`, and one of them does.
-/

universe u

namespace Published3.LieSuper

/-- Over the algebraically closed field `K` of characteristic zero, the element `u` of Vogel's
algebra `Λ` is detected by the Lie superalgebras `D(2,1;α)` and by no other basic simple Lie
superalgebra: the character of `Λ` vanishes on `u` for every metrized basic simple Lie superalgebra
that is not isomorphic to a `D(2,1;α)`, and it does not vanish on `u` for some metrized basic simple
Lie superalgebra that is isomorphic to a `D(2,1;α)`.

See more: cdm-vassiliev-book p.225
See more: lieberum-vassiliev-not-from-semisimple p.6
Convention: the list of the source is that of the basic simple Lie superalgebras, which contains the simple Lie algebras; `osp(4|2)` is isomorphic to `D(2,1;1)` and counts as a `D(2,1;α)`; the detection by one value of `α` is asked. -/
def IsDetectedOnlyByDTwoOne (K : Type u) [Field K] [IsAlgClosed K] [CharZero K] [Algebra ℚ K]
    (u : Jacobi.Lambda) : Prop :=
  (∀ (L : Type u) [AddCommGroup L] [Module K L] (g : LieSuperalgebraB K L)
      (B : LinearMap.BilinForm K L), g.IsBasicSimple → g.IsMetrized B →
      (∀ α : K, ¬g.IsDTwoOneAlpha α) → g.vogelCharacter B u = 0) ∧
    ∃ (L : Type u) (_ : AddCommGroup L) (_ : Module K L) (g : LieSuperalgebraB K L)
      (B : LinearMap.BilinForm K L) (α : K), g.IsBasicSimple ∧ g.IsMetrized B ∧
      g.IsDTwoOneAlpha α ∧ g.vogelCharacter B u ≠ 0

end Published3.LieSuper
