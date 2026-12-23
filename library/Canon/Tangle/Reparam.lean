/-
Orientation-preserving changes of parametrisation of tangles, after Chmutov–Duzhin–Mostovoy,
Introduction to Vassiliev knot invariants, §1.7.1: two parametrised tangles related by such a
change are the same oriented tangle.

Main declaration: `TangleB.IsReparam`.
-/
import Canon.Tangle.Basic

open Set
open scoped ContDiff

namespace TangleB

variable {a c : ℕ}

/-- An increasing diffeomorphism of the real line: a smooth map `ℝ → ℝ` with everywhere positive
derivative that is onto. -/
def IsIncrDiffeo (φ : ℝ → ℝ) : Prop :=
  ContDiff ℝ ∞ φ ∧ (∀ t, 0 < deriv φ t) ∧ Function.Surjective φ

/-- `T'` is obtained from `T` by the change of parametrisation with the given data: the boxes
agree; the `i`-th arc of `T`, composed with the increasing diffeomorphism `φ i` of `ℝ` fixing `0`
and `1`, is the arc `σ i` of `T'` on `[0, 1]`; and the `j`-th closed curve of `T`, composed with
the increasing diffeomorphism `ψ j` of `ℝ` commuting with `t ↦ t + 1`, is the closed curve `τ j`
of `T'`. -/
def IsReparamVia (T T' : TangleB a c) (σ : Equiv.Perm (Fin a)) (τ : Equiv.Perm (Fin c))
    (φ : Fin a → ℝ → ℝ) (ψ : Fin c → ℝ → ℝ) : Prop :=
  T.width = T'.width ∧ T.height = T'.height ∧
  (∀ i, IsIncrDiffeo (φ i) ∧ φ i 0 = 0 ∧ φ i 1 = 1 ∧
    ∀ t ∈ Icc (0 : ℝ) 1, T'.arc (σ i) t = T.arc i (φ i t)) ∧
  ∀ j, IsIncrDiffeo (ψ j) ∧ (∀ t, ψ j (t + 1) = ψ j t + 1) ∧
    ∀ t, T'.circle (τ j) t = T.circle j (ψ j t)

/-- `T.IsReparam T'` says that `T'` is obtained from `T` by an orientation-preserving change of
parametrisation, so that `T` and `T'` are the same oriented tangle: the boxes agree, and after
a permutation of the arcs and one of the closed curves, each arc of `T'` is the corresponding arc
of `T` composed with an increasing diffeomorphism of `[0, 1]`, and each closed curve of `T'` is
the corresponding one of `T` composed with an increasing diffeomorphism of the circle `ℝ/ℤ`.

See more: cdm-vassiliev-book p.28
Convention: an increasing diffeomorphism of the closed interval from 0 to 1 is given by one of `ℝ` fixing 0 and 1, and one of the circle `ℝ/ℤ` by one of `ℝ` commuting with `t ↦ t + 1`; the components may be renumbered.
-/
def IsReparam (T T' : TangleB a c) : Prop :=
  ∃ (σ : Equiv.Perm (Fin a)) (τ : Equiv.Perm (Fin c)) (φ : Fin a → ℝ → ℝ) (ψ : Fin c → ℝ → ℝ),
    T.IsReparamVia T' σ τ φ ψ

end TangleB
