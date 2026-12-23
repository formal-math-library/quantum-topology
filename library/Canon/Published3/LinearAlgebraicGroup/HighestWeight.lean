/-
The highest weights of the rational representations of a reductive group.
-/
import Canon.Lie.Root
import Canon.Published3.LinearAlgebraicGroup.Integrable

/-!
# Highest weights of a reductive group

Let `T` be a maximal torus of a connected reductive group `G`, and choose positive roots.  A vector
of a rational representation of `G` is maximal when it is a weight vector of `T` that the positive
root vectors kill.  The weights of the maximal vectors are the highest weights of the irreducible
rational representations.

## Main definition

* `Published3.LinearAlgebraicGroup.IsHighestWeight G T x l`: the form `l` is such a weight, when the
  roots with positive real part at `x` are the positive ones.
-/

attribute [local instance] LieRing.ofAssociativeRing

namespace Published3.LinearAlgebraicGroup

open _root_.LinearAlgebraicGroup

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The linear form `l` on the Lie algebra of the maximal torus `T` is a *highest weight* of the
connected reductive group `G`: some rational representation of `G` of finite dimension has a nonzero
vector on which the Lie algebra of `T` acts by `l` and which every positive root vector kills.  The
positive roots are those with positive real part at the element `x` of the Lie algebra of `T`, at
which no root has real part zero.

Original citation: Humphreys, Linear Algebraic Groups.
See more: standard notion (Conrad, Reductive group schemes, Theorem 1.5.7)
Convention: a weight of `T` is recorded by its differential, and the representation acts through its own. For other groups `G` and `T`, or where a root has real part zero at `x`, the same condition is the default. -/
def IsHighestWeight (G T : Subgroup (GL n ℂ)) (x : lieSubalgebra G T)
    (l : Module.Dual ℂ (lieSubalgebra G T)) : Prop :=
  ∃ (V : Type) (_ : AddCommGroup V) (_ : Module ℂ V) (_ : Module.Finite ℂ V)
    (r : lieAlgebra G →ₗ⁅ℂ⁆ Module.End ℂ V) (v : V), IsIntegrable G r ∧ v ≠ 0 ∧
      (∀ h : lieSubalgebra G T, r h v = l h • v) ∧
        ∀ (α : Module.Dual ℂ (lieSubalgebra G T)) (e : lieAlgebra G),
          (lieSubalgebra G T).IsRootOf ⊤ α → 0 < (α x).re →
            (∀ h : lieSubalgebra G T, ⁅(h : lieAlgebra G), e⁆ = α h • e) → r e v = 0

end Published3.LinearAlgebraicGroup
