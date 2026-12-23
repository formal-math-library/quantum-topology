/-
Representations of a transformation group on singular cochains and cohomology.
-/
import Canon.AlgebraicTopology.RelativePath
import Canon.Lemmas.SingularCohomology.Basic
import Mathlib.RepresentationTheory.Invariants
import Mathlib.Topology.Algebra.ConstMulAction

/-!
# The action of a transformation group on cohomology

A group `G` that acts on a space `X` by homeomorphisms acts linearly on the singular cochains and on
the singular cohomology of `X`, and on the cohomology of `X` modulo an invariant subset: the element
`g` acts by the pull-back along the action of `g⁻¹`.  When `G` is finite and its order is invertible
in the coefficients, the average over `G` projects the cochains onto the invariant ones.

## Main definitions

* `Published3.singularCochainRep R G X A n`: the action on the cochains.
* `Published3.averageCochain R G X A n`: the average of a cochain over a finite group.
* `Published3.singularCohomologyRep R G X A n`: the action on `H^n(X; A)`.
* `Published3.relativeCohomologyRep R G A hS n`: the action on `H^n(X, S; A)`.
-/

universe u v w

namespace Published3

open AlgebraicTopology

/-- The action of the inverse of a group element on a space, as a continuous map. -/
def inverseAction {G : Type*} [Group G] (X : Type u) [TopologicalSpace X] [MulAction G X]
    [ContinuousConstSMul G X] (g : G) : C(X, X) :=
  ⟨fun x => g⁻¹ • x, continuous_const_smul g⁻¹⟩

section

variable {G : Type*} [Group G] (X : Type u) [TopologicalSpace X] [MulAction G X]
  [ContinuousConstSMul G X]

/-- The inverse of the identity acts as the identity. -/
theorem inverseAction_one : inverseAction X (1 : G) = .id X :=
  ContinuousMap.ext fun x => by
    show (1 : G)⁻¹ • x = x
    rw [inv_one, one_smul]

/-- The inverse of a product acts as the inverse of its first factor followed by that of the
second. -/
theorem inverseAction_mul (g h : G) :
    inverseAction X (g * h) = (inverseAction X h).comp (inverseAction X g) :=
  ContinuousMap.ext fun x => by
    show (g * h)⁻¹ • x = h⁻¹ • g⁻¹ • x
    rw [mul_inv_rev, mul_smul]

end

variable (R : Type w) [CommRing R] (G : Type*) [Group G] (X : Type u) [TopologicalSpace X]
  [MulAction G X] [ContinuousConstSMul G X] (A : Type v) [AddCommGroup A] [Module R A]

/-- The **representation of `G` on the singular cochains** of a space `X` on which it acts by
homeomorphisms: `g` takes a cochain to its pull-back along the action of `g⁻¹`.

See more: standard textbooks -/
noncomputable def singularCochainRep (n : ℕ) : Representation R G (singularCochain X A n) where
  toFun g := singularCochainMap R A n (inverseAction X g)
  map_one' := by
    rw [inverseAction_one]
    exact singularCochainMap_id R A n
  map_mul' g h := by
    rw [inverseAction_mul]
    exact singularCochainMap_comp R A n _ _

/-- The **average of a singular cochain** of a space `X` over a finite group `G` that acts on it:
the sum of the pull-backs of the cochain along the actions of all elements, divided by the order of
`G`.

See more: standard textbooks
Convention: the order of the group is invertible in the ring of coefficients. -/
noncomputable def averageCochain [Fintype G] [Invertible (Fintype.card G : R)] (n : ℕ) :
    singularCochain X A n →ₗ[R] singularCochain X A n :=
  (singularCochainRep R G X A n).averageMap

/-- The **representation of `G` on the singular cohomology** `H^n(X; A)` of a space `X` on which it
acts by homeomorphisms: `g` takes a class to its pull-back along the action of `g⁻¹`.

See more: standard textbooks -/
noncomputable def singularCohomologyRep (n : ℕ) :
    Representation R G (singularCohomologyB R X A n) where
  toFun g := singularCohomologyB.map R A n (inverseAction X g)
  map_one' := by
    rw [inverseAction_one]
    exact singularCohomologyB.map_id R A n
  map_mul' g h := by
    rw [inverseAction_mul]
    exact singularCohomologyB.map_comp R A n _ _

/-- The **representation of `G` on the relative cohomology** `H^n(X, S; A)` of a space `X` on which
it acts by homeomorphisms modulo an invariant subset `S`: `g` takes a class to its pull-back along
the action of `g⁻¹`.

See more: standard textbooks -/
noncomputable def relativeCohomologyRep {X} [TopologicalSpace X] [MulAction G X]
    [ContinuousConstSMul G X] {S : Set X} (hS : ∀ g : G, Set.MapsTo (g • ·) S S) (n : ℕ) :
    Representation R G (relativeCohomology R X A S n) where
  toFun g := relativeCohomology.map R A n (inverseAction X g) (hS g⁻¹)
  map_one' := by
    refine LinearMap.ext fun c => ?_
    obtain ⟨φ, rfl⟩ := Submodule.Quotient.mk_surjective _ c
    exact congrArg Submodule.Quotient.mk
      (Subtype.ext (LinearMap.congr_fun (singularCochainRep R G X A n).map_one' φ.1))
  map_mul' g h := by
    refine LinearMap.ext fun c => ?_
    obtain ⟨φ, rfl⟩ := Submodule.Quotient.mk_surjective _ c
    exact congrArg Submodule.Quotient.mk
      (Subtype.ext (LinearMap.congr_fun ((singularCochainRep R G X A n).map_mul' g h) φ.1))

end Published3
