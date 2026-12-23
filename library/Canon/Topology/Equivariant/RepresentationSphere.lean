import Canon.Topology.Homotopy.Basic
import Mathlib.Algebra.Group.Action.Option
import Mathlib.CategoryTheory.Action.Basic
import Mathlib.GroupTheory.GroupAction.Defs
import Mathlib.Topology.Algebra.ConstMulAction
import Mathlib.Topology.Compactification.OnePoint.Basic

/-!
# Representation spheres and the suspension by a representation

Let a group `G` act on a real inner product space `V` of finite dimension by isometries.  The
representation sphere `S^V` is the one-point compactification of `V`, based at the added point
`∞`; `G` acts on it through `V` and fixes `∞`.  The suspension of a based `G`-space `X` by `V` is
the smash product `Σ^V X = X ∧ S^V` with the diagonal action, again a based `G`-space.

Both are defined here for a continuous action of a group on any topological space `V`.  A based
`G`-space is given as a `G`-space `X` with a point `x₀` of its fixed point set, and the suspension
is returned as an object of the category of actions of `G` on pointed spaces.

* `RepresentationSphere V` : the sphere `S^V`, with its base point `RepresentationSphere.base`,
  the inclusion `RepresentationSphere.of` of `V`, and the action of `G`.
* `RepresentationSphere.Smash V x₀` : the space `X ∧ S^V`, with its points
  `RepresentationSphere.Smash.mk x s`, its base point and the diagonal action of `G`.
* `RepresentationSphere.suspension V x₀` : the suspension `Σ^V X`, a based `G`-space.
-/

universe u w

/-- The representation sphere `S^V` of a space `V`: its one-point compactification `V ∪ {∞}`. -/
def RepresentationSphere (V : Type*) : Type _ :=
  OnePoint V

namespace RepresentationSphere

open scoped OnePoint
open CategoryTheory

variable {G : Type w} {V X : Type u}

/-- The topology of the one-point compactification. -/
instance [TopologicalSpace V] : TopologicalSpace (RepresentationSphere V) :=
  inferInstanceAs (TopologicalSpace (OnePoint V))

/-- The base point of `S^V`, the added point `∞`. -/
def base : RepresentationSphere V :=
  (∞ : OnePoint V)

/-- The inclusion of `V` in `S^V`. -/
def of (v : V) : RepresentationSphere V :=
  (v : OnePoint V)

/-- An element of `G` acts on `S^V` as it does on `V`, and fixes `∞`. -/
instance [SMul G V] : SMul G (RepresentationSphere V) :=
  inferInstanceAs (SMul G (Option V))

/-- The action of `G` on `S^V` induced by its action on `V`. -/
instance [Monoid G] [MulAction G V] : MulAction G (RepresentationSphere V) :=
  inferInstanceAs (MulAction G (Option V))

/-- Each element of a group acting on `V` by continuous maps acts on `S^V` by a continuous
map. -/
instance [Group G] [MulAction G V] [TopologicalSpace V] [ContinuousConstSMul G V] :
    ContinuousConstSMul G (RepresentationSphere V) :=
  ⟨fun g => (Homeomorph.smul g).onePointCongr.continuous⟩

variable [Group G] [MulAction G X] (V) [MulAction G V]

/-- The relation on `X × S^V` which identifies with each other all the pairs `(x, s)` with
`x = x₀` or `s = ∞`. -/
def smashSetoid (x₀ : X) : Setoid (X × RepresentationSphere V) where
  r p q := p = q ∨ (p.1 = x₀ ∨ p.2 = base) ∧ (q.1 = x₀ ∨ q.2 = base)
  iseqv :=
    { refl := fun _ => .inl rfl
      symm := fun h => h.elim (fun h => .inl h.symm) fun h => .inr ⟨h.2, h.1⟩
      trans := fun h h' =>
        h.elim (fun e => e ▸ h') fun hw =>
          h'.elim (fun e => e ▸ .inr hw) fun hw' => .inr ⟨hw.1, hw'.2⟩ }

/-- The smash product `X ∧ S^V` of a `G`-space `X`, based at a fixed point `x₀`, with the
representation sphere of `V`: the quotient of `X × S^V` in which the pairs `(x, s)` with
`x = x₀` or `s = ∞` form one point. -/
def Smash (x₀ : MulAction.fixedPoints G X) : Type u :=
  Quotient (smashSetoid V (x₀ : X))

namespace Smash

variable {V} {x₀ : MulAction.fixedPoints G X}

/-- The quotient topology of the smash product. -/
instance [TopologicalSpace X] [TopologicalSpace V] : TopologicalSpace (Smash V x₀) :=
  inferInstanceAs (TopologicalSpace (Quotient (smashSetoid V (x₀ : X))))

/-- The point `[x, s]` of `X ∧ S^V`. -/
def mk (x : X) (s : RepresentationSphere V) : Smash V x₀ :=
  Quotient.mk _ (x, s)

variable (V x₀) in
/-- The base point of `X ∧ S^V`, the class of the pairs `(x₀, s)` and `(x, ∞)`. -/
def base : Smash V x₀ :=
  mk x₀ RepresentationSphere.base

/-- The diagonal action of `G` on `X ∧ S^V`: `g • [x, s] = [g • x, g • s]`. -/
instance : SMul G (Smash V x₀) :=
  ⟨fun g => Quotient.map (fun p => (g • p.1, g • p.2)) fun p q h => by
    have hx : g • (x₀ : X) = x₀ := x₀.2 g
    have hs : g • (RepresentationSphere.base : RepresentationSphere V) = .base := rfl
    rcases h with rfl | h
    · exact Or.inl rfl
    · refine Or.inr ?_
      aesop⟩

/-- The diagonal action of `G` on `X ∧ S^V` is an action. -/
instance : MulAction G (Smash V x₀) where
  one_smul := by
    rintro ⟨p⟩
    exact congrArg (Quotient.mk _) (by simp)
  mul_smul g h := by
    rintro ⟨p⟩
    exact congrArg (Quotient.mk _) (by simp [mul_smul])

/-- The base point of `X ∧ S^V` is fixed by `G`. -/
theorem smul_base (g : G) : g • base V x₀ = base V x₀ := by
  have hx : g • (x₀ : X) = x₀ := x₀.2 g
  have hs : g • (RepresentationSphere.base : RepresentationSphere V) = .base := rfl
  exact congrArg (Quotient.mk _) (by simp [*])

/-- Each element of `G` acts on `X ∧ S^V` by a continuous map. -/
instance [TopologicalSpace X] [TopologicalSpace V] [ContinuousConstSMul G X]
    [ContinuousConstSMul G V] : ContinuousConstSMul G (Smash V x₀) :=
  ⟨fun _ => continuous_quot_lift _ (continuous_quot_mk.comp (by fun_prop))⟩

end Smash

variable [TopologicalSpace X] [ContinuousConstSMul G X] [TopologicalSpace V]
  [ContinuousConstSMul G V]

/-- The *suspension* `Σ^V X = X ∧ S^V` of a based `G`-space `X` by a representation `V` of `G`:
the smash product of `X` with the *representation sphere* `S^V`, as a based `G`-space.  Here
`S^V` is the one-point compactification `V ∪ {∞}` of `V`, based at `∞`, on which `G` acts
through its action on `V` and fixes `∞`; the smash product is the quotient space of `X × S^V` in
which the pairs `(x, s)` with `x` the base point `x₀` of `X` or `s = ∞` form one point, the base
point; and `G` acts diagonally, `g • [x, s] = [g • x, g • s]`.

The based `G`-space `X` is a space on which `G` acts by continuous maps, with a point `x₀` fixed
by `G`; the suspension is an object of the category of actions of `G` on pointed spaces.  The
source takes `V` a real inner product space of finite dimension on which `G` acts by
isometries, and then `S^V` is a sphere of dimension `dim V`.

See more: lms-equivariant-stable p.11 -/
def suspension (x₀ : MulAction.fixedPoints G X) : Action PointedTopCat.{u} G where
  V := PointedTopCat.of (Smash V x₀) (Smash.base V x₀)
  ρ :=
    { toFun := fun g =>
        Under.homMk (TopCat.ofHom ⟨fun a => g • a, continuous_const_smul g⟩)
          (TopCat.ext fun _ => Smash.smul_base g)
      map_one' := Under.UnderMorphism.ext (TopCat.ext fun a : Smash V x₀ => one_smul G a)
      map_mul' := fun g h =>
        Under.UnderMorphism.ext (TopCat.ext fun a : Smash V x₀ => mul_smul g h a) }

end RepresentationSphere
