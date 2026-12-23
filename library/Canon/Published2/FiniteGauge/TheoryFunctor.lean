/-
Finite gauge theory as a functor on the bordism category.
-/
import Canon.Lemmas.Links2.FiniteGauge.AmplitudeLaws
import Mathlib.Algebra.Category.ModuleCat.Basic

/-!
# Finite gauge theory as a functor

The gauge theory of a finite group `G`, twisted by a cocycle of degree `d + 1`, sends a closed
oriented manifold of dimension `d` to its state space and a bordism of dimension `d + 1` to its
amplitude.  Equivalent bordisms have the same amplitude, and amplitudes compose when bordisms are
glued, so this is a functor on the bordism category.

## Main definition

* `Published2.FiniteGauge.theoryFunctor α hα`: the functor, for the cocycle `α`.
-/

universe u

open BordismB CategoryTheory FiniteGauge

namespace Published2.FiniteGauge

variable {G : Type u} [Group G] [Finite G] {d : ℕ}

/-- The **functor of finite gauge theory** (Dijkgraaf–Witten theory for `d = 2`), for a finite group
`G` and a cocycle `α` of degree `d + 1` with values in the circle: from the category of closed
oriented manifolds of dimension `d` and classes of bordisms to the complex vector spaces.  It sends
a manifold to its state space and the class of a bordism to the amplitude of the bordism, the path
integral over the bundles with a given restriction to the outgoing end.

See more: freed-quinn-finite-gauge-group p.12
Convention: the hermitian metrics of the state spaces are left out; the vector of a bordism is read as a linear map from the states of the incoming end to those of the outgoing end. -/
noncomputable def theoryFunctor (α : (Fin (d + 1) → G) → Circle)
    (hα : groupCohomology.IsMulCocycleOf (1 : G →* MulAut Circle) α) :
    ClosedOrientedManifold d ⥤ ModuleCat.{u} ℂ where
  obj S := ModuleCat.of ℂ (StateSpace α hα S)
  map f := ModuleCat.ofHom (classAmplitude α hα f)
  map_id S := congrArg ModuleCat.ofHom (classAmplitude_id S)
  map_comp f g := congrArg ModuleCat.ofHom (classAmplitude_comp f g)

end Published2.FiniteGauge
