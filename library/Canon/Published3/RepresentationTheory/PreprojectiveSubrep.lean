/-
Submodules and quotients of modules over the preprojective algebra of a quiver.
-/
import Canon.Published3.RepresentationTheory.PreprojectiveRep
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Submodules and quotients of modules over the preprojective algebra of a quiver

## Main definitions

* `Published3.PreprojectiveRep.Subrep M`: the submodules of `M`.
* `Published3.PreprojectiveRep.Subrep.quotient N`: the quotient of `M` by its submodule `N`.
* `Published3.PreprojectiveRep.Subrep.mkQ N`: the projection of `M` onto the quotient. -/

namespace Published3.PreprojectiveRep

universe u v v' w

variable {k : Type u} [Field k] {Q : Type v} [Quiver.{v'} Q] [Fintype Q]
  [∀ i j : Q, Fintype (i ⟶ j)]

/-- A **submodule** of a module over the preprojective algebra of a quiver: a subspace at every
vertex, such that the maps of the arrows, in both directions, send each of these subspaces into the
next.

See more: standard notion (subrepresentations of a quiver) -/
structure Subrep (M : PreprojectiveRep.{u, v, v', w} k Q) where
  /-- The subspace at a vertex. -/
  space (i : Q) : Submodule k (M.space i)
  /-- The subspaces are stable under the maps of the arrows. -/
  le_comap_map {i j : Q} (a : (i ⟶ j) ⊕ (j ⟶ i)) : space i ≤ (space j).comap (M.map a)

namespace Subrep

variable {M : PreprojectiveRep.{u, v, v', w} k Q} (N : Subrep M)

/-- The **quotient** of a module over the preprojective algebra of a quiver by a submodule: the
quotient spaces at the vertices with the maps induced by those of the arrows.

See more: standard notion (quotients of representations of a quiver) -/
def quotient : PreprojectiveRep.{u, v, v', w} k Q where
  space i := M.space i ⧸ N.space i
  map a := Submodule.mapQ _ _ (M.map a) (N.le_comap_map a)
  sum_map_comp_map i := by
    refine Submodule.linearMap_qext _ (LinearMap.ext fun x => ?_)
    have h := congrArg (N.space i).mkQ (LinearMap.congr_fun (M.sum_map_comp_map i) x)
    simpa [LinearMap.sum_apply] using h

/-- The **projection** of a module over the preprojective algebra of a quiver onto its quotient by a
submodule.

See more: standard notion (quotients of representations of a quiver) -/
def mkQ : Hom M N.quotient where
  app i := (N.space i).mkQ
  app_comp_map _ := rfl

end Subrep

end Published3.PreprojectiveRep
