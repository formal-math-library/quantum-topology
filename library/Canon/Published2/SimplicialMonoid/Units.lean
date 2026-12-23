/-
The units of a simplicial commutative monoid.
-/
import Mathlib.Algebra.Category.MonCat.Basic
import Mathlib.Algebra.Group.Submonoid.Operations
import Mathlib.AlgebraicTopology.SimplicialSet.PiZero

/-!
# The units of a simplicial commutative monoid

The path components of a simplicial commutative monoid `A` form a commutative monoid `π₀ A`.  The
components that are invertible in it make up a simplicial submonoid of `A`, the units of `A`.

## Main definitions

* `Published2.SimplicialMonoid.units A`: the units of `A`.
* `Published2.SimplicialMonoid.unitsInclusion A`: their inclusion into `A`.
-/

universe u

open CategoryTheory Simplicial Opposite

namespace Published2.SimplicialMonoid

variable (A : SimplicialObject AddCommMonCat.{u})

/-- Two vertices of the same component stay in the same component when a vertex is added to them. -/
theorem mk_add_right_congr {x x' : A _⦋0⦌} (y : A _⦋0⦌)
    (h : (SSet.π₀.mk x : SSet.π₀ (A ⋙ forget AddCommMonCat)) = SSet.π₀.mk x') :
    (SSet.π₀.mk (x + y) : SSet.π₀ (A ⋙ forget AddCommMonCat)) = SSet.π₀.mk (x' + y) := by
  have hδ (i : Fin 2) (z : A _⦋1⦌) : A.δ i (z + A.σ (0 : Fin 1) y) = A.δ i z + y := by
    rw [map_add, SimplicialObject.δ, SimplicialObject.σ, ← ConcreteCategory.comp_apply,
      ← Functor.map_comp, ← op_comp, Subsingleton.elim (SimplexCategory.δ i ≫ _) (𝟙 ⦋0⦌), op_id,
      CategoryTheory.Functor.map_id, ConcreteCategory.id_apply]
  exact congrArg (SSet.π₀.lift (fun x : A _⦋0⦌ =>
    (SSet.π₀.mk (x + y) : SSet.π₀ (A ⋙ forget AddCommMonCat))) fun x₀ x₁ e => SSet.π₀.sound
      (SSet.Edge.mk (X := A ⋙ forget AddCommMonCat)
        (show A _⦋1⦌ from (show A _⦋1⦌ from e.edge) + A.σ (0 : Fin 1) y)
        ((hδ 1 _).trans (congrArg (· + y) e.src_eq))
        ((hδ 0 _).trans (congrArg (· + y) e.tgt_eq)))) h

/-- The **units** of a simplicial commutative monoid `A`: the simplicial submonoid of `A` that
consists of the path components which are invertible in the commutative monoid `π₀ A`.  A simplex
belongs to it when for each of its vertices `v` there is a vertex `y` of `A` such that `v + y` lies
in the path component of `0`.

See more: lurie-ec1 p.55
See more: hopkins-lurie-ambidexterity p.128
Convention: the monoids are written additively; the source has an `E_∞`-space, for which a simplicial commutative monoid is a strict model. -/
def units : SimplicialObject AddCommMonCat.{u} where
  obj k := AddCommMonCat.of
    ({ carrier := {x | ∀ v : ⦋0⦌ ⟶ k.unop, ∃ y : A _⦋0⦌,
        (SSet.π₀.mk (A.map v.op x + y) : SSet.π₀ (A ⋙ forget AddCommMonCat)) =
          SSet.π₀.mk (0 : A _⦋0⦌)}
       zero_mem' := fun v => ⟨0, by rw [map_zero, add_zero]⟩
       add_mem' := fun {x x'} hx hx' v => by
         obtain ⟨y, hy⟩ := hx v
         obtain ⟨y', hy'⟩ := hx' v
         refine ⟨y + y', ?_⟩
         rw [map_add, add_add_add_comm, mk_add_right_congr A _ hy, zero_add, hy'] } :
      AddSubmonoid (A.obj k))
  map f := AddCommMonCat.ofHom (((A.map f).hom.comp (AddSubmonoid.subtype _)).codRestrict _
    fun x v => by
      have := x.2 (v ≫ f.unop)
      rwa [op_comp, Functor.map_comp] at this)

/-- The **inclusion of the units** of a simplicial commutative monoid `A` into `A`.

See more: lurie-ec1 p.55 -/
def unitsInclusion : units A ⟶ A where
  app k := AddCommMonCat.ofHom (AddSubmonoid.subtype _)

end Published2.SimplicialMonoid
