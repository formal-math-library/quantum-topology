/-
Examples of equivariant functors.
-/
import Canon.Published2.EquivariantFunctor.Structure
import Canon.TensorCat.CategoryGroupAction.Examples
import Mathlib.CategoryTheory.SingleObj

/-!
# Examples of equivariant functors

* `Published2.EquivariantFunctor.ofMap f hf`: the functor of an equivariant map.
* `Published2.EquivariantFunctor.ofHom c`: the identity functor of a category with one object, with
  the isomorphisms that a character gives.
-/

namespace Published2.EquivariantFunctor

open CategoryTheory TensorCat

universe w u u'

section Discrete

variable {G : Type w} [Group G] {X : Type u} {Y : Type u'} [MulAction G X] [MulAction G Y]

/-- An equivariant map between two sets with actions of `G`, as an equivariant functor of the
discrete categories. -/
def ofMap (f : X → Y) (hf : ∀ (g : G) (x : X), f (g • x) = g • f x) :
    EquivariantFunctor (CategoryGroupAction.ofMulAction G X)
      (CategoryGroupAction.ofMulAction G Y) :=
  ⟨Discrete.functor fun x => ⟨f x⟩, fun g => Discrete.natIso fun x =>
    Discrete.eqToIso (hf g x.as), fun _ _ _ => Subsingleton.elim _ _⟩

end Discrete

section Character

variable {G : Type w} [Group G] {A : Type u} [CommGroup A]

/-- The multiplication by an element of a commutative group `A`, as an isomorphism of the identity
functor of the category with one object and the elements of `A` as morphisms. -/
def mulIso (a : A) : 𝟭 (SingleObj A) ≅ 𝟭 (SingleObj A) :=
  NatIso.ofComponents (fun _ => ⟨a, a⁻¹, inv_mul_cancel a, mul_inv_cancel a⟩)
    fun _ => mul_comm _ _

/-- The identity functor with the multiplications by the values of a character, as an equivariant
functor. -/
def ofHom (c : G →* A) : EquivariantFunctor (CategoryGroupAction.trivial G (SingleObj A))
    (CategoryGroupAction.trivial G (SingleObj A)) :=
  ⟨𝟭 _, fun g => mulIso (c g), fun g h X => by
    change c (g * h) * 1 = 1 * c h * c g
    rw [mul_one, one_mul, mul_comm (c h), c.map_mul]⟩

end Character

end Published2.EquivariantFunctor
