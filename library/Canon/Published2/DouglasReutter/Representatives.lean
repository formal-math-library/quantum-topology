import Canon.DouglasReutter.State

/-!
# Representatives of the simple labels, chosen simplex by simplex

The state sum of Douglas and Reutter labels the edges of a complex with ordered vertices by simple
objects and its triangles by simple 1-morphisms, one of each class.  The representatives may be
chosen at every edge and at every triangle anew.

## Main definitions

* `Published2.DouglasReutter.Representatives M V`: such a choice.
* `Published2.DouglasReutter.Representatives.Contains`: the states with chosen labels.
-/

namespace Published2.DouglasReutter

open CategoryTheory Bicategory SemistrictMonoidal PreAbstractSimplicialComplex
open _root_.DouglasReutter

universe w v u u₁

variable {B : Type u} [Bicategory.{w, v} B] [Bicategory.Strict B] [∀ a b : B, Preadditive (a ⟶ b)]

/-- A *choice of representatives* for the labels of the edges and triangles of the complexes on the
ordered vertices `V`, in a prefusion 2-category with tensor product `□`:

* at every edge `x < y` a set of simple objects, one from each equivalence class;
* at every triangle `x < y < z`, for chosen objects `A`, `X`, `Y` of its edges `x y`, `y z`, `x z`,
  a set of simple 1-morphisms from `A □ X` to `Y`, one from each isomorphism class.

A simplicial skeleton of the 2-category makes the same choice at all edges and at all triangles.

See more: douglas-reutter-fusion-2-categories-4-manifolds p.68
Convention: the representatives are chosen at each edge and triangle separately, where the source has one skeleton for all of them; for objects that are not chosen the sets of 1-morphisms are not used and nothing is asked of them. -/
structure Representatives (M : SemistrictMonoidal B) (V : Type u₁) [LinearOrder V] where
  /-- The chosen simple objects at an edge. -/
  obj (x y : V) (hxy : x < y) : Set B
  /-- The chosen simple 1-morphisms at a triangle. -/
  hom (x y z : V) (hxy : x < y) (hyz : y < z) (A X Y : B) : Set (M.tensorObj A X ⟶ Y)
  isSimple_of_mem {x y : V} {hxy : x < y} {A : B} : A ∈ obj x y hxy → IsSimple A
  simple_of_mem {x y z : V} {hxy : x < y} {hyz : y < z} {A X Y : B} {f : M.tensorObj A X ⟶ Y} :
    A ∈ obj x y hxy → X ∈ obj y z hyz → Y ∈ obj x z (hxy.trans hyz) →
      f ∈ hom x y z hxy hyz A X Y → Simple f
  existsUnique_obj {x y : V} (hxy : x < y) (A : B) : IsSimple A →
    ∃! X : B, X ∈ obj x y hxy ∧ Nonempty (Bicategory.Equivalence A X)
  existsUnique_hom {x y z : V} {hxy : x < y} {hyz : y < z} {A X Y : B} (f : M.tensorObj A X ⟶ Y) :
    A ∈ obj x y hxy → X ∈ obj y z hyz → Y ∈ obj x z (hxy.trans hyz) → Simple f →
      ∃! g : M.tensorObj A X ⟶ Y, g ∈ hom x y z hxy hyz A X Y ∧ Nonempty (f ≅ g)

variable {M : SemistrictMonoidal B} {V : Type u₁} [LinearOrder V]
  {K : PreAbstractSimplicialComplex V}

/-- A state *has chosen labels* when its object on every edge and its 1-morphism on every triangle
are among the representatives chosen there.

See more: douglas-reutter-fusion-2-categories-4-manifolds p.68 -/
def Representatives.Contains (ω : Representatives M V) (Γ : State M K) : Prop :=
  (∀ e : K.OrdEdge, Γ.obj e ∈ ω.obj e.1.1 e.1.2 e.2.1) ∧
    ∀ t : K.OrdTriangle, Γ.hom t ∈ ω.hom t.1.1 t.1.2.1 t.1.2.2 t.2.1 t.2.2.1 _ _ _

end Published2.DouglasReutter
