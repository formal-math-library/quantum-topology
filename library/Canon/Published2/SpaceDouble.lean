/-
The double of a space along a subspace, and of a simplicial complex along a full subcomplex.
-/
import Mathlib.AlgebraicTopology.SimplicialComplex.Basic
import Mathlib.Topology.Constructions

/-!
# Doubles

Two copies of a space glued along a subspace form the double of the space along that subspace. It
folds back onto the space. Two copies of a simplicial complex glued along a full subcomplex form a
simplicial complex.

## Main definitions

* `Published2.SpaceDouble A`: the double of a space along the subspace `A`.
* `Published2.SpaceDouble.inl`, `Published2.SpaceDouble.inr`: the two copies of the space in it.
* `Published2.SpaceDouble.fold`: the fold map onto the space.
* `Published2.SpaceDouble.complex K W`: the double of a simplicial complex.
-/

namespace Published2

universe u

variable {X : Type u}

/-- The **double** of the space `X` along the subspace `A`: two copies of `X` in which the two
copies of each point of `A` are identified, with the quotient topology.

See more: standard textbooks
Convention: `A` is any subset; for the boundary of a manifold it is the double of the manifold. -/
def SpaceDouble (A : Set X) : Type u :=
  Quot fun p q : X ⊕ X => ∃ x ∈ A, p = Sum.inl x ∧ q = Sum.inr x

namespace SpaceDouble

variable (A : Set X)

instance [TopologicalSpace X] : TopologicalSpace (SpaceDouble A) :=
  inferInstanceAs (TopologicalSpace (Quot _))

/-- The inclusion of the space in its double as the first copy.

See more: standard textbooks -/
def inl (x : X) : SpaceDouble A := Quot.mk _ (Sum.inl x)

/-- The inclusion of the space in its double as the second copy.

See more: standard textbooks -/
def inr (x : X) : SpaceDouble A := Quot.mk _ (Sum.inr x)

/-- The **fold map** of the double onto the space, which is the identity on each of the two copies.

See more: standard textbooks -/
def fold : SpaceDouble A → X :=
  Quot.lift (Sum.elim id id) fun _ _ ⟨_, _, hp, hq⟩ => by rw [hp, hq]; rfl

/-- The **double of the simplicial complex** `K` along the full subcomplex on the set `W` of
vertices: its vertices are those of two copies of `K`, the two copies of a vertex in `W` being
identified, and its simplices are the simplices of the two copies.

See more: standard textbooks
Convention: a subcomplex that is not full becomes full in the barycentric subdivision. -/
noncomputable def complex (K : PreAbstractSimplicialComplex X) (W : Set X) :
    PreAbstractSimplicialComplex (SpaceDouble W) :=
  open Classical in K.map (inl W) ⊔ K.map (inr W)

end SpaceDouble

end Published2
