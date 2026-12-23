/-
Modules over the preprojective algebra of a quiver.
-/
import Mathlib.Combinatorics.Quiver.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Defs

/-!
# Modules over the preprojective algebra of a quiver

The double of a finite quiver has two arrows for every arrow `a` of the quiver: `a` itself and an
arrow `a*` in the other direction. The preprojective algebra is the path algebra of the double,
divided by the relation that the sum of the commutators `a a* - a* a` is zero. A module over it is a
family of vector spaces at the vertices with linear maps along the arrows of the double.

## Main definitions

* `Published3.PreprojectiveRep k Q`: the finite-dimensional modules.
* `Published3.PreprojectiveRep.Hom M N`: the homomorphisms.
* `Published3.PreprojectiveRep.incoming M i`: the signed sum of the arrows into a vertex.
* `Published3.PreprojectiveRep.IsInTop M i`, `Published3.PreprojectiveRep.IsSocleFree M i`: whether
  the simple module at `i` occurs in the top, and whether it does not occur in the socle. -/

namespace Published3

universe u v v' w w'

/-- The arrows which leave the vertex `i` in the **double** of a quiver, each with its end: the
arrows of the quiver out of `i`, and the arrows of the quiver into `i` in the other direction. -/
abbrev DoubleStar {Q : Type v} [Quiver.{v'} Q] (i : Q) : Type max v v' :=
  (j : Q) × ((i ⟶ j) ⊕ (j ⟶ i))

/-- The **sign** of an arrow of the double of a quiver: `1` for an arrow of the quiver and `-1` for
one in the other direction. -/
def doubleSign {Q : Type v} [Quiver.{v'} Q] {i j : Q} (a : (i ⟶ j) ⊕ (j ⟶ i)) : ℤ :=
  a.elim (fun _ => 1) fun _ => -1

/-- A finite-dimensional **module over the preprojective algebra** of the finite quiver `Q`, over
the field `k`: a vector space at every vertex and a linear map for each of the two directions of
every arrow, such that at every vertex the composites there and back add up to zero, where those
which start against the direction of an arrow are subtracted.

See more: standard notion (Geiss, Leclerc and Schröer, Semicanonical bases and preprojective algebras,
arXiv:math/0402448, Section 3.1 (modules as representations: Section 2) (after Gelfand and
Ponomarev, 1979); Geiß, Leclerc, Schröer, Cluster structures on quantum coordinate rings,
arXiv:1104.0531, 9.1)
Convention: the reference starts from a graph; the directions of its edges, which make it a quiver, only affect the signs, and another choice gives an isomorphic algebra. -/
structure PreprojectiveRep (k : Type u) [Field k] (Q : Type v) [Quiver.{v'} Q] [Fintype Q]
    [∀ i j : Q, Fintype (i ⟶ j)] where
  /-- The vector space at a vertex. -/
  space : Q → Type w
  [addCommGroup : ∀ i, AddCommGroup (space i)]
  [module : ∀ i, Module k (space i)]
  [finiteDimensional : ∀ i, FiniteDimensional k (space i)]
  /-- The linear map of an arrow in one of its directions. -/
  map {i j : Q} (a : (i ⟶ j) ⊕ (j ⟶ i)) : space i →ₗ[k] space j
  /-- The relation of the preprojective algebra. -/
  sum_map_comp_map (i : Q) : ∑ a : DoubleStar i, doubleSign a.2 • map a.2.swap ∘ₗ map a.2 = 0

namespace PreprojectiveRep

variable {k : Type u} [Field k] {Q : Type v} [Quiver.{v'} Q] [Fintype Q]
  [∀ i j : Q, Fintype (i ⟶ j)]

instance (M : PreprojectiveRep.{u, v, v', w} k Q) (i : Q) : AddCommGroup (M.space i) :=
  M.addCommGroup i

instance (M : PreprojectiveRep.{u, v, v', w} k Q) (i : Q) : Module k (M.space i) := M.module i

instance (M : PreprojectiveRep.{u, v, v', w} k Q) (i : Q) : FiniteDimensional k (M.space i) :=
  M.finiteDimensional i

/-- A **homomorphism** of modules over the preprojective algebra of a quiver: a linear map at every
vertex, which commute with the maps of the arrows in both directions.

See more: standard notion (morphisms of representations of a quiver) -/
@[ext]
structure Hom (M : PreprojectiveRep.{u, v, v', w} k Q)
    (N : PreprojectiveRep.{u, v, v', w'} k Q) where
  /-- The linear map at a vertex. -/
  app (i : Q) : M.space i →ₗ[k] N.space i
  /-- The maps commute with those of the arrows. -/
  app_comp_map {i j : Q} (a : (i ⟶ j) ⊕ (j ⟶ i)) : app j ∘ₗ M.map a = N.map a ∘ₗ app i

variable (M : PreprojectiveRep.{u, v, v', w} k Q)

/-- The **sum of the arrows into the vertex `i`**, with the signs of the relation: a linear map to
the space at `i` from the direct sum of the spaces at the other ends of these arrows.

See more: standard notion (P. Baumann and J. Kamnitzer, Preprojective algebras and MV polytopes)
Convention: the direct sum over the finitely many arrows is written as their product. -/
def incoming (i : Q) : ((a : DoubleStar i) → M.space a.1) →ₗ[k] M.space i :=
  ∑ a : DoubleStar i, doubleSign a.2 • M.map a.2.swap ∘ₗ LinearMap.proj a

/-- The simple module at the vertex `i` occurs in the **top** of the module `M`: the arrows into `i`
do not reach the whole space at `i`.

See more: standard notion (P. Baumann and J. Kamnitzer, Preprojective algebras and MV polytopes) -/
def IsInTop (i : Q) : Prop := ¬ Function.Surjective (M.incoming i)

/-- The simple module at the vertex `i` does not occur in the **socle** of the module `M`: only the
zero vector at `i` is sent to zero by all arrows out of `i`.

See more: standard notion (P. Baumann and J. Kamnitzer, Preprojective algebras and MV polytopes) -/
def IsSocleFree (i : Q) : Prop :=
  ∀ x : M.space i, (∀ j (a : (i ⟶ j) ⊕ (j ⟶ i)), M.map a x = 0) → x = 0

end PreprojectiveRep

end Published3
