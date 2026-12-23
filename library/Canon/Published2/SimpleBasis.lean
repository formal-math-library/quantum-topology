import Canon.CategoryTheory.Linear.FiniteSemisimple

/-!
# Finite semisimple categories with chosen simple objects

* `Published2.FiniteSemisimple.IsSimpleBasis k S`: the family `S` has one member in each
  isomorphism class of simple objects of a finite semisimple category.
-/

namespace Published2.FiniteSemisimple

open CategoryTheory

universe w v u

/-- A family `S` of objects of a linear category `C` over a field `k` is a **basis of simple
objects** when `C` is finite semisimple and `S` contains exactly one object of each isomorphism
class of simple objects: the members of `S` are simple, no two of them are isomorphic, and every
simple object of `C` is isomorphic to one of them. So `C` with `S` is a finite semisimple category
with a chosen set of simple objects. The family is then finite, there are only zero morphisms
between different members, and every object is a direct sum of finitely many members.

Convention: the endomorphisms of a simple object form a division algebra over `k`, which may be larger than `k`; over an algebraically closed field it is `k`.

See more: standard notion (representatives of the simple objects of a finite semisimple category;
egno-tensor-categories p.22 for semisimple categories and their simple objects) -/
structure IsSimpleBasis (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C]
    [Linear k C] {ι : Type*} (S : ι → C) : Prop where
  /-- The category is finite semisimple. -/
  isFiniteSemisimple : Linear.IsFiniteSemisimple k C
  /-- The members are simple objects. -/
  simple (i : ι) : Simple (S i)
  /-- Different members are not isomorphic. -/
  eq_of_iso {i j : ι} (e : S i ≅ S j) : i = j
  /-- Every simple object is isomorphic to a member. -/
  exists_iso (T : C) [Simple T] : ∃ i, Nonempty (T ≅ S i)

end Published2.FiniteSemisimple
