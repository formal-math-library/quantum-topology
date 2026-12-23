import Canon.HigherCat.NUple

/-!
# Codiscrete simplicial spaces

On every set there is a codiscrete n-uple simplicial space: it has the elements of the set as
objects, and exactly one simplex of each kind with given vertices. For a set with two elements there
are an arrow from the first object to the second and one back, and they are inverse to each other:
maps from this space to a Segal space are used to test which of its arrows are invertible.

## Main definitions

* `Published3.SegalSpace.codiscrete n S`: the codiscrete n-uple simplicial space on the set `S`.
-/

universe u

open CategoryTheory HigherCat

namespace Published3.SegalSpace

/-- The *codiscrete* n-uple simplicial space on a set `S`. A simplex of dimension `m` of its level
`(k_1, …, k_n)` is a family of elements of `S`, one for each vertex `(v_1, …, v_n, j)`, with
`0 ≤ v_i ≤ k_i` and `0 ≤ j ≤ m`, of the product of the simplices of dimensions `k_1, …, k_n, m`.
For a set with two elements this is the walking isomorphism, two objects with an arrow from each of
them to the other, in the form with contractible levels.

See more: standard notion (codiscrete presheaf on a set, the right adjoint of taking the set of objects) -/
def codiscrete (n : ℕ) (S : Type u) : NUpleSimplicialSpace.{u} n where
  obj k :=
    { obj m := ((i : Fin n) → Fin ((k.unop i).len + 1)) → Fin (m.unop.len + 1) → S
      map f := ↾fun s v j => s v (f.unop.toOrderHom j) }
  map f := { app m := ↾fun s v j => s (fun i => (f.unop i).toOrderHom (v i)) j }

end Published3.SegalSpace
