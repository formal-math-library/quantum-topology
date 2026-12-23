/-
The tensor product of two simple objects of the category of graded vector spaces.
-/
import Canon.TensorCat.VecG

/-!
# The tensor product of two lines of `Vec_G^ω`

For an element `g` of a group `G` let `δ_g` be the graded vector space with one basis vector, of
degree `g`. The tensor product `δ_g ⊗ δ_h` is isomorphic to `δ_{gh}`.

## Main definition

* `Published.VecG.singleTensorIso`: the isomorphism `δ_g ⊗ δ_h ≅ δ_m` for `g * h = m`. For
  `m = 1` it makes `δ_g` and `δ_h` inverse to each other, as `δ_1` is the unit object.
-/

namespace Published.VecG

open CategoryTheory MonoidalCategory TensorCat TensorCat.VecG

universe u v

variable {k : Type u} [CommRing k] {G : Type v} [Group G]
  {ω : groupCohomology.mulCocycles₃ G kˣ}

/-- The basis vector of `δ_g ⊗ δ_h` has the degree `g * h`. -/
theorem degPreserving_single {g h m : G} (e : g * h = m) :
    Obj.DegPreserving (single k ω g ⊗ single k ω h) (single k ω m) (Equiv.prodPUnit PUnit) :=
  fun _ => e.symm

/-- The isomorphism `δ_g ⊗ δ_h ≅ δ_m` of graded vector spaces with twisted associator, for elements
`g`, `h` and `m` of the group with `g * h = m`: it sends the tensor product of the basis vectors of
`δ_g` and `δ_h` to the basis vector of `δ_m`. The case `m = g * h` is the isomorphism of
`δ_g ⊗ δ_h` with `δ_{gh}`, and the case `m = 1` is an isomorphism with the unit object.

Convention: `k` is any commutative ring, as for `TensorCat.VecG`.

See more: egno-tensor-categories p.44; egno-tensor-categories p.45 -/
def singleTensorIso {g h m : G} (e : g * h = m) :
    single k ω g ⊗ single k ω h ≅ single k ω m :=
  monoIso (Equiv.prodPUnit PUnit) (degPreserving_single e) fun _ => 1

end Published.VecG
