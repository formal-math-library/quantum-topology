/-
The classes and the products of the one-dimensional graded vector spaces.
-/
import Canon.Lemmas.TensorCat.VecG.Simples
import Canon.Published3.TensorCat.GradedLine

/-!
# The classes and the products of the graded lines

The simple objects of the category `Vec_G^ω` of graded vector spaces are the lines `δ_g`, one for
each element `g` of the group, and they multiply as the elements of the group.

## Main definitions

* `Published3.gradedLineClass k ω`: the bijection of the group with the classes of simple objects.
* `Published3.gradedLineTensor k ω g h`: the isomorphism `δ_g ⊗ δ_h ≅ δ_{gh}`.
-/

universe u v

open CategoryTheory MonoidalCategory TensorCat

namespace Published3

/-- The **classes of the simple objects** of the category `Vec_G^ω` over a field: the bijection that
sends an element `g` of the group to the class of the line `δ_g`.

See more: rowell-wang-math-tqc p.29
See more: dgno-braided-fusion-i p.33
See more: douglas-reutter-fusion-2-categories-4-manifolds p.40
See more: rowell-wang-math-tqc p.29
Convention: the second source has a trivial cocycle and describes the line as a module over the functions on the group; the cocycle changes neither the objects nor the morphisms. -/
noncomputable def gradedLineClass (k : Type u) [Field k] {G : Type v} [Group G]
    (ω : groupCohomology.mulCocycles₃ G kˣ) : G ≃ SimpleClass (VecG k ω) :=
  VecG.simpleClassEquiv k ω

/-- The isomorphism **`δ_g ⊗ δ_h ≅ δ_{gh}`** of graded lines: it carries the product of the two
basis vectors to the basis vector.

See more: egno-tensor-categories p.44
Convention: any commutative ring `k` and any 3-cocycle `ω`, which does not change the product of objects. -/
def gradedLineTensor (k : Type u) [CommRing k] {G : Type v} [Group G]
    (ω : groupCohomology.mulCocycles₃ G kˣ) (g h : G) :
    gradedLine k ω g ⊗ gradedLine k ω h ≅ gradedLine k ω (g * h) :=
  VecG.monoIso (X := VecG.single k ω g ⊗ VecG.single k ω h) (Y := VecG.single k ω (g * h))
    (Equiv.prodPUnit PUnit) (fun _ => rfl) fun _ => 1

end Published3
