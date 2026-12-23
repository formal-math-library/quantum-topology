/-
The finitely generated objects of the category `Rep_q(G)` of a connected reductive group.
-/
import Canon.QuantumGroup.LusztigRep

/-!
# The finitely generated objects of `Rep_q(G)`

Let `G` be a connected reductive group with weight lattice `Λ`, `k` a commutative ring and `q` a
unit of `k`.  The objects of `Rep_q(G)` that are finitely generated as `k`-modules, with all the
morphisms of `Rep_q(G)` between them, form the full subcategory `Rep_q^fd(G)`.

Over a field it is the category of the objects of finite dimension, and it coincides with
`QuantumGroup.FreeLusztigRep G k q`, the subcategory of the objects that are free of finite rank.
Over a ring that is not a field it is larger, and some of its objects have no dual: over `ℤ` the
module `ℤ / 2` with the trivial action is one.

## Main definitions

* `QuantumGroup.LusztigRep.isFG G k q`: the property of being finitely generated over `k`.
* `QuantumGroup.FGLusztigRep G k q`: the full subcategory of the finitely generated objects.
-/

universe u

open CategoryTheory

namespace QuantumGroup

variable {I : Type*} [Fintype I] {Λ : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ]

/-- The property of an object of `Rep_q(G)` that its underlying `k`-module is finitely
generated. -/
abbrev LusztigRep.isFG (G : ReductiveDatum I Λ) (k : Type u) [CommRing k] (q : kˣ) :
    ObjectProperty (LusztigRep G k q) :=
  fun V => Module.Finite k V.V

/-- The subcategory `Rep_q^fd(G)` of the category `Rep_q(G)` of a connected reductive group `G`
with weight lattice `Λ`, over a commutative ring `k` with a unit `q`, the image of the variable
of `ℤ[X, X⁻¹]`: its objects are the objects of `Rep_q(G)` whose underlying `k`-module is
finitely generated, and its morphisms are all the morphisms of `Rep_q(G)` between them, so that
the subcategory is full.

See more: gjs-finiteness-skein-modules p.9
See more: gjs-finiteness-skein-modules p.9 -/
abbrev FGLusztigRep (G : ReductiveDatum I Λ) (k : Type u) [CommRing k] (q : kˣ) : Type _ :=
  (LusztigRep.isFG G k q).FullSubcategory

namespace FGLusztigRep

variable {G : ReductiveDatum I Λ} {k : Type u} [CommRing k] {q : kˣ}

instance instFinite (V : FGLusztigRep G k q) : Module.Finite k V.obj.V :=
  V.property

end FGLusztigRep

end QuantumGroup
