/-
Categorifications of based rings by multifusion and by semisimple tensor categories.
-/
import Canon.TensorCat.Basic
import Canon.TensorCat.Grothendieck
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# Categorification of based rings

* `TensorCat.IsCategorification k C S i`: the `k`-linear monoidal category `C`, with the ring
  isomorphism `i` from `R` to its Grothendieck ring, is a categorification over `k` of the based
  ring `R` with basis `S`: a multifusion category whose based Grothendieck ring is `(R, S)`.
  As a type, these pairs form `TensorCat.Categorification`.
* `TensorCat.IsSemisimpleCategorification k C S i`: the sense of the word for based rings of
  any rank, such as the representation ring of `SL_n`: `C` is a semisimple tensor category.

The two agree on unital based rings of finite rank over an algebraically closed field.
-/

namespace TensorCat

open CategoryTheory CategoryTheory.Limits MonoidalCategory

universe w v u

/-- Let `R` be a based ring, entered as a ring with the set `S` of the members of its basis. A
`k`-linear monoidal category `C` together with a ring isomorphism `i : R ≃+* GrothendieckRing C`
is a **categorification of `(R, S)` over `k`** when

* `C` is a multifusion category over `k`: multitensor, semisimple, with finitely many simple
  objects up to isomorphism;
* `i` is an isomorphism of based rings: it maps `S` onto the set of classes of simple objects,
  the basis of the Grothendieck ring.

Over an algebraically closed field a set with a categorification is the finite basis of a
multifusion ring, so the axioms of a based ring need no hypothesis of their own.

Convention: Definition 4.10.1, over any field where the book's is algebraically closed; the parents of multifusion are written out; the based ring enters as its ring and the set of its basis elements, whose axioms follow over an algebraically closed field, as proved.

See more: egno-tensor-categories p.95 -/
def IsCategorification (k : Type w) [Field k] (C : Type u) [Category.{v} C]
    [Preadditive C] [Linear k C] [MonoidalCategory C] {R : Type*} [Ring R] (S : Set R)
    (i : R ≃+* GrothendieckRing C) : Prop :=
  IsMultitensor k C ∧ IsSemisimple C ∧ IsMultifusion k C ∧
    i '' S = GrothendieckRing.simpleClasses C

/-- A `k`-linear monoidal category `C` with a ring isomorphism `i` from `R` to its Grothendieck
ring is a **semisimple categorification of `(R, S)` over `k`**, the sense in which a
representation ring such as that of `SL_n` is categorified, when

* `C` is a tensor category over `k`: abelian and rigid, with finite-dimensional spaces of
  morphisms, objects of finite length, bilinear tensor product and scalar endomorphisms of the
  unit object;
* `C` is semisimple;
* `i` maps `S` onto the set of classes of the simple objects.

There may be infinitely many simple objects.

Convention: "categorification" as said of a representation ring of any rank: a rigid semisimple tensor category whose Grothendieck ring matches the basis, with no pivotal structure (a pivotal one is one with that added); for finite rank over an algebraically closed field, `IsCategorification` with simple unit.

See more: tuba-wenzl-braided p.1
See more: egno-tensor-categories p.283 -/
def IsSemisimpleCategorification (k : Type w) [Field k] (C : Type u) [Category.{v} C]
    [Preadditive C] [Linear k C] [MonoidalCategory C] {R : Type*} [Ring R] (S : Set R)
    (i : R ≃+* GrothendieckRing C) : Prop :=
  IsTensor k C ∧ IsSemisimple C ∧ i '' S = GrothendieckRing.simpleClasses C

end TensorCat
