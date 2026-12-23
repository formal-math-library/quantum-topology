/-
Isomorphism classes of simple objects, rank and fusion multiplicities.
-/
import Canon.Lemmas.TensorCat.SimpleUnit
import Canon.TensorCat.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Simple objects up to isomorphism

* `TensorCat.SimpleClass C`: the type `O(C)` of isomorphism classes of simple objects,
  with `SimpleClass.mk X` the class of a simple object and `SimpleClass.out a` a chosen
  representative.
* `TensorCat.SimpleClass.unit k C`: the class of the unit object of a fusion category.
* `TensorCat.SimpleClass.dual k a`: the class of the dual objects of a class, in a
  multifusion category.
* `TensorCat.rank C`: the number of isomorphism classes of simple objects.
* `TensorCat.fusionCoeff k X Y Z`: the fusion multiplicity `N_{XY}^Z`.
-/

namespace TensorCat

open CategoryTheory CategoryTheory.Limits MonoidalCategory

universe w v u

section Classes

variable (C : Type u) [Category.{v} C] [HasZeroMorphisms C]

/-- Two simple objects are related when they are isomorphic. -/
def simpleSetoid : Setoid {X : C // Simple X} where
  r X Y := Nonempty (X.1 ≅ Y.1)
  iseqv := ⟨fun _ => ⟨Iso.refl _⟩, fun ⟨e⟩ => ⟨e.symm⟩, fun ⟨e⟩ ⟨f⟩ => ⟨e ≪≫ f⟩⟩

/-- `O(C)`, the set of isomorphism classes of simple objects of `C`: the quotient of the
simple objects by the relation of being isomorphic.

See more: egno-tensor-categories p.26 -/
def SimpleClass : Type u :=
  Quotient (simpleSetoid C)

/-- The rank of `C`: the number of isomorphism classes of simple objects.

Convention: the rank is `0` when there are infinitely many classes.

See more: rowell-stong-wang-classification-mtc p.1 ; rowell-wang-math-tqc p.10 -/
noncomputable def rank : ℕ :=
  Nat.card (SimpleClass C)

end Classes

namespace SimpleClass

section

variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C]

/-- The isomorphism class `[X]` in `O(C)` of a simple object `X`.

See more: egno-tensor-categories p.26 -/
def mk (X : C) [h : Simple X] : SimpleClass C :=
  Quotient.mk (simpleSetoid C) ⟨X, h⟩

/-- A chosen simple object in the given isomorphism class; any two choices are
isomorphic.

Convention: the representative of a class is an arbitrary object of the class; the restriction `X_0 = 𝟙`, on which sources differ, is dropped: the representative of the class of the unit object is isomorphic to `𝟙`, not required to be equal to it.

See more: rowell-wang-math-tqc p.10 -/
noncomputable def out (a : SimpleClass C) : C :=
  (Quotient.out a).1

instance simple_out (a : SimpleClass C) : Simple a.out :=
  (Quotient.out a).2

end

section Tensor

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C]

variable (C) in
/-- The class of the unit object in `O(C)`, for a fusion category `C`, where the unit
object is simple.

See more: rowell-wang-math-tqc p.10 ; egno-tensor-categories p.241 -/
def unit [IsFusion k C] : SimpleClass C :=
  Quotient.mk (simpleSetoid C) ⟨𝟙_ C, IsFusion.simple_unit k C⟩

open Classical in
/-- The dual class `a*` of a class `a` in `O(C)`, for a multifusion category `C`: the
class `b` such that the chosen representative of `b` is a dual of the chosen
representative of `a`. Such a class exists and is unique, and it is the class of every
dual of every object of the class `a`.

Convention: `X*` is the dual with evaluation `X* ⊗ X ⟶ 𝟙`, Mathlib's right dual; in a multifusion category the dual on the other side lies in the same class, and a dual class always exists, so the fallback value `a` is never taken.

See more: rowell-wang-math-tqc p.10 ; egno-tensor-categories p.241 -/
noncomputable def dual [IsMultifusion k C] (a : SimpleClass C) : SimpleClass C :=
  if h : ∃ b : SimpleClass C, Nonempty (ExactPairing a.out b.out) then h.choose else a

end Tensor

end SimpleClass

section Fusion

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C]

/-- The fusion multiplicity `N_{XY}^Z`, as the dimension of the space of morphisms from
`Z` to `X ⊗ Y`.

Convention: this is the number of summands isomorphic to `Z` in a decomposition of `X ⊗ Y` into simple objects when `Z` is simple with `End Z = k`; in general it is only this dimension, and it is `0` when the space of morphisms is not finite-dimensional.

See more: egno-tensor-categories p.241 -/
noncomputable def fusionCoeff (X Y Z : C) : ℕ :=
  Module.finrank k (Z ⟶ X ⊗ Y)

end Fusion

end TensorCat
