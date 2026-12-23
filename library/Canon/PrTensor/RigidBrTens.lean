/-
The sub-4-category of cp-rigid braided tensor categories of the Morita 4-category of braided
tensor categories.
-/
import Canon.PrTensor.Presentation

/-!
# The Morita theory `RigidBrTens`

Brochier, Jordan and Snyder single out, inside the symmetric monoidal Morita 4-category
`BrTens` of braided tensor categories, the part on which they prove 3-dualizability.

* `PrTensor.SubBrTens.IsRigidBrTens S`: the sub-4-category `S` of `BrTens` is `RigidBrTens`.
  Its objects are the cp-rigid braided tensor categories, its 1-morphisms the cp-rigid
  central algebras, its 2-morphisms the centered bimodule categories with enough compact
  projectives, and it is full on 3-morphisms and on 4-morphisms.

A sub-4-category is a `PrTensor.SubBrTens`: classes of cells that contain the units and are
closed under the composites and the Deligne–Kelly products of `BrTens`. That exactly one
sub-4-category is `RigidBrTens`, which rests on the closure of the three classes of cells,
is the theorem `PrTensor.SubBrTens.IsRigidBrTens.existsUnique` of
`Canon.PrTensor.RigidBrTens.Sanity`.
-/

namespace PrTensor

open CategoryTheory

universe u

variable {k : Type u} [Field k]

namespace SubBrTens

/-- The objects of `RigidBrTens`: the braided tensor categories whose tensor category is
cp-rigid. -/
def IsRigidBrTens.IsObj (X : BrTensCat k) : Prop :=
  IsCpRigid k X.carrier

/-- The 1-morphisms of `RigidBrTens`: the central algebras whose tensor category is
cp-rigid. -/
def IsRigidBrTens.IsOne {A B : BrTensCat k} (C : CentralAlg A B) : Prop :=
  IsCpRigid k C.carrier

/-- The 2-morphisms of `RigidBrTens`: the centered bimodule categories that have enough
compact projectives. -/
def IsRigidBrTens.IsTwo {A B : BrTensCat k} {C D : CentralAlg A B} (M : CenteredBimod C D) :
    Prop :=
  HasEnoughCompactProjectives k M.carrier

/-- The sub-4-category `S` of `BrTens` is the Morita 4-category `RigidBrTens` of cp-rigid
braided tensor categories:
* the objects of `S` are exactly the braided tensor categories whose tensor category is
  cp-rigid;
* its 1-morphisms between two of its objects are exactly the central algebras whose tensor
  category is cp-rigid;
* its 2-morphisms between two of its 1-morphisms are exactly the centered bimodule
  categories that have enough compact projectives;
* every centered bimodule functor between two of its 2-morphisms is one of its 3-morphisms.

Its 4-morphisms are all the bimodule transformations between its 3-morphisms, as for every
sub-4-category given by its cells. The field `k` is arbitrary. That the three classes of
cells are closed under the composites and the Deligne–Kelly products of `BrTens`, which the
source asserts with the definition, is the statement that some sub-4-category satisfies this
condition; exactly one does.

Convention: the 4-category is given by the condition that singles it out among the sub-4-categories of `BrTens`, whose closure under composites, units and products is part of their structure; that one exists, the closure asserted with the definition, and only one, is proved over every field.

See more: brochier-jordan-snyder-dualizability p.48
See more: brochier-jordan-snyder-dualizability p.7
See more: brochier-jordan-snyder-dualizability p.48
See more: brochier-jordan-snyder-dualizability p.7 -/
def IsRigidBrTens (S : SubBrTens k) : Prop :=
  (∀ X : BrTensCat k, S.obj X ↔ IsRigidBrTens.IsObj X) ∧
    (∀ {X Y : S.Obj} (C : CentralAlg X.1 Y.1), S.one C ↔ IsRigidBrTens.IsOne C) ∧
      (∀ {X Y : S.Obj} {C D : S.One X Y} (M : CenteredBimod C.1 D.1),
        S.two M ↔ IsRigidBrTens.IsTwo M) ∧
        ∀ {X Y : S.Obj} {C D : S.One X Y} {M N : S.Two C D} (f : M.1 ⟶ N.1), S.three f

end SubBrTens

end PrTensor
