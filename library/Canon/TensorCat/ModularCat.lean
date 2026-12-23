/-
Modular categories whose unit object need not be simple, as data, with and without a square
root of the anomaly in each factor, and the equivalence of the latter.
-/
import Canon.TensorCat.Functor
import Canon.TensorCat.ModularFactor
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# Modular categories as data, and square roots of their anomalies

`TensorCat.IsMultimodular k θ` says that a given braided monoidal linear category with duals
and a twist `θ` is a modular category whose unit object need not be simple.  Here such
categories form a type, so that one may speak of all of them and of their classes.

* `TensorCat.ModularCat k`: the modular categories over `k`, unit object not necessarily
  simple, each given by its type of objects together with all of its structure.
* `TensorCat.AnomalyRootedModularCat k`: the pairs `(C, a)` of such a category and a choice,
  for every factor `s` of `C`, of a square root `a_s` of the anomaly of `s`.
* `TensorCat.AnomalyRootedModularCat.IsEquivalent P Q`: some braided tensor functor that is an
  equivalence preserves the twists and the square roots.

Modular categories without further data are compared by `TensorCat.IsRibbonEquivalent`, applied
to their twists.
-/

universe w v v₁ v₂ u u₁ u₂

namespace TensorCat

open CategoryTheory MonoidalCategory

set_option linter.checkUnivs false in
/-- A **modular tensor category over `k`** whose unit object need not be simple, as data: a
type `carrier` with the structure of a braided monoidal `k`-linear category with duals and an
automorphism `twist` of its identity functor, which together are modular in the sense of
`TensorCat.IsMultimodular`: the category is multifusion over `k`, `twist` is a ribbon
structure, and every factor has the scalars as its only endomorphisms and a non-degenerate
S-matrix.  The field `k` is algebraically closed.  The zero category is one, with no factor.

Up to ribbon equivalence these are exactly the direct sums of finitely many modular categories
with simple unit object (`TensorCat.isMultimodular_iff_exists_isRibbonEquivalent`).

Convention: duals are a chosen structure, on which none of the conditions depends.

See more: bdsv-modular-categories-bordism p.45
See more: bdsv-modular-categories-bordism p.38 -/
structure ModularCat (k : Type w) [Field k] [IsAlgClosed k] where
  /-- The type of objects. -/
  carrier : Type u
  /-- Morphisms, identities and composition. -/
  [category : Category.{v} carrier]
  /-- Addition of morphisms, for which composition is biadditive. -/
  [preadditive : Preadditive carrier]
  /-- Multiplication of morphisms by scalars, for which composition is bilinear. -/
  [linear : Linear k carrier]
  /-- The tensor product, the unit object, the associator and the unitors. -/
  [monoidalCategory : MonoidalCategory carrier]
  /-- The braiding. -/
  [braidedCategory : BraidedCategory carrier]
  /-- A right dual of every object, with its evaluation and coevaluation. -/
  [rightRigidCategory : RightRigidCategory carrier]
  /-- The twist, an automorphism of the identity functor. -/
  twist : 𝟭 carrier ≅ 𝟭 carrier
  /-- The category with its twist is modular, its unit object not necessarily simple. -/
  isMultimodular : IsMultimodular k twist

namespace ModularCat

variable {k : Type w} [Field k] [IsAlgClosed k]

instance (C : ModularCat.{w, v, u} k) : Category.{v} C.carrier :=
  C.category

instance (C : ModularCat.{w, v, u} k) : Preadditive C.carrier :=
  C.preadditive

instance (C : ModularCat.{w, v, u} k) : Linear k C.carrier :=
  C.linear

instance (C : ModularCat.{w, v, u} k) : MonoidalCategory C.carrier :=
  C.monoidalCategory

instance (C : ModularCat.{w, v, u} k) : BraidedCategory C.carrier :=
  C.braidedCategory

instance (C : ModularCat.{w, v, u} k) : RightRigidCategory C.carrier :=
  C.rightRigidCategory

end ModularCat

set_option linter.checkUnivs false in
/-- A modular tensor category over `k`, its unit object not necessarily simple, **together with
a choice, for each factor, of a square root of its anomaly**: a pair `(C, a)` in which `a` attaches to every
factor `s` of `C` an element `a_s = root s` of `k` whose square is the anomaly
`p_s^+ / p_s^-` of `s`.

See more: bdsv-modular-categories-bordism p.45 -/
structure AnomalyRootedModularCat (k : Type w) [Field k] [IsAlgClosed k] extends ModularCat.{w, v, u} k where
  /-- The element `a_s` of `k` attached to the factor `s`. -/
  root : UnitFactor carrier → k
  /-- The square of `a_s` is the anomaly of the factor `s`. -/
  root_sq : ∀ s : UnitFactor carrier, root s ^ 2 = s.anomaly k twist

namespace AnomalyRootedModularCat

variable {k : Type w} [Field k] [IsAlgClosed k]

/-- Two pairs `(C, a)` and `(C', a')` of a modular tensor category and a square root of the
anomaly in each factor are **equivalent** when there is a braided balanced monoidal `k`-linear
equivalence `F : C ⥤ C'`, that is a braided monoidal functor that is a tensor functor over `k`
and an equivalence of categories and that carries the twist of `C` to the twist of `C'`, which
preserves the extra data: `a_s = a'_{s'}` for every factor `s` of `C` and the matching factor
`s'` of `C'`, the one whose underlying object is isomorphic to `F s`.

See more: bdsv-modular-categories-bordism p.45 -/
def IsEquivalent (P : AnomalyRootedModularCat.{w, v₁, u₁} k)
    (Q : AnomalyRootedModularCat.{w, v₂, u₂} k) : Prop :=
  ∃ (F : P.carrier ⥤ Q.carrier) (_ : F.Braided), IsTensorFunctor k F ∧ F.IsEquivalence ∧
    PreservesTwist F P.twist Q.twist ∧
      ∀ (s : UnitFactor P.carrier) (s' : UnitFactor Q.carrier),
        Nonempty (F.obj (s.subobject : P.carrier) ≅ (s'.subobject : Q.carrier)) →
          P.root s = Q.root s'

end AnomalyRootedModularCat

end TensorCat
