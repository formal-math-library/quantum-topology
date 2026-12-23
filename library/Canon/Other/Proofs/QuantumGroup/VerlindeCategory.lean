import Canon.Other.Proofs.Category.NegligibleQuotient.Pivotal
import Canon.Other.Proofs.Lemmas.Category.Pivotal
import Canon.Other.Proofs.Lemmas.QuantumGroup.Tilting.Closure
import Canon.Other.Proofs.Lemmas.QuantumGroup.TypeA.ClosedAlcove
import Canon.Other.Proofs.Lemmas.QuantumGroup.TypeOneSpherical
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.GroupTheory.OrderOfElement

/-!
# The Verlinde fusion categories of `SL(n)`

For `n = m + 1` and a complex number `q` whose square has order `ℓ ≥ n`, the Verlinde category is
the quotient of the tilting modules of quantum `sl(n)` at `q` by the negligible morphisms. Its
objects `V_w` are the Weyl modules of the weights `w` with coordinate sum at most `ℓ - n`. It is a
fusion category (`Canon.QuantumGroup.VerlindeCategory.Fusion`), graded by the restriction of weights to
the centre of `SL(n)` (`Canon.QuantumGroup.VerlindeCategory.CentralGrading`).

## Main definitions

* `Canon.VerlindeCategory`: the category, with its linear, monoidal and rigid structures.
* `Canon.VerlindeCategory.functor`: the quotient functor from tilting modules.
* `Canon.VerlindeCategory.weyl`: the objects `V_w` of the weights of the alcove.
-/

noncomputable section

open CategoryTheory MonoidalCategory Limits

namespace Canon

open LusztigSpecialisation

namespace LusztigSpecialisation.TypeA

variable {m : ℕ} {q : ℂˣ}

variable (m q) in
/-- The modules from which the category is made: the tilting modules of type one. -/
abbrev tiltingObjects :
    ObjectProperty (FinDimModule ℂ (LusztigSpecialisation (CartanDatum.typeA m) q)) :=
  tiltingModules (CartanDatum.typeA m) q

/-- They are closed under tensor products. -/
theorem tiltingObjects_isMonoidal : (tiltingObjects m q).IsMonoidal :=
  tiltingModules_isMonoidal CartanDatum.TypeA.isFiniteType

/-- They are closed under duals. -/
theorem tiltingObjects_isClosedUnderRightDuals :
    IsClosedUnderRightDuals (tiltingObjects m q) :=
  tiltingModules_isClosedUnderRightDuals CartanDatum.TypeA.isFiniteType

/-- The Weyl modules of the closed alcove are among them. -/
theorem tiltingObjects_weylModule [NeZero m] (hℓ : m + 1 ≤ orderOf (q ^ 2)) (w : Fin m → ℕ)
    (hw : ∑ i, w i + (m + 1) ≤ orderOf (q ^ 2))
    [Module.Finite ℂ (WeylModule (CartanDatum.typeA m) q w)] :
    tiltingObjects m q (FinDimModule.of ℂ _ (WeylModule (CartanDatum.typeA m) q w)) :=
  ⟨isTypeOne_weylModule _ q _,
    (isHighestWeightTilting_weylModule_of_sum_add_le (by omega) (by omega)).1⟩

instance : (tiltingObjects m q).IsMonoidal := tiltingObjects_isMonoidal

instance : IsClosedUnderRightDuals (tiltingObjects m q) := tiltingObjects_isClosedUnderRightDuals

variable (m q) in
/-- The category of tilting modules of quantum `sl(m + 1)` at `q`. -/
abbrev Tilting : Type 1 := (tiltingObjects m q).FullSubcategory

/-- Tilting modules of type A with their dual modules. -/
@[implicit_reducible]
def rightRigid : RightRigidCategory (Tilting m q) :=
  DualClosed.rightRigidCategory (tiltingObjects m q)

attribute [local instance] rightRigid

/-- Tilting modules of type A with the pivotal element `K_{2ρ}`. -/
@[implicit_reducible]
def pivotal : PivotalCategory (Tilting m q) :=
  letI := FinDimModule.pivotalCategory (isPivotalElement_pivotalElement (k := ℂ)
    (D := CartanDatum.typeA m) (ζ := q) CartanDatum.TypeA.isFiniteType)
  DualClosed.pivotalCategory (tiltingObjects m q)

attribute [local instance] pivotal

/-- The pivotal element makes tilting modules of type A additive spherical. -/
theorem isAdditiveSpherical : IsAdditiveSpherical ℂ (Tilting m q) :=
  tiltingModules_isAdditiveSpherical CartanDatum.TypeA.isFiniteType

/-- The pivotal element makes tilting modules of type A spherical. -/
theorem isSpherical : IsSpherical (Tilting m q) :=
  haveI := isAdditiveSpherical (m := m) (q := q)
  IsAdditiveSpherical.toIsSpherical (k := ℂ)

end LusztigSpecialisation.TypeA

open LusztigSpecialisation.TypeA (Tilting)

attribute [local instance] TypeA.rightRigid TypeA.pivotal TypeA.isSpherical

variable {m : ℕ} {q : ℂˣ}

/-- The Verlinde fusion category of `SL(n)` at `q`, where `n = m + 1 ≥ 2` and `q²` has order
`ℓ ≥ n`: the objects are the tilting modules of quantum `sl(n)` at `q`, and two morphisms are
identified when their difference is negligible.


-/
def VerlindeCategory (_hm : 1 ≤ m) (_hℓ : m + 1 ≤ orderOf (q ^ 2)) : Type 1 :=
  NegligibleQuotient (Tilting m q)

namespace VerlindeCategory

variable {hm : 1 ≤ m} {hℓ : m + 1 ≤ orderOf (q ^ 2)}

/-- Morphisms are classes of maps of tilting modules. -/
instance instCategory : Category (VerlindeCategory hm hℓ) := by
  delta VerlindeCategory
  infer_instance

/-- Classes are added by representatives. -/
instance instPreadditive : Preadditive (VerlindeCategory hm hℓ) := by
  delta VerlindeCategory
  infer_instance

/-- Classes are scaled by representatives. -/
instance instLinear : Linear ℂ (VerlindeCategory hm hℓ) := by
  delta VerlindeCategory
  infer_instance

/-- The tensor product is that of modules. -/
instance instMonoidalCategory : MonoidalCategory (VerlindeCategory hm hℓ) := by
  delta VerlindeCategory
  infer_instance

instance : MonoidalPreadditive (VerlindeCategory hm hℓ) := by
  delta VerlindeCategory
  infer_instance

instance : MonoidalLinear ℂ (VerlindeCategory hm hℓ) := by
  delta VerlindeCategory
  infer_instance

/-- Right duals are dual modules. -/
instance instRightRigidCategory : RightRigidCategory (VerlindeCategory hm hℓ) := by
  delta VerlindeCategory
  infer_instance

/-- The pivotal element turns right duals into left duals. -/
instance instRigidCategory : RigidCategory (VerlindeCategory hm hℓ) where
  toRightRigidCategory := instRightRigidCategory
  toLeftRigidCategory := by
    delta VerlindeCategory
    exact { leftDual := fun X => { leftDual := Xᘁ, exact := exactPairingDualSelf X } }

variable (hm hℓ) in
/-- The quotient functor from tilting modules to the Verlinde category. -/
def functor : Tilting m q ⥤ VerlindeCategory hm hℓ :=
  NegligibleQuotient.functor (Tilting m q)

variable (hm hℓ) in
/-- The object `V_w` of a weight `w` with coordinate sum at most `ℓ - n`: the class of the Weyl
module of highest weight `w`, which is tilting.


-/
def weyl (w : {w : Fin m → ℕ // ∑ i, w i ≤ orderOf (q ^ 2) - (m + 1)}) : VerlindeCategory hm hℓ :=
  haveI : NeZero m := ⟨by omega⟩
  haveI := finite_weylModule_of_isFiniteType (k := ℂ) (ζ := q)
    (CartanDatum.TypeA.isFiniteType (m := m)) w.1
  (functor hm hℓ).obj ⟨FinDimModule.of ℂ _ (WeylModule (CartanDatum.typeA m) q w.1),
    LusztigSpecialisation.TypeA.tiltingObjects_weylModule hℓ _ (by have := w.2; omega)⟩

end VerlindeCategory

end Canon

end
