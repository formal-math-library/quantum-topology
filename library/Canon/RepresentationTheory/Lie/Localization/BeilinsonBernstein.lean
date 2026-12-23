import Canon.RepresentationTheory.Lie.Localization.Functor
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Topology.Order


noncomputable section

universe u

open CategoryTheory Limits ZeroObject
open scoped TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing

instance ModuleCat.tensorInduction_additive {U D : Type u} [Ring U] [Ring D] (φ : U →+* D) :
    (ModuleCat.tensorInduction φ).Additive where
  map_add {_ _ f g} := ModuleCat.hom_ext (Submodule.linearMap_qext _
    (TensorProduct.AlgebraTensorModule.ext fun d m =>
      congrArg Submodule.Quotient.mk (TensorProduct.tmul_add d (f.hom m) (g.hom m))))

namespace LieAlgebra

variable {k A L : Type u} [Field k] [IsAlgClosed k] [CommRing A] [Algebra k A] [LieRing L]
  [LieAlgebra k L]

instance : TopologicalSpace (borelSubalgebras k L) :=
  .generateFrom {U | ∃ (n m : ℕ) (φ : Fin m → Module.Dual k (⋀[k]^n L))
    (p : MvPolynomial (Fin m) k), U = {x | Module.finrank k x.1 = n ∧ ∃ v : Fin n → L,
      (∀ i, v i ∈ x.1) ∧ MvPolynomial.eval (fun i => φ i (exteriorPower.ιMulti k n v)) p ≠ 0}}

def ActionEnveloping.ofLieHom (α : L →ₗ⁅k⁆ Derivation k A A) : L →ₗ⁅k⁆ ActionEnveloping α :=
  { ActionEnveloping.ofLie α with
    map_lie' := fun {x y} => by
      have h := RingQuot.mkAlgHom_rel k (ActionEnveloping.Rel.lie (α := α) x y)
      simp only [map_mul, map_add] at h
      change ofLie α x * ofLie α y = ofLie α y * ofLie α x + ofLie α ⁅x, y⁆ at h
      change ofLie α ⁅x, y⁆ = ⁅ofLie α x, ofLie α y⁆
      rw [LieRing.of_associative_ring_bracket, h]
      abel }

variable [CharZero k] [FiniteDimensional k L] (α : L →ₗ⁅k⁆ Derivation k A A)
  (η : abstractCartan k L →ₗ[k] A ⊗[k] L) (l' : Module.Dual k (abstractCartan k L))

instance : Ring (TwistedDiffOpAt α η l') := @RingQuot.instRing (CartanDiffOp α) _ _

def envelopingToTwistedDiffOpAt : UniversalEnvelopingAlgebra k L →ₐ[k] TwistedDiffOpAt α η l' :=
  UniversalEnvelopingAlgebra.lift k
    ((((RingQuot.mkAlgHom k _).comp (RingQuot.mkAlgHom k _) :
      ActionEnveloping α →ₐ[k] TwistedDiffOpAt α η l').toLieHom).comp
        (ActionEnveloping.ofLieHom α))

namespace IsKilling

variable [IsKilling k L] (H : LieSubalgebra k L) [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable k H L] (b : (rootSystem H).Base) (l : Module.Dual k H)
  (h : ∀ z ∈ infinitesimalCharacterKernel H b l,
    envelopingToTwistedDiffOpAt α η l' (z : UniversalEnvelopingAlgebra k L) = 0)

def centralQuotientToTwistedDiffOpAt : CentralQuotient H b l →ₐ[k] TwistedDiffOpAt α η l' :=
  RingQuot.liftAlgHom k ⟨envelopingToTwistedDiffOpAt α η l', by
    rintro _ _ ⟨z, hz, rfl, rfl⟩
    rw [h z hz, map_zero]⟩

abbrev beilinsonBernsteinLocalization :
    ModuleCat.{u} (CentralQuotient H b l) ⥤ ModuleCat.{u} (TwistedDiffOpAt α η l') :=
  ModuleCat.tensorInduction (centralQuotientToTwistedDiffOpAt α η l' H b l h).toRingHom

def beilinsonBernsteinLocalizationLeftDerived (j : ℤ) :
    ModuleCat.{u} (CentralQuotient H b l) ⥤ ModuleCat.{u} (TwistedDiffOpAt α η l') :=
  if 0 < j then 0 else (beilinsonBernsteinLocalization α η l' H b l h).leftDerived (-j).toNat

def borelCoinvariants (V : ModuleCat.{u} (CentralQuotient H b l)) (x : borelSubalgebras k L) :
    ModuleCat.{u} (UniversalEnvelopingAlgebra k x.1) :=
  (UniversalEnvelopingAlgebra.coinvariantsFunctor k x.1 (derivedSeries k x.1 1)).obj
    ((ModuleCat.restrictScalars ((RingQuot.mkRingHom _ :
      UniversalEnvelopingAlgebra k L →+* CentralQuotient H b l).comp x.1.envelopingIncl)).obj V)

def IsExponent (V : ModuleCat.{u} (CentralQuotient H b l))
    (μ : Module.Dual k (abstractCartan k L)) : Prop :=
  ∃ U : Set (borelSubalgebras k L), IsOpen U ∧ Dense U ∧ ∀ x ∈ U,
    ∃ m : borelCoinvariants H b l V x, m ≠ 0 ∧ ∀ (s : abstractCartan k L) (y : x.1),
      abstractCartanToFibre k L x s = LieSubmodule.Quotient.mk' _ y → ∃ n : ℕ,
        (UniversalEnvelopingAlgebra.ι k y - algebraMap k _ ((μ + abstractRho k L) s)) ^ n • m = 0

end IsKilling

end LieAlgebra
