import Canon.Algebra.Lie.TraceForm
import Canon.RepresentationTheory.Lie.HarishChandraIsomorphism
import Canon.RepresentationTheory.Lie.IntegralWeight
import Canon.RepresentationTheory.Lie.Localization
import Canon.RingTheory.HopfAlgebra.Drinfeld.Basic
import Mathlib.LinearAlgebra.Contraction

universe u

open LieAlgebra Module

attribute [local instance 100] LieRing.ofAssociativeRing

namespace Submodule

def supProper (R M : Type*) [Ring R] [AddCommGroup M] [Module R M] : Submodule R M :=
  sSup {N | N ≠ ⊤}

end Submodule

namespace UniversalEnvelopingAlgebra

variable {K : Type u} [Field K] {L : Type u} [LieRing L] [LieAlgebra K L]

open Classical in
noncomputable def extendCharacter (H 𝔟 : LieSubalgebra K L) (hH : H ≤ 𝔟) (l : Dual K H) :
    LieCharacter K 𝔟 :=
  if h : ∃! χ : LieCharacter K 𝔟, ∀ x : H, χ ⟨x, hH x.2⟩ = l x then h.exists.choose else 0

abbrev vermaModuleOfWeight (H 𝔟 : LieSubalgebra K L) (hH : H ≤ 𝔟) (l : Dual K H) : Type u :=
  inducedCharacterModule 𝔟 (extendCharacter H 𝔟 hH l)

variable (K L) in
def trivialCentralCharacter :
    CategoryTheory.ObjectProperty (ModuleCat.{u} (UniversalEnvelopingAlgebra K L)) := fun M =>
  ∀ z ∈ Subalgebra.center K (UniversalEnvelopingAlgebra K L), ∀ m : M,
    z • m = algebraMap K (UniversalEnvelopingAlgebra K L) (counitAlgHom K L z) • m

end UniversalEnvelopingAlgebra

namespace RootPairing.Base

variable {ι K M N : Type*} [Field K] [CharZero K] [AddCommGroup M] [Module K M] [AddCommGroup N]
  [Module K N] [Fintype ι] {P : RootPairing ι K M N}

noncomputable def dotAction (b : P.Base) (w : P.weylGroup) (l : M) : M :=
  (w : P.Aut) • (l + b.rho) - b.rho

end RootPairing.Base

namespace RootPairing.Base

variable {ι M N : Type*} [AddCommGroup M] [AddCommGroup N] {P : RootPairing ι ℤ M N}

def centerCharacterProjection (b : P.Base) :
    P.dominantWeights (b.support : Set ι) →+ M ⧸ P.rootSpan ℤ :=
  (P.rootSpan ℤ).mkQ.toAddMonoidHom.comp (P.dominantWeights _).subtype

end RootPairing.Base

namespace LieAlgebra.IsKilling

open LieModule UniversalEnvelopingAlgebra

variable {K L : Type u} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L] [IsKilling K L]
  [FiniteDimensional K L] (H : LieSubalgebra K L) [H.IsCartanSubalgebra] [IsTriangularizable K H L]
  (b : (rootSystem H).Base)

abbrev verma (l : Dual K H) : Type u :=
  vermaModuleOfWeight H (standardParabolic H b ∅)
    (fun _ hx ↦ LieSubalgebra.subset_lieSpan (Or.inl (Or.inl hx))) l

abbrev simpleQuotientVerma (l : Dual K H) : Type u :=
  verma H b l ⧸ Submodule.supProper (UniversalEnvelopingAlgebra K L) (verma H b l)

abbrev dotVerma (w : (rootSystem H).weylGroup) : Type u := verma H b (b.dotAction w 0)

abbrev dotSimple (w : (rootSystem H).weylGroup) : Type u :=
  simpleQuotientVerma H b (b.dotAction w 0)

end LieAlgebra.IsKilling
