import Canon.RingTheory.Representation.CentralCharacter
import Canon.Skein.Chebyshev.Threading
import Canon.Skein.CharacterVariety.Scheme
import Canon.Skein.Module.Basic
import Canon.Skein.Representation.ClassicalShadow
import Canon.Topology.ThreeManifold.ReshetikhinTuraev.Basic


noncomputable section

open Set LaurentPolynomial QuadraticMap
open scoped Manifold ContDiff
open scoped MatrixGroups

namespace Skein

variable {π : Type*} [Group π]

def CharacterEval (_χ : characterRing ℂ 2 π →ₐ[ℂ] ℂ) : Type := ℂ

instance (χ : characterRing ℂ 2 π →ₐ[ℂ] ℂ) : AddCommGroup (CharacterEval χ) :=
  inferInstanceAs (AddCommGroup ℂ)

instance (χ : characterRing ℂ 2 π →ₐ[ℂ] ℂ) : Module (characterRing ℂ 2 π) (CharacterEval χ) :=
  Module.compHom ℂ (χ : characterRing ℂ 2 π →+* ℂ)

def centralRepOfClass (c : Additive π →+ ZMod 2) : π →* SL(2, ℂ) :=
  MonoidHom.mk' (fun γ => (-1) ^ (c (.ofMul γ)).val) fun a b => by
    rw [ofMul_mul, map_add, ZMod.val_add, ← pow_add]
    conv_rhs => rw [← Nat.mod_add_div ((c (.ofMul a)).val + (c (.ofMul b)).val) 2, pow_add,
      pow_mul, neg_one_sq, one_pow, mul_one]

end Skein

namespace Kauffman

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] {HM : Type*} [TopologicalSpace HM]
  {IM : ModelWithCorners ℝ EM HM}
variable {M : Type*} [TopologicalSpace M] [PathConnectedSpace M] [ChartedSpace HM M]
  [FiniteDimensional ℝ EM] [IsManifold IM ∞ M] [SecondCountableTopology M]
  [Fact (Module.finrank ℝ EM = 3)] (o : ManifoldOrientation IM M)
  (ζ : ℂˣ) (ρ : PathConnectedSpace.FundamentalGroup M →* SL(2, ℂ))

open scoped Classical in
def reducedSkeinSubmodule : Submodule ℂ (skeinModule M o ℂ ζ) :=
  Submodule.span ℂ {x | ∃ (L : FramedLink M) (k : L.ι), x = threadComponents M o ℂ ζ L
      (fun j => if j = k then Polynomial.Chebyshev.C ℂ (orderOf ((ζ : ℂ) ^ 2)) else Polynomial.X) +
    (ρ (FundamentalGroup.Concat.mk (((PathConnectedSpace.somePath _ _).trans
      ((L.toFun k).comp ⟨fun θ => (θ, ⟨1 / 2, by norm_num, by norm_num⟩,
        ⟨1 / 2, by norm_num, by norm_num⟩), by fun_prop⟩).circleLoop).trans
      (PathConnectedSpace.somePath _ _).symm)) : Matrix (Fin 2) (Fin 2) ℂ).trace •
      Submodule.Quotient.mk (Finsupp.single (Quot.mk _ (L.sublink {k}ᶜ)) 1)}

abbrev reducedSkeinModule : Type _ := skeinModule M o ℂ ζ ⧸ reducedSkeinSubmodule o ζ ρ

open scoped Classical in
def HasClassicalShadow {W : Type*} [AddCommGroup W] [Module ℂ W]
    (f : skeinModule M o ℂ ζ →ₗ[ℂ] W) (χ : Skein.sl2CharacterVarietyOfSpace M) : Prop :=
  ∀ (L : FramedLink M) (k : L.ι), f (threadComponents M o ℂ ζ L fun j =>
      if j = k then Polynomial.Chebyshev.C ℂ (orderOf ((ζ : ℂ) ^ 2)) else Polynomial.X) =
    -Skein.sl2CharacterVariety.loopTrace ((L.toFun k).comp ⟨fun θ => (θ, ⟨1 / 2, by norm_num,
        by norm_num⟩, ⟨1 / 2, by norm_num, by norm_num⟩), by fun_prop⟩).circleLoop χ •
      f (Submodule.Quotient.mk (Finsupp.single (Quot.mk _ (L.sublink {k}ᶜ)) 1))

variable (o₃ : ManifoldOrientation 𝓘(ℝ, ℝ × ℝ × ℝ) (ℝ × ℝ × ℝ))

def halfKirbyColor (N : ℕ) : Polynomial ℤ[T;T⁻¹] :=
  ∑ i ∈ Finset.range ((N - 1) / 2), Polynomial.C (unknotBracket o₃ (Polynomial.Chebyshev.S _ i)) *
    Polynomial.Chebyshev.S _ i

end Kauffman

def FramedLink.negativeUnknot : FramedLink (ℝ × ℝ × ℝ) where
  ι := Unit
  toFun k := (⟨fun p : ℝ × ℝ × ℝ => (p.1, p.2.1, -p.2.2), by fun_prop⟩ :
    C(ℝ × ℝ × ℝ, ℝ × ℝ × ℝ)).comp (positiveUnknot.toFun k)
  injective a b h := by
    simp only [ContinuousMap.comp_apply, ContinuousMap.coe_mk, Prod.mk.injEq, neg_inj] at h
    exact positiveUnknot.injective (Prod.ext h.1 (Prod.ext h.2.1 h.2.2))

namespace FramedLink

open Kauffman

def IsSurgeryImage (P : FramedLink (ℝ × ℝ × ℝ)) {M : Type*} [TopologicalSpace M]
    (e : M ≃ₜ P.surgery) (L : FramedLink (ℝ × ℝ × ℝ)) (S : Set L.ι) (L₀ : FramedLink M) : Prop :=
  ∃ (eS : S ≃ P.ι) (e₀ : ↥Sᶜ ≃ L₀.ι), (∀ k : S, L.toFun k = P.toFun (eS k)) ∧
    ∀ k x, ∃ h, e (L₀.toFun (e₀ k) x) = (Quot.mk P.SurgeryGlue (.inl ⟨L.toFun k x, h⟩) : P.surgery)

end FramedLink
