import Canon.Skein.CharacterVariety.Scheme
import Canon.Skein.Representation.ClassicalShadow
import Mathlib.RingTheory.TensorProduct.Basic


noncomputable section

namespace Kauffman

def expPiIUnit (t : ℝ) : ℂˣ :=
  Units.mk0 (Complex.exp (Real.pi * Complex.I * t)) (Complex.exp_ne_zero _)

end Kauffman

namespace Skein

def sl2CharacterVariety.irreducibleLocus (π : Type*) [Group π] : Set (sl2CharacterVariety π) :=
  {x | sl2CharacterVariety.IsIrreducible x}

def irreducibleCharacters (M : Type*) [TopologicalSpace M] [PathConnectedSpace M] :
    Set (sl2CharacterVarietyOfSpace M) :=
  sl2CharacterVariety.irreducibleLocus (PathConnectedSpace.FundamentalGroup M)

end Skein
