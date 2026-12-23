import Canon.Skein.CharacterVariety.Group
import Canon.Skein.Module.Basic
import Canon.Skein.Module.Specialization
import Canon.Skein.CharacterVariety.BullockMap
import Canon.Topology.ThreeManifold.Surgery
import Mathlib.FieldTheory.RatFunc.AsPolynomial

noncomputable section

open Set LaurentPolynomial Topology
open scoped Manifold Polynomial ContDiff

local notation "𝕀" => Ioo (-1 : ℝ) 1

namespace Kauffman


def ratFuncParameter : (RatFunc ℚ)ˣ := Units.mk0 RatFunc.X RatFunc.X_ne_zero

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {𝓜 : ModelWithCorners ℝ E H}
  (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold 𝓜 ∞ M]
  [SecondCountableTopology M] [Fact (Module.finrank ℝ E = 3)] (o : ManifoldOrientation 𝓜 M)

abbrev rationalSkeinModule : Type _ := skeinModule M o ℚ[T;T⁻¹] (isUnit_T 1).unit

abbrev ratFuncSkeinModule : Type _ := skeinModule M o (RatFunc ℚ) ratFuncParameter

abbrev ratFuncSkeinAlgebra {E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [FiniteDimensional ℝ E'] [TopologicalSpace H'] {IF : ModelWithCorners ℝ E' H'}
    (F : Type*) [TopologicalSpace F] [ChartedSpace H' F] [IsManifold IF ∞ F]
    [SecondCountableTopology F] [Fact (Module.finrank ℝ E' = 2)]
    (o : ManifoldOrientation (IF.prod 𝓘(ℝ, ℝ)) (F × 𝕀)) : Type _ :=
  SkeinAlgebra F o (RatFunc ℚ) ratFuncParameter

def IsStandardPresentation {E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [FiniteDimensional ℝ E'] [TopologicalSpace H'] {IF : ModelWithCorners ℝ E' H'}
    (F : Type*) [TopologicalSpace F] [ChartedSpace H' F] [IsManifold IF ∞ F]
    [SecondCountableTopology F] [Fact (Module.finrank ℝ E' = 2)]
    (o : ManifoldOrientation (IF.prod 𝓘(ℝ, ℝ)) (F × 𝕀))
    (ζ : ℂˣ) (α : SkeinAlgebra F o ℂ ζ) (c : FramedLinkClass (F × 𝕀) →₀ ℂ) : Prop :=
  (c.support : Set (FramedLinkClass (F × 𝕀))) ⊆ simpleDiagrams F ∧
    Finsupp.linearCombination ℂ (fun s => RingQuot.mkAlgHom ℂ (stackRel F o ℂ ζ)
      (FreeAlgebra.ι ℂ s)) c = α

end Kauffman
