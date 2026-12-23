import Canon.Geometry.Manifold.Instances.OpenInterval
import Canon.Skein.Module.Basic
import Mathlib.Algebra.FreeAlgebra
import Mathlib.Algebra.RingQuot


noncomputable section

open Set LaurentPolynomial
open scoped Manifold ContDiff

namespace Kauffman

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {𝓝 : ModelWithCorners ℝ E H}
  (F : Type*) [TopologicalSpace F] [ChartedSpace H F] [IsManifold 𝓝 ∞ F]
  [SecondCountableTopology F] [Fact (Module.finrank ℝ E = 2)]
  (o : ManifoldOrientation (𝓝.prod 𝓘(ℝ, ℝ)) (F × Ioo (-1 : ℝ) 1)) (R : Type*)
  [CommRing R] (A : Rˣ)

def stackRel (x y : FreeAlgebra R (FramedLinkClass (F × Ioo (-1 : ℝ) 1))) : Prop :=
  (∃ L₁ L₂ L : FramedLink (F × Ioo (-1 : ℝ) 1), (∀ p ∈ L₁.ribbon, 0 < (p.2 : ℝ)) ∧
    (∀ p ∈ L₂.ribbon, (p.2 : ℝ) < 0) ∧ L.ribbon = L₁.ribbon ∪ L₂.ribbon ∧
    x = FreeAlgebra.ι R (Quot.mk _ L₁ : FramedLinkClass (F × Ioo (-1 : ℝ) 1)) *
      FreeAlgebra.ι R (Quot.mk _ L₂ : FramedLinkClass (F × Ioo (-1 : ℝ) 1)) ∧
    y = FreeAlgebra.ι R (Quot.mk _ L : FramedLinkClass (F × Ioo (-1 : ℝ) 1))) ∨
  (∃ L : FramedLink (F × Ioo (-1 : ℝ) 1), L.ribbon = ∅ ∧
    x = FreeAlgebra.ι R (Quot.mk _ L : FramedLinkClass (F × Ioo (-1 : ℝ) 1)) ∧ y = 1) ∨
  ∃ z ∈ Submodule.span R (Finsupp.mapRange (eval₂ (Int.castRingHom R) A) (map_zero _) ''
      skeinRelations (F × Ioo (-1 : ℝ) 1) o),
    x = Finsupp.linearCombination R (FreeAlgebra.ι R) z ∧ y = 0

abbrev SkeinAlgebra : Type _ := RingQuot (stackRel F o R A)

def SkeinAlgebra.of (L : FramedLink (F × Ioo (-1 : ℝ) 1)) : SkeinAlgebra F o R A :=
  RingQuot.mkAlgHom R _ (FreeAlgebra.ι R (Quot.mk _ L : FramedLinkClass (F × Ioo (-1 : ℝ) 1)))

def SkeinAlgebra.ofSkeinModule :
    skeinModule (F × Ioo (-1 : ℝ) 1) o R A →ₗ[R] SkeinAlgebra F o R A :=
  Submodule.liftQ _ ((RingQuot.mkAlgHom R (stackRel F o R A)).toLinearMap ∘ₗ
    Finsupp.linearCombination R (FreeAlgebra.ι R)) <| by
      intro z hz
      rw [LinearMap.mem_ker, LinearMap.comp_apply, AlgHom.toLinearMap_apply]
      exact (RingQuot.mkAlgHom_rel R (s := stackRel F o R A)
        (Or.inr (Or.inr ⟨z, hz, rfl, rfl⟩))).trans (map_zero _)

end Kauffman
