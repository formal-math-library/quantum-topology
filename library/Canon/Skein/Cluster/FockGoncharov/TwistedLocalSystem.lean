import Canon.Geometry.Manifold.FlatConnection.RepresentationVariety
import Canon.Skein.Cluster.FockGoncharov.Pinning
import Canon.Skein.Teichmuller.FockGoncharov.LocalSystem.GLocalSystem
import Canon.Skein.Teichmuller.FockGoncharov.Configuration
import Canon.RingTheory.HopfAlgebra.BraidedDual
import Canon.CategoryTheory.Monoidal.AlgebraObject.Braided
import Canon.CategoryTheory.Monoidal.Module.TwistedBimodule
import Canon.Geometry.Manifold.Topological.EmbeddingCategory
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Canon.AlgebraicTopology.TQFT.FiniteGauge.Untwisted
import Mathlib.Algebra.Category.HopfAlgCat.Basic
import Mathlib.Algebra.Lie.Classical
import Mathlib.Algebra.Lie.UniversalEnveloping
import Mathlib.CategoryTheory.Groupoid.FreeGroupoid
import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.RingTheory.HahnSeries.PowerSeries
import Mathlib.RingTheory.PowerSeries.Exp
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas


noncomputable section

open Bundle

section PuncturedTangentBundle

namespace PuncturedTangentBundle

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M]

def fibreLoop (x : PuncturedTangentBundle I M) (w : TangentSpace I x.1.proj)
    (hw : LinearIndependent ℝ ![x.1.2, w]) : Path x x where
  toFun t := ⟨⟨x.1.proj, Real.cos (2 * Real.pi * t) • x.1.2 + Real.sin (2 * Real.pi * t) • w⟩,
    fun h => by
      obtain ⟨hc, hs⟩ := LinearIndependent.pair_iff.1 hw _ _ h
      have h1 := Real.cos_sq_add_sin_sq (2 * Real.pi * t)
      rw [hc, hs] at h1
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero,
        zero_ne_one] at h1⟩
  continuous_toFun :=
    ((FiberBundle.continuous_totalSpaceMk E (TangentSpace I) x.1.proj).comp
      (by fun_prop)).subtype_mk _
  source' := by
    simp only [Set.Icc.coe_zero, mul_zero, Real.cos_zero, one_smul, Real.sin_zero, zero_smul,
      add_zero]
  target' := by
    simp only [Set.Icc.coe_one, mul_one, Real.cos_two_pi, one_smul, Real.sin_two_pi, zero_smul,
      add_zero]

def fibreGenerator (x : PuncturedTangentBundle I M) (w : TangentSpace I x.1.proj)
    (hw : LinearIndependent ℝ ![x.1.2, w]) :
    FundamentalGroup.Concat (PuncturedTangentBundle I M) x :=
  FundamentalGroup.Concat.mk (fibreLoop x w hw)

end PuncturedTangentBundle

end PuncturedTangentBundle
