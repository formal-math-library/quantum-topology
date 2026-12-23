import Canon.Skein.Module.Basic
import Mathlib.RingTheory.HahnSeries.PowerSeries
import Mathlib.RingTheory.PowerSeries.Exp


noncomputable section

open Set
open scoped Manifold ContDiff

local notation "𝒞𝓛" M:max => HahnModule ℕ ℂ (FramedLinkClass M →₀ ℂ)

local notation "⟪" L "⟫" =>
  HahnModule.of ℂ (HahnSeries.single (0 : ℕ)
    (Finsupp.single (Quot.mk FramedLink.Isotopic L) (1 : ℂ)))

variable {M : Type*} [TopologicalSpace M]

instance FramedLinkClass.instAddCommGroupHahnModule : AddCommGroup (𝒞𝓛 M) :=
  HahnModule.instAddCommGroup

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {𝓜 : ModelWithCorners ℝ E H} [ChartedSpace H M] [IsManifold 𝓜 ∞ M]
  [SecondCountableTopology M] [Fact (Module.finrank ℝ E = 3)] (o : ManifoldOrientation 𝓜 M)

















def FramedLink.IsUnionUnknot (L L' : FramedLink M) : Prop :=
  ∃ β ∈ SkeinCube.orientedCharts o, Disjoint (range β) L.ribbon ∧
    L'.ribbon = L.ribbon ∪ β '' Kauffman.unknotRibbon

namespace Kauffman

variable (M) (R : Type*) [CommRing R] (A : Rˣ)





def seriesT : (HahnSeries ℕ ℂ)ˣ where
  val := HahnSeries.toPowerSeries.symm (PowerSeries.rescale (1 / 4 : ℂ) (PowerSeries.exp ℂ))
  inv := HahnSeries.toPowerSeries.symm (PowerSeries.rescale (-1 / 4 : ℂ) (PowerSeries.exp ℂ))
  val_inv := by
    rw [← map_mul, PowerSeries.exp_mul_exp_eq_exp_add, show (1 / 4 : ℂ) + -1 / 4 = 0 by ring,
      PowerSeries.rescale_zero_apply, PowerSeries.constantCoeff_exp, map_one, map_one]
  inv_val := by
    rw [← map_mul, PowerSeries.exp_mul_exp_eq_exp_add, show (-1 / 4 : ℂ) + 1 / 4 = 0 by ring,
      PowerSeries.rescale_zero_apply, PowerSeries.constantCoeff_exp, map_one, map_one]

end Kauffman
