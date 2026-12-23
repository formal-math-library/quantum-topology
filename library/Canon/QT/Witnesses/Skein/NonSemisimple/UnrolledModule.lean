import Canon.Skein.NonSemisimple.UnrolledModule
import Canon.Skein.NonSemisimple.UnrolledModule.Sanity


namespace QT.Witnesses.Skein.NonSemisimple.UnrolledModule

open QuantumSl2 QuantumSl2.OddWeightModule

noncomputable def vOne : OddWeightModule.{0} 3 1 := typical 3 1 1

theorem vOne_not_simple :
    LinearMap.range singularInclusion.toLinearMap ≠ ⊥ ∧
      LinearMap.range singularInclusion.toLinearMap ≠ ⊤ ∧
      (∀ w : Fin 3 → ℂ, w ∈ LinearMap.range singularInclusion.toLinearMap ↔ w 0 = 0) ∧
      ∀ a, ∀ w ∈ LinearMap.range singularInclusion.toLinearMap,
        vOne.ρ a w ∈ LinearMap.range singularInclusion.toLinearMap :=
  typicalThreeOne_not_simple

theorem finrank_vOne : Module.finrank ℂ vOne = 3 := finrank_typical

theorem vOne_isHighestWeight :
    vOne.IsHighestWeight ((1 : ℂ) / ((1 : ℤ) : ℂ) + ((3 : ℕ) : ℂ) - 1) :=
  typical_isHighestWeight (by norm_num)

end QT.Witnesses.Skein.NonSemisimple.UnrolledModule
