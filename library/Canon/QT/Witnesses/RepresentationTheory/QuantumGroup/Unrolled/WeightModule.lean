import Canon.RepresentationTheory.QuantumGroup.Unrolled.WeightModule
import Canon.RepresentationTheory.QuantumGroup.Unrolled.WeightModule.Sanity

open QuantumSl2 QuantumSl2.WeightModule

namespace QT.Witnesses.RepresentationTheory.QuantumGroup.Unrolled.WeightModule

/-- The standard simple weight module `S_1` at `r = 3`: highest weight `1`, dimension `2`.
(See more: bcgp-non-semisimple-tqft, §2.1, pdf p. 6.) -/
noncomputable def sOneAtThree : QuantumSl2.WeightModule.{0} 3 :=
  standardSimple 3 ⟨1, by norm_num⟩

/-- `S_1` at `r = 3` is two-dimensional. -/
theorem finrank_sOneAtThree : Module.finrank ℂ sOneAtThree = 2 :=
  finrank_standardSimple 3 ⟨1, by norm_num⟩

/-- `S_1` at `r = 3` has exactly the weights `1` and `−1`. -/
theorem weights_sOneAtThree : sOneAtThree.weights = {1, -1} :=
  weights_standardSimple_three_one

/-- The identity morphism `S_1 → S_1` (at `r = 3`) of the category `C` of weight modules.
(See more: bcgp-non-semisimple-tqft, §2.1, pdf p. 6.) -/
noncomputable def idSOneAtThree : QuantumSl2.WeightModule.Hom sOneAtThree sOneAtThree where
  toLinearMap := LinearMap.id
  comm a := by rw [LinearMap.id_comp, LinearMap.comp_id]

/-- The identity morphism of `S_1` is not the zero morphism. -/
theorem idSOneAtThree_ne_zero :
    idSOneAtThree.toLinearMap ≠ (0 : sOneAtThree →ₗ[ℂ] sOneAtThree) := by
  intro h
  have h2 : Module.finrank ℂ sOneAtThree = 0 := by
    have : (LinearMap.id : sOneAtThree →ₗ[ℂ] sOneAtThree) = 0 := h
    have : Subsingleton sOneAtThree := subsingleton_of_forall_eq 0 fun v => by
      simpa using LinearMap.congr_fun this v
    exact Module.finrank_zero_of_subsingleton
  rw [finrank_sOneAtThree] at h2
  exact absurd h2 (by norm_num)

end QT.Witnesses.RepresentationTheory.QuantumGroup.Unrolled.WeightModule

