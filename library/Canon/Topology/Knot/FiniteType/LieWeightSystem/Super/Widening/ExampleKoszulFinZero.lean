import Canon.Topology.Knot.FiniteType.LieWeightSystem.Super


namespace KoszulFinZeroExample

theorem superKoszulSign_fin_zero :
    ∀ (σ : Equiv.Perm (Fin 0)) (p : Fin 0 → ZMod 2), σ.superKoszulSign p = 1 := by
  decide

theorem superPermAction_fin_zero (σ : Equiv.Perm (Fin 0)) (v : Fin 0 → Matrix (Fin 1 ⊕ Fin 1)
    (Fin 1 ⊕ Fin 1) ℚ) :
    TensorPower.superPermAction (Matrix.superGrading ℚ 1 1) σ (PiTensorProduct.tprod ℚ v) =
      PiTensorProduct.tprod ℚ v := by
  rw [TensorPower.superPermAction, LinearMap.sum_apply, Fintype.sum_unique]
  erw [LinearMap.smul_apply]
  rw [superKoszulSign_fin_zero σ, Units.val_one, Int.cast_one, one_smul, LinearMap.comp_apply,
    PiTensorProduct.map_tprod]
  rw [LinearEquiv.coe_coe, PiTensorProduct.reindex_tprod]
  congr 1
  funext a
  exact a.elim0

end KoszulFinZeroExample
