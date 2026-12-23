import Canon.RepresentationTheory.QuantumGroup.RMatrix.Widening.RecoversSource

namespace QuantumGroup.RMatrixSanity

open TensorProduct PiTensorProduct QuantumGroup

section VermaBraidRelators

variable {F W : Type*} [Field F] [AddCommGroup W] [Module F W]

/-- The Yang–Baxter equation for `c` on `W ⊗ (W ⊗ W)` (`c ⊗ id` transported along the associator,
and `id ⊗ c`) gives it on `W^{⊗3}` in the form `B₁₂ B₂₃ B₁₂ = B₂₃ B₁₂ B₂₃` with
`B₁₂ = pairCongr c 0 1` and `B₂₃ = pairCongr c 1 0`: the hypothesis of
`braidWordHom_braidRelationsSet_of_yangBaxter`. It is the converse of
`yangBaxter_assoc_of_pairCongr`.
See more: Garoufalidis–Lê, The colored Jones function is q-holonomic, §7.3.3, unnumbered.
Catalogue: qt-con-braid-group-representation-from-a-braiding-r-matrix-acting-o. -/
theorem pairCongr_yangBaxter_of_assoc (c : W ⊗[F] W ≃ₗ[F] W ⊗[F] W)
    (hc : (TensorProduct.assoc F W W W).conj (c.toLinearMap.rTensor W) * c.toLinearMap.lTensor W *
        (TensorProduct.assoc F W W W).conj (c.toLinearMap.rTensor W) =
      c.toLinearMap.lTensor W * (TensorProduct.assoc F W W W).conj (c.toLinearMap.rTensor W) *
        c.toLinearMap.lTensor W) :
    TensorPower.pairCongr c 0 1 * TensorPower.pairCongr c 1 0 *
        TensorPower.pairCongr c 0 1 =
      TensorPower.pairCongr c 1 0 * TensorPower.pairCongr c 0 1 *
        TensorPower.pairCongr c 1 0 := by
  have castSelf : ∀ {n : ℕ} (h : n = n) (w : ⨂[F]^n W), TensorPower.cast F W h w = w :=
    fun h w => by rw [TensorPower.cast_refl]; rfl
  have hij : ((⟨1, by decide⟩ : Fin (3 - 1)) : ℕ) = (⟨0, by decide⟩ : Fin (3 - 1)) + 1 := rfl
  have e0 : ∀ w, braidGeneratorAction c 3 ⟨0, by decide⟩ w = TensorPower.pairCongr c 0 1 w :=
    fun w => (castSelf _ _).trans (congrArg (TensorPower.pairCongr c 0 1) (castSelf _ w))
  have e1 : ∀ w, braidGeneratorAction c 3 ⟨1, by decide⟩ w = TensorPower.pairCongr c 1 0 w :=
    fun w => (castSelf _ _).trans (congrArg (TensorPower.pairCongr c 1 0) (castSelf _ w))
  let T := insertThreeAt (F := F) hij (fun _ => (0 : W))
  let E : W ⊗[F] (W ⊗[F] W) ≃ₗ[F] ⨂[F]^(1 + 2) W :=
    (TensorProduct.congr (PiTensorProduct.subsingletonEquiv (s := fun _ : Fin 1 => W) 0).symm
      TensorPower.tensorSquareEquiv).trans TensorPower.mulEquiv
  have hTE : ∀ u, T u = E u := by
    intro u
    induction u using TensorProduct.induction_on with
    | zero => simp
    | add s t hs ht => simp only [map_add, hs, ht]
    | tmul x v =>
      induction v using TensorProduct.induction_on with
      | zero => simp
      | add s t hs ht => simp only [TensorProduct.tmul_add, map_add, hs, ht]
      | tmul y z =>
        simp only [T, E, insertThreeAt_tmul, insertAt_tmul, LinearEquiv.trans_apply,
          TensorProduct.congr_tmul, PiTensorProduct.subsingletonEquiv_symm_apply',
          tensorSquare_tmul, tensorPowerMul_tmul_tprod]
        congr 1
        funext k
        fin_cases k <;> rfl
  have hT := braidGeneratorAction_insertThreeAt c hij (fun _ => (0 : W))
  refine LinearEquiv.ext fun w => ?_
  obtain ⟨u, rfl⟩ := E.surjective w
  rw [← hTE]
  simp only [LinearEquiv.mul_apply]
  rw [← e0 (T u), (hT u).2, ← e1 (T _), (hT _).1, ← e0 (T _), (hT _).2]
  rw [← e1 (T u), (hT u).1, ← e0 (T _), (hT _).2, ← e1 (T _), (hT _).1]
  exact congrArg T (LinearMap.congr_fun hc u)

end VermaBraidRelators

end QuantumGroup.RMatrixSanity
