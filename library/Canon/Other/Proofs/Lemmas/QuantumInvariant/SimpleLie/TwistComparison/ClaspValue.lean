import Canon.Other.Proofs.Lemmas.QuantumGroup.InverseMonodromyTrace
import Canon.Other.Proofs.Lemmas.QuantumGroup.RMatrixEveryParameter.Monodromy
import Canon.Other.Proofs.Lemmas.QuantumInvariant.ColouredConjugation
import Canon.Other.Proofs.Lemmas.QuantumInvariant.YangBaxter
import Canon.Other.Proofs.QuantumInvariant.ColourValue

/-!
# The value of a clasp of two Weyl modules

The closure of a full twist on two strands, positive or negative, coloured by two Weyl modules is
a Hopf link. Its value is the character of the first module at plus or minus the highest weight of
the second shifted by `ρ`, times the quantum dimension of the second.

## Main statements

* `Canon.LusztigSpecialisation.IsColouredInvariant.eq_weightedCharacterSum_of_clasp`
-/

noncomputable section

open TensorProduct

namespace Canon.LusztigSpecialisation

variable {I : Type} [Fintype I] {D : CartanDatum I} {k : Type} [Field k] [CharZero k] {ζ s : kˣ}

/-- A clasp of two Weyl modules has as its value the character of the first at `± (μ + ρ)`, `μ` the
highest weight of the second, times the quantum dimension of the second. -/
theorem IsColouredInvariant.eq_weightedCharacterSum_of_clasp (hD : D.IsFiniteType)
    {g : Fin 2 → I → ℕ} (δ : ℤˣ) {x : k}
    (h : IsColouredInvariant D ζ s (fun j => WeylModule D ζ (g j))
      (BraidGroup.σ (n := 2) 0 ^ (2 * (δ : ℤ))) id x) :
    x = weightedCharacterSum D ζ (WeylModule D ζ (g 0)) s
        ((δ : ℤ) • ((fun i => (g 1 i : ℤ)) + D.weylVector)) * D.weylQuantumDimension ζ (g 1) := by
  classical
  have hfd : ∀ j, FiniteDimensional k (WeylModule D ζ (g j)) := fun j =>
    finiteDimensional_weylModule hD
  set σ₀ := BraidGroup.σ (n := 2) 0
  -- put the second colour first
  have h' := h.conjugate hD σ₀
  rw [show σ₀ * σ₀ ^ (2 * (δ : ℤ)) * σ₀⁻¹ = σ₀ ^ (2 * (δ : ℤ)) by group] at h'
  set colour := (id : Fin 2 → Fin 2) ∘ (BraidGroup.toPerm σ₀).symm
  have hc0 : colour 0 = 1 := by simp [colour, σ₀, BraidGroup.left, BraidGroup.right]
  have hc1 : colour 1 = 0 := by simp [colour, σ₀, BraidGroup.left, BraidGroup.right]
  obtain ⟨-, -, -, -, word, R, ρ, hR, hρ, rfl⟩ := h'.exists_eq_trace
  obtain ⟨hs, hword, -, -, -⟩ := id hR
  set V := fun j : Fin 2 => WeylModule D ζ (g j)
  obtain ⟨R₁, R₂, hR₁, hR₂, hcomm⟩ := exists_isRMatrixAction_commute_monodromy
    (V := V 1) (W := V 0) hD hword hs (isTypeOne_weylModule D ζ (g 1))
    (isTypeOne_weylModule D ζ (g 0))
  set M : Module.End k (V 1 ⊗[k] V 0) := (TensorProduct.comm k (V 0) (V 1)).toLinearMap ∘ₗ R₂ ∘ₗ
    (TensorProduct.comm k (V 1) (V 0)).toLinearMap ∘ₗ R₁ with hM
  set K : Module.End k (V 1 ⊗[k] V 0) :=
    TensorProduct.map (Algebra.lsmul k k (V 1) (pivotalElement D ζ))
      (Algebra.lsmul k k (V 0) (pivotalElement D ζ))
  -- the two colours in the two places
  let ι : ∀ j, V j →ₗ[LusztigSpecialisation D ζ] (∀ l, V l) := fun j =>
    LinearMap.single (LusztigSpecialisation D ζ) V j
  let ι' : ∀ j, V j →ₗ[k] (∀ l, V l) := fun j => (ι j).restrictScalars k
  have h01 : BraidGroup.left (n := 2) 0 ≠ BraidGroup.right 0 :=
    EnhancedYangBaxterOperator.left_ne_right 0
  let E : (⨂[k] _ : Fin 2, ∀ l, V l) ≃ₗ[k] (∀ l, V l) ⊗[k] (∀ l, V l) :=
    EnhancedYangBaxterOperator.snocEquiv 1 ≪≫ₗ
      TensorProduct.congr (PiTensorProduct.subsingletonEquiv 0) (LinearEquiv.refl k _)
  have hE : ∀ z, E (insertPair h01 0 z) = z := fun z => by
    induction z with
    | zero => simp
    | tmul a b => simp [E, EnhancedYangBaxterOperator.snocEquiv_tprod, Fin.init_def,
        PiTensorProduct.subsingletonEquiv_apply_tprod, BraidGroup.left, BraidGroup.right]
    | add a b ha hb => simp only [map_add, ha, hb]
  let P : (⨂[k] _ : Fin 2, ∀ l, V l) →ₗ[k] V 1 ⊗[k] V 0 :=
    TensorProduct.map (LinearMap.proj 1) (LinearMap.proj 0) ∘ₗ E.toLinearMap
  let J : V 1 ⊗[k] V 0 →ₗ[k] ⨂[k] _ : Fin 2, ∀ l, V l :=
    insertPair h01 0 ∘ₗ TensorProduct.map (ι' 1) (ι' 0)
  have hPJ : P ∘ₗ J = LinearMap.id := TensorProduct.ext' fun a b => by
    simp only [P, J, LinearMap.comp_apply, LinearEquiv.coe_coe, hE]
    simp [ι', ι]
  have hKJ : (PiTensorProduct.map fun p => colouredPivot D ζ V (colour p)) = J ∘ₗ K ∘ₗ P := by
    refine PiTensorProduct.ext (MultilinearMap.ext fun v => ?_)
    simp only [LinearMap.compMultilinearMap_apply, PiTensorProduct.map_tprod, LinearMap.comp_apply,
      P, LinearEquiv.coe_coe]
    rw [show E (PiTensorProduct.tprod k v) = v 0 ⊗ₜ v 1 by
      simp [E, EnhancedYangBaxterOperator.snocEquiv_tprod, Fin.init_def,
        PiTensorProduct.subsingletonEquiv_apply_tprod]]
    simp only [TensorProduct.map_tmul, J, K, LinearMap.comp_apply, insertPair_tmul]
    refine congrArg _ (funext fun p => ?_)
    fin_cases p <;>
      simp [hc0, hc1, colouredPivot_apply, ι', ι, BraidGroup.left, BraidGroup.right, Pi.single_smul]
  have hι : ∀ z, R (TensorProduct.map (ι' 1) (ι' 0) z) = TensorProduct.map (ι' 1) (ι' 0) (R₁ z) :=
    fun z => LinearMap.congr_fun (hR₁.comp_map hR (ι 1) (ι 0)) z
  have hι' : ∀ z, R (TensorProduct.map (ι' 0) (ι' 1) z) = TensorProduct.map (ι' 0) (ι' 1) (R₂ z) :=
    fun z => LinearMap.congr_fun (hR₂.comp_map hR (ι 0) (ι 1)) z
  have hJ : ∀ z, (ρ (σ₀ ^ (2 : ℤ)) : Module.End k (⨂[k] _ : Fin 2, ∀ l, V l)) (J z) =
      J (M z) := fun z => by
    rw [zpow_two, map_mul, Units.val_mul, hρ, Module.End.mul_apply]
    simp only [J, LinearMap.comp_apply, pairMap_insertPair, LinearEquiv.coe_coe, hι, hM]
    rw [← TensorProduct.map_comm, hι', ← TensorProduct.map_comm]
  -- its trace
  have htrace : ∀ {β : BraidGroup 2} {N : Module.End k (V 1 ⊗[k] V 0)},
      (∀ z, (ρ β : Module.End k (⨂[k] _ : Fin 2, ∀ l, V l)) (J z) = J (N z)) →
      LinearMap.trace k _ ((ρ β : Module.End k (⨂[k] _ : Fin 2, ∀ l, V l)) *
        PiTensorProduct.map fun p => colouredPivot D ζ V (colour p)) =
        LinearMap.trace k _ (K ∘ₗ N) := fun {β N} hN => by
    rw [hKJ, Module.End.mul_eq_comp, ← LinearMap.comp_assoc,
      show (ρ β : Module.End k (⨂[k] _ : Fin 2, ∀ l, V l)) ∘ₗ J = J ∘ₗ N from LinearMap.ext hN,
      LinearMap.comp_assoc, LinearMap.trace_comp_comm', LinearMap.comp_assoc,
      LinearMap.comp_assoc, hPJ, LinearMap.comp_id]
    exact LinearMap.trace_mul_comm k N K
  rcases Int.units_eq_one_or δ with rfl | rfl
  · simp only [Units.val_one, mul_one, one_zsmul]
    rw [htrace hJ]
    obtain ⟨v, hv, hgen, htop⟩ := exists_generator_of_equiv_weylModule hD
      (LinearEquiv.refl (LusztigSpecialisation D ζ) (V 1))
    exact trace_monodromy_eq hD hR₁ hR₂ hcomm hv hgen htop
  · simp only [Units.val_neg, Units.val_one, neg_one_zsmul]
    set U := ρ (σ₀ ^ (2 : ℤ)) with hU
    have hPJ' : ∀ z, P (J z) = z := LinearMap.congr_fun hPJ
    set M' : Module.End k (V 1 ⊗[k] V 0) :=
      P ∘ₗ (↑U⁻¹ : Module.End k (⨂[k] _ : Fin 2, ∀ l, V l)) ∘ₗ J with hM'
    have hM'M : M' * M = 1 := LinearMap.ext fun z => by
      show P ((↑U⁻¹ : Module.End k (⨂[k] _ : Fin 2, ∀ l, V l)) (J (M z))) = z
      rw [← hJ, ← Module.End.mul_apply, Units.inv_mul, Module.End.one_apply, hPJ']
    have hJ' : ∀ z, (↑U⁻¹ : Module.End k (⨂[k] _ : Fin 2, ∀ l, V l)) (J z) = J (M' z) :=
      fun z => by
        have e : M (M' z) = z := LinearMap.congr_fun (mul_eq_one_comm.1 hM'M) z
        conv_lhs => rw [← e, ← hJ, ← Module.End.mul_apply, Units.inv_mul, Module.End.one_apply]
    rw [show σ₀ ^ (2 * (-1 : ℤ)) = (σ₀ ^ (2 : ℤ))⁻¹ by group]
    rw [htrace (fun z => by rw [map_inv]; exact hJ' z)]
    exact trace_inverse_monodromy_eq hD hR₁ hR₂ hcomm hM'M

end Canon.LusztigSpecialisation

end
