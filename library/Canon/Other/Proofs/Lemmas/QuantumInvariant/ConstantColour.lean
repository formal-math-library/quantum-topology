import Canon.Other.Proofs.Lemmas.QuantumGroup.RMatrixWordIndependence
import Canon.Other.Proofs.Lemmas.QuantumInvariant.ColouredModule

/-!
# Links with one module on every component

When every colour is the same module, the coloured number of a closed braid is the trace of the
braid on the tensor power of that module against the pivotal element, whatever the labels of the
components are.
-/

noncomputable section

open TensorProduct

namespace Canon.LusztigSpecialisation

variable {I : Type*} [Fintype I] {D : CartanDatum I} {k : Type*} [Field k] [CharZero k]
  {ζ s : kˣ} {J : Type*} [Fintype J] [DecidableEq J] {M : Type*} [AddCommGroup M] [Module k M]
  [Module (LusztigSpecialisation D ζ) M] [IsScalarTower k (LusztigSpecialisation D ζ) M]
  {n : ℕ} {word : List I} {R₀ : M ⊗[k] M →ₗ[k] M ⊗[k] M}

omit [Fintype I] [CharZero k] [Module (LusztigSpecialisation D ζ) M]
  [IsScalarTower k (LusztigSpecialisation D ζ) M] in
/-- The map assembled from one map on every pair of copies keeps each pair of copies. -/
lemma piRMatrix_const_single (a b : J) (z : M ⊗[k] M) :
    piRMatrix (V := fun _ : J => M) (fun _ _ => R₀)
        (TensorProduct.map (LinearMap.single k (fun _ : J => M) a)
          (LinearMap.single k (fun _ : J => M) b) z) =
      TensorProduct.map (LinearMap.single k (fun _ : J => M) a)
        (LinearMap.single k (fun _ : J => M) b) (R₀ z) := by
  induction z with
  | zero => simp
  | add u v hu hv => simp only [map_add, hu, hv]
  | tmul v w =>
    simp only [piRMatrix, LinearMap.sum_apply, LinearMap.comp_apply, TensorProduct.map_tmul,
      LinearMap.proj_apply, LinearMap.coe_single]
    rw [Finset.sum_eq_single a (fun i _ hi => by simp [Pi.single_eq_of_ne hi]) (by simp),
      Finset.sum_eq_single b (fun j _ hj => by simp [Pi.single_eq_of_ne hj]) (by simp)]
    simp

omit [Fintype J] in
/-- On one copy the R-matrix of copies of a module is the R-matrix of the module. -/
lemma IsRMatrixAction.restrict_copy {R : (J → M) ⊗[k] (J → M) →ₗ[k] (J → M) ⊗[k] (J → M)}
    (h : IsRMatrixAction D ζ s word (J → M) (J → M) R) (hM : IsTypeOne D ζ M) (j : J) :
    IsRMatrixAction D ζ s word M M
      (TensorProduct.map (LinearMap.proj (φ := fun _ : J => M) j)
          (LinearMap.proj (φ := fun _ : J => M) j) ∘ₗ R ∘ₗ
        TensorProduct.map (LinearMap.single k (fun _ : J => M) j)
          (LinearMap.single k (fun _ : J => M) j)) := by
  obtain ⟨hs, hw, -, -, h⟩ := h
  refine ⟨hs, hw, hM, hM, fun μ ν v hv w hw' => ?_⟩
  have hsingle : ∀ (μ : I → ℤ), ∀ v ∈ weightSpace D ζ M μ,
      Pi.single (M := fun _ : J => M) j v ∈ weightSpace D ζ (J → M) μ := fun μ v hv =>
    mem_weightSpace_pi.2 fun i => by
      rcases eq_or_ne i j with rfl | hi
      · simpa using hv
      · simp [hi]
  obtain ⟨hfin, hval⟩ := h μ ν _ (hsingle μ v hv) _ (hsingle ν w hw')
  let P : (J → M) ⊗[k] (J → M) →ₗ[k] M ⊗[k] M :=
    TensorProduct.map (LinearMap.proj (φ := fun _ : J => M) j)
      (LinearMap.proj (φ := fun _ : J => M) j)
  have e : ∀ m, rMatrixTerm D ζ s word M M m μ ν v w =
      P (rMatrixTerm D ζ s word (J → M) (J → M) m μ ν
        (Pi.single j v) (Pi.single j w)) := fun m => by simp [rMatrixTerm, P]
  refine ⟨hfin.subset fun m hm hz => hm (by simp only [e, hz, map_zero]), ?_⟩
  simp only [LinearMap.comp_apply, TensorProduct.map_tmul, LinearMap.coe_single, hval, e]
  exact P.toAddMonoidHom.map_finsum hfin

/-- A coloured number with the same module on every component is a trace on the tensor power of
that module. -/
theorem IsColouredInvariant.eq_trace_constant [FiniteDimensional k M] {β : BraidGroup n}
    {colour : Fin n → J} {x : k} (h : IsColouredInvariant D ζ s (fun _ : J => M) β colour x)
    (hR₀ : IsRMatrixAction D ζ s word M M R₀) (hD : D.IsFiniteType)
    {ρ₀ : BraidGroup n →* (Module.End k (⨂[k] _ : Fin n, M))ˣ}
    (hρ₀ : ∀ i, (ρ₀ (BraidGroup.σ i) : Module.End k (⨂[k] _ : Fin n, M)) =
      pairMap ((TensorProduct.comm k M M).toLinearMap ∘ₗ R₀)
        (EnhancedYangBaxterOperator.left_ne_right i)) :
    x = LinearMap.trace k (⨂[k] _ : Fin n, M)
      ((ρ₀ β : Module.End k (⨂[k] _ : Fin n, M)) *
        PiTensorProduct.map fun _ => DistribSMul.toLinearMap k M (pivotalElement D ζ)) := by
  obtain ⟨-, -, -, hcol, w, R, ρ, hR, hρ, rfl⟩ := h.exists_eq_trace
  obtain ⟨hs, hw, -, -, -⟩ := id hR₀
  obtain rfl : R = piRMatrix fun _ _ => R₀ :=
    hR.eq_of_isFiniteType hD (isRMatrixAction_piRMatrix hs hw fun _ _ => hR₀)
  let ι : (Fin n → J) → (⨂[k] _ : Fin n, M) →ₗ[k] ⨂[k] _ : Fin n, (J → M) := fun c =>
    PiTensorProduct.map fun p => LinearMap.single k (fun _ : J => M) (c p)
  -- a generator carries the summand of a colouring to that of the colouring after the swap
  have hσ : ∀ (i : Fin (n - 1)) (c : Fin n → J) (z : ⨂[k] _ : Fin n, M),
      (ρ (BraidGroup.σ i) : Module.End k (⨂[k] _ : Fin n, (J → M))) (ι c z) =
        ι (c ∘ Equiv.swap (BraidGroup.left i) (BraidGroup.right i))
          ((ρ₀ (BraidGroup.σ i) : Module.End k (⨂[k] _ : Fin n, M)) z) := by
    intro i c
    refine LinearMap.congr_fun (f := (_ : Module.End k _) ∘ₗ ι c) (g := ι _ ∘ₗ _) ?_
    refine PiTensorProduct.ext (MultilinearMap.ext fun v => ?_)
    simp only [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply, hρ, hρ₀, ι,
      PiTensorProduct.map_tprod, pairMap_tprod, LinearEquiv.coe_coe]
    rw [← TensorProduct.map_tmul, piRMatrix_const_single]
    generalize R₀ (v (BraidGroup.left i) ⊗ₜ[k] v (BraidGroup.right i)) = z
    induction z with
    | zero => simp
    | add a b ha hb => simp only [map_add, ha, hb]
    | tmul a b =>
      simp only [TensorProduct.map_tmul, TensorProduct.comm_tmul, insertPair_tmul,
        PiTensorProduct.map_tprod]
      refine congrArg _ (funext fun p => ?_)
      rcases eq_or_ne p (BraidGroup.right i) with rfl | hr
      · simp
      rcases eq_or_ne p (BraidGroup.left i) with rfl | hl
      · simp [Function.update_of_ne hr]
      simp [Function.update_of_ne hr, Function.update_of_ne hl,
        Equiv.swap_apply_of_ne_of_ne hl hr]
  have hall : ∀ (γ : BraidGroup n) (c : Fin n → J) (z : ⨂[k] _ : Fin n, M),
      (ρ γ : Module.End k (⨂[k] _ : Fin n, (J → M))) (ι c z) =
        ι (c ∘ ⇑(BraidGroup.toPerm γ)⁻¹) ((ρ₀ γ : Module.End k (⨂[k] _ : Fin n, M)) z) := by
    intro γ
    induction γ using BraidGroup.induction_on with
    | one => intro c z; simp
    | σ_mul i γ ih =>
      intro c z
      rw [map_mul ρ, Units.val_mul, Module.End.mul_apply, ih, hσ, map_mul ρ₀, Units.val_mul,
        Module.End.mul_apply, map_mul BraidGroup.toPerm, BraidGroup.toPerm_σ]
      simp [Equiv.Perm.coe_mul, Function.comp_assoc]
    | inv_σ_mul i γ ih =>
      intro c z
      have hinv : ∀ (c : Fin n → J) (z : ⨂[k] _ : Fin n, M),
          (ρ (BraidGroup.σ i)⁻¹ : Module.End k (⨂[k] _ : Fin n, (J → M))) (ι c z) =
            ι (c ∘ Equiv.swap (BraidGroup.left i) (BraidGroup.right i))
              ((ρ₀ (BraidGroup.σ i)⁻¹ : Module.End k (⨂[k] _ : Fin n, M)) z) := fun c z => by
        have h1 := hσ i (c ∘ Equiv.swap (BraidGroup.left i) (BraidGroup.right i))
          ((ρ₀ (BraidGroup.σ i)⁻¹ : Module.End k (⨂[k] _ : Fin n, M)) z)
        rw [map_inv ρ₀, show ∀ y, (ρ₀ (BraidGroup.σ i) : Module.End k (⨂[k] _ : Fin n, M))
            (((ρ₀ (BraidGroup.σ i))⁻¹ : (Module.End k (⨂[k] _ : Fin n, M))ˣ).val y) = y from fun y =>
              LinearMap.congr_fun (Units.mul_inv (ρ₀ (BraidGroup.σ i))) y,
          show (c ∘ Equiv.swap (BraidGroup.left i) (BraidGroup.right i)) ∘
            Equiv.swap (BraidGroup.left i) (BraidGroup.right i) = c by ext p; simp] at h1
        rw [map_inv ρ, map_inv ρ₀, ← h1, ← Module.End.mul_apply, Units.inv_mul,
          Module.End.one_apply]
      rw [map_mul, Units.val_mul, Module.End.mul_apply, ih, hinv, map_mul ρ₀, Units.val_mul,
        Module.End.mul_apply, map_mul BraidGroup.toPerm, map_inv BraidGroup.toPerm,
        BraidGroup.toPerm_σ]
      simp [Equiv.Perm.coe_mul, Function.comp_assoc]
  have hfix : colour ∘ ⇑(BraidGroup.toPerm β)⁻¹ = colour := funext fun p => by
    simpa using (hcol ((BraidGroup.toPerm β)⁻¹ p)).symm
  let π : (⨂[k] _ : Fin n, (J → M)) →ₗ[k] ⨂[k] _ : Fin n, M :=
    PiTensorProduct.map fun p => LinearMap.proj (colour p)
  let K : Module.End k (⨂[k] _ : Fin n, M) :=
    PiTensorProduct.map fun _ => DistribSMul.toLinearMap k M (pivotalElement D ζ)
  have hK : (PiTensorProduct.map fun p => colouredPivot D ζ (fun _ : J => M) (colour p)) =
      ι colour ∘ₗ K ∘ₗ π := by
    refine PiTensorProduct.ext (MultilinearMap.ext fun v => ?_)
    simp only [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply, ι, K, π,
      PiTensorProduct.map_tprod, colouredPivot]
    congr! with p
  have hπι : π ∘ₗ ι colour = LinearMap.id := by
    refine PiTensorProduct.ext (MultilinearMap.ext fun v => ?_)
    simp [π, ι]
  have hβ : (ρ β : Module.End k (⨂[k] _ : Fin n, (J → M))) ∘ₗ ι colour =
      ι colour ∘ₗ (ρ₀ β : Module.End k (⨂[k] _ : Fin n, M)) := LinearMap.ext fun z => by
    simp only [LinearMap.comp_apply, hall, hfix]
  rw [Module.End.mul_eq_comp, hK, ← LinearMap.comp_assoc, ← LinearMap.comp_assoc, hβ,
    LinearMap.trace_comp_comm', ← LinearMap.comp_assoc, ← LinearMap.comp_assoc, hπι,
    LinearMap.id_comp]
  rfl

end Canon.LusztigSpecialisation

end
