/-
Tests of the maps into shifted and rotated modules.
-/
import Canon.Lemmas.QuantumGroup.GTL.Action
import Canon.Lemmas.QuantumGroup.GTL.Tensor.DrinfeldModule
import Canon.Lemmas.StatementNotions.MeromorphicTensor.ShiftExamples
import Canon.QuantumGroup.QuantumAffine.DrinfeldTensor.Sanity
import Canon.QuantumGroup.Yangian.MeromorphicTensor.Shift

/-!
# Tests of the maps into shifted and rotated modules

With no shift, or rotated by `1` when no `q_i` is `±1`, a map is a map of modules; shifts add and
rotations multiply under composition; the evaluation module at `a + s` of the Yangian of `sl(2)` is
that at `a` shifted by `s` and by no other parameter; the vector module of quantum affine `sl(3)` at
`aζ` is that at `a` rotated by `ζ` and by no other parameter.
-/

noncomputable section

namespace StatementNotions.MeromorphicTensor

open QuantumGroup YangianEvalSlTwo

section Yangian

open QuantumGroup.Yangian

variable {I : Type} {C : CartanDatum I} {ħ : ℂ} {M N P : Type}
  [AddCommGroup M] [Module ℂ M] [Module (Yangian C ħ) M] [IsScalarTower ℂ (Yangian C ħ) M]
  [AddCommGroup N] [Module ℂ N] [Module (Yangian C ħ) N] [IsScalarTower ℂ (Yangian C ħ) N]
  [AddCommGroup P] [Module ℂ P] [Module (Yangian C ħ) P] [IsScalarTower ℂ (Yangian C ħ) P]

/-- The operators shifted by `0`. -/
theorem shiftedOp_zero_shift {V : Type} [AddCommGroup V] [Module ℂ V] (c : ℕ → V) (r : ℕ) :
    shiftedOp c 0 r = c r := by
  rw [shiftedOp, Finset.sum_range_succ, Finset.sum_eq_zero fun k hk => ?_]
  · simp
  · rw [zero_pow (Nat.sub_ne_zero_of_lt (Finset.mem_range.1 hk))]
    simp

/-- **With no shift** the maps are the maps of modules. -/
theorem isShiftMap_zero_iff (f : M →ₗ[ℂ] N) :
    IsShiftMap C ħ 0 f ↔ ∀ (y : Yangian C ħ) (m : M), f (y • m) = y • f m := by
  refine ⟨fun h y => ?_, fun h => ⟨fun i r m => ?_, fun s i r m => ?_⟩⟩
  · obtain ⟨z, rfl⟩ := RingQuot.mkAlgHom_surjective ℂ (Rel C ħ) y
    induction z using FreeAlgebra.induction with
    | grade0 c => intro m; simp [AlgHom.commutes, algebraMap_smul]
    | grade1 g =>
      intro m
      rcases g with ⟨s, i, r⟩ | ⟨i, r⟩
      · exact (h.x_apply s i r m).trans (shiftedOp_zero_shift _ r)
      · exact (h.xi_apply i r m).trans (shiftedOp_zero_shift _ r)
    | mul z₁ z₂ h₁ h₂ => intro m; simp [mul_smul, h₁, h₂]
    | add z₁ z₂ h₁ h₂ => intro m; simp [add_smul, h₁, h₂]
  all_goals rw [shiftedOp_zero_shift, h]

/-- Shifting twice is shifting by the sum. -/
theorem shiftedOp_add_shift {V : Type} [AddCommGroup V] [Module ℂ V] (c : ℕ → V) (a b : ℂ) (r : ℕ) :
    shiftedOp (fun n => shiftedOp c b n) a r = shiftedOp c (a + b) r := by
  rw [GTL.shiftedOp_eq, GTL.shiftedOp_eq,
    show (fun n => shiftedOp c b n) = GTL.shiftedSeq c b from funext (GTL.shiftedOp_eq c b),
    GTL.shiftedSeq, GTL.evalSeq_shiftedSeq, GTL.shiftedSeq]
  simp [Polynomial.C_add, add_comm, add_left_comm]

/-- A linear map moves through the shifted operators. -/
theorem map_shiftedOp {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (g : V →ₗ[ℂ] W) (c : ℕ → V) (a : ℂ) (r : ℕ) :
    g (shiftedOp c a r) = shiftedOp (fun k => g (c k)) a r := by
  simp [shiftedOp, map_sum]

/-- **Shifts add**: `(N(a))(b) = N(a + b)`. -/
theorem IsShiftMap.comp {a b : ℂ} {f : M →ₗ[ℂ] N} {g : N →ₗ[ℂ] P} (hf : IsShiftMap C ħ a f)
    (hg : IsShiftMap C ħ b g) : IsShiftMap C ħ (a + b) (g ∘ₗ f) := by
  refine ⟨fun i r m => ?_, fun s i r m => ?_⟩
  · rw [LinearMap.comp_apply, hf.xi_apply, map_shiftedOp, ← shiftedOp_add_shift]
    simp only [hg.xi_apply, LinearMap.comp_apply]
  · rw [LinearMap.comp_apply, hf.x_apply, map_shiftedOp, ← shiftedOp_add_shift]
    simp only [hg.x_apply, LinearMap.comp_apply]

/-- **Example.** The evaluation module at `a + s` is that at `a` shifted by `s`. -/
theorem isShiftMap_eval (h a s : ℂ) :
    IsShiftMap CartanDatum.slTwo h s (evalId h a (a + s)) :=
  ⟨fun i r v => by rw [evalId_xi, shiftedOp_xi_eval],
    fun ε i r v => by rw [evalId_x, shiftedOp_x_eval]⟩

/-- **Non-example.** It is shifted by no other parameter. -/
theorem not_isShiftMap_eval (h a s t : ℂ) (hst : s ≠ t) :
    ¬ IsShiftMap CartanDatum.slTwo h t (evalId h a (a + s)) := fun hf => hst <| by
  have e := hf.x_apply true 0 1 (bottomVector h (a + s))
  rw [evalId_x, shiftedOp_x_eval, show evalId h a (a + s) (bottomVector h (a + s)) =
    bottomVector h a from rfl, unitOp_true_bottomVector] at e
  simpa using (smul_left_injective ℂ (topVector_ne_zero h a) e)

end Yangian

section QuantumLoop

open QuantumGroup.QuantumAffine

variable {I : Type} {C : CartanDatum I} {q : ℂˣ} {M N P : Type}
  [AddCommGroup M] [Module ℂ M] [Module (QuantumAffine C q) M]
  [IsScalarTower ℂ (QuantumAffine C q) M]
  [AddCommGroup N] [Module ℂ N] [Module (QuantumAffine C q) N]
  [IsScalarTower ℂ (QuantumAffine C q) N]
  [AddCommGroup P] [Module ℂ P] [Module (QuantumAffine C q) P]
  [IsScalarTower ℂ (QuantumAffine C q) P]

/-- **Rotated by `1`** the maps are the maps of modules, when no `q_i` is `±1`. -/
theorem isRotationMap_one_iff (hq : ∀ i, (qPow C q i : ℂ) - ((qPow C q i)⁻¹ : ℂˣ) ≠ 0)
    (f : M →ₗ[ℂ] N) :
    IsRotationMap C q 1 f ↔ ∀ (y : QuantumAffine C q) (m : M), f (y • m) = y • f m := by
  refine ⟨fun h y m => ?_, fun h => ⟨h _, fun s i n m => by simp [h], fun s i k m => by simp [h]⟩⟩
  let ρ : QuantumAffine C q →ₐ[ℂ] Module.End ℂ (M × N) := Algebra.lsmul ℂ ℂ (M × N)
  let g : (M × N) ≃ₗ[ℂ] M × N :=
    LinearEquiv.skewProd (LinearEquiv.refl ℂ M) (LinearEquiv.refl ℂ N) f
  have key : ∀ z, (∀ m, f (z • m) = z • f m) → (g.conjAlgEquiv ℂ).toAlgHom (ρ z) = ρ z :=
    fun z hz => LinearMap.ext fun ⟨m, n⟩ => by
      simp [g, ρ, LinearEquiv.conjAlgEquiv_apply, hz, smul_sub]
  have := GTL.algHom_eq_of_phi hq (f := (g.conjAlgEquiv ℂ).toAlgHom.comp ρ) (g := ρ)
    (fun s i k => key _ fun m => by simpa using h.x_apply s i k m)
    (key _ h.cHalf_apply) (fun s i n => key _ fun m => by simpa using h.phi_apply s i n m)
  refine (neg_add_eq_zero.1 ?_).symm
  simpa [g, ρ, LinearEquiv.conjAlgEquiv_apply] using
    congrArg Prod.snd (LinearMap.congr_fun (AlgHom.congr_fun this y) (m, 0))

/-- **Rotations multiply**: `(N(ζ))(η) = N(ζη)`. -/
theorem IsRotationMap.comp {ζ η : ℂˣ} {f : M →ₗ[ℂ] N} {g : N →ₗ[ℂ] P}
    (hf : IsRotationMap C q ζ f) (hg : IsRotationMap C q η g) :
    IsRotationMap C q (ζ * η) (g ∘ₗ f) :=
  ⟨fun m => by rw [LinearMap.comp_apply, hf.cHalf_apply, hg.cHalf_apply, LinearMap.comp_apply],
    fun s i n m => by
      rw [LinearMap.comp_apply, hf.phi_apply, map_smul, hg.phi_apply, smul_smul, Units.val_mul,
        mul_zpow, LinearMap.comp_apply],
    fun s i k m => by
      rw [LinearMap.comp_apply, hf.x_apply, map_smul, hg.x_apply, smul_smul, Units.val_mul,
        mul_zpow, LinearMap.comp_apply]⟩

open QuantumAffineDrinfeldTensorSanity in
/-- **Example.** The vector module at `aζ` of quantum affine `sl(3)` is that at `a` rotated by
`ζ`. -/
theorem isRotationMap_vector (a : ℂˣ) (hv : (q : ℂ) - (q⁻¹ : ℂˣ) ≠ 0) (ζ : ℂˣ) :
    IsRotationMap (CartanDatum.typeA 2) q ζ (vectorId a hv ζ) := by
  rw [show vectorId a hv ζ = (rotate a hv ζ).symm.toLinearMap from rfl]
  refine ⟨fun m => ?_, fun s i n m => ?_, fun s i k m => ?_⟩ <;>
    obtain ⟨v, rfl⟩ := (rotate a hv ζ).surjective m <;>
    simp only [LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
  · rw [slThree_cHalf_smul, slThree_cHalf_smul, LinearEquiv.symm_apply_apply]
  · rw [phi_smul_rotate, LinearEquiv.symm_apply_apply]
  · rw [x_smul_rotate, LinearEquiv.symm_apply_apply]

/-- **Non-example.** It is rotated by no other parameter. -/
theorem not_isRotationMap_vector (a : ℂˣ) (hv : (q : ℂ) - (q⁻¹ : ℂˣ) ≠ 0) {ζ η : ℂˣ}
    (h : ζ ≠ η) : ¬ IsRotationMap (CartanDatum.typeA 2) q η (vectorId a hv ζ) := fun hf => h <| by
  have e := hf.x_apply 1 0 1 (RepModule.of (slThreeEnd (a * ζ) hv) (Pi.single 1 1))
  rw [x_one_smul_vector, map_smul,
    show vectorId a hv ζ (RepModule.of (slThreeEnd (a * ζ) hv) (Pi.single 1 1)) =
      RepModule.of (slThreeEnd a hv) (Pi.single 1 1) from rfl,
    show vectorId a hv ζ (RepModule.of (slThreeEnd (a * ζ) hv) (Pi.single 0 1)) =
      RepModule.of (slThreeEnd a hv) (Pi.single 0 1) from rfl,
    x_one_smul_vector, smul_smul, zpow_one] at e
  refine Units.ext (mul_right_cancel₀ a.ne_zero ?_)
  rw [← smul_left_injective ℂ (vector_single_ne_zero a hv) e, Units.val_mul, mul_comm]

end QuantumLoop

end StatementNotions.MeromorphicTensor

end
