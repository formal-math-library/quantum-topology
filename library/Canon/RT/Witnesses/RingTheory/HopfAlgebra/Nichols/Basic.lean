import Canon.RingTheory.HopfAlgebra.Nichols.Basic
import Canon.RingTheory.HopfAlgebra.Nichols.Basic.Sanity

noncomputable section

open Coalgebra TensorProduct TensorAlgebra

namespace RT.Witnesses.RingTheory.HopfAlgebra.Nichols.Basic

/-- The generator `X = ι 1` of `T(ℚ) = ℚ[X]`. -/
abbrev lineX : TensorAlgebra ℚ ℚ := ι ℚ (1 : ℚ)

/-- The braiding of the quantum line at `q = -1`, `c(a ⊗ b) = -b ⊗ a`. -/
abbrev lineC : ℚ ⊗[ℚ] ℚ →ₗ[ℚ] ℚ ⊗[ℚ] ℚ :=
  (YetterDrinfeldModule.quantumLineGenerator (-1 : ℚˣ)).braiding
    (YetterDrinfeldModule.quantumLineGenerator (-1 : ℚˣ))

/-- The ideal `(X²) = X²·T(V)` of `T(ℚ) = ℚ[X]`. -/
def lineIdeal : Submodule ℚ (TensorAlgebra ℚ ℚ) :=
  LinearMap.range (LinearMap.mulLeft ℚ (lineX * lineX))

theorem mem_lineIdeal (b : TensorAlgebra ℚ ℚ) : lineX * lineX * b ∈ lineIdeal :=
  ⟨b, by simp [mul_assoc]⟩

theorem ι_eq_smul (v : ℚ) : ι ℚ v = v • lineX := by
  rw [← map_smul, smul_eq_mul, mul_one]

theorem ι_mul_ι_mul_mem (v w : ℚ) (b : TensorAlgebra ℚ ℚ) :
    ι ℚ v * ι ℚ w * b ∈ lineIdeal := by
  rw [ι_eq_smul, ι_eq_smul, smul_mul_assoc, smul_mul_assoc, mul_smul_comm, smul_mul_assoc]
  exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (mem_lineIdeal b))

/-- `T(ℚ)` is commutative: `X` commutes with everything. -/
theorem lineX_commute (a : TensorAlgebra ℚ ℚ) : Commute lineX a := by
  induction a using TensorAlgebra.induction with
  | algebraMap r => exact Algebra.commute_algebraMap_right r _
  | ι v => rw [ι_eq_smul]; exact (Commute.refl _).smul_right v
  | add a b ha hb => exact ha.add_right hb
  | mul a b ha hb => exact ha.mul_right hb

/-- The algebra map `σ : X ↦ -X` (the action of `g`). -/
def lineSign : TensorAlgebra ℚ ℚ →ₐ[ℚ] TensorAlgebra ℚ ℚ := lift ℚ (-(ι ℚ))

/-- The generator map behind `braidingLeft lineC`. -/
def lineE : ℚ →ₗ[ℚ] (Module.End ℚ (TensorAlgebra ℚ ℚ ⊗[ℚ] ℚ))ᵐᵒᵖ :=
  (MulOpposite.opLinearEquiv ℚ).toLinearMap ∘ₗ (TensorProduct.curry
      ((LinearMap.mul' ℚ (TensorAlgebra ℚ ℚ)).rTensor ℚ ∘ₗ
        (TensorProduct.assoc ℚ (TensorAlgebra ℚ ℚ) (TensorAlgebra ℚ ℚ) ℚ).symm.toLinearMap ∘ₗ
        ((ι ℚ).rTensor ℚ ∘ₗ lineC).lTensor (TensorAlgebra ℚ ℚ) ∘ₗ
        (TensorProduct.assoc ℚ (TensorAlgebra ℚ ℚ) ℚ ℚ).toLinearMap)).flip

theorem braidingLeft_eq (v : ℚ) (u : TensorAlgebra ℚ ℚ) :
    braidingLeft lineC (v ⊗ₜ u) = (lift ℚ lineE u).unop (1 ⊗ₜ v) := rfl

theorem lineE_apply (u a : TensorAlgebra ℚ ℚ) :
    (lift ℚ lineE u).unop (a ⊗ₜ (1 : ℚ)) = (a * lineSign u) ⊗ₜ (1 : ℚ) := by
  induction u using TensorAlgebra.induction generalizing a with
  | algebraMap r =>
      simp [Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul']
  | ι v =>
      simp [lineE, lineSign, NicholsSanity.quantumLineGenerator_braiding]
  | add x y hx hy => simp [hx, hy, mul_add, TensorProduct.add_tmul]
  | mul x y hx hy => simp [hx, hy, mul_assoc]

theorem braidingLeft_one_tmul (u : TensorAlgebra ℚ ℚ) :
    braidingLeft lineC ((1 : ℚ) ⊗ₜ u) = lineSign u ⊗ₜ (1 : ℚ) := by
  rw [braidingLeft_eq, lineE_apply, one_mul]

/-- The generator map behind `braidedComul lineC`: `v ↦ L_v`. -/
def lineF : ℚ →ₗ[ℚ] Module.End ℚ (TensorAlgebra ℚ ℚ ⊗[ℚ] TensorAlgebra ℚ ℚ) :=
  TensorProduct.curry
    ((LinearMap.mul' ℚ (TensorAlgebra ℚ ℚ) ∘ₗ map (ι ℚ) LinearMap.id).rTensor
        (TensorAlgebra ℚ ℚ) ∘ₗ
        (TensorProduct.assoc ℚ ℚ (TensorAlgebra ℚ ℚ) (TensorAlgebra ℚ ℚ)).symm.toLinearMap +
      (LinearMap.mul' ℚ (TensorAlgebra ℚ ℚ) ∘ₗ map (ι ℚ) LinearMap.id).lTensor
          (TensorAlgebra ℚ ℚ) ∘ₗ
        (TensorProduct.assoc ℚ (TensorAlgebra ℚ ℚ) ℚ (TensorAlgebra ℚ ℚ)).toLinearMap ∘ₗ
        (braidingLeft lineC).rTensor (TensorAlgebra ℚ ℚ) ∘ₗ
        (TensorProduct.assoc ℚ ℚ (TensorAlgebra ℚ ℚ) (TensorAlgebra ℚ ℚ)).symm.toLinearMap)

theorem braidedComul_eq (y : TensorAlgebra ℚ ℚ) :
    braidedComul lineC y = lift ℚ lineF y (1 ⊗ₜ 1) := rfl

theorem lineF_one_tmul (u w : TensorAlgebra ℚ ℚ) :
    lineF 1 (u ⊗ₜ w) = (lineX * u) ⊗ₜ w + lineSign u ⊗ₜ (lineX * w) := by
  simp [lineF, braidingLeft_one_tmul]

theorem lineF_one_lineF_one_tmul (u w : TensorAlgebra ℚ ℚ) :
    lineF 1 (lineF 1 (u ⊗ₜ w)) =
      (lineX * lineX * u) ⊗ₜ w + lineSign (lineSign u) ⊗ₜ (lineX * lineX * w) := by
  have hσ : lineSign (lineX * u) = -(lineX * lineSign u) := by simp [lineSign]
  rw [lineF_one_tmul, map_add, lineF_one_tmul, lineF_one_tmul, hσ, TensorProduct.neg_tmul]
  simp only [mul_assoc]
  abel

/-- The span `(X²) ⊗ T(V) + T(V) ⊗ (X²)` contains `L_X²(z)` for every `z`. -/
theorem lineF_one_lineF_one_mem (z : TensorAlgebra ℚ ℚ ⊗[ℚ] TensorAlgebra ℚ ℚ) :
    lineF 1 (lineF 1 z) ∈ LinearMap.range (lineIdeal.subtype.rTensor (TensorAlgebra ℚ ℚ)) ⊔
      LinearMap.range (lineIdeal.subtype.lTensor (TensorAlgebra ℚ ℚ)) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul u w =>
      rw [lineF_one_lineF_one_tmul]
      refine Submodule.add_mem_sup ⟨⟨_, mem_lineIdeal u⟩ ⊗ₜ w, rfl⟩
        ⟨lineSign (lineSign u) ⊗ₜ ⟨_, mem_lineIdeal w⟩, rfl⟩
  | add x y hx hy => simpa only [map_add] using add_mem hx hy

/-- Model: the ideal `(X²)` of the quantum line at `q = -1` over `ℚ` is in the class `S`
(Andruskiewitsch–Schneider, Example 2.6 with `N = 2`: `X²` is primitive). -/
theorem quantumLineNegOne_isBraidedHopfIdeal :
    IsBraidedHopfIdeal ((YetterDrinfeldModule.quantumLineGenerator (-1 : ℚˣ)).braiding
      (YetterDrinfeldModule.quantumLineGenerator (-1 : ℚˣ))) lineIdeal where
  mul_mem_left a x hx := by
    obtain ⟨b, rfl⟩ := hx
    simp only [LinearMap.mulLeft_apply]
    rw [← mul_assoc, ← mul_assoc, ← (lineX_commute a).eq, mul_assoc lineX a,
      ← (lineX_commute a).eq, ← mul_assoc, mul_assoc]
    exact mem_lineIdeal _
  mul_mem_right a x hx := by
    obtain ⟨b, rfl⟩ := hx
    simp only [LinearMap.mulLeft_apply, mul_assoc]
    simpa only [mul_assoc] using mem_lineIdeal (b * a)
  proj_mem n x hx := by
    obtain ⟨b, rfl⟩ := hx
    have h2 : lineX * lineX ∈ LinearMap.range (ι ℚ : ℚ →ₗ[ℚ] TensorAlgebra ℚ ℚ) ^ 2 := by
      rw [pow_two]
      exact Submodule.mul_mem_mul (LinearMap.mem_range_self _ _) (LinearMap.mem_range_self _ _)
    simp only [LinearMap.mulLeft_apply, GradedAlgebra.proj_apply]
    rw [DirectSum.coe_decompose_mul_of_left_mem _ n h2]
    split_ifs
    · exact mem_lineIdeal _
    · exact zero_mem _
  le_ker_counit := by
    rintro x ⟨b, rfl⟩
    simp [algebraMapInv]
  le_ker_ιInv := by
    rintro x ⟨b, rfl⟩
    let _ : Module ℚᵐᵒᵖ ℚ := Module.compHom _ ((RingHom.id ℚ).fromOpposite mul_comm)
    have _ : IsCentralScalar ℚ ℚ := ⟨fun r m => rfl⟩
    show (toTrivSqZeroExt (M := ℚ) (lineX * lineX * b)).snd = 0
    rw [map_mul, map_mul, toTrivSqZeroExt_ι, TrivSqZeroExt.inr_mul_inr, zero_mul,
      TrivSqZeroExt.snd_zero]
  comul_mem x hx := by
    obtain ⟨b, rfl⟩ := hx
    rw [braidedComul_eq]
    simp only [LinearMap.mulLeft_apply, map_mul, lift_ι_apply, Module.End.mul_apply]
    exact lineF_one_lineF_one_mem _

/-- Model: the ideal `(X²)` of the quantum line at `q = -1` over `ℚ` is in the class `S̃`: it is
stable under the action of `ℚ[Γ]` (`g·X² = X²`) and the coaction (`δX² = g² ⊗ X²`). -/
theorem quantumLineNegOne_isTensorAlgebraHopfIdeal :
    (YetterDrinfeldModule.quantumLineGenerator (-1 : ℚˣ)).IsTensorAlgebraHopfIdeal lineIdeal where
  toIsBraidedHopfIdeal := quantumLineNegOne_isBraidedHopfIdeal
  act_mem h x hx := by
    obtain ⟨b, rfl⟩ := hx
    simp only [LinearMap.mulLeft_apply]
    induction h using MonoidAlgebra.induction_on with
    | of g =>
        have hg : comul (R := ℚ) (MonoidAlgebra.of ℚ (Multiplicative ℤ) g) =
            MonoidAlgebra.of ℚ _ g ⊗ₜ MonoidAlgebra.of ℚ _ g := by
          simp [MonoidAlgebra.of_apply]
        rw [NicholsSanity.tensorAlgebraAct_mul_of_comul _ _ hg,
          NicholsSanity.tensorAlgebraAct_mul_of_comul _ _ hg,
          NicholsSanity.tensorAlgebraAct_ι]
        exact ι_mul_ι_mul_mem _ _ _
    | add f g hf hg => simpa only [map_add, LinearMap.add_apply] using add_mem hf hg
    | smul r f hf => simpa only [map_smul, LinearMap.smul_apply] using Submodule.smul_mem _ r hf
  coact_mem x hx := by
    obtain ⟨b, rfl⟩ := hx
    simp only [LinearMap.mulLeft_apply, map_mul, NicholsSanity.tensorAlgebraCoact_ι]
    generalize (YetterDrinfeldModule.quantumLineGenerator (-1 : ℚˣ)).tensorAlgebraCoact b = z
    simp only [YetterDrinfeldModule.quantumLineGenerator, TensorProduct.mk_apply,
      LinearMap.lTensor_tmul, Algebra.TensorProduct.tmul_mul_tmul]
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul h y =>
        rw [Algebra.TensorProduct.tmul_mul_tmul]
        exact ⟨_ ⊗ₜ ⟨_, mem_lineIdeal y⟩, rfl⟩
    | add y z hy hz => simpa only [mul_add] using add_mem hy hz

end RT.Witnesses.RingTheory.HopfAlgebra.Nichols.Basic

