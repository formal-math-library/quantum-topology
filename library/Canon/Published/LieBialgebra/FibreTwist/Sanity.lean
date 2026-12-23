import Canon.Lemmas.Links.LieBialgebra.FibreFunctorNatural
import Canon.Lemmas.Links.LieBialgebra.Quasitriangular
import Canon.Published.LieBialgebra.FibreFunctor.Sanity
import Canon.Published.LieBialgebra.FibreTwist
import Canon.Published.LieBialgebra.Quasitriangular.Sanity

/-!
# Tests for the twist of a quasitriangular Lie bialgebra

* On all modules of the Lie algebra the tensor structure of the fibre functor is the multiplication
  by the twist.
* The twist begins with `1 + (ħ / 2) rᵒᵖ`. So the comultiplication `x ↦ F Δ(x) F⁻¹` quantizes the
  cobracket.
* An example with a twist that is not `1`.
-/

namespace Published.LieBialgebra.FibreTwistSanity

open DrinfeldYetterModule TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing

attribute [local instance] envelopingLieRingModule envelopingLieModule

variable {R L V W : Type*} [CommRing R] [Algebra ℚ R] [LieRing L] [LieAlgebra R L]
  {B : LieBialgebra R L} {r : L ⊗[R] L} [AddCommGroup V] [Module R V] [LieRingModule L V]
  [LieModule R L V] [AddCommGroup W] [Module R W] [LieRingModule L W] [LieModule R L W]
  {Φ : GradedCompletion (FreeAlgebra.gradedPart R (Fin 2))}

/-- **The tensor structure of the fibre functor is the multiplication by the twist** on the tensor
product of two modules of the Lie algebra. -/
theorem fibreTensor_tmul (Φ : GradedCompletion (FreeAlgebra.gradedPart R (Fin 2)))
    (h : B.IsQuasitriangular r) (n : ℕ) (v : V) (w : W) :
    fibreTensor Φ (ofQuasitriangular h V) (ofQuasitriangular h W) n (v ⊗ₜ w) =
      TensorProduct.map
        (LinearMap.applyₗ v ∘ₗ
          (UniversalEnvelopingAlgebra.lift R (LieModule.toEnd R L V)).toLinearMap)
        (LinearMap.applyₗ w ∘ₗ
          (UniversalEnvelopingAlgebra.lift R (LieModule.toEnd R L W)).toLinearMap)
        (PowerSeries.coeff n (fibreTwist Φ h)) := by
  have hV := (QuasitriangularSanity.isHom_iff h (LinearMap.applyₗ v ∘ₗ
    (UniversalEnvelopingAlgebra.lift R (LieModule.toEnd R L V)).toLinearMap)).2 fun x u => by
      rw [EnvelopingModuleTest.lie_eq_mul, LinearMap.comp_apply, AlgHom.toLinearMap_apply, map_mul,
        UniversalEnvelopingAlgebra.lift_ι_apply]
      rfl
  have hW := (QuasitriangularSanity.isHom_iff h (LinearMap.applyₗ w ∘ₗ
    (UniversalEnvelopingAlgebra.lift R (LieModule.toEnd R L W)).toLinearMap)).2 fun x u => by
      rw [EnvelopingModuleTest.lie_eq_mul, LinearMap.comp_apply, AlgHom.toLinearMap_apply, map_mul,
        UniversalEnvelopingAlgebra.lift_ι_apply]
      rfl
  rw [fibreTwist, PowerSeries.coeff_mk, map_fibreTensor Φ hV hW]
  simp

/-- The twist begins with `1`, so that it is invertible. -/
theorem coeff_zero_fibreTwist {μ : R} (hΦ : Associator.IsDrinfeldAssociator μ Φ)
    (h : B.IsQuasitriangular r) : PowerSeries.coeff 0 (fibreTwist Φ h) = 1 := by
  rw [fibreTwist, PowerSeries.coeff_mk, (FibreFunctorSanity.fibreTensor_zero_and_one _ _ hΦ 1 1).1]
  rfl

/-- The term of index `1` of the twist is half of `rᵒᵖ`. -/
theorem coeff_one_fibreTwist {μ : R} (hΦ : Associator.IsDrinfeldAssociator μ Φ)
    (h : B.IsQuasitriangular r) : PowerSeries.coeff 1 (fibreTwist Φ h) =
      algebraMap ℚ R 2⁻¹ • TensorProduct.map (UniversalEnvelopingAlgebra.ι R : L →ₗ⁅R⁆ _).toLinearMap
        (UniversalEnvelopingAlgebra.ι R : L →ₗ⁅R⁆ _).toLinearMap (TensorProduct.comm R L L r) := by
  rw [fibreTwist, PowerSeries.coeff_mk, (FibreFunctorSanity.fibreTensor_zero_and_one _ _ hΦ 1 1).2]
  obtain ⟨n, a, b, rfl⟩ := TensorProduct.exists_sum_tmul_eq r
  rw [QuasitriangularSanity.coaction_sum]
  simp [actionMap, sum_tmul, EnvelopingModuleTest.lie_eq_mul, -UniversalEnvelopingAlgebra.ι_apply]

/-- **The twist quantizes the cobracket**: with the comultiplication `Δ' x = F Δ(x) F⁻¹`, the term of
index `1` of `Δ' x` minus its opposite is the cobracket of `x`. -/
theorem comul_sub_comm {μ : R} (hΦ : Associator.IsDrinfeldAssociator μ Φ)
    (h : B.IsQuasitriangular r)
    {G : PowerSeries (UniversalEnvelopingAlgebra R L ⊗[R] UniversalEnvelopingAlgebra R L)}
    (hG : fibreTwist Φ h * G = 1) (x : L) :
    PowerSeries.coeff 1 (fibreTwist Φ h * PowerSeries.C
          (UniversalEnvelopingAlgebra.ι R x ⊗ₜ 1 + 1 ⊗ₜ UniversalEnvelopingAlgebra.ι R x) * G) -
        TensorProduct.comm R _ _ (PowerSeries.coeff 1 (fibreTwist Φ h * PowerSeries.C
          (UniversalEnvelopingAlgebra.ι R x ⊗ₜ 1 + 1 ⊗ₜ UniversalEnvelopingAlgebra.ι R x) * G)) =
      TensorProduct.map (UniversalEnvelopingAlgebra.ι R : L →ₗ⁅R⁆ _).toLinearMap
        (UniversalEnvelopingAlgebra.ι R : L →ₗ⁅R⁆ _).toLinearMap (B.cobracket x) := by
  set D := UniversalEnvelopingAlgebra.ι R x ⊗ₜ[R] (1 : UniversalEnvelopingAlgebra R L) +
    1 ⊗ₜ UniversalEnvelopingAlgebra.ι R x with hD
  set I := TensorProduct.map (UniversalEnvelopingAlgebra.ι R : L →ₗ⁅R⁆ _).toLinearMap
    (UniversalEnvelopingAlgebra.ι R : L →ₗ⁅R⁆ _).toLinearMap with hI
  have hc (a b : PowerSeries (UniversalEnvelopingAlgebra R L ⊗[R] UniversalEnvelopingAlgebra R L)) :
      PowerSeries.coeff 1 (a * b) = PowerSeries.coeff 0 a * PowerSeries.coeff 1 b +
        PowerSeries.coeff 1 a * PowerSeries.coeff 0 b := by
    rw [PowerSeries.coeff_mul, Finset.Nat.antidiagonal_succ]
    simp
  have h₀ : PowerSeries.coeff 0 G = 1 := by
    have := congrArg (PowerSeries.coeff 0) hG
    simpa [PowerSeries.coeff_mul, coeff_zero_fibreTwist hΦ, -PowerSeries.coeff_zero_eq_constantCoeff]
      using this
  have h₁ : PowerSeries.coeff 1 G = -PowerSeries.coeff 1 (fibreTwist Φ h) := by
    have := congrArg (PowerSeries.coeff 1) hG
    rw [hc, h₀, coeff_zero_fibreTwist hΦ, one_mul, mul_one, PowerSeries.coeff_one,
      if_neg one_ne_zero] at this
    exact eq_neg_of_add_eq_zero_left this
  have h₂ : PowerSeries.coeff 1 (fibreTwist Φ h * PowerSeries.C D * G) =
      PowerSeries.coeff 1 (fibreTwist Φ h) * D - D * PowerSeries.coeff 1 (fibreTwist Φ h) := by
    rw [hc, PowerSeries.coeff_mul_C, PowerSeries.coeff_mul_C, h₀, h₁, coeff_zero_fibreTwist hΦ,
      one_mul, mul_one, mul_neg, neg_add_eq_sub]
  have h₃ (s : L ⊗[R] L) : I s * D - D * I s = -I ⁅x, s⁆ := by
    induction s with
    | zero => simp
    | add s t hs ht => rw [map_add, lie_add, map_add, neg_add, ← hs, ← ht]; noncomm_ring
    | tmul a b =>
      simp only [hD, hI, map_tmul, TensorProduct.LieModule.lie_tmul_right, map_add, mul_add, add_mul,
        Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul, LieHom.coe_toLinearMap,
        LieHom.map_lie, LieRing.of_associative_ring_bracket, sub_tmul, tmul_sub]
      abel
  have h₄ (s : L ⊗[R] L) : TensorProduct.comm R _ _ (I s) = I (TensorProduct.comm R L L s) := by
    induction s with
    | zero => simp
    | add s t hs ht => rw [map_add, map_add, hs, ht, map_add, map_add]
    | tmul a b => rfl
  have h₅ : PowerSeries.coeff 1 (fibreTwist Φ h * PowerSeries.C D * G) =
      algebraMap ℚ R 2⁻¹ • I (B.cobracket x) := by
    rw [h₂, coeff_one_fibreTwist hΦ, smul_mul_assoc, mul_smul_comm, ← smul_sub, h₃, ← map_neg, ← lie_neg,
      ← LieAlgebra.coboundaryCobracket_apply R, ← (Links.LieBialgebra.isQuasitriangular_neg_comm h).1]
  rw [h₅, map_smul, h₄, LieBialgebra.comm_cobracket_eq_neg, map_neg, smul_neg, sub_neg_eq_add,
    ← add_smul, ← map_add]
  norm_num

/-- Over the rational numbers the twist begins with `1 + (ħ / 2) rᵒᵖ`. -/
theorem coeff_one_fibreTwist_rat {L : Type} [LieRing L] [LieAlgebra ℚ L] {B : LieBialgebra ℚ L}
    {r : L ⊗[ℚ] L} {Φ : GradedCompletion (FreeAlgebra.gradedPart ℚ (Fin 2))}
    (hΦ : Associator.IsDrinfeldAssociator (1 : ℚ) Φ) (h : B.IsQuasitriangular r) :
    PowerSeries.coeff 1 (fibreTwist Φ h) =
      (1 / 2 : ℚ) • TensorProduct.map (UniversalEnvelopingAlgebra.ι ℚ : L →ₗ⁅ℚ⁆ _).toLinearMap
        (UniversalEnvelopingAlgebra.ι ℚ : L →ₗ⁅ℚ⁆ _).toLinearMap (TensorProduct.comm ℚ L L r) := by
  rw [coeff_one_fibreTwist hΦ]
  norm_num

/-- For the endomorphisms of the line, with the zero cobracket and `r = 1 ⊗ 1`, the twist is
not `1`. -/
theorem fibreTwist_ne_one {Φ : GradedCompletion (FreeAlgebra.gradedPart ℚ (Fin 2))}
    (hΦ : Associator.IsDrinfeldAssociator (1 : ℚ) Φ) :
    fibreTwist Φ QuasitriangularSanity.isQuasitriangular_one ≠ 1 := by
  intro h₁
  have h₂ := congrArg (PowerSeries.coeff 1) h₁
  rw [coeff_one_fibreTwist_rat hΦ, PowerSeries.coeff_one, if_neg one_ne_zero] at h₂
  have h₃ := congrArg (TensorProduct.map
    (UniversalEnvelopingAlgebra.lift ℚ (LieHom.id : Module.End ℚ ℚ →ₗ⁅ℚ⁆ Module.End ℚ ℚ)).toLinearMap
    (UniversalEnvelopingAlgebra.lift ℚ (LieHom.id : Module.End ℚ ℚ →ₗ⁅ℚ⁆ Module.End ℚ ℚ)).toLinearMap)
    h₂
  have h₄ := congrArg (LinearMap.mul' ℚ (Module.End ℚ ℚ)) h₃
  simp [UniversalEnvelopingAlgebra.lift_ι_apply, -UniversalEnvelopingAlgebra.ι_apply] at h₄

end Published.LieBialgebra.FibreTwistSanity
