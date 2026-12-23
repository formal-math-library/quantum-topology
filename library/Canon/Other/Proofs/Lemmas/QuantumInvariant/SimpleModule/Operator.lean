import Canon.Other.Proofs.Lemmas.QuantumGroup.RMatrixWordIndependence
import Canon.Other.Proofs.Lemmas.QuantumGroup.RMatrixBraiding
import Canon.Other.Proofs.Lemmas.QuantumGroup.SimpleModule.RationalForm
import Canon.Other.Proofs.Lemmas.QuantumGroup.WeylModuleOperator
import Canon.Other.Proofs.QuantumInvariant.ModuleInvariant

/-!
# The operator of a simple module

At a transcendental parameter every simple finite-dimensional module of type one has exactly one
module operator. Its twist is the weight scalar at the greatest weight; that the twist of the
inverse is the inverse is read off at the least weight.

## Main statements

* `Canon.LusztigSpecialisation.HasExtremeWeights.exists_moduleOperator`
-/

noncomputable section

open TensorProduct Finsupp

namespace Canon

/-- Operators with the same `R`, `μ`, `a` and `b` are equal. -/
lemma EnhancedYangBaxterOperator.ext_of_eq {k V : Type*} [CommRing k] [AddCommGroup V]
    [Module k V] [Module.Free k V] [Module.Finite k V] {e e' : EnhancedYangBaxterOperator k V}
    (hR : e.R = e'.R) (hμ : e.μ = e'.μ) (ha : e.a = e'.a) (hb : e.b = e'.b) : e = e' := by
  cases e
  cases e'
  subst hR hμ ha hb
  rfl

namespace LusztigSpecialisation

variable {I : Type*} [Fintype I] {D : CartanDatum I} {k : Type*} [Field k] [CharZero k] {ζ : kˣ}
  (hζ : Function.Injective (evalLaurent ζ))
  {V : Type*} [AddCommGroup V] [Module k V] [Module (LusztigSpecialisation D ζ) V]
  [IsScalarTower k (LusztigSpecialisation D ζ) V]

/-- The scalar of a positive curl on a module of greatest weight `top`. -/
def curlScalar (D : CartanDatum I) (s ζ : kˣ) (top : I → ℤ) : kˣ :=
  s ^ (D.symmetriserGcd * D.weightExponent top top : ℤ) * ζ ^ D.weightPairing top D.twoRho

section Trace

variable [FiniteDimensional k V] (X : Module.End k (V ⊗[k] V))
  (hK : ∀ γ, Commute X (squareK D hζ V γ))

omit [Fintype I] in
include hK in
/-- Against the pivot, an operator commuting with every `K γ ⊗ K γ` has a partial trace commuting
with every `K γ`. -/
lemma partialTrace_pivot_commute_K (γ : I →₀ ℤ) :
    Commute (partialTraceRight (X * (genericAction D hζ V
      (QuantumGroup.K D.twoRho)).lTensor V))
      (genericAction D hζ V (QuantumGroup.K γ)) :=
  (commute_partialTraceRight_of_commute (hK γ)
    (G' := genericAction D hζ V (QuantumGroup.K (-γ)))
    (by rw [← map_mul, QuantumGroup.K_mul_K_neg, map_one])
    ((show Commute (QuantumGroup.K γ : GenericQuantumGroup D) (QuantumGroup.K D.twoRho) from
      QuantumGroup.K_comm _ _).map _)).symm

omit [Fintype I] in
include hK in
/-- Against the pivot, an operator commuting with `Δ (F i)` and `K γ ⊗ K γ` has a partial trace
commuting with `F i`. -/
lemma partialTrace_pivot_commute_F (hD : D.IsFiniteType)
    (hF : ∀ i, Commute X (squareF D hζ V i)) (i : I) :
    Commute (partialTraceRight (X * (genericAction D hζ V
      (QuantumGroup.K D.twoRho)).lTensor V))
      (genericAction D hζ V (QuantumGroup.F i)) := by
  have hK' : ∀ γ δ : I →₀ ℤ, genericAction D hζ V (QuantumGroup.K γ) *
      genericAction D hζ V (QuantumGroup.K δ) = genericAction D hζ V (QuantumGroup.K (γ + δ)) :=
    fun γ δ => by rw [← map_mul, QuantumGroup.K_mul_K]
  have hKF : ∀ γ, genericAction D hζ V (QuantumGroup.K γ) *
      genericAction D hζ V (QuantumGroup.F i) =
      ((ζ ^ (-((D.d i : ℤ) * D.rootLattice.coroot i γ)) : kˣ) : k) •
        (genericAction D hζ V (QuantumGroup.F i) *
          genericAction D hζ V (QuantumGroup.K γ)) := fun γ => by
    rw [← map_mul, QuantumGroup.K_mul_F, genericAction_smul, map_mul, map_qVar_zpow]
  refine commute_partialTraceRight (G := genericAction D hζ V
    (QuantumGroup.K (-single i 1))) (t := ((ζ ^ (2 * (D.d i : ℤ)) : kˣ) : k))
    (G' := genericAction D hζ V (QuantumGroup.K (single i 1))) (hF i) (hK _)
    (by rw [hK', add_neg_cancel, QuantumGroup.K_zero, map_one]) ?_ ?_
  · rw [hKF, smul_smul, ← Units.val_mul, ← zpow_add, hD.coroot_twoRho,
      show 2 * (D.d i : ℤ) + -((D.d i : ℤ) * 2) = 0 by ring, zpow_zero, Units.val_one, one_smul]
  · rw [← mul_assoc (genericAction D hζ V (QuantumGroup.K (-single i 1))), hK',
      add_comm, ← hK', mul_assoc (genericAction D hζ V (QuantumGroup.K D.twoRho)), hKF,
      mul_smul_comm, smul_mul_assoc, mul_assoc, mul_assoc, hK', neg_add_cancel,
      QuantumGroup.K_zero, map_one, mul_one]
    congr 3
    rw [map_neg, D.rootLattice_coroot_single, D.a_self]
    ring

end Trace

variable {top bot : I → ℤ} {v : V} (h : HasExtremeWeights D hζ (V := V) top bot v)
  (hV : IsTypeOne D ζ V) [FiniteDimensional k V]

include h hV in
/-- The module is generated under the `F i` by singular vectors. -/
lemma HasExtremeWeights.isFGenerated : IsFGenerated D hζ V := by
  intro S htop hF
  refine eq_top_iff.2 fun y hy => ?_
  clear hy
  have hgen : y ∈ Submodule.span k (Set.range (loweringVector D hζ v)) := by
    rw [h.span_loweringVector hζ hV]; trivial
  induction hgen using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨w, rfl⟩ := hz
    induction w with
    | nil => exact htop top v h.mem h.E_eq_zero
    | cons i w ih => exact hF i _ ih
  | zero => exact zero_mem _
  | add a b _ _ ha hb => exact add_mem ha hb
  | smul c a _ ha => exact S.smul_mem c ha

include h hV in
/-- An endomorphism that commutes with the `F i` and is a scalar at the greatest vector is that
scalar. -/
lemma HasExtremeWeights.eq_smul (T : Module.End k V) {a : k}
    (hF : ∀ i, Commute T (genericAction D hζ V (QuantumGroup.F i))) (hv : T v = a • v) :
    T = a • 1 := by
  refine LinearMap.ext_on_range (h.span_loweringVector hζ hV) fun w => ?_
  induction w with
  | nil => simpa [loweringVector] using hv
  | cons i w ih =>
    have e := LinearMap.congr_fun (hF i).eq (loweringVector D hζ v w)
    simp only [Module.End.mul_apply] at e
    rw [loweringVector, e, ih]
    simp

variable {s : kˣ}

include h hV in
/-- Every `F i` kills the least weight vectors. -/
lemma HasExtremeWeights.F_apply_of_least {w : V} (hw : w ∈ weightSpace D ζ V bot) (i : I) :
    genericAction D hζ V (QuantumGroup.F i) w = 0 := by
  have hmem := genericAction_mem_weightSpace (D := D) hζ hV (x := QuantumGroup.F i)
    (ν := -single i 1) (fun j => by
      rw [QuantumGroup.K_mul_F]
      congr 3
      rw [map_neg, RootDatum.rootHom_single]
      simp [CartanDatum.rootLattice, CartanDatum.weightLattice, linearCombination_single]
      exact D.symmetrizable i j) hw
  rw [map_neg, ← sub_eq_add_neg] at hmem
  exact (Submodule.eq_bot_iff _).1
    (h.eq_bot_of_lt _ (single_nonneg.2 zero_le_one) (single_ne_zero.2 one_ne_zero)) _ hmem

include h hV in
/-- A simple module has exactly one module operator, with the curl scalar as twist. -/
theorem HasExtremeWeights.exists_moduleOperator
    (hD : D.IsFiniteType) (hs : s ^ D.weightDenominator = ζ) :
    ∃ (word : List I) (e : EnhancedYangBaxterOperator k V),
      IsModuleOperator D ζ s V word e ∧ e.a = curlScalar D s ζ top ∧
        ∀ word' o, IsModuleOperator D ζ s V word' o → o = e := by
  classical
  obtain ⟨word, hword⟩ := hD.exists_isLongestWord
  obtain ⟨R, hR, hbij, -⟩ := exists_isRMatrixAction hζ hD hs hword hV hV
  have hgen := h.isFGenerated hζ hV
  obtain ⟨hF, hK⟩ := hR.commute_square hζ hD
  let cR := (LinearEquiv.ofBijective R hbij).trans (TensorProduct.comm k V V)
  have hsymm : ∀ {T : Module.End k (V ⊗[k] V)}, Commute cR.toLinearMap T →
      Commute cR.symm.toLinearMap T := fun {T} hT => by
    refine LinearMap.ext fun u => cR.injective ?_
    have := LinearMap.congr_fun hT.eq (cR.symm u)
    simp only [Module.End.mul_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply] at this ⊢
    exact this.symm
  let P : V ≃ₗ[k] V := LinearEquiv.ofBijective
    (genericAction D hζ V (QuantumGroup.K D.twoRho))
    ⟨genericAction_K_injective hζ _, LinearMap.surjective_of_injective
      (genericAction_K_injective hζ _)⟩
  have hP : ∀ u, P u = pivotalElement D ζ • u := fun u => genericAction_K hζ _ u
  -- the partial trace at the greatest vector
  have hT : partialTraceRight (cR.toLinearMap * P.toLinearMap.lTensor V) =
      (curlScalar D s ζ top : k) • (1 : Module.End k V) := by
    refine h.eq_smul hζ hV _ (partialTrace_pivot_commute_F hζ cR.toLinearMap hK hD hF) ?_
    rw [show P.toLinearMap = genericAction D hζ V (QuantumGroup.K D.twoRho) from rfl,
      partialTraceRight_apply_of_diagonal hζ hV h.mem
      (fun ν => ((s ^ (D.symmetriserGcd * D.weightExponent top ν : ℤ) : kˣ) : k))
      fun ν z hz => by
        show cR _ = _
        simp only [cR, LinearEquiv.trans_apply, LinearEquiv.ofBijective_apply,
          hR.apply_of_highest hζ hD h.mem h.E_eq_zero hz, map_smul, TensorProduct.comm_tmul],
      curlScalar, mul_comm, Units.val_mul]
  -- and of the inverse, at a least vector
  obtain ⟨w, hw, hw0⟩ := (Submodule.ne_bot_iff _).1 h.bot_ne_bot
  have hT' : partialTraceRight (cR.symm.toLinearMap * P.toLinearMap.lTensor V) =
      (((curlScalar D s ζ top)⁻¹ : kˣ) : k) • (1 : Module.End k V) := by
    set T := partialTraceRight (cR.symm.toLinearMap * P.toLinearMap.lTensor V)
    obtain ⟨a, ha⟩ : ∃ a, a • v = T v := by
      refine Submodule.mem_span_singleton.1 (h.mem_span _ (mem_weightSpace_of_K_smul hζ hV
        fun i => ?_))
      have e := LinearMap.congr_fun (partialTrace_pivot_commute_K hζ cR.symm.toLinearMap
        (fun γ => hsymm (hK γ)) (single i 1)).eq v
      simp only [Module.End.mul_apply] at e
      rw [genericAction_K_apply hζ h.mem, map_smul, genericAction_K] at e
      refine e.symm.trans ?_
      rw [D.weightPairing_single, one_mul, zpow_mul, zpow_natCast]
      rfl
    have hTs : T = a • 1 := h.eq_smul hζ hV _ (partialTrace_pivot_commute_F hζ _
      (fun γ => hsymm (hK γ)) hD fun i => hsymm (hF i)) ha.symm
    rw [hTs]
    congr 1
    have hTw : T w = (((curlScalar D s ζ top)⁻¹ : kˣ) : k) • w := by
      show partialTraceRight (cR.symm.toLinearMap *
        (genericAction D hζ V (QuantumGroup.K D.twoRho)).lTensor V) w = _
      rw [partialTraceRight_apply_of_diagonal hζ hV hw
        (fun ν => ((s ^ (-(D.symmetriserGcd * D.weightExponent bot ν)) : kˣ) : k))
        fun ν z hz => by
          show cR.symm _ = _
          rw [LinearEquiv.symm_apply_eq, map_smul]
          simp only [cR, LinearEquiv.trans_apply, LinearEquiv.ofBijective_apply,
            hR.apply_of_lowest hζ hD hz hw (h.F_apply_of_least hζ hV hw), map_smul,
            TensorProduct.comm_tmul, smul_smul]
          rw [← Units.val_mul, ← zpow_add, D.weightExponent_comm ν, neg_add_cancel, zpow_zero,
            Units.val_one, one_smul],
        h.pairing_bot, curlScalar, ← h.exponent_bot, mul_inv_rev, ← zpow_neg, ← zpow_neg,
        Units.val_mul]
    rw [hTs, LinearMap.smul_apply, Module.End.one_apply] at hTw
    exact smul_left_injective k hw0 hTw
  let e : EnhancedYangBaxterOperator k V :=
    { R := cR, μ := P, a := curlScalar D s ζ top, b := 1
      yangBaxter := hR.yangBaxter hζ hD hgen
      commute_map := hK D.twoRho
      partialTrace_R := by rw [mul_one]; exact hT
      partialTrace_R_symm := by rw [mul_one]; exact hT' }
  refine ⟨word, e, ⟨⟨R, hR, rfl⟩, hP, rfl⟩, rfl, fun word' o ⟨⟨R', hR', ho⟩, hμ, hb'⟩ => ?_⟩
  obtain rfl := hR'.eq_of_isFiniteType hD hR
  have hoR : o.R = cR := LinearEquiv.toLinearMap_injective ho
  have hoμ : o.μ = P := LinearEquiv.ext fun u => (hμ u).trans (hP u).symm
  refine EnhancedYangBaxterOperator.ext_of_eq hoR hoμ (Units.ext ?_) hb'
  have e1 := o.partialTrace_R
  rw [hoR, hoμ, hb', mul_one, ← Module.End.mul_eq_comp, hT] at e1
  exact (smul_left_injective k h.ne_zero (LinearMap.congr_fun e1 v)).symm

end LusztigSpecialisation

end Canon

end
