import Canon.Lemmas.QuantumGroup.GTL.InverseUnit
import Canon.Lemmas.QuantumGroup.GTL.Tensor.ModuleTensor
import Canon.Lemmas.QuantumGroup.Yangian.EvalTensorSlTwo
import Canon.Lemmas.QuantumGroup.Yangian.TrivialActions
import Canon.Lemmas.QuantumGroup.Yangian.TwoFactors
import Canon.QuantumGroup.Yangian.DrinfeldTensor

/-!
# Tests of the deformed Drinfeld tensor product

Over the Yangian of `sl(2)`: a tensor product of two evaluation modules at `ħ = 3` with the shift
`-1`; outside the domain the formulas alone do not make a tensor product; a module does not change up
to the shift when it is tensored with the trivial line; the product is determined by the
identification; another shift gives another module; a product is non-congruent at a shift that is a
difference of poles up to an integer.

Over that of `sl(2) × sl(2)`: a pole of one node on the first factor may not meet a pole of the
other node on the second.
-/

noncomputable section

open Filter Topology TensorProduct
open scoped ModuleCat

namespace QuantumGroup.YangianDrinfeldTensorSanity

open Yangian YangianTrivial YangianEvalSlTwo YangianEvalTensor

/-- The shifted operators of a geometric sequence: the pole moves from `a` to `a + s`. -/
theorem shiftedOp_pow_smul {M : Type} [AddCommGroup M] [Module ℂ M] (a s : ℂ) (v : M) (r : ℕ) :
    shiftedOp (fun k => a ^ k • v) s r = (a + s) ^ r • v := by
  rw [shiftedOp, add_pow, Finset.sum_smul]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [smul_smul]
  ring_nf

/-- **The poles of an evaluation module**: `a` of `ξ(u)` and `x^±(u)`, and `a ± ħ` of `ξ(u)⁻¹`. -/
theorem poleSet_eval {h a : ℂ} (h0 : h ≠ 0) :
    poleSet CartanDatum.slTwo h (Eval h a) = {a, a + h, a - h} := by
  have : FiniteDimensional ℂ (Eval h a) := inferInstanceAs (FiniteDimensional ℂ (Fin 2 → ℂ))
  have hx : ∀ b, xPoles CartanDatum.slTwo h (Eval h a) b 0 = {a} := fun b => by
    rw [xPoles, RationalSeries.poles_const_smul h0, poles_xOp]
  have hxi : xiPoles CartanDatum.slTwo h (Eval h a) 0 = {a} := by
    rw [xiPoles, RationalSeries.poles_const_smul h0,
      show xiOp CartanDatum.slTwo h (Eval h a) 0 = _ from funext fun r => xiOp_eval r]
    exact RationalSeries.poles_pow_smul a (evalEnd_ne_zero 0 0 (by simp))
  have hinv : ∀ u ≠ a,
      (u ∈ RationalSeries.poles (xiInvOp CartanDatum.slTwo h (Eval h a) 0) ↔
        u = a + h ∨ u = a - h) := fun u hu => by
    rw [← not_iff_not, ← GTL.isUnit_xiField_iff_notMem_poles h0 0 (by simp [hxi, hu]),
      xiField_eval hu, ← map_smul, ← map_one (evalEnd h a), ← map_add,
      MulEquiv.isUnit_map, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, Matrix.det_fin_two]
    have hz : u - a ≠ 0 := sub_ne_zero.2 hu
    have e : (1 + h * (u - a)⁻¹) * (1 - h * (u - a)⁻¹) =
        (u - a + h) * (u - a - h) / (u - a) ^ 2 := by field_simp
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul, mul_one, mul_zero,
      mul_neg, one_ne_zero, zero_ne_one, if_true, if_false, add_zero, sub_zero, ← sub_eq_add_neg, e]
    simp [hz, sub_eq_zero, add_eq_zero_iff_eq_neg]
    constructor <;> intro hh <;> constructor <;> intro e <;> first
      | exact hh.1 (by linear_combination e)
      | exact hh.2 (by linear_combination e)
  ext u
  simp only [poleSet, Set.mem_iUnion, Set.mem_union, hxi, hx, Unique.exists_iff, Fin.default_eq_zero,
    exists_const, Set.mem_singleton_iff, Set.mem_insert_iff]
  by_cases hu : u = a
  · simp [hu]
  · simp [hu, hinv u hu]

/-- **Example.** The product of the evaluation modules at `3` and `1` with the shift `-1`, for every
`ħ` at which it is in the source's setting. -/
theorem isDrinfeldTensor_ident (h : ℂ)
    (hd : Disjoint ((· + (-1 : ℂ)) '' poleSet CartanDatum.slTwo h (Eval h 3))
      (poleSet CartanDatum.slTwo h (Eval h 1))) :
    IsDrinfeldTensor CartanDatum.slTwo h (-1) (ident (h := h)) where
  finiteDimensional := ⟨inferInstanceAs (FiniteDimensional ℂ (Fin 2 → ℂ)),
    inferInstanceAs (FiniteDimensional ℂ (Fin 2 → ℂ))⟩
  disjoint_poleSet := hd
  xi_apply i r v w := by
    obtain rfl := Subsingleton.elim i 0
    refine ident.symm.injective ?_
    have hW : ∀ k, xi CartanDatum.slTwo h 0 k • w = evalEnd h 1 !![1, 0; 0, -1] w := fun k => by
      change xiOp CartanDatum.slTwo h (Eval h 1) 0 k w = _
      simp [xiOp_eval]
    have hV : ∀ k, shiftedOp (xiOp CartanDatum.slTwo h (Eval h 3) 0) (-1) k =
        (2 : ℂ) ^ k • evalEnd h 3 !![1, 0; 0, -1] := fun k => by
      rw [show xiOp CartanDatum.slTwo h (Eval h 3) 0 = _ from funext fun m => xiOp_eval m,
        shiftedOp_pow_smul]
      norm_num
    rw [ident_symm_xi, LinearEquiv.symm_apply_apply]
    simp only [hW, hV, LinearMap.smul_apply, ← smul_tmul', ← Finset.sum_smul, smul_smul]
    rw [geom_sum_eq (by norm_num)]
    congr 2
    ring
  xPlus_apply i r φ ψ v w := by
    obtain rfl := Subsingleton.elim i 0
    let f : ℂ → ℂ := fun z => z ^ r *
      (φ v + h * (z - 2)⁻¹ * φ (evalEnd h 3 !![1, 0; 0, -1] v)) * ψ (unitOp h 1 true w)
    have hf : DifferentiableOn ℂ f (Metric.ball 1 1) := fun z hz =>
      DifferentiableAt.differentiableWithinAt <| by
        have : z - 2 ≠ 0 := fun e => by
          rw [sub_eq_zero] at e
          rw [e, Metric.mem_ball, dist_eq_norm] at hz
          norm_num at hz
        fun_prop (disch := exact this)
    filter_upwards [Complex.eventually_residue_eq one_pos hf (g := fun z => z ^ r *
        φ (xiField CartanDatum.slTwo h (Eval h 3) 0 (z - (-1)) v) *
        ψ (RationalSeries.value (xOp CartanDatum.slTwo h (Eval h 1) true 0) z w))
      fun z hz hz1 => by
        have : z - (-1) ≠ 3 := fun e => by
          rw [show z = 2 by linear_combination e, Metric.mem_ball, dist_eq_norm] at hz
          norm_num at hz
        rw [xiField_eval this, value_xOp true hz1]
        simp only [f, LinearMap.add_apply, LinearMap.smul_apply, Module.End.one_apply, map_add,
          map_smul, smul_eq_mul, show z - (-1) - 3 = z - 2 by ring]
        ring] with ε hε
    rw [poles_xOp, finsum_mem_singleton, hε, ident_symm_xPlus,
      show xOp CartanDatum.slTwo h (Eval h 3) true 0 = _ from funext fun m => xOp_eval true m,
      shiftedOp_pow_smul]
    have hP : evalEnd h 3 !![1 - h, 0; 0, 1 + h] v = v - h • evalEnd h 3 !![1, 0; 0, -1] v := by
      rw [show (!![1 - h, 0; 0, 1 + h] : Matrix (Fin 2) (Fin 2) ℂ) = 1 - h • !![1, 0; 0, -1] by
        ext a b; fin_cases a <;> fin_cases b <;> simp [sub_eq_add_neg], map_sub, map_smul, map_one]
      rfl
    simp [f, hP, unitOp, dualDistrib_apply]
    norm_num
    ring
  xMinus_apply i r φ ψ v w := by
    obtain rfl := Subsingleton.elim i 0
    let f : ℂ → ℂ := fun z => z ^ r * φ (unitOp h 3 false v) *
      (ψ w + h * (z - 1)⁻¹ * ψ (evalEnd h 1 !![1, 0; 0, -1] w))
    have hf : DifferentiableOn ℂ f (Metric.ball 2 1) := fun z hz =>
      DifferentiableAt.differentiableWithinAt <| by
        have : z - 1 ≠ 0 := fun e => by
          rw [sub_eq_zero] at e
          rw [e, Metric.mem_ball, dist_eq_norm] at hz
          norm_num at hz
        fun_prop (disch := exact this)
    filter_upwards [Complex.eventually_residue_eq one_pos hf (g := fun z => z ^ r *
        φ (RationalSeries.value (xOp CartanDatum.slTwo h (Eval h 3) false 0) (z - (-1)) v) *
        ψ (xiField CartanDatum.slTwo h (Eval h 1) 0 z w))
      fun z hz hz2 => by
        have h1 : z ≠ 1 := fun e => by
          rw [e, Metric.mem_ball, dist_eq_norm] at hz
          norm_num at hz
        have h2 : z - (-1) ≠ 3 := fun e => hz2 (by linear_combination e)
        rw [xiField_eval h1, value_xOp false h2]
        simp only [f, LinearMap.add_apply, LinearMap.smul_apply, Module.End.one_apply, map_add,
          map_smul, smul_eq_mul, show z - (-1) - 3 = z - 2 by ring]
        ring] with ε hε
    rw [poles_xOp, finsum_mem_singleton, show (3 : ℂ) + -1 = 2 by norm_num, hε, ident_symm_xMinus,
      show x CartanDatum.slTwo h false 0 r • w =
        xOp CartanDatum.slTwo h (Eval h 1) false 0 r w from rfl, xOp_eval]
    have hQ : evalEnd h 1 !![1 + h, 0; 0, 1 - h] w = w + h • evalEnd h 1 !![1, 0; 0, -1] w := by
      rw [show (!![1 + h, 0; 0, 1 - h] : Matrix (Fin 2) (Fin 2) ℂ) = 1 + h • !![1, 0; 0, -1] by
        ext a b; fin_cases a <;> fin_cases b <;> simp [sub_eq_add_neg], map_add, map_smul, map_one]
      rfl
    simp [f, hQ, unitOp, dualDistrib_apply]
    norm_num
    ring

/-- **Example.** The product of the evaluation modules at `3` and `1` with the shift `-1` and
`ħ = 3`: the poles `{2, -1, 5}` and `{1, -2, 4}` are disjoint. -/
theorem isDrinfeldTensor_evalTensor :
    IsDrinfeldTensor CartanDatum.slTwo 3 (-1) (ident (h := 3)) :=
  isDrinfeldTensor_ident 3 <| by
    rw [poleSet_eval (by norm_num), poleSet_eval (by norm_num)]
    norm_num [Set.image_insert_eq]

/-- **Non-example.** For `ħ = 1` the same formulas hold, but the pole `3 - ħ` of `ξ(u)⁻¹` on the
first factor moves to the pole `1` of the second: this is no deformed tensor product. -/
theorem not_isDrinfeldTensor_evalTensor_overlap :
    ¬ IsDrinfeldTensor CartanDatum.slTwo 1 (-1) (ident (h := 1)) := fun h => by
  have hd := h.disjoint_poleSet
  rw [poleSet_eval one_ne_zero, poleSet_eval one_ne_zero] at hd
  norm_num [Set.image_insert_eq] at hd

/-- **Non-example.** On the evaluation modules at `0` of the two factors of `𝔰𝔩₂ × 𝔰𝔩₂` the currents
of different nodes have the pole `0`: without a shift they have no deformed tensor product. -/
theorem not_isDrinfeldTensor_factor {U : Type} [AddCommGroup U] [Module ℂ U]
    [Module (Yangian CartanDatum.typeA1A1 Complex.I) U]
    [IsScalarTower ℂ (Yangian CartanDatum.typeA1A1 Complex.I) U]
    (e : Factor 0 ⊗[ℂ] Factor 1 ≃ₗ[ℂ] U) :
    ¬ IsDrinfeldTensor CartanDatum.typeA1A1 Complex.I 0 e := fun h => by
  have hp : ∀ i : Fin 2, (0 : ℂ) ∈ poleSet CartanDatum.typeA1A1 Complex.I (Factor i) := fun i => by
    refine Set.mem_iUnion.2 ⟨i, Or.inr (Set.mem_iUnion.2 ⟨true, ?_⟩)⟩
    rw [xPoles, RationalSeries.poles_const_smul Complex.I_ne_zero, poles_xOp_factor_self]
    rfl
  exact Set.disjoint_left.1 h.disjoint_poleSet ⟨0, hp 0, add_zero 0⟩ (hp 1)

/-- **Non-example.** The polynomials with the zero action, whose tensor square has the zero action
too, are infinite-dimensional: this is no deformed tensor product. -/
theorem not_isDrinfeldTensor_polynomial (s : ℂ) :
    ¬ IsDrinfeldTensor (V := RepModule (zeroAction (Polynomial ℂ)))
      (W := RepModule (zeroAction (Polynomial ℂ))) CartanDatum.slTwo Complex.I s
      (RepModule.of (zeroAction (RepModule (zeroAction (Polynomial ℂ)) ⊗[ℂ]
        RepModule (zeroAction (Polynomial ℂ))))) := fun h => by
  have : FiniteDimensional ℂ (Polynomial ℂ) := h.finiteDimensional.1
  exact Polynomial.not_finite this

/-- **Non-example.** The polynomials with the zero action are no second factor either when the first
factor is a line. -/
theorem not_isDrinfeldTensor_line_polynomial (s : ℂ) :
    ¬ IsDrinfeldTensor (V := RepModule (zeroAction ℂ)) (W := RepModule (zeroAction (Polynomial ℂ)))
      CartanDatum.slTwo Complex.I s (RepModule.of (zeroAction (RepModule (zeroAction ℂ) ⊗[ℂ]
        RepModule (zeroAction (Polynomial ℂ))))) := fun h => by
  have : FiniteDimensional ℂ (Polynomial ℂ) := h.finiteDimensional.2
  exact Polynomial.not_finite this

/-- **Non-example.** Nor are they a first factor when the second is a line. -/
theorem not_isDrinfeldTensor_polynomial_line (s : ℂ) :
    ¬ IsDrinfeldTensor (V := RepModule (zeroAction (Polynomial ℂ))) (W := RepModule (zeroAction ℂ))
      CartanDatum.slTwo Complex.I s (RepModule.of (zeroAction (RepModule
        (zeroAction (Polynomial ℂ)) ⊗[ℂ] RepModule (zeroAction ℂ)))) := fun h => by
  have : FiniteDimensional ℂ (Polynomial ℂ) := h.finiteDimensional.1
  exact Polynomial.not_finite this

/-- **Non-example.** The same module is not the product with the shift `0`. -/
theorem not_isDrinfeldTensor_evalTensor_zero :
    ¬ IsDrinfeldTensor CartanDatum.slTwo 3 0 (ident (h := 3)) := by
  intro h
  let φ : Module.Dual ℂ (Eval 3 3) := (LinearMap.proj 0 : (Fin 2 → ℂ) →ₗ[ℂ] ℂ)
  let ψ : Module.Dual ℂ (Eval 3 1) := (LinearMap.proj 0 : (Fin 2 → ℂ) →ₗ[ℂ] ℂ)
  have h1 := congrArg (fun z => dualDistrib ℂ (Eval 3 3) (Eval 3 1) (φ ⊗ₜ ψ) (ident.symm z))
    (h.xi_apply 0 1 (topVector 3 3) (topVector 3 1))
  have hW : ∀ k, xi CartanDatum.slTwo 3 0 k • topVector 3 1 =
      evalEnd 3 1 !![1, 0; 0, -1] (topVector 3 1) := fun k => by
    change xiOp CartanDatum.slTwo 3 (Eval 3 1) 0 k _ = _
    simp [xiOp_eval]
  simp only [ident_symm_xi, LinearEquiv.symm_apply_apply, hW] at h1
  simp [shiftedOp, xiOp_eval, Finset.sum_range_succ, dualDistrib_apply] at h1
  have e₁ : φ (evalEnd 3 3 !![1, 0; 0, -1] (topVector 3 3)) = 1 := by
    change Matrix.mulVec !![(1 : ℂ), 0; 0, -1] ![1, 0] 0 = 1
    simp [Matrix.mulVec, dotProduct]
  have e₂ : ψ (evalEnd 3 1 !![1, 0; 0, -1] (topVector 3 1)) = 1 := by
    change Matrix.mulVec !![(1 : ℂ), 0; 0, -1] ![1, 0] 0 = 1
    simp [Matrix.mulVec, dotProduct]
  rw [show φ (topVector 3 3) = 1 from rfl, show ψ (topVector 3 1) = 1 from rfl, e₁, e₂] at h1
  norm_num at h1

open scoped Pointwise in
/-- **Example.** The product of the evaluation module at `0` with itself and the shift `ħ + 1` is
non-congruent, although `ħ + 1` is a difference of poles up to an integer: `ħ` is a pole of `ξ(u)⁻¹`
alone. -/
theorem exists_isNonCongruentModule_evalTensor {h : ℂ} (hh : ∀ r : ℚ, h ≠ r) :
    h + 1 ∈ poleSet CartanDatum.slTwo h (Eval h 0) - poleSet CartanDatum.slTwo h (Eval h 0) +
      Set.range ((↑) : ℤ → ℂ) ∧
    ∃ ρ : Yangian CartanDatum.slTwo h →ₐ[ℂ] Module.End ℂ (Eval h 0 ⊗[ℂ] Eval h 0),
      IsDrinfeldTensor CartanDatum.slTwo h (h + 1) (RepModule.of ρ) ∧
        IsNonCongruentModule CartanDatum.slTwo h (RepModule ρ) := by
  have h0 : h ≠ 0 := by simpa using hh 0
  have : FiniteDimensional ℂ (Eval h 0) := inferInstanceAs (FiniteDimensional ℂ (Fin 2 → ℂ))
  obtain ⟨P, K, hP, hP0⟩ := GTL.exists_isPoleBound_xiPoles (C := CartanDatum.slTwo) h0 (Eval h 0)
  have hP0 : ∀ i, ∀ p ∈ P i, p = 0 := fun i p hp => by
    have := hP0 i hp
    obtain rfl := Subsingleton.elim i 0
    rwa [xiPoles, RationalSeries.poles_const_smul h0,
      show xiOp CartanDatum.slTwo h (Eval h 0) 0 = _ from funext fun r => xiOp_eval r,
      RationalSeries.poles_pow_smul 0 (evalEnd_ne_zero 0 0 (by simp))] at this
  have hne : ∀ a b : ℤ, a ≠ 0 → (a : ℂ) * h + b ≠ 0 := fun a b ha e => hh (-b / a) (by
    have : (a : ℂ) ≠ 0 := by exact_mod_cast ha
    push_cast
    field_simp
    linear_combination e)
  have hs : GTL.IsGenericShift P P (h + 1) := fun i j p hp hq => by
    have := hP0 j _ hq
    rw [hP0 i p hp] at this
    exact hne 1 1 one_ne_zero (by push_cast; linear_combination this)
  refine ⟨⟨h, ⟨h, ?_, 0, ?_, sub_zero h⟩, 1, ⟨1, by simp⟩, rfl⟩, GTL.tensorAction h0 hP hP hs,
    (GTL.isDrinfeldTensor_iff h0 hP hP hs _).2 ⟨?_, fun _ _ => rfl⟩,
    Module.Finite.equiv (RepModule.of _), fun σ i => ?_⟩
  · simp [poleSet_eval h0]
  · simp [poleSet_eval h0]
  · rw [poleSet_eval h0, Set.disjoint_left]
    rintro _ ⟨x, hx, rfl⟩ hy
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, zero_add, zero_sub] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with e | e | e
    · exact hne 1 1 (by decide) (by push_cast; linear_combination e)
    · exact one_ne_zero (by linear_combination e : (1 : ℂ) = 0)
    · exact hne 2 1 (by decide) (by push_cast; linear_combination e)
    · exact hne 2 1 (by decide) (by push_cast; linear_combination e)
    · exact hne 1 1 (by decide) (by push_cast; linear_combination e)
    · exact hne 3 1 (by decide) (by push_cast; linear_combination e)
    · exact one_ne_zero (by linear_combination e : (1 : ℂ) = 0)
    · exact hne (-1) 1 (by decide) (by push_cast; linear_combination e)
    · exact hne 1 1 (by decide) (by push_cast; linear_combination e)
  · have hb := (GTL.isPoleBound_tensorHom h0 (GTL.isPoleBound_leftAction hP)
      (GTL.isPoleBound_rightAction hP) GTL.commute_leftAction_rightAction hs σ i).poles_subset
    have hx : ∀ a ∈ xPoles CartanDatum.slTwo h (RepModule (GTL.tensorAction h0 hP hP hs)) σ i,
        a = h + 1 ∨ a = 0 := fun a ha => by
      rw [xPoles, RationalSeries.poles_const_smul h0] at ha
      have := hb ha
      simp only [Finset.coe_union, Finset.coe_image, Set.mem_union, Set.mem_image,
        Finset.mem_coe] at this
      exact this.imp (fun ⟨p, hp, e⟩ => by rw [← e, hP0 i p hp, zero_add]) (hP0 i a)
    intro a ha b hb n hn
    rcases hx a ha with rfl | rfl <;> rcases hx b hb with rfl | rfl
    · exact_mod_cast (by linear_combination -hn : (n : ℂ) = 0)
    · exact absurd (by push_cast; linear_combination hn) (hne 1 (1 - n) (by decide))
    · exact absurd (by push_cast; linear_combination -hn) (hne 1 (1 + n) (by decide))
    · exact_mod_cast (by linear_combination -hn : (n : ℂ) = 0)

/-- **Tensoring with the trivial line** moves an evaluation module from `a` to `a + s`. -/
theorem exists_isDrinfeldTensor_evalTrivial (a s : ℂ) :
    ∃ e : Eval Complex.I a ⊗[ℂ] YangianTrivial.module 1 ≃ₗ[ℂ] Eval Complex.I (a + s),
      IsDrinfeldTensor CartanDatum.slTwo Complex.I s e := by
  let line : YangianTrivial.module 1 ≃ₗ[ℂ] ℂ :=
    (moduleEquiv 1).symm.trans (LinearEquiv.funUnique (Fin 1) ℂ ℂ)
  let c : Eval Complex.I a ≃ₗ[ℂ] Eval Complex.I (a + s) := LinearEquiv.refl ℂ (Fin 2 → ℂ)
  refine ⟨((TensorProduct.congr (LinearEquiv.refl ℂ _) line).trans (TensorProduct.rid ℂ _)).trans c,
    ⟨inferInstanceAs (FiniteDimensional ℂ (Fin 2 → ℂ)), inferInstance⟩,
    by simp [poleSet_eq_empty (isKilled_module 1)],
    fun i r v w => ?_, fun i r φ ψ v w => ?_, fun i r φ ψ v w => ?_⟩
  all_goals obtain rfl := Subsingleton.elim i 0
  · have hV : ∀ k, shiftedOp (xiOp CartanDatum.slTwo Complex.I (Eval Complex.I a) 0) s k =
        (a + s) ^ k • evalEnd Complex.I a !![1, 0; 0, -1] := fun k => by
      rw [show xiOp CartanDatum.slTwo Complex.I (Eval Complex.I a) 0 = _ from
        funext fun m => xiOp_eval m, shiftedOp_pow_smul]
    change xiOp CartanDatum.slTwo Complex.I (Eval Complex.I (a + s)) 0 r _ = _
    simp [hV, (smul_module 1 _ 0 _).1, xiOp_eval, smul_smul, mul_comm]
    rfl
  · rw [poles_zero (fun n => xOp_eq_zero (isKilled_module 1) true 0 n)]
    simp only [Set.mem_empty_iff_false, finsum_false, finsum_zero, add_zero]
    rw [show xOp CartanDatum.slTwo Complex.I (Eval Complex.I a) true 0 = _ from
      funext fun m => xOp_eval true m, shiftedOp_pow_smul]
    refine Eventually.of_forall fun ε => ?_
    have hw : ψ w = line w * ψ (line.symm 1) := by
      rw [← smul_eq_mul, ← map_smul, ← map_smul, smul_eq_mul, mul_one, line.symm_apply_apply]
    have hx : ∀ u : Eval Complex.I (a + s), x CartanDatum.slTwo Complex.I true 0 r • u =
        (a + s) ^ r • evalEnd Complex.I (a + s) !![0, 1; 0, 0] u := fun u => by
      change xOp CartanDatum.slTwo Complex.I (Eval Complex.I (a + s)) true 0 r u = _
      rw [xOp_eval]
      rfl
    have hc : ∀ u, c.symm (evalEnd Complex.I (a + s) !![0, 1; 0, 0] (c u)) =
        evalEnd Complex.I a !![0, 1; 0, 0] u := fun u => rfl
    simp [hx, hc, hw, dualDistrib_apply, smul_smul]
    ring
  · let f : ℂ → ℂ := fun z => z ^ r * φ (unitOp Complex.I a false v) * ψ w
    have hf : DifferentiableOn ℂ f (Metric.ball (a + s) 1) := by fun_prop
    filter_upwards [Complex.eventually_residue_eq one_pos hf (g := fun z => z ^ r *
        φ (RationalSeries.value (xOp CartanDatum.slTwo Complex.I (Eval Complex.I a) false 0)
          (z - s) v) *
        ψ (xiField CartanDatum.slTwo Complex.I (YangianTrivial.module 1) 0 z w))
      fun z _ hz => by
        have h2 : z - s ≠ a := fun e => hz (by linear_combination e)
        rw [value_xOp false h2, xiField,
          value_zero (fun n => xiOp_eq_zero (isKilled_module 1) 0 n)]
        simp [f, show z - s - a = z - (a + s) by ring]
        ring] with ε hε
    rw [poles_xOp, finsum_mem_singleton, hε, (smul_module 1 w 0 r).2 false]
    have hw : ψ w = line w * ψ (line.symm 1) := by
      rw [← smul_eq_mul, ← map_smul, ← map_smul, smul_eq_mul, mul_one, line.symm_apply_apply]
    have hx : ∀ u : Eval Complex.I (a + s), x CartanDatum.slTwo Complex.I false 0 r • u =
        (a + s) ^ r • evalEnd Complex.I (a + s) !![0, 0; 1, 0] u := fun u => by
      change xOp CartanDatum.slTwo Complex.I (Eval Complex.I (a + s)) false 0 r u = _
      rw [xOp_eval]
      rfl
    have hc : ∀ u, c.symm (evalEnd Complex.I (a + s) !![0, 0; 1, 0] (c u)) =
        evalEnd Complex.I a !![0, 0; 1, 0] u := fun u => rfl
    simp [f, hx, hc, hw, unitOp, dualDistrib_apply, smul_smul]
    ring

/-- **The product is determined by the identification**: two such modules are isomorphic by it. -/
theorem isDrinfeldTensor_unique {V W U U' : Type} [AddCommGroup V] [Module ℂ V]
    [Module (Yangian CartanDatum.slTwo 3) V] [IsScalarTower ℂ (Yangian CartanDatum.slTwo 3) V]
    [AddCommGroup W] [Module ℂ W] [Module (Yangian CartanDatum.slTwo 3) W]
    [IsScalarTower ℂ (Yangian CartanDatum.slTwo 3) W] [Module.Finite ℂ V] [Module.Finite ℂ W]
    [AddCommGroup U] [Module ℂ U] [Module (Yangian CartanDatum.slTwo 3) U]
    [IsScalarTower ℂ (Yangian CartanDatum.slTwo 3) U]
    [AddCommGroup U'] [Module ℂ U'] [Module (Yangian CartanDatum.slTwo 3) U']
    [IsScalarTower ℂ (Yangian CartanDatum.slTwo 3) U'] {s : ℂ}
    {e : V ⊗[ℂ] W ≃ₗ[ℂ] U} {e' : V ⊗[ℂ] W ≃ₗ[ℂ] U'}
    (h : IsDrinfeldTensor CartanDatum.slTwo 3 s e) (h' : IsDrinfeldTensor CartanDatum.slTwo 3 s e')
    (i : Fin 1) (r : ℕ) (b : Bool) (v : V) (w : W) :
    e.symm (xi CartanDatum.slTwo 3 i r • e (v ⊗ₜ w)) =
        e'.symm (xi CartanDatum.slTwo 3 i r • e' (v ⊗ₜ w)) ∧
      e.symm (x CartanDatum.slTwo 3 b i r • e (v ⊗ₜ w)) =
        e'.symm (x CartanDatum.slTwo 3 b i r • e' (v ⊗ₜ w)) := by
  refine ⟨by rw [h.xi_apply, h'.xi_apply, e.symm_apply_apply, e'.symm_apply_apply], ?_⟩
  refine sub_eq_zero.1 (eq_zero_of_pairing fun φ ψ => ?_)
  rw [map_sub, sub_eq_zero]
  cases b
  · obtain ⟨ε, hε, hε'⟩ := ((h.xMinus_apply i r φ ψ v w).and (h'.xMinus_apply i r φ ψ v w)).exists
    exact hε.trans hε'.symm
  · obtain ⟨ε, hε, hε'⟩ := ((h.xPlus_apply i r φ ψ v w).and (h'.xPlus_apply i r φ ψ v w)).exists
    exact hε.trans hε'.symm

/-- **Example.** The trivial line. -/
theorem isTrivialModule_line :
    IsTrivialModule CartanDatum.slTwo Complex.I (YangianTrivial.module 1) :=
  isTrivialModule_module

/-- **Non-example.** The two-dimensional evaluation module is not trivial. -/
theorem not_isTrivialModule_eval (a : ℂ) :
    ¬ IsTrivialModule CartanDatum.slTwo Complex.I (Eval Complex.I a) := fun h => by
  have := h.1
  rw [show Module.finrank ℂ (Eval Complex.I a) = 2 from Module.finrank_fin_fun ℂ] at this
  omega

/-- **Non-example.** Two copies of the trivial line are not a trivial module. -/
theorem not_isTrivialModule_two :
    ¬ IsTrivialModule CartanDatum.slTwo Complex.I (YangianTrivial.module 2) := fun h => by
  have := h.1
  rw [finrank_module] at this
  omega

/-- **Non-example.** The zero module is not trivial. -/
theorem not_isTrivialModule_zero :
    ¬ IsTrivialModule CartanDatum.slTwo Complex.I (YangianTrivial.module 0) := fun h => by
  have := h.1
  rw [finrank_module] at this
  omega

/-- **The trivial module is unique.** Every linear isomorphism of two trivial modules respects the
action of the whole Yangian: the complex scalars of the algebra act as those of the space. -/
theorem exists_equiv_of_isTrivialModule {I : Type} {C : CartanDatum I} {ħ : ℂ} {V W : Type}
    [AddCommGroup V] [Module ℂ V] [Module (Yangian C ħ) V] [IsScalarTower ℂ (Yangian C ħ) V]
    [AddCommGroup W] [Module ℂ W] [Module (Yangian C ħ) W] [IsScalarTower ℂ (Yangian C ħ) W]
    (hV : IsTrivialModule C ħ V) (hW : IsTrivialModule C ħ W) :
    ∃ e : V ≃ₗ[ℂ] W, ∀ (a : Yangian C ħ) (v : V), e (a • v) = a • e v := by
  have : Module.Finite ℂ V := Module.finite_of_finrank_eq_succ hV.1
  have : Module.Finite ℂ W := Module.finite_of_finrank_eq_succ hW.1
  obtain ⟨e⟩ := FiniteDimensional.nonempty_linearEquiv_of_finrank_eq (hV.1.trans hW.1.symm)
  refine ⟨e, fun a => ?_⟩
  obtain ⟨a, rfl⟩ := RingQuot.mkAlgHom_surjective ℂ _ a
  induction a using FreeAlgebra.induction with
  | grade0 z =>
    intro v
    rw [AlgHom.commutes, algebraMap_smul, algebraMap_smul, map_smul]
  | grade1 g =>
    intro v
    cases g with
    | x b i r =>
      change e (x C ħ b i r • v) = x C ħ b i r • e v
      rw [(hV.2 v i r).2 b, map_zero, (hW.2 (e v) i r).2 b]
    | xi i r =>
      change e (xi C ħ i r • v) = xi C ħ i r • e v
      rw [(hV.2 v i r).1, map_zero, (hW.2 (e v) i r).1]
  | mul a b ha hb =>
    intro v
    rw [map_mul, mul_smul, mul_smul, ha, hb]
  | add a b ha hb =>
    intro v
    rw [map_add, add_smul, add_smul, map_add, ha, hb]

end QuantumGroup.YangianDrinfeldTensorSanity

end
