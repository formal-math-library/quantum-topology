import Canon.Skein.Cluster.QuantumEnsemble.Heisenberg
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

noncomputable section

open MeasureTheory LinearMap.BilinForm

namespace ClusterAlgebra.HeisenbergSanity

section Algebra

variable {Λ : Type} [AddCommGroup Λ] (B : LinearMap.BilinForm ℤ Λ) (ħ : ℝ) (D : ℤ)

/-- `x_u x_v = x_v x_u + 2πiħ B(u,v)/D`: the defining relation holds in `H_T`.
Catalogue: qt-def-heisenberg-algebra. -/
theorem x_mul_x (u v : Λ) : HeisenbergAlgebra.x B ħ D u * HeisenbergAlgebra.x B ħ D v =
    HeisenbergAlgebra.x B ħ D v * HeisenbergAlgebra.x B ħ D u +
      algebraMap ℂ _ (((2 * Real.pi * ħ * B u v / D : ℝ) : ℂ) * Complex.I) := by
  simpa only [HeisenbergAlgebra.x, map_add, map_mul, AlgHom.commutes] using
    RingQuot.mkAlgHom_rel ℂ (s := HeisenbergAlgebra.Rel B ħ D) (Or.inr ⟨u, v, rfl, rfl⟩)

/-- `[x_u, x_v] = 2πiħ (u,v)`, `(u,v) = B(u,v)/D`.
Catalogue: qt-def-heisenberg-algebra. -/
theorem heisenbergAlgebra_commutator (u v : Λ) :
    HeisenbergAlgebra.x B ħ D u * HeisenbergAlgebra.x B ħ D v -
      HeisenbergAlgebra.x B ħ D v * HeisenbergAlgebra.x B ħ D u =
      algebraMap ℂ _ (((2 * Real.pi * ħ * B u v / D : ℝ) : ℂ) * Complex.I) := by
  rw [x_mul_x, add_sub_cancel_left]

/-- At `ħ = 0` every additive `φ : Λ → ℂ` gives a character `x_v ↦ φ v` of `H_T`.
Catalogue: qt-def-heisenberg-algebra. -/
theorem heisenbergAlgebra_character_hbar_zero (φ : Λ →+ ℂ) :
    ∃ χ : HeisenbergAlgebra B 0 D →ₐ[ℂ] ℂ, ∀ v, χ (HeisenbergAlgebra.x B 0 D v) = φ v := by
  refine ⟨RingQuot.liftAlgHom ℂ ⟨FreeAlgebra.lift ℂ ⇑φ, ?_⟩, fun v => ?_⟩
  · rintro _ _ (⟨u, v, rfl, rfl⟩ | ⟨u, v, rfl, rfl⟩) <;> simp [mul_comm]
  · simp [HeisenbergAlgebra.x]

/-- `x_v* = x_v`.
Catalogue: qt-def-heisenberg-algebra. -/
theorem heisenbergAlgebra_star_x (v : Λ) :
    HeisenbergAlgebra.star B ħ D (HeisenbergAlgebra.x B ħ D v) =
      MulOpposite.op (HeisenbergAlgebra.x B ħ D v) := by
  let _ : Algebra ℂ (HeisenbergAlgebra B ħ D)ᵐᵒᵖ := Algebra.compHom _ (starRingEnd ℂ)
  have h : HeisenbergAlgebra.x B ħ D v = RingQuot.mkRingHom _ (FreeAlgebra.ι ℂ v) := by
    rw [HeisenbergAlgebra.x, ← RingQuot.mkAlgHom_coe ℂ]; rfl
  simp only [HeisenbergAlgebra.star]
  rw [h, RingQuot.lift_mkRingHom_apply]
  exact (FreeAlgebra.lift_ι_apply _ _).trans (congrArg MulOpposite.op h)

/-- `(c·1)* = c̄·1`: `*` is antilinear.
Catalogue: qt-def-heisenberg-algebra. -/
theorem heisenbergAlgebra_star_algebraMap (c : ℂ) :
    HeisenbergAlgebra.star B ħ D (algebraMap ℂ _ c) =
      MulOpposite.op (algebraMap ℂ (HeisenbergAlgebra B ħ D) (starRingEnd ℂ c)) := by
  let _ : Algebra ℂ (HeisenbergAlgebra B ħ D)ᵐᵒᵖ := Algebra.compHom _ (starRingEnd ℂ)
  have h : algebraMap ℂ (HeisenbergAlgebra B ħ D) c =
      RingQuot.mkRingHom _ (algebraMap ℂ (FreeAlgebra ℂ Λ) c) := by
    rw [← RingQuot.mkAlgHom_coe ℂ]; exact ((RingQuot.mkAlgHom ℂ _).commutes c).symm
  simp only [HeisenbergAlgebra.star]
  rw [h, RingQuot.lift_mkRingHom_apply]
  exact AlgHom.commutes _ c

end Algebra

section Weyl

open Polynomial

/-- The skew form `B((a,b),(c,d)) = ad − bc` on `ℤ²`. -/
def weylForm : LinearMap.BilinForm ℤ (ℤ × ℤ) :=
  LinearMap.mk₂ ℤ (fun u v => u.1 * v.2 - u.2 * v.1)
    (fun _ _ _ => by simp only [Prod.fst_add, Prod.snd_add]; ring)
    (fun _ _ _ => by simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring)
    (fun _ _ _ => by simp only [Prod.fst_add, Prod.snd_add]; ring)
    (fun _ _ _ => by simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring)

/-- `x_(a,b) ↦ a·X + b·(−2πi)·d/dX` on `ℂ[X]`. -/
def weylOp (v : ℤ × ℤ) : Module.End ℂ ℂ[X] :=
  (v.1 : ℂ) • LinearMap.mulLeft ℂ X + ((v.2 : ℂ) * (-2 * Real.pi * Complex.I)) • derivative

theorem weylOp_apply (v : ℤ × ℤ) (f : ℂ[X]) : weylOp v f =
    C (v.1 : ℂ) * (X * f) + C ((v.2 : ℂ) * (-2 * Real.pi * Complex.I)) * derivative f := by
  simp [weylOp, Polynomial.smul_eq_C_mul]

/-- The representation of `H_T` (`Λ = ℤ²`, `B = ad − bc`, `ħ = 1`, `D = 1`) on `ℂ[X]`,
`x_(a,b) ↦ a·X − 2πi b·d/dX`. -/
def weylRep : HeisenbergAlgebra weylForm 1 1 →ₐ[ℂ] Module.End ℂ ℂ[X] :=
  RingQuot.liftAlgHom ℂ ⟨FreeAlgebra.lift ℂ weylOp, by
    rintro _ _ (⟨u, v, rfl, rfl⟩ | ⟨u, v, rfl, rfl⟩)
    · refine LinearMap.ext fun f => ?_
      simp only [map_add, FreeAlgebra.lift_ι_apply, LinearMap.add_apply, weylOp_apply,
        Prod.fst_add, Prod.snd_add, Int.cast_add, add_mul]
      ring
    · refine LinearMap.ext fun f => ?_
      simp only [map_mul, map_add, FreeAlgebra.lift_ι_apply, AlgHom.commutes,
        Module.End.mul_apply, LinearMap.add_apply, weylOp_apply, Module.algebraMap_end_apply,
        derivative_mul, derivative_X, derivative_C, weylForm, LinearMap.mk₂_apply,
        Polynomial.smul_eq_C_mul]
      push_cast
      simp only [map_mul, map_sub, map_neg, map_intCast, map_ofNat, zero_mul, zero_add, one_mul,
        div_one, mul_one]
      ring⟩

/-- `H_T` is not the zero ring for a skew `B` with `ħ·B ≠ 0`: `Λ = ℤ²`, `B = ad − bc`, `ħ = 1`,
`D = 1` (it acts faithfully on scalars through `weylRep` on `ℂ[X]`).
Catalogue: qt-def-heisenberg-algebra. -/
theorem heisenbergAlgebra_nontrivial_weyl : Nontrivial (HeisenbergAlgebra weylForm 1 1) :=
  weylRep.toRingHom.domain_nontrivial

end Weyl

/-- The log-coordinate identification carries `da_1 ⋯ da_n` to the measure `da` of `A_i^+`.
Catalogue: qt-def-logarithmic-feed-a-space-and-its-hilbert-space. -/
theorem map_logCoordinatesEquiv_volume (I : Type) [Fintype I] :
    (volume : Measure (I → ℝ)).map (fun a => (logCoordinatesEquiv I a : I → ℝ)) =
      positiveATorusMeasure I := by
  have hm : Measurable fun (a : I → ℝ) (b : I) => Real.exp (a b) :=
    measurable_pi_lambda _ fun b => Real.continuous_exp.measurable.comp (measurable_pi_apply b)
  have hs : MeasurableSet (positiveATorus I) := by
    simp only [positiveATorus, Set.ofPred_forall]
    exact MeasurableSet.iInter fun a => measurableSet_lt measurable_const (measurable_pi_apply a)
  rw [positiveATorusMeasure, Measure.restrict_eq_self_of_ae_mem]
  · rfl
  · exact (ae_map_iff hm.aemeasurable hs).2 (Filter.Eventually.of_forall fun a b => Real.exp_pos _)

/-- The log unit cube `[0,1]^I` has indicator of norm `1` in `L²(A_log,i(ℝ))`.
Catalogue: qt-def-logarithmic-feed-a-space-and-its-hilbert-space. -/
theorem norm_indicator_logUnitCube (I : Type) [Fintype I] :
    ‖(indicatorConstLp 2 (measurableSet_Icc (a := (0 : I → ℝ)) (b := 1)) measure_Icc_lt_top.ne
      (1 : ℂ) : logFeedL2 I)‖ = 1 := by
  rw [norm_indicatorConstLp (by norm_num) (by simp), measureReal_def,
    Real.volume_Icc_pi_toReal zero_le_one]
  simp

/-- The rank-one feed `(ε = 0, d = 1)`. -/
def feedOne : Feed Unit where
  ε := 0
  d := fun _ => 1
  d_pos _ := one_pos
  skew _ _ := by simp

/-- Rank one: `A' = 2/A`, so `µ(a) = log 2 - a`.
Catalogue: qt-def-logarithmic-feed-a-space-and-its-hilbert-space. -/
theorem logMutate_feedOne (a : Unit → ℝ) : feedOne.logMutate () a () = Real.log 2 - a () := by
  simp only [Feed.logMutate, Feed.mutateACluster, Function.update_self, feedOne, Matrix.zero_apply,
    neg_zero, Int.toNat_zero, pow_zero, Finset.prod_const_one, one_add_one_eq_two]
  rw [Real.log_mul (inv_ne_zero (Real.exp_pos _).ne') two_ne_zero, Real.log_inv, Real.log_exp]
  ring

/-- `µ_k` fixes the log coordinates `a_j`, `j ≠ k`.
Catalogue: qt-def-logarithmic-feed-a-space-and-its-hilbert-space. -/
theorem logMutate_of_ne {I : Type} [Fintype I] [DecidableEq I] (i : Feed I) {j k : I} (h : j ≠ k)
    (a : I → ℝ) : i.logMutate k a j = a j := by
  simp only [Feed.logMutate, Feed.mutateACluster, Function.update_of_ne h, Real.log_exp]

/-- The feed `A`: `ε = [[0,2],[-1,0]]`, `d = (1,2)`; `ε̂_01 = 1`. -/
def feedA : Feed (Fin 2) where
  ε := !![0, 2; -1, 0]
  d := ![1, 2]
  d_pos a := by fin_cases a <;> simp
  skew a b := by fin_cases a <;> fin_cases b <;> simp

theorem lcm_A : Finset.univ.lcm feedA.d = 2 := by decide

theorem dualD_A : feedA.integralLanglandsDual.d = ![2, 1] := by
  funext a; fin_cases a <;> simp only [Feed.integralLanglandsDual, lcm_A] <;> decide

theorem lcm_dual_A : Finset.univ.lcm feedA.integralLanglandsDual.d = 2 := by rw [dualD_A]; decide

theorem dualDualD_A : feedA.integralLanglandsDual.integralLanglandsDual.d 0 = 1 := by
  show Finset.univ.lcm feedA.integralLanglandsDual.d / feedA.integralLanglandsDual.d 0 = 1
  rw [lcm_dual_A, dualD_A]; decide

theorem doubleForm_inl_inr {I : Type} [Fintype I] [DecidableEq I]
    (i : Feed I) (a b : I) : i.doubleQuantumForm
    (i.toFeedLattice.doubleBasis (.inl a)) (i.toFeedLattice.doubleBasis (.inr b)) =
      if a = b then i.integralLanglandsDual.d a else 0 := by
  simp only [Feed.doubleQuantumForm, LinearMap.compl₁₂_apply, LinearMap.coe_comp,
    Function.comp_apply, LinearEquiv.coe_coe, Module.Basis.repr_self, Finsupp.lcoeFun_apply,
    Finsupp.single_eq_pi_single, Matrix.toBilin'_single, Matrix.fromBlocks_apply₁₂,
    Matrix.diagonal_apply]

theorem doubleForm_inl_inl {I : Type} [Fintype I] [DecidableEq I]
    (i : Feed I) (a b : I) : i.doubleQuantumForm
    (i.toFeedLattice.doubleBasis (.inl a)) (i.toFeedLattice.doubleBasis (.inl b)) =
      i.ε a b * i.integralLanglandsDual.d b := by
  simp only [Feed.doubleQuantumForm, LinearMap.compl₁₂_apply, LinearMap.coe_comp,
    Function.comp_apply, LinearEquiv.coe_coe, Module.Basis.repr_self, Finsupp.lcoeFun_apply,
    Finsupp.single_eq_pi_single, Matrix.toBilin'_single, Matrix.fromBlocks_apply₁₁, Matrix.of_apply]

/-- The coordinate function `a ↦ a_p` as a continuous linear map. -/
def coordCLM {I : Type} [Fintype I] (p : I) : (I → ℝ) →L[ℝ] ℂ :=
  Complex.ofRealCLM.comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : I => ℝ) p)

theorem lineDeriv_const_one {I : Type} [Fintype I] (a : I → ℝ) (v : I → ℝ) :
    lineDeriv ℝ (fun _ : I → ℝ => (1 : ℂ)) a v = 0 :=
  ((hasFDerivAt_const (1 : ℂ) a).hasLineDerivAt v).lineDeriv

theorem lineDeriv_coord {I : Type} [Fintype I] [DecidableEq I] (c : ℂ) (p : I) (g : (I → ℝ) → ℂ)
    (hg : ∀ b, g b = c * coordCLM p b) (a : I → ℝ) : lineDeriv ℝ g a (Pi.single p 1) = c := by
  have h := ((coordCLM p).hasFDerivAt (x := a)).const_mul c
  rw [((h.congr_of_eventuallyEq (Filter.Eventually.of_forall hg)).hasLineDerivAt _).lineDeriv]
  simp [coordCLM]

/-- `α+_p - α-_p = Σ_j ε_pj a_j`.
Catalogue: qt-con-heisenberg-algebra-h-i-acting-on-a-i. -/
theorem alphaPlus_sub_alphaMinus {I : Type} [Fintype I] [DecidableEq I]
    (i : Feed I) (p : I) {K : Type} [CommRing K] (a : I → K) :
    i.alphaPlus p a - i.alphaMinus p a = ∑ j, (i.ε p j : K) * a j := by
  rw [Feed.alphaPlus, Feed.alphaMinus, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← sub_mul, ← Int.cast_sub, max_zero_sub_max_neg_zero_eq_self]

/-- `x̂_p 1 = -α+_p`.
Catalogue: qt-con-heisenberg-algebra-h-i-acting-on-a-i. -/
theorem heisenbergX_one {I : Type} [Fintype I] [DecidableEq I]
    (i : Feed I) (ħ : ℝ) (p : I) (a : I → ℝ) :
    i.heisenbergX ħ p (fun _ => 1) a = -((i.alphaPlus p a : ℝ) : ℂ) := by
  rw [Feed.heisenbergX, lineDeriv_const_one]; ring

/-- `[x̂_p, b̂_p] 1 = 2πiħ_p`, `ħ_p = ħ/d_p`.
Catalogue: qt-con-heisenberg-algebra-h-i-acting-on-a-i. -/
theorem heisenbergX_heisenbergB_one {I : Type} [Fintype I] [DecidableEq I]
    (i : Feed I) (ħ : ℝ) (p : I) (a : I → ℝ) :
    i.heisenbergX ħ p (Feed.heisenbergB p fun _ => 1) a -
      Feed.heisenbergB p (i.heisenbergX ħ p fun _ => 1) a =
      2 * Real.pi * Complex.I * ((ħ / i.d p : ℝ) : ℂ) := by
  rw [Feed.heisenbergX, lineDeriv_coord 1 p _ (fun b => by simp [Feed.heisenbergB, coordCLM])]
  simp only [Feed.heisenbergB]
  rw [heisenbergX_one]; ring

/-- In `H~_A`, `[x_1, b_1] = 2πiħ_1 = πiħ`.
Catalogue: qt-con-heisenberg-algebra-h-i-acting-on-a-i. -/
theorem heisenbergAlgebra_comm_A (ħ : ℝ) :
    feedA.heisenbergAlgebraGen ħ (.inl 1) * feedA.heisenbergAlgebraGen ħ (.inr 1) -
      feedA.heisenbergAlgebraGen ħ (.inr 1) * feedA.heisenbergAlgebraGen ħ (.inl 1) =
      algebraMap ℂ _ (((Real.pi * ħ : ℝ) : ℂ) * Complex.I) := by
  rw [Feed.heisenbergAlgebraGen, Feed.heisenbergAlgebraGen, x_mul_x, add_sub_cancel_left,
    doubleForm_inl_inr, if_pos rfl, dualD_A, Matrix.cons_val_one, Matrix.cons_val_zero]
  congr 1; rw [lcm_A]; push_cast; ring

/-- `x̃_p 1 = -α-_p`, i.e. `x̃_p = 2πiħ_p ∂/∂a_p - α-_p`.
Catalogue: qt-con-opposite-heisenberg-algebra-h-op-i-acting-on-a-i. -/
theorem oppositeHeisenbergX_one {I : Type} [Fintype I] [DecidableEq I]
    (i : Feed I) (ħ : ℝ) (p : I) (a : I → ℝ) :
    i.oppositeHeisenbergX ħ p (fun _ => 1) a = -((i.alphaMinus p a : ℝ) : ℂ) := by
  have h := congrArg (fun r : ℝ => (r : ℂ)) (alphaPlus_sub_alphaMinus i p a)
  push_cast at h
  rw [Feed.oppositeHeisenbergX, heisenbergX_one]
  simp only [Feed.heisenbergB, mul_one]
  linear_combination -h

/-- In `H^op_A`, `[x̃_0, x̃_1] = -2πiħ ε̂_01 = -2πiħ`.
Catalogue: qt-con-opposite-heisenberg-algebra-h-op-i-acting-on-a-i. -/
theorem oppositeHeisenbergAlgebra_comm_A (ħ : ℝ) :
    (HeisenbergAlgebra.x _ _ _ (feedA.chiralDual.toFeedLattice.doubleBasis (.inl 0)) :
      feedA.oppositeHeisenbergAlgebra ħ) *
      HeisenbergAlgebra.x _ _ _ (feedA.chiralDual.toFeedLattice.doubleBasis (.inl 1)) -
    HeisenbergAlgebra.x _ _ _ (feedA.chiralDual.toFeedLattice.doubleBasis (.inl 1)) *
      HeisenbergAlgebra.x _ _ _ (feedA.chiralDual.toFeedLattice.doubleBasis (.inl 0)) =
      algebraMap ℂ _ (((-2 * Real.pi * ħ : ℝ) : ℂ) * Complex.I) := by
  rw [x_mul_x, add_sub_cancel_left, doubleForm_inl_inl]
  have h1 : feedA.chiralDual.integralLanglandsDual.d = ![2, 1] := dualD_A
  have h2 : Finset.univ.lcm feedA.chiralDual.d = 2 := lcm_A
  have h3 : feedA.chiralDual.ε 0 1 = -2 := rfl
  rw [h1, h2, h3, Matrix.cons_val_one, Matrix.cons_val_zero]
  congr 1; push_cast; ring

/-- `X̂_p B̂_p = q_p² B̂_p X̂_p`, `q_p² = exp(2πiħ_p)` (the relation of `D_q^i`).
Catalogue: qt-con-difference-operators-x-p-b-p-and-the-quantum-torus-algebra-d. -/
theorem differenceX_differenceB {I : Type} [Fintype I] [DecidableEq I]
    (i : Feed I) (ħ : ℝ) (p : I) (f : (I → ℂ) → ℂ) (a : I → ℂ) :
    i.differenceX ħ p (Feed.differenceB p f) a =
      Complex.exp (2 * Real.pi * Complex.I * ((ħ / i.d p : ℝ) : ℂ)) *
        Feed.differenceB p (i.differenceX ħ p f) a := by
  simp only [Feed.differenceX, Feed.differenceB, Pi.add_apply, Pi.single_eq_same, Complex.exp_add]
  ring

theorem alphaPlus_A0 (a : Fin 2 → ℂ) : feedA.alphaPlus 0 a = 2 * a 1 := by
  simp [Feed.alphaPlus, Fin.sum_univ_two, feedA, max_def]

theorem alphaPlus_A1 (a : Fin 2 → ℂ) : feedA.alphaPlus 1 a = 0 := by
  simp [Feed.alphaPlus, Fin.sum_univ_two, feedA, max_def]

/-- On `A`, `X̂_0 X̂_1 = q^{2ε̂_01} X̂_1 X̂_0 = exp(2πiħ) X̂_1 X̂_0`.
Catalogue: qt-con-difference-operators-x-p-b-p-and-the-quantum-torus-algebra-d. -/
theorem differenceX_comm_A (ħ : ℝ) (f : (Fin 2 → ℂ) → ℂ) (a : Fin 2 → ℂ) :
    feedA.differenceX ħ 0 (feedA.differenceX ħ 1 f) a =
      Complex.exp (2 * Real.pi * Complex.I * ħ) *
        feedA.differenceX ħ 1 (feedA.differenceX ħ 0 f) a := by
  simp only [Feed.differenceX, alphaPlus_A0, alphaPlus_A1, Pi.add_apply, Pi.single_eq_same,
    neg_zero, Complex.exp_zero, one_mul]
  rw [add_right_comm a (Pi.single 1 _)]
  simp only [← mul_assoc, ← Complex.exp_add]
  congr 2
  rw [show ((feedA.d 1 : ℤ) : ℝ) = 2 by simp [feedA]]
  push_cast; ring

/-- `x̂^bold_p 1 = -Σ_q ε_pq a_q`.
Catalogue: qt-con-alternate-realization-of-the-heisenberg-operators-and-intert. -/
theorem altHeisenbergX_one {I : Type} [Fintype I] [DecidableEq I]
    (i : Feed I) (ħ : ℝ) (p : I) (a : I → ℝ) :
    i.altHeisenbergX ħ p (fun _ => 1) a = -((∑ q, (i.ε p q : ℝ) * a q : ℝ) : ℂ) := by
  rw [Feed.altHeisenbergX, lineDeriv_const_one]; ring

/-- `[x̂^bold_p, b̂^bold_p] 1 = 2πiħ_p`.
Catalogue: qt-con-alternate-realization-of-the-heisenberg-operators-and-intert. -/
theorem altHeisenbergX_altHeisenbergB_one {I : Type} [Fintype I] [DecidableEq I]
    (i : Feed I) (ħ : ℝ) (p : I) (a : I → ℝ) :
    i.altHeisenbergX ħ p (Feed.altHeisenbergB p fun _ => 1) a -
      Feed.altHeisenbergB p (i.altHeisenbergX ħ p fun _ => 1) a =
      2 * Real.pi * Complex.I * ((ħ / i.d p : ℝ) : ℂ) := by
  rw [Feed.altHeisenbergX,
    lineDeriv_coord 2 p _ (fun b => by simp [Feed.altHeisenbergB, coordCLM])]
  simp only [Feed.altHeisenbergB]
  rw [altHeisenbergX_one]; ring

/-- `X̂∨_p B̂∨_p = (q∨_p)² B̂∨_p X̂∨_p`, `q∨_p = exp(πi/ħ_p)`.
Catalogue: qt-con-langlands-modular-duality-for-the-heisenberg-quantum-torus-a. -/
theorem langlandsDualDifferenceX_B {I : Type} [Fintype I] [DecidableEq I]
    (i : Feed I) (ħ : ℝ) (p : I) (f : (I → ℂ) → ℂ) (a : I → ℂ) :
    i.langlandsDualDifferenceX ħ p (i.langlandsDualDifferenceB ħ p f) a =
      Complex.exp (2 * Real.pi * Complex.I / ((ħ / i.d p : ℝ) : ℂ)) *
        i.langlandsDualDifferenceB ħ p (i.langlandsDualDifferenceX ħ p f) a := by
  simp only [Feed.langlandsDualDifferenceX, Feed.langlandsDualDifferenceB, Pi.add_apply,
    Pi.single_eq_same, add_div, Complex.exp_add]
  ring

/-- The modular double: `X̂_p` commutes with `B̂∨_p` (`ħ ≠ 0`).
Catalogue: qt-con-langlands-modular-duality-for-the-heisenberg-quantum-torus-a. -/
theorem differenceX_langlandsDualDifferenceB {I : Type} [Fintype I] [DecidableEq I]
    (i : Feed I) (ħ : ℝ) (hħ : ħ ≠ 0) (p : I)
    (f : (I → ℂ) → ℂ) (a : I → ℂ) :
    i.differenceX ħ p (i.langlandsDualDifferenceB ħ p f) a =
      i.langlandsDualDifferenceB ħ p (i.differenceX ħ p f) a := by
  have h : ((ħ / i.d p : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (div_ne_zero hħ (Int.cast_ne_zero.2 (i.d_pos p).ne'))
  simp only [Feed.differenceX, Feed.langlandsDualDifferenceB, Pi.add_apply, Pi.single_eq_same,
    add_div, Complex.exp_add, mul_div_cancel_right₀ _ h, Complex.exp_two_pi_mul_I]
  ring

/-- `[x̂∨_p, b̂∨_p] 1 = 2πi/ħ_p = 2πiħ∨_p` (`ħ ≠ 0`).
Catalogue: qt-con-langlands-modular-duality-for-the-heisenberg-quantum-torus-a. -/
theorem langlandsDualX_B_one {I : Type} [Fintype I] [DecidableEq I]
    (i : Feed I) (ħ : ℝ) (hħ : ħ ≠ 0) (p : I) (a : I → ℝ) :
    i.langlandsDualX ħ p (i.langlandsDualB ħ p fun _ => 1) a -
      i.langlandsDualB ħ p (i.langlandsDualX ħ p fun _ => 1) a =
      2 * Real.pi * Complex.I / ((ħ / i.d p : ℝ) : ℂ) := by
  have h : ((ħ / i.d p : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (div_ne_zero hħ (Int.cast_ne_zero.2 (i.d_pos p).ne'))
  simp only [Feed.langlandsDualX, Feed.langlandsDualB, Feed.heisenbergX, Feed.heisenbergB]
  rw [lineDeriv_coord (((ħ / i.d p : ℝ) : ℂ))⁻¹ p _
    (fun b => by simp [Feed.langlandsDualB, Feed.heisenbergB, coordCLM]), lineDeriv_const_one]
  field_simp
  ring

/-- In `H^{ħ∨}_A`, `[x∨_0, b∨_0] = 2πiħ∨_0 = 2πi d_0/ħ = 2πi/ħ`.
Catalogue: qt-con-langlands-modular-duality-for-the-heisenberg-quantum-torus-a. -/
theorem langlandsDualHeisenbergAlgebra_comm_A (ħ : ℝ) :
    (HeisenbergAlgebra.x _ _ _ (feedA.integralLanglandsDual.toFeedLattice.doubleBasis (.inl 0)) :
      feedA.langlandsDualHeisenbergAlgebra ħ) *
      HeisenbergAlgebra.x _ _ _ (feedA.integralLanglandsDual.toFeedLattice.doubleBasis (.inr 0)) -
    HeisenbergAlgebra.x _ _ _ (feedA.integralLanglandsDual.toFeedLattice.doubleBasis (.inr 0)) *
      HeisenbergAlgebra.x _ _ _ (feedA.integralLanglandsDual.toFeedLattice.doubleBasis (.inl 0)) =
      algebraMap ℂ _ (((2 * Real.pi / ħ : ℝ) : ℂ) * Complex.I) := by
  rw [x_mul_x, add_sub_cancel_left, doubleForm_inl_inr, if_pos rfl, dualDualD_A, lcm_dual_A, lcm_A]
  congr 1; push_cast; ring

section DualTorus

variable {R : Type} [CommRing R] {E : Type} [AddCommGroup E] {ω : Rˣ}
  {B : LinearMap.BilinForm ℤ E}

/-- `Z_a Z_b = ω^{B(a,b) − B(b,a)} Z_b Z_a`. -/
theorem monomial_comm (a b : E) : QuantumTorus.monomial R ω B a * QuantumTorus.monomial R ω B b =
    algebraMap R _ ↑(ω ^ (B a b - B b a)) *
      (QuantumTorus.monomial R ω B b * QuantumTorus.monomial R ω B a) := by
  have h : ∀ a b : E, QuantumTorus.monomial R ω B a * QuantumTorus.monomial R ω B b =
      algebraMap R _ ↑(ω ^ B a b) * QuantumTorus.monomial R ω B (a + b) := fun a b => by
    simp only [QuantumTorus.monomial]
    rw [← map_mul, ← AlgHom.commutes (RingQuot.mkAlgHom R _), ← map_mul]
    exact RingQuot.mkAlgHom_rel R (Or.inl ⟨a, b, rfl, rfl⟩)
  rw [h, h, add_comm b a, ← mul_assoc, ← map_mul, ← Units.val_mul, ← zpow_add, sub_add_cancel]

theorem doubleForm_inl_inr_self {I : Type} [Fintype I] [DecidableEq I] (i : Feed I) (a : I) :
    i.doubleQuantumForm (i.toFeedLattice.doubleBasis (.inl a))
      (i.toFeedLattice.doubleBasis (.inr a)) = i.integralLanglandsDual.d a := by
  rw [doubleForm_inl_inr, if_pos rfl]

theorem doubleForm_inr_inl_self {I : Type} [Fintype I] [DecidableEq I] (i : Feed I) (a : I) :
    i.doubleQuantumForm (i.toFeedLattice.doubleBasis (.inr a))
      (i.toFeedLattice.doubleBasis (.inl a)) = -i.integralLanglandsDual.d a := by
  simp only [Feed.doubleQuantumForm, LinearMap.compl₁₂_apply, LinearMap.coe_comp,
    Function.comp_apply, LinearEquiv.coe_coe, Module.Basis.repr_self, Finsupp.lcoeFun_apply,
    Finsupp.single_eq_pi_single, Matrix.toBilin'_single, Matrix.fromBlocks_apply₂₁,
    Matrix.neg_apply, Matrix.diagonal_apply_eq]

/-- In `D^{i∨}_{q∨}`, `X∨_p B∨_p = (q∨_p)² B∨_p X∨_p` with `(q∨_p)² = exp(2πi/ħ_p)`, FG's
`q∨_p = exp(πi/ħ_p)` (the factor of `langlandsDualDifferenceX_B`).
Catalogue: qt-con-langlands-modular-duality-for-the-heisenberg-quantum-torus-a. -/
theorem langlandsDualDoubleQuantumTorus_X_B {I : Type} [Fintype I] [DecidableEq I]
    (i : Feed I) (ħ : ℝ) (p : I) :
    let t := modularParameter ((Finset.univ.lcm i.d / ħ : ℝ) : ℂ)
      (Finset.univ.lcm i.integralLanglandsDual.d)
    (i.integralLanglandsDual.doubleX ℂ t p * i.integralLanglandsDual.doubleB ℂ t p :
      i.langlandsDualDoubleQuantumTorus ħ) =
      algebraMap ℂ _ (Complex.exp (2 * Real.pi * Complex.I / ((ħ / i.d p : ℝ) : ℂ))) *
        (i.integralLanglandsDual.doubleB ℂ t p * i.integralLanglandsDual.doubleX ℂ t p) := by
  intro t
  simp only [Feed.doubleX, Feed.doubleB]
  rw [monomial_comm, doubleForm_inl_inr_self, doubleForm_inr_inl_self]
  congr 2
  have hd : (i.d p : ℂ) ≠ 0 := Int.cast_ne_zero.2 (i.d_pos p).ne'
  have he : 0 < Finset.univ.lcm i.d / i.d p := i.integralLanglandsDual.d_pos p
  have hn : 0 < Finset.univ.lcm i.integralLanglandsDual.d / i.integralLanglandsDual.d p :=
    i.integralLanglandsDual.integralLanglandsDual.d_pos p
  have hD : Finset.univ.lcm i.d ≠ 0 := fun h => by rw [h, Int.zero_ediv] at he; exact he.false
  have hD' : Finset.univ.lcm i.integralLanglandsDual.d ≠ 0 := fun h => by
    rw [h, Int.zero_ediv] at hn; exact hn.false
  have he' : ((i.integralLanglandsDual.d p : ℤ) : ℂ) ≠ 0 :=
    Int.cast_ne_zero.2 (i.integralLanglandsDual.d_pos p).ne'
  have h1 : ((i.integralLanglandsDual.d p : ℤ) : ℂ) = ((Finset.univ.lcm i.d : ℤ) : ℂ) / i.d p := by
    simp only [Feed.integralLanglandsDual]
    exact Int.cast_div (Finset.dvd_lcm (Finset.mem_univ p)) hd
  have h2 : ((i.integralLanglandsDual.integralLanglandsDual.d p : ℤ) : ℂ) =
      ((Finset.univ.lcm i.integralLanglandsDual.d : ℤ) : ℂ) / i.integralLanglandsDual.d p := by
    simp only [Feed.integralLanglandsDual]
    exact Int.cast_div (Finset.dvd_lcm (Finset.mem_univ p)) he'
  rw [Units.val_zpow_eq_zpow_val]
  simp only [t, modularParameter, Units.val_mk0]
  rw [← Complex.exp_int_mul]
  congr 1
  rw [sub_neg_eq_add, ← two_mul, Int.cast_mul, h2, h1]
  rcases eq_or_ne ħ 0 with rfl | hħ
  · simp
  have : ((Finset.univ.lcm i.d : ℤ) : ℂ) ≠ 0 := Int.cast_ne_zero.2 hD
  have : ((Finset.univ.lcm i.integralLanglandsDual.d : ℤ) : ℂ) ≠ 0 := Int.cast_ne_zero.2 hD'
  push_cast
  field_simp

end DualTorus

end ClusterAlgebra.HeisenbergSanity

namespace ClusterAlgebra.HeisenbergSanity

/-- `d∨_q = D / d_q` as a real number, `D = lcm d`. -/
theorem langlandsDual_d_cast {I : Type} [Fintype I] [DecidableEq I] (i : Feed I) (q : I) :
    ((i.integralLanglandsDual.d q : ℤ) : ℝ) = ((Finset.univ.lcm i.d : ℤ) : ℝ) / (i.d q : ℝ) := by
  simp only [Feed.integralLanglandsDual]
  exact Int.cast_div (Finset.dvd_lcm (Finset.mem_univ q)) (Int.cast_ne_zero.2 (i.d_pos q).ne')

/-- `H~_i` is `H_T` of the double lattice with form `ε̂`-block and `D = lcm d`: in `H~_i`, the
generators `x_{e_p}`, `x_{f_q}` of `LinearMap.BilinForm.HeisenbergAlgebra` satisfy FG's
relations (67)-(68), `[x_p, x_q] = 2πiħ ε_pq/d_q = 2πiħ ε̂_pq`, `[x_p, b_q] = 2πiħ_p δ_pq`.
Catalogue: qt-con-heisenberg-algebra-h-i-acting-on-a-i. -/
theorem heisenbergAlgebra_agreement {I : Type} [Fintype I] [DecidableEq I]
    (i : Feed I) (ħ : ℝ) (p q : I) :
    let x : I ⊕ I → LinearMap.BilinForm.HeisenbergAlgebra i.doubleQuantumForm ħ
        (Finset.univ.lcm i.d) := fun r =>
      LinearMap.BilinForm.HeisenbergAlgebra.x _ _ _ (i.toFeedLattice.doubleBasis r)
    x (.inl p) * x (.inl q) - x (.inl q) * x (.inl p) =
        algebraMap ℂ (i.heisenbergAlgebra ħ)
          (((2 * Real.pi * ħ * ((i.ε p q : ℝ) / i.d q) : ℝ) : ℂ) * Complex.I) ∧
      x (.inl p) * x (.inr q) - x (.inr q) * x (.inl p) =
        algebraMap ℂ (i.heisenbergAlgebra ħ)
          (if p = q then ((2 * Real.pi * (ħ / i.d p) : ℝ) : ℂ) * Complex.I else 0) := by
  intro x
  have hD : ((Finset.univ.lcm i.d : ℤ) : ℝ) ≠ 0 := by
    have he : 0 < Finset.univ.lcm i.d / i.d q := i.integralLanglandsDual.d_pos q
    exact Int.cast_ne_zero.2 fun h => by rw [h, Int.zero_ediv] at he; exact he.false
  have hd : ∀ r, (i.d r : ℝ) ≠ 0 := fun r => Int.cast_ne_zero.2 (i.d_pos r).ne'
  refine ⟨?_, ?_⟩
  · dsimp only [x]
    rw [x_mul_x, add_sub_cancel_left, doubleForm_inl_inl]
    congr 1
    rw [mul_left_inj' Complex.I_ne_zero, Complex.ofReal_inj, Int.cast_mul, langlandsDual_d_cast]
    field_simp [hd q]
  · dsimp only [x]
    rw [x_mul_x, add_sub_cancel_left, doubleForm_inl_inr]
    split_ifs with h
    · subst h
      congr 1
      rw [mul_left_inj' Complex.I_ne_zero, Complex.ofReal_inj, langlandsDual_d_cast]
      field_simp [hd p]
    · simp

/-- The generators `x_p, b_p` of `H~_i` span `H_T`'s generators: for every `v` of the double
lattice, `LinearMap.BilinForm.HeisenbergAlgebra.x v = Σ_r v_r • heisenbergAlgebraGen r`
(`H_T`'s `x` is additive in `v`, and `heisenbergAlgebraGen` is `x` on the double basis).
Catalogue: qt-con-heisenberg-algebra-h-i-acting-on-a-i. -/
theorem heisenbergAlgebraGen_agreement {I : Type} [Fintype I] [DecidableEq I]
    (i : Feed I) (ħ : ℝ) (v : i.toFeedLattice.DoubleLattice) :
    (LinearMap.BilinForm.HeisenbergAlgebra.x i.doubleQuantumForm ħ (Finset.univ.lcm i.d) v :
      i.heisenbergAlgebra ħ) =
      ∑ r, i.toFeedLattice.doubleBasis.repr v r • i.heisenbergAlgebraGen ħ r := by
  let φ : i.toFeedLattice.DoubleLattice →+ i.heisenbergAlgebra ħ :=
    AddMonoidHom.mk' (LinearMap.BilinForm.HeisenbergAlgebra.x _ _ _) fun u w => by
      have h := RingQuot.mkAlgHom_rel ℂ
        (s := LinearMap.BilinForm.HeisenbergAlgebra.Rel i.doubleQuantumForm ħ
          (Finset.univ.lcm i.d)) (Or.inl ⟨u, w, rfl, rfl⟩)
      simpa only [LinearMap.BilinForm.HeisenbergAlgebra.x, map_add] using h
  show φ v = _
  conv_lhs => rw [← i.toFeedLattice.doubleBasis.sum_repr v]
  rw [map_sum]
  exact Finset.sum_congr rfl fun r _ => map_zsmul φ _ _

/-- Rank one: the log coordinate `a = log 2` is the positive point `A = exp a = 2`.
Catalogue: qt-def-logarithmic-feed-a-space-and-its-hilbert-space. -/
theorem logCoordinatesEquiv_log_two :
    (logCoordinatesEquiv Unit (fun _ => Real.log 2) : Unit → ℝ) = fun _ => 2 := by
  funext b
  show Real.exp (Real.log 2) = 2
  exact Real.exp_log two_pos

/-- On `A`, `α-_1 = [1]+ a_0 + [0]+ a_1 = a_0` (`ε_10 = -1`, `ε_11 = 0`).
Catalogue: qt-con-heisenberg-algebra-h-i-acting-on-a-i. -/
theorem alphaMinus_A1 (a : Fin 2 → ℂ) : feedA.alphaMinus 1 a = a 0 := by
  simp [Feed.alphaMinus, Fin.sum_univ_two, feedA, max_def]

end ClusterAlgebra.HeisenbergSanity

namespace ClusterAlgebra.HeisenbergSanity

/-- `d∨∨_q = D∨ d_q / D` in `ℂ` (`D = lcm d`, `D∨ = lcm d∨`). -/
theorem dualDualD_cast {I : Type} [Fintype I] [DecidableEq I] (i : Feed I) (q : I) :
    ((i.integralLanglandsDual.integralLanglandsDual.d q : ℤ) : ℂ) =
      ((Finset.univ.lcm i.integralLanglandsDual.d : ℤ) : ℂ) * (i.d q : ℂ) /
        ((Finset.univ.lcm i.d : ℤ) : ℂ) := by
  have hd : (i.d q : ℂ) ≠ 0 := Int.cast_ne_zero.2 (i.d_pos q).ne'
  have he : 0 < Finset.univ.lcm i.d / i.d q := i.integralLanglandsDual.d_pos q
  have hD : Finset.univ.lcm i.d ≠ 0 := fun h => by rw [h, Int.zero_ediv] at he; exact he.false
  have he' : ((i.integralLanglandsDual.d q : ℤ) : ℂ) ≠ 0 :=
    Int.cast_ne_zero.2 (i.integralLanglandsDual.d_pos q).ne'
  have h1 : ((i.integralLanglandsDual.d q : ℤ) : ℂ) = ((Finset.univ.lcm i.d : ℤ) : ℂ) / i.d q := by
    simp only [Feed.integralLanglandsDual]
    exact Int.cast_div (Finset.dvd_lcm (Finset.mem_univ q)) hd
  have h2 : ((i.integralLanglandsDual.integralLanglandsDual.d q : ℤ) : ℂ) =
      ((Finset.univ.lcm i.integralLanglandsDual.d : ℤ) : ℂ) / i.integralLanglandsDual.d q := by
    simp only [Feed.integralLanglandsDual]
    exact Int.cast_div (Finset.dvd_lcm (Finset.mem_univ q)) he'
  have : ((Finset.univ.lcm i.d : ℤ) : ℂ) ≠ 0 := Int.cast_ne_zero.2 hD
  rw [h2, h1]
  field_simp

/-- The parameter of `D^{i∨}_{q∨}`: `t∨^(D∨/d∨_p) = exp(πi d_p/ħ) = exp(πi/ħ_p)`, FG's `q∨_p`,
for every feed; for `ħ ≠ 0` this is the printed set-up, at `ħ = 0` both sides are `1`.
Catalogue: qt-con-langlands-modular-duality-for-the-heisenberg-quantum-torus-a. -/
theorem langlandsDualParameter_pow {I : Type} [Fintype I] [DecidableEq I]
    (i : Feed I) (ħ : ℝ) (p : I) :
    ((modularParameter ((Finset.univ.lcm i.d / ħ : ℝ) : ℂ) (Finset.univ.lcm i.integralLanglandsDual.d) :
      ℂˣ) : ℂ) ^ (Finset.univ.lcm i.integralLanglandsDual.d / i.integralLanglandsDual.d p) =
      Complex.exp (Real.pi * Complex.I * i.d p / ħ) := by
  have hn : 0 < Finset.univ.lcm i.integralLanglandsDual.d / i.integralLanglandsDual.d p :=
    i.integralLanglandsDual.integralLanglandsDual.d_pos p
  have hD' : Finset.univ.lcm i.integralLanglandsDual.d ≠ 0 := fun h => by
    rw [h, Int.zero_ediv] at hn; exact hn.false
  have hD : Finset.univ.lcm i.d ≠ 0 := fun h => by
    have he : 0 < Finset.univ.lcm i.d / i.d p := i.integralLanglandsDual.d_pos p
    rw [h, Int.zero_ediv] at he; exact he.false
  have hc : ((Finset.univ.lcm i.integralLanglandsDual.d / i.integralLanglandsDual.d p : ℤ) : ℂ) =
      ((Finset.univ.lcm i.integralLanglandsDual.d : ℤ) : ℂ) * (i.d p : ℂ) /
        ((Finset.univ.lcm i.d : ℤ) : ℂ) := dualDualD_cast i p
  simp only [modularParameter, Units.val_mk0]
  rw [← Complex.exp_int_mul, hc]
  congr 1
  rcases eq_or_ne ħ 0 with rfl | hħ
  · simp
  have : ((Finset.univ.lcm i.d : ℤ) : ℂ) ≠ 0 := Int.cast_ne_zero.2 hD
  have : ((Finset.univ.lcm i.integralLanglandsDual.d : ℤ) : ℂ) ≠ 0 := Int.cast_ne_zero.2 hD'
  have : (ħ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hħ
  push_cast
  field_simp

/-- The edge `ħ = 0` of the printed domain (`ħ∨ = 1/ħ`): the parameter of `D^{i∨}_{q∨}` is the
junk value `t∨ = 1`, so the torus is commutative there.
Catalogue: qt-con-langlands-modular-duality-for-the-heisenberg-quantum-torus-a. -/
theorem langlandsDualParameter_zero {I : Type} [Fintype I] [DecidableEq I] (i : Feed I) :
    modularParameter ((Finset.univ.lcm i.d / (0 : ℝ) : ℝ) : ℂ) (Finset.univ.lcm i.integralLanglandsDual.d)
      = 1 := by
  ext
  simp [modularParameter]

/-- Inside the printed domain: on `A` (`d = (1,2)`, `D = 2`, `d∨ = (2,1)`, `D∨ = 2`) at `ħ = 2`,
`ħ_0 = 2` and FG's `q∨_0 = exp(πi/ħ_0) = i`; the parameter of `D^{A∨}_{q∨}` gives it.
Catalogue: qt-con-langlands-modular-duality-for-the-heisenberg-quantum-torus-a. -/
theorem langlandsDualParameter_A :
    ((modularParameter ((Finset.univ.lcm feedA.d / (2 : ℝ) : ℝ) : ℂ)
      (Finset.univ.lcm feedA.integralLanglandsDual.d) : ℂˣ) : ℂ) ^
      (Finset.univ.lcm feedA.integralLanglandsDual.d / feedA.integralLanglandsDual.d 0) = Complex.I := by
  rw [langlandsDualParameter_pow]
  have : ((feedA.d 0 : ℤ) : ℂ) = 1 := by simp [feedA]
  rw [this]
  convert Complex.exp_pi_div_two_mul_I using 2
  push_cast
  ring

/-- In `D^{i∨}_{q∨}`, `X∨_p X∨_q = exp(2πi ε_pq d_p/ħ) X∨_q X∨_p`, for every feed: FG's
`[x̂∨_p, x̂∨_q] = 2πiħ ε̂_pq/(ħ_p ħ_q) = 2πi ε_pq d_p/ħ` (`ε̂_pq = ε_pq/d_q`, `ħ_p = ħ/d_p`); at
`ħ = 0` both sides have factor `1`.
Catalogue: qt-con-langlands-modular-duality-for-the-heisenberg-quantum-torus-a. -/
theorem langlandsDualDoubleQuantumTorus_X_X {I : Type} [Fintype I] [DecidableEq I]
    (i : Feed I) (ħ : ℝ) (p q : I) :
    (i.integralLanglandsDual.doubleX ℂ _ p * i.integralLanglandsDual.doubleX ℂ _ q :
      i.langlandsDualDoubleQuantumTorus ħ) =
      algebraMap ℂ _ (Complex.exp (2 * Real.pi * Complex.I * ((i.ε p q * i.d p : ℤ) : ℂ) / ħ)) *
        (i.integralLanglandsDual.doubleX ℂ _ q * i.integralLanglandsDual.doubleX ℂ _ p :
          i.langlandsDualDoubleQuantumTorus ħ) := by
  simp only [Feed.doubleX]
  rw [monomial_comm, doubleForm_inl_inl, doubleForm_inl_inl]
  congr 2
  have hn : 0 < Finset.univ.lcm i.integralLanglandsDual.d / i.integralLanglandsDual.d p :=
    i.integralLanglandsDual.integralLanglandsDual.d_pos p
  have hD' : Finset.univ.lcm i.integralLanglandsDual.d ≠ 0 := fun h => by
    rw [h, Int.zero_ediv] at hn; exact hn.false
  have hD : Finset.univ.lcm i.d ≠ 0 := fun h => by
    have he : 0 < Finset.univ.lcm i.d / i.d p := i.integralLanglandsDual.d_pos p
    rw [h, Int.zero_ediv] at he; exact he.false
  have hε : ∀ a b, i.integralLanglandsDual.ε a b = -i.ε b a := fun _ _ => rfl
  have hs : ((i.ε q p : ℤ) : ℂ) * (i.d q : ℂ) = -((i.ε p q : ℂ) * (i.d p : ℂ)) := by
    exact_mod_cast i.skew q p
  rw [Units.val_zpow_eq_zpow_val]
  simp only [modularParameter, Units.val_mk0]
  rw [← Complex.exp_int_mul]
  congr 1
  rw [hε, hε]
  push_cast
  rw [dualDualD_cast, dualDualD_cast]
  rcases eq_or_ne ħ 0 with rfl | hħ
  · simp
  have : ((Finset.univ.lcm i.d : ℤ) : ℂ) ≠ 0 := Int.cast_ne_zero.2 hD
  have : ((Finset.univ.lcm i.integralLanglandsDual.d : ℤ) : ℂ) ≠ 0 := Int.cast_ne_zero.2 hD'
  have : (ħ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hħ
  field_simp
  linear_combination (-1 : ℂ) * hs

/-- The sign of the `X∨X∨` factor: on `A` (`ε_01 = 2`, `d_0 = 1`) at `ħ = 8`, in `D^{A∨}_{q∨}`,
`X∨_0 X∨_1 = exp(2πi·2/8) X∨_1 X∨_0 = i X∨_1 X∨_0` (not `-i`).
Catalogue: qt-con-langlands-modular-duality-for-the-heisenberg-quantum-torus-a. -/
theorem langlandsDualDoubleQuantumTorus_X_X_A :
    (feedA.integralLanglandsDual.doubleX ℂ _ 0 * feedA.integralLanglandsDual.doubleX ℂ _ 1 :
      feedA.langlandsDualDoubleQuantumTorus 8) =
      algebraMap ℂ _ Complex.I *
        (feedA.integralLanglandsDual.doubleX ℂ _ 1 * feedA.integralLanglandsDual.doubleX ℂ _ 0 :
          feedA.langlandsDualDoubleQuantumTorus 8) := by
  simp only [Feed.doubleX]
  rw [monomial_comm, doubleForm_inl_inl, doubleForm_inl_inl]
  congr 2
  have h1 : feedA.integralLanglandsDual.integralLanglandsDual.d 1 = 2 := by
    show Finset.univ.lcm feedA.integralLanglandsDual.d / feedA.integralLanglandsDual.d 1 = 2
    rw [lcm_dual_A, dualD_A]; decide
  have hε : ∀ a b, feedA.integralLanglandsDual.ε a b = -feedA.ε b a := fun _ _ => rfl
  have hn : -feedA.ε 1 0 * 2 - -feedA.ε 0 1 * 1 = 4 := by decide
  rw [hε, hε, dualDualD_A, h1, hn, Units.val_zpow_eq_zpow_val]
  simp only [modularParameter, Units.val_mk0, lcm_A, lcm_dual_A]
  rw [← Complex.exp_int_mul]
  convert Complex.exp_pi_div_two_mul_I using 2
  push_cast
  ring

/-- The edge `ħ = 0` of the printed domain: there `D^{i∨}_{q∨}` is the declared junk, `t∨ = 1`,
and `X∨_p X∨_q = X∨_q X∨_p` for every feed.
Catalogue: qt-con-langlands-modular-duality-for-the-heisenberg-quantum-torus-a. -/
theorem langlandsDualDoubleQuantumTorus_zero_comm {I : Type} [Fintype I] [DecidableEq I]
    (i : Feed I) (p q : I) :
    (i.integralLanglandsDual.doubleX ℂ _ p * i.integralLanglandsDual.doubleX ℂ _ q :
      i.langlandsDualDoubleQuantumTorus 0) =
      (i.integralLanglandsDual.doubleX ℂ _ q * i.integralLanglandsDual.doubleX ℂ _ p :
        i.langlandsDualDoubleQuantumTorus 0) := by
  rw [langlandsDualDoubleQuantumTorus_X_X]
  simp

end ClusterAlgebra.HeisenbergSanity

