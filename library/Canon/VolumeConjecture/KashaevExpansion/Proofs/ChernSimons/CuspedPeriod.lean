/-
The cocycle of Cheeger, Chern and Simons on the image of a chain of hyperbolic space.
-/
import Canon.Lemmas.Gauge.CheegerChernSimons.ChainCocycleBoundary
import Canon.Lemmas.Geometry.Manifold.ClosedFormBoundary
import Canon.VolumeConjecture.KashaevExpansion.Proofs.ChernSimons.CuspedGauge
import Canon.VolumeConjecture.KashaevExpansion.Proofs.ChernSimons.CuspedIntegrals

/-!
# The cocycle on chains of hyperbolic space

A smooth map `F` of hyperbolic space to `SL(3, ℂ)` carries a chain of simplices that are smooth in
the coordinates `(x, y, t)` to a smooth chain.  The cocycle of that chain is the sum of the
integrals of the cubic density of `F` plus the left invariant boundary term.

## Main results

* `VolumeConjecture.Expansion.exists_chainCocycle_push_eq`: the value of the cocycle.
-/

noncomputable section

open MeasureTheory Set Manifold SingularSubdivision Matrix
open scoped MatrixGroups Matrix.Norms.L2Operator ContDiff Manifold Real

set_option maxSynthPendingDepth 3

namespace VolumeConjecture.Expansion

open Hyperbolic Hyperbolic.UpperHalfSpace

/-- A height moved to a positive one, the heights from `m` on being fixed. -/
def liftHeight (m s : ℝ) : ℝ := m / 2 + Real.smoothTransition (2 * s / m - 1) * (s - m / 2)

/-- The moved height is positive. -/
theorem liftHeight_pos {m : ℝ} (hm : 0 < m) (s : ℝ) : 0 < liftHeight m s := by
  rw [liftHeight]
  rcases le_or_gt (m / 2) s with h | h
  · have := mul_nonneg (Real.smoothTransition.nonneg (2 * s / m - 1)) (sub_nonneg.2 h)
    linarith
  · rw [Real.smoothTransition.zero_of_nonpos (by rw [sub_nonpos, div_le_one hm]; linarith)]
    linarith

/-- Heights from `m` on are fixed. -/
theorem liftHeight_of_le {m s : ℝ} (hm : 0 < m) (hs : m ≤ s) : liftHeight m s = s := by
  rw [liftHeight, Real.smoothTransition.one_of_one_le
    (by rw [le_sub_iff_add_le, le_div_iff₀ hm]; linarith)]
  ring

/-- The moved height is smooth. -/
theorem contDiff_liftHeight (m : ℝ) : ContDiff ℝ ∞ (liftHeight m) := by
  unfold liftHeight
  exact contDiff_const.add ((Real.smoothTransition.contDiff.comp
    (((contDiff_const.mul contDiff_id).div_const m).sub contDiff_const)).mul
    (contDiff_id.sub contDiff_const))

/-- The alternated trace of the values of `M⁻¹ dM` on three vectors is their determinant times
its value on the coordinate vectors. -/
theorem alternatedTrace_leftLog {n : ℕ} (M : ℂ × ℝ → Matrix (Fin n) (Fin n) ℂ) (x : ℂ × ℝ)
    (w : Fin 3 → ℂ × ℝ) :
    alternatedTrace (leftLog M x (w 0)) (leftLog M x (w 1)) (leftLog M x (w 2)) =
      (coordinateBasis.det w : ℂ) * alternatedTrace (leftLog M x (1, 0))
        (leftLog M x (Complex.I, 0)) (leftLog M x (0, 1)) := by
  have h : ∀ v : ℂ × ℝ, leftLog M x v = (v.1.re : ℂ) • leftLog M x (1, 0) +
      ((v.1.im : ℂ) • leftLog M x (Complex.I, 0) + (v.2 : ℂ) • leftLog M x (0, 1)) := fun v => by
    have e : v = v.1.re • ((1, 0) : ℂ × ℝ) + (v.1.im • (Complex.I, 0) + v.2 • (0, 1)) := by
      refine Prod.ext (Complex.ext ?_ ?_) ?_ <;> simp
    conv_lhs => rw [e]
    simp only [leftLog, map_add, map_smul, mul_add, mul_smul_comm, Complex.coe_smul]
  rw [h (w 0), h (w 1), h (w 2), alternatedTrace_linearCombination, Module.Basis.det_apply,
    Matrix.det_fin_three]
  simp only [Module.Basis.toMatrix_apply, coordinateBasis_repr, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, Complex.ofReal_sub, Complex.ofReal_add,
    Complex.ofReal_mul]
  ring

variable {M : ℂ × ℝ → Matrix (Fin 3) (Fin 3) ℂ} {c : (Fin 4 → ℝ) → ℂ × ℝ}
  {g : Gauge.GaugeTransformation 𝓘(ℝ, Fin 4 → ℝ) (Fin 4 → ℝ) (Gauge.specialLinearMker 3)}

/-- A component of the cubic form on the standard simplex of a composite `M ∘ c` is minus six
times the pull back of the cubic density of `M`. -/
theorem realCubicForm_comp_apply (L : ℂ →L[ℝ] ℝ) (hc : ContDiff ℝ ∞ c)
    (hM : ∀ a, ContDiffAt ℝ ∞ M (c a)) (hg : ∀ a, g a = M (c a)) {x : Fin 3 → ℝ}
    (hx : x ∈ affineSimplex 3) :
    (Gauge.realCubicForm L g ((SmoothSimplex.inclusion 3).affine 𝓘(ℝ, Fin 4 → ℝ) x) fun j =>
        mfderivWithin 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 4 → ℝ)
          ((SmoothSimplex.inclusion 3).affine 𝓘(ℝ, Fin 4 → ℝ)) (affineSimplex 3) x
          (Pi.single j (1 : ℝ))) =
      L (-6 * simplexPullback (cubicDensity M) (fun y => c (Fin.cons (1 - ∑ j, y j) y)) x) := by
  set A : (Fin 3 → ℝ) → Fin 4 → ℝ := fun y => Fin.cons (1 - ∑ j, y j) y with hAdef
  have hA : EqOn ((SmoothSimplex.inclusion 3).affine 𝓘(ℝ, Fin 4 → ℝ)) A (affineSimplex 3) :=
    fun y hy => by
      rw [SmoothSimplex.affine, dif_pos hy]
      rfl
  have hu : UniqueDiffWithinAt ℝ (affineSimplex 3) x :=
    uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.1 (AffineSimplex.uniqueMDiffWithinAt hx)
  have hcd : Differentiable ℝ c := hc.differentiable (by simp)
  have hAd : DifferentiableWithinAt ℝ A (affineSimplex 3) x :=
    ((AffineSimplex.contDiff_cons 3).differentiable (by simp) x).differentiableWithinAt
  set P := fderivWithin ℝ A (affineSimplex 3) x
  set a := A x with ha
  have hP : mfderivWithin 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 4 → ℝ)
      ((SmoothSimplex.inclusion 3).affine 𝓘(ℝ, Fin 4 → ℝ)) (affineSimplex 3) x = P := by
    rw [mfderivWithin_eq_fderivWithin]
    exact fderivWithin_congr hA (hA hx)
  have hcomp : fderivWithin ℝ (fun y => c (A y)) (affineSimplex 3) x = (fderiv ℝ c a).comp P :=
    fderiv_comp_fderivWithin (g := c) x (hcd a) hAd hu
  have hθ : ∀ v : TangentSpace 𝓘(ℝ, Fin 4 → ℝ) a, g.maurerCartan a ![v] =
      leftLog M (c a) (fderiv ℝ c a (NormedSpace.fromTangentSpace a v)) := by
    intro v
    rw [Gauge.GaugeTransformation.maurerCartan_apply,
      Gauge.GaugeTransformation.differentialForm_apply, hg, leftLog]
    refine congrArg ((M (c a)).adjugate * ·) ?_
    have e : (⇑g : (Fin 4 → ℝ) → Matrix (Fin 3) (Fin 3) ℂ) = M ∘ c := funext hg
    have d := fderiv_comp a ((hM a).differentiableAt (by simp)) (hcd a)
    show mfderiv 𝓘(ℝ, Fin 4 → ℝ) 𝓘(ℝ, Matrix (Fin 3) (Fin 3) ℂ) (⇑g) a v = _
    rw [e, mfderiv_eq_fderiv, d]
    rfl
  rw [hA hx, hP, Gauge.realCubicForm_apply]
  refine congrArg L ?_
  erw [hθ, hθ, hθ]
  show (3 : ℝ) • alternatedTrace (leftLog M (c a) (fderiv ℝ c a (P (Pi.single 0 1))))
    (leftLog M (c a) (fderiv ℝ c a (P (Pi.single 1 1))))
    (leftLog M (c a) (fderiv ℝ c a (P (Pi.single 2 1)))) = _
  rw [alternatedTrace_leftLog M (c a) fun j => fderiv ℝ c a (P (Pi.single j 1)), simplexPullback,
    hcomp, cubicDensity, Complex.real_smul, Complex.real_smul]
  simp only [ContinuousLinearMap.comp_apply]
  push_cast
  ring

/-- Minus a sixth of the cubic period of a composite `M ∘ c` on the standard simplex is the
integral of the cubic density of `M` over `c`. -/
theorem neg_sixth_cubicPeriod_inclusion (hc : ContDiff ℝ ∞ c)
    (hM : ∀ a, ContDiffAt ℝ ∞ M (c a)) (hg : ∀ a, g a = M (c a)) :
    -(1 / 6) * Gauge.cubicPeriod g (Finsupp.single (SmoothSimplex.inclusion 3) (1 : ℤ)) =
      ∫ x in affineSimplex 3,
        simplexPullback (cubicDensity M) (fun y => c (Fin.cons (1 - ∑ j, y j) y)) x := by
  set X : (Fin 3 → ℝ) → ℂ := fun x =>
    simplexPullback (cubicDensity M) (fun y => c (Fin.cons (1 - ∑ j, y j) y)) x
  have hS : MeasurableSet (affineSimplex 3) := (AffineSimplex.isClosed 3).measurableSet
  have hint : ∀ L : ℂ →L[ℝ] ℝ, IntegrableOn (fun x => L (-6 * X x)) (affineSimplex 3) := fun L =>
    ((SmoothSimplex.inclusion 3).integrableOn_integrand
      (Gauge.isSmoothForm_realCubicForm L g)).congr_fun
        (fun x hx => realCubicForm_comp_apply L hc hM hg hx) hS
  have hval : ∀ L : ℂ →L[ℝ] ℝ, Manifold.chainIntegral 𝓘(ℝ, Fin 4 → ℝ) (Gauge.realCubicForm L g)
      (Finsupp.single (SmoothSimplex.inclusion 3) (1 : ℤ)) =
        ∫ x in affineSimplex 3, L (-6 * X x) := fun L => by
    rw [chainIntegral_single, Int.cast_one, one_mul]
    exact setIntegral_congr_fun hS fun x hx => realCubicForm_comp_apply L hc hM hg hx
  have hY : IntegrableOn (fun x => -6 * X x) (affineSimplex 3) := by
    refine IntegrableOn.congr_fun
      ((hint Complex.reCLM).ofReal.add ((hint Complex.imCLM).ofReal.mul_const Complex.I))
      (fun x _ => Complex.re_add_im _) hS
  have hper : Gauge.cubicPeriod g (Finsupp.single (SmoothSimplex.inclusion 3) (1 : ℤ)) =
      ∫ x in affineSimplex 3, -6 * X x :=
    Complex.ext ((hval Complex.reCLM).trans (Complex.reCLM.integral_comp_comm hY))
      ((hval Complex.imCLM).trans (Complex.imCLM.integral_comp_comm hY))
  rw [hper, integral_const_mul, ← mul_assoc]
  norm_num

/-- **The cocycle on a pushed chain.** A left invariant homomorphism `D` on two-chains, zero on
simplices in cosets of `N`, by which the cocycle of the image of a smooth chain under a smooth map
of hyperbolic space differs from the integrals of the cubic density. -/
theorem exists_chainCocycle_push_eq :
    ∃ D : SChain (SpecialLinearGroup (Fin 3) ℂ) 2 →+
        ℂ ⧸ AddSubgroup.zmultiples (4 * (π : ℂ) ^ 2),
      (∀ a z, D (push ⟨fun b => a * b, continuous_const_mul a⟩ 2 z) = D z) ∧
      (∀ (τ : C(Splx 2, SpecialLinearGroup (Fin 3) ℂ)) a,
        (∀ t, a⁻¹ * τ t ∈ Ptolemy.unipotentSubgroup 3) → D (Finsupp.single τ 1) = 0) ∧
      ∀ F : C(UpperHalfSpace, SpecialLinearGroup (Fin 3) ℂ),
        ContDiffOn ℝ ∞ (squareMatrix F) {y | 0 < y.2} →
        ∀ z : SChain UpperHalfSpace 3,
          (∀ τ ∈ z.support,
            IsSmoothOnSimplex 𝓘(ℝ, ℂ × ℝ) (ℂ × ℝ) 3 (coords ∘ τ)) →
          Gauge.chainCocycle 3 (push F 3 z) =
            ((z.sum fun τ k => k • simplexIntegral (cubicDensity (squareMatrix F)) (coords ∘ τ) :
              ℂ) : ℂ ⧸ AddSubgroup.zmultiples (4 * (π : ℂ) ^ 2)) +
              D (sbdry _ 2 (push F 3 z)) := by
  obtain ⟨D, h1, h2, h3⟩ := Gauge.exists_chainCocycleBoundary 3
  refine ⟨D, h1, h2, fun F hF z hz => ?_⟩
  have key : ∀ τ ∈ z.support, Gauge.chainCocycle 3 (push F 3 (Finsupp.single τ 1)) =
      ((simplexIntegral (cubicDensity (squareMatrix F)) (coords ∘ τ) : ℂ) :
        ℂ ⧸ AddSubgroup.zmultiples (4 * (π : ℂ) ^ 2)) +
        D (sbdry _ 2 (push F 3 (Finsupp.single τ 1))) := by
    intro τ hτ
    obtain ⟨f, hf, hσ⟩ := SmoothSimplex.exists_eq_map_inclusion
      (⟨coords ∘ τ, hz τ hτ⟩ : SmoothSimplex 𝓘(ℝ, ℂ × ℝ) (ℂ × ℝ) 3)
    have hτf : ∀ t : Splx 3, coords (τ t) = f t.1 := fun t => congrFun (congrArg Subtype.val hσ) t
    have hfd : ContDiff ℝ ∞ f := contMDiff_iff_contDiff.1 hf
    obtain ⟨t₀, ht₀, hmin⟩ := (isCompact_stdSimplex ℝ (Fin 4)).exists_isMinOn
      ⟨_, single_mem_stdSimplex ℝ 0⟩ hfd.continuous.snd.continuousOn
    set m := (f t₀).2
    have hm : 0 < m := by
      show 0 < (f t₀).2
      rw [← hτf ⟨t₀, ht₀⟩, coords_snd]
      exact (τ _).t_pos
    set c : (Fin 4 → ℝ) → ℂ × ℝ := fun a => ((f a).1, liftHeight m (f a).2)
    have hc : ContDiff ℝ ∞ c := hfd.fst.prodMk ((contDiff_liftHeight m).comp hfd.snd)
    have hpos : ∀ a, 0 < (c a).2 := fun a => liftHeight_pos hm _
    have hM : ∀ a, ContDiffAt ℝ ∞ (squareMatrix F) (c a) := fun a =>
      hF.contDiffAt (isOpen_upperHalf.mem_nhds (hpos a))
    have hdet : ∀ a, (squareMatrix F (c a)).det = 1 := fun a => by
      rw [squareMatrix, dif_pos (hpos a)]
      exact (F _).2
    have hmem : ∀ a, squareMatrix F (c a) ∈ Gauge.detSlit 3 := fun a => by
      show (squareMatrix F (c a)).det ∈ Complex.slitPlane
      rw [hdet]
      exact Complex.one_mem_slitPlane
    set v : (Fin 4 → ℝ) → Gauge.detSlit 3 := fun a => Gauge.intoDetSlit 3 (squareMatrix F (c a))
    have hv : ContMDiff 𝓘(ℝ, Fin 4 → ℝ) 𝓘(ℝ, Matrix (Fin 3) (Fin 3) ℂ) ∞ v :=
      (Gauge.contMDiffOn_intoDetSlit 3).comp_contMDiff
        (contMDiff_iff_contDiff.2 (contDiff_iff_contDiffAt.2 fun a => (hM a).comp a hc.contDiffAt))
        hmem
    have hv1 : ∀ a, (v a).1 = squareMatrix F (c a) := fun a =>
      Gauge.coe_intoDetSlit 3 (hmem a)
    have hcτ : ∀ t : Splx 3, c t.1 = coords (τ t) := fun t => by
      rw [hτf]
      exact Prod.ext rfl (liftHeight_of_le hm (hmin t.2))
    have hd : toSChain 3 (Finsupp.single ((SmoothSimplex.inclusion 3).map hv) (1 : ℤ)) =
        push (Gauge.slInclusion 3) 3 (push F 3 (Finsupp.single τ 1)) := by
      rw [push_single, push_single]
      refine Finsupp.mapDomain_single.trans (congrArg (Finsupp.single · 1) ?_)
      refine ContinuousMap.ext fun t => Subtype.ext ?_
      show (v t.1).1 = (F (τ t)).1
      rw [hv1, hcτ, squareMatrix_coords]
    have hg : ∀ a, (Gauge.unitDet 3).comap hv a = squareMatrix F (c a) := fun a => by
      rw [Gauge.GaugeTransformation.comap_apply,
        Gauge.unitDet_apply_of_det_eq_one 3 (by rw [hv1, hdet]), hv1]
    rw [h3 _ _ hd, ← pushChain_single hv, ← Gauge.cubicPeriod_comap,
      neg_sixth_cubicPeriod_inclusion hc hM hg]
    congr 2
    have heq : EqOn (simplexCoords (coords ∘ τ)) (fun y => c (Fin.cons (1 - ∑ j, y j) y))
        (affineSimplex 3) := fun y hy => by
      rw [simplexCoords, dif_pos hy]
      exact (hcτ _).symm
    refine setIntegral_congr_fun (AffineSimplex.isClosed 3).measurableSet fun x hx => ?_
    simp only [simplexPullback]
    rw [fderivWithin_congr heq (heq hx), heq hx]
  have h := Finset.sum_congr rfl fun τ hτ => congrArg (z τ • ·) (key τ hτ)
  simp only [smul_add, Finset.sum_add_distrib, ← QuotientAddGroup.mk_zsmul,
    ← QuotientAddGroup.mk_sum, ← map_zsmul, ← map_sum, Finsupp.smul_single, smul_eq_mul,
    mul_one] at h
  rw [show ∑ τ ∈ z.support, Finsupp.single τ (z τ) = z from z.sum_single] at h
  exact h

end VolumeConjecture.Expansion

end
