/-
Tests for the pointwise linearised Seiberg-Witten operator.
-/
import Canon.SeibergWitten.LinearizationSymbol
import Canon.SeibergWitten.Monopole
import Canon.SeibergWitten.Dirac.Sanity
import Canon.Lemmas.SeibergWitten.Dirac
import Mathlib.Tactic

/-!
# Tests for the linearised operator at a point

The operator is the derivative of the Seiberg-Witten map on spinors and one-forms, and contains
the infinitesimal gauge action and its adjoint as in the source.  Its principal symbol is
computed, is injective for nonzero covectors (ellipticity) and is skew for the scalar product of
the source, and the operator is formally self-adjoint for the volume of the frame: for two jets
the difference `⟨T v, w⟩ - ⟨v, T w⟩` is a divergence.  Values are computed on flat space and in
the frame `∂/∂(x 0), exp (x 0) ∂/∂(x 1), ∂/∂(x 2)`, whose fields do not commute.
-/

namespace SeibergWitten

open scoped Manifold ContDiff
open Set Quaternion Manifold

/-- The pointwise scalar product of the source on triples of a spinor, an imaginary valued
one-form and an imaginary valued function: the real part of the Hermitian product of the
spinors plus the products of the components. -/
noncomputable def tripleInner (n : Fin 3 → ℝ) (v w : ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) : ℝ :=
  (spinorInner n v.1 w.1).re + v.2.1 ⬝ᵥ w.2.1 + v.2.2 * w.2.2

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {e : Fin 3 → (x : M) → TangentSpace I x}

/-- The infinitesimal gauge action, (I, 10) of the source: on a function alone the operator is
`i f ↦ (-(i f) ψ, 2 d(i f), 0)`. -/
theorem linearizationSymbol_function (he : IsLocalFrameOn I E ∞ e univ)
    (u : (x : M) → TangentSpace I x) (x : M) (ψ : ℍ[ℝ]) (a : Fin 3 → ℝ) (f : ℝ)
    (df : Fin 3 → ℝ) :
    linearizationSymbol he u x ψ a ((0, 0, f), fun i => (0, 0, df i)) =
      (-(f • spinorSMul (direction he u x) Complex.I ψ), fun k => 2 * df k, 0) := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · have hc : ∀ v : Fin 3 → ℝ, clifford v 0 = 0 := fun v => by simp [clifford]
    simp [linearizationSymbol, linearizationSpinor, dirac, spinorDeriv, clifford_zero_left, hc,
      spinorSMul]
  · funext k
    simp [linearizationSymbol, linearizationForm, quadraticPolar_apply, spinorInner, spinorSMul]
  · simp [linearizationSymbol, linearizationFunction, spinorInner]

/-- The operator on spinors and one-forms is the linearisation of the Seiberg-Witten map: along
the line `t ↦ (ψ + t φ, A + t i b)` the Seiberg-Witten map is its value at `(ψ, A)` plus `t`
times the first two components of the operator on `(φ, i b, 0)` plus `t²` times the quadratic
term `((1/2) c(i b) φ, (1/2) q(φ))`. -/
theorem seibergWittenAt_add_smul (he : IsLocalFrameOn I E ∞ e univ)
    (u : (x : M) → TangentSpace I x) (η : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) (x : M)
    (ψ φ : ℍ[ℝ]) (a b : Fin 3 → ℝ) (dψ dφ : Fin 3 → ℍ[ℝ]) (da db : Fin 3 → Fin 3 → ℝ) (t : ℝ) :
    seibergWittenAt he u η x ((ψ + t • φ, a + t • b), fun i => (dψ i + t • dφ i, da i + t • db i)) =
      seibergWittenAt he u η x ((ψ, a), fun i => (dψ i, da i))
        + t • ((linearizationSymbol he u x ψ a ((φ, b, 0), fun i => (dφ i, db i, 0))).1,
            (linearizationSymbol he u x ψ a ((φ, b, 0), fun i => (dφ i, db i, 0))).2.1)
        + (t ^ 2) • ((1 / 2 : ℝ) • spinorSMul (direction he u x) Complex.I (clifford b φ),
            fun k => (1 / 2) * (quadratic (direction he u x) φ (Pi.single k 1)).im) := by
  refine Prod.ext ?_ ?_
  · simp only [seibergWittenAt, linearizationSymbol, linearizationSpinor, Prod.fst_add,
      Prod.smul_fst]
    have h1 : (fun i => dψ i + t • dφ i) = dψ + t • dφ := rfl
    rw [h1, dirac_add_oneForm, dirac_add, dirac_smul]
    generalize dirac he u x a ψ dψ = D1
    generalize dirac he u x a φ dφ = D2
    generalize direction he u x = n
    ext <;> simp [clifford, spinorSMul, re_imQ, imI_imQ, imJ_imQ, imK_imQ] <;> ring
  · funext k
    simp only [seibergWittenAt, linearizationSymbol, linearizationForm, Prod.snd_add,
      Prod.smul_snd, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have h1 : (fun i => da i + t • db i) = da + t • db := rfl
    have h2 : ∑ m, structureFunction he (k + 1) (k + 2) m x * (t • b) m =
        t * ∑ m, structureFunction he (k + 1) (k + 2) m x * b m := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun m _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring
    rw [h1, curvature_add_oneForm, h2]
    generalize curvature he u x a da (k + 1) (k + 2) = C
    generalize (∑ m, structureFunction he (k + 1) (k + 2) m x * b m) = S
    generalize direction he u x = n
    generalize (Pi.single k 1 : Fin 3 → ℝ) = v
    generalize η x ![e (k + 1) x, e (k + 2) x] = c
    simp [quadratic, quadraticPolar_apply, spinorInner, spinorSMul, clifford, re_imQ, imI_imQ,
      imJ_imQ, imK_imQ]
    ring

/-- The principal symbol of the operator at the covector `ξ`, that is its value on a jet with
vanishing value and derivatives `ξ i • (φ, b, f)`: Clifford multiplication on the spinor, and
`(b, f) ↦ (-ξ × b + 2 f ξ, -2 ξ · b)` on one-forms and functions. -/
theorem linearizationSymbol_symbol (he : IsLocalFrameOn I E ∞ e univ)
    (u : (x : M) → TangentSpace I x) (x : M) (ψ : ℍ[ℝ]) (a ξ : Fin 3 → ℝ) (φ : ℍ[ℝ])
    (b : Fin 3 → ℝ) (f : ℝ) :
    linearizationSymbol he u x ψ a (0, fun i => ξ i • (φ, b, f)) =
      (clifford ξ φ, -crossProduct ξ b + (2 * f) • ξ, -2 * (ξ ⬝ᵥ b)) := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · simp only [linearizationSymbol, linearizationSpinor, dirac, spinorDeriv, Fin.sum_univ_three]
    ext <;> simp [clifford, spinorSMul, re_imQ, imI_imQ, imJ_imQ, imK_imQ] <;> ring
  · funext k
    fin_cases k <;>
      simp [linearizationSymbol, linearizationForm, quadraticPolar_apply, spinorInner,
        spinorSMul, crossProduct] <;>
      ring
  · simp [linearizationSymbol, linearizationFunction, spinorInner, dotProduct,
      Fin.sum_univ_three]

/-- Ellipticity, the first part of Proposition (I, 2.9) of the source: the principal symbol at a
nonzero covector is injective. -/
theorem linearizationSymbol_symbol_injective (he : IsLocalFrameOn I E ∞ e univ)
    (u : (x : M) → TangentSpace I x) (x : M) (ψ : ℍ[ℝ]) (a ξ : Fin 3 → ℝ) (hξ : ξ ≠ 0)
    (φ : ℍ[ℝ]) (b : Fin 3 → ℝ) (f : ℝ)
    (h : linearizationSymbol he u x ψ a (0, fun i => ξ i • (φ, b, f)) = 0) :
    φ = 0 ∧ b = 0 ∧ f = 0 := by
  rw [linearizationSymbol_symbol] at h
  have h1 : clifford ξ φ = 0 := congrArg Prod.fst h
  have h2 : -crossProduct ξ b + (2 * f) • ξ = 0 := congrArg (fun t => t.2.1) h
  have h3 : -2 * (ξ ⬝ᵥ b) = 0 := congrArg (fun t => t.2.2) h
  have hφ : φ = 0 := clifford_injective ξ hξ (by rw [h1, clifford]; simp)
  have hS : 0 < ξ 0 ^ 2 + ξ 1 ^ 2 + ξ 2 ^ 2 := by
    by_contra hS
    apply hξ
    have h0 : ξ 0 = 0 ∧ ξ 1 = 0 ∧ ξ 2 = 0 := by
      refine ⟨?_, ?_, ?_⟩ <;> nlinarith [sq_nonneg (ξ 0), sq_nonneg (ξ 1), sq_nonneg (ξ 2)]
    funext i
    fin_cases i
    · exact h0.1
    · exact h0.2.1
    · exact h0.2.2
  have e0 := congrFun h2 0
  have e1 := congrFun h2 1
  have e2 := congrFun h2 2
  simp [crossProduct] at e0 e1 e2
  simp only [dotProduct, Fin.sum_univ_three] at h3
  have hf : f * (ξ 0 ^ 2 + ξ 1 ^ 2 + ξ 2 ^ 2) = 0 := by
    linear_combination (1 / 2) * ξ 0 * e0 + (1 / 2) * ξ 1 * e1 + (1 / 2) * ξ 2 * e2
  have hf0 : f = 0 := by
    rcases mul_eq_zero.mp hf with h | h
    · exact h
    · exact absurd h hS.ne'
  subst hf0
  have hb : ∀ j, b j * (ξ 0 ^ 2 + ξ 1 ^ 2 + ξ 2 ^ 2) = 0 := by
    intro j
    fin_cases j
    · show b 0 * (ξ 0 ^ 2 + ξ 1 ^ 2 + ξ 2 ^ 2) = 0
      linear_combination ξ 1 * e2 - ξ 2 * e1 - (1 / 2) * ξ 0 * h3
    · show b 1 * (ξ 0 ^ 2 + ξ 1 ^ 2 + ξ 2 ^ 2) = 0
      linear_combination ξ 2 * e0 - ξ 0 * e2 - (1 / 2) * ξ 1 * h3
    · show b 2 * (ξ 0 ^ 2 + ξ 1 ^ 2 + ξ 2 ^ 2) = 0
      linear_combination ξ 0 * e1 - ξ 1 * e0 - (1 / 2) * ξ 2 * h3
  refine ⟨hφ, ?_, rfl⟩
  funext j
  rcases mul_eq_zero.mp (hb j) with h | h
  · exact h
  · exact absurd h hS.ne'

/-- The principal symbol is skew for the scalar product of the source on triples, as it is for a
formally self-adjoint operator of first order. -/
theorem linearizationSymbol_symbol_skew (he : IsLocalFrameOn I E ∞ e univ)
    (u : (x : M) → TangentSpace I x) (x : M) (ψ : ℍ[ℝ]) (a ξ : Fin 3 → ℝ)
    (v w : ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) :
    tripleInner (direction he u x) (linearizationSymbol he u x ψ a (0, fun i => ξ i • v)) w
      + tripleInner (direction he u x) v
          (linearizationSymbol he u x ψ a (0, fun i => ξ i • w)) = 0 := by
  obtain ⟨φ, b, f⟩ := v
  obtain ⟨φ', b', f'⟩ := w
  rw [linearizationSymbol_symbol, linearizationSymbol_symbol]
  simp [tripleInner, spinorInner, clifford, re_imQ, imI_imQ, imJ_imQ, imK_imQ, crossProduct,
    dotProduct, Fin.sum_univ_three]
  ring

/-- Formal self-adjointness, the second part of Proposition (I, 2.9) of the source, for a nowhere
vanishing field `u`: for two jets `(v, dv)` and `(w, dw)` the difference `⟨T v, w⟩ - ⟨v, T w⟩` is
the divergence, for the volume of the frame, of the vector field with components
`X i = ⟨σ_i v, w⟩`, where `σ_i` is the principal symbol at the covector dual to `e i`: the sum of
the derivatives `⟨σ_i (dv i), w⟩ + ⟨σ_i v, dw i⟩` of `X i` along `e i` and of `(div e i) X i`.  The
integral of a divergence over a closed manifold vanishes. -/
theorem linearizationSymbol_formally_selfAdjoint (he : IsLocalFrameOn I E ∞ e univ)
    (u : (x : M) → TangentSpace I x) (hu : ∀ y, u y ≠ 0) (x : M) (ψ : ℍ[ℝ]) (a : Fin 3 → ℝ)
    (J J' : (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) × (Fin 3 → ℍ[ℝ] × (Fin 3 → ℝ) × ℝ)) :
    tripleInner (direction he u x) (linearizationSymbol he u x ψ a J) J'.1
        - tripleInner (direction he u x) J.1 (linearizationSymbol he u x ψ a J') =
      ∑ i, (tripleInner (direction he u x)
              (linearizationSymbol he u x ψ a (0, Pi.single i (J.2 i))) J'.1
          + tripleInner (direction he u x)
              (linearizationSymbol he u x ψ a (0, Pi.single i J.1)) (J'.2 i)
          + frameDivergence he i x * tripleInner (direction he u x)
              (linearizationSymbol he u x ψ a (0, Pi.single i J.1)) J'.1) := by
  have hc : ∀ i j k, structureFunction he i j k x = -structureFunction he j i k x :=
    fun i j k => structureFunction_antisymm he i j k x
  have h0 : ∀ i k, structureFunction he i i k x = 0 := fun i k => structureFunction_self he i k x
  have hk0 := direction_dotProduct_frameDeriv he u hu x 0
  have hk1 := direction_dotProduct_frameDeriv he u hu x 1
  have hk2 := direction_dotProduct_frameDeriv he u hu x 2
  have e01 : (0 : Fin 3) + 1 = 1 := rfl
  have e02 : (0 : Fin 3) + 2 = 2 := rfl
  have e11 : (1 : Fin 3) + 1 = 2 := rfl
  have e12 : (1 : Fin 3) + 2 = 0 := rfl
  have e21 : (2 : Fin 3) + 1 = 0 := rfl
  have e22 : (2 : Fin 3) + 2 = 1 := rfl
  obtain ⟨⟨φ, b, f⟩, dv⟩ := J
  obtain ⟨⟨φ', b', f'⟩, dw⟩ := J'
  simp only [tripleInner, linearizationSymbol, linearizationSpinor, linearizationForm,
    linearizationFunction, dirac, spinorDeriv, frameDeriv_imQ_direction, Fin.sum_univ_three,
    frameDivergence, dotProduct, e01, e02, e11, e12, e21, e22] at hk0 hk1 hk2 ⊢
  generalize frameDeriv e 0 (direction he u) x = d0 at hk0 ⊢
  generalize frameDeriv e 1 (direction he u) x = d1 at hk1 ⊢
  generalize frameDeriv e 2 (direction he u) x = d2 at hk2 ⊢
  generalize direction he u x = n at hk0 hk1 hk2 ⊢
  generalize dv 0 = dv0
  generalize dv 1 = dv1
  generalize dv 2 = dv2
  generalize dw 0 = dw0
  generalize dw 1 = dw1
  generalize dw 2 = dw2
  obtain ⟨dφ0, db0, df0⟩ := dv0
  obtain ⟨dφ1, db1, df1⟩ := dv1
  obtain ⟨dφ2, db2, df2⟩ := dv2
  obtain ⟨dφ'0, db'0, df'0⟩ := dw0
  obtain ⟨dφ'1, db'1, df'1⟩ := dw1
  obtain ⟨dφ'2, db'2, df'2⟩ := dw2
  simp [spinorInner, spinorSMul, clifford, quadraticPolar_apply, re_spinCoeff, imI_spinCoeff,
    imJ_spinCoeff, imK_spinCoeff, frameLeviCivitaCoeff, re_imQ, imI_imQ, imJ_imQ, imK_imQ, h0,
    hc 1 0, hc 2 0, hc 2 1]
  linear_combination
    ((φ.re * φ'.imI - φ.imI * φ'.re + φ.imJ * φ'.imK - φ.imK * φ'.imJ)) * hk0
    + ((φ.re * φ'.imJ - φ.imI * φ'.imK - φ.imJ * φ'.re + φ.imK * φ'.imI)) * hk1
    + ((φ.re * φ'.imK + φ.imI * φ'.imJ - φ.imJ * φ'.imI - φ.imK * φ'.re)) * hk2

/-- The part of order zero of the composition of the infinitesimal gauge action with its
adjoint is multiplication by `|ψ|²`: the function component of the operator on the spinor
`-(i f) ψ` is `|ψ|² f`. -/
theorem linearizationSymbol_gauge_adjoint (he : IsLocalFrameOn I E ∞ e univ)
    (u : (x : M) → TangentSpace I x) (x : M) (hu : u x ≠ 0) (ψ : ℍ[ℝ]) (a : Fin 3 → ℝ) (f : ℝ) :
    (linearizationSymbol he u x ψ a
      ((-(f • spinorSMul (direction he u x) Complex.I ψ), 0, 0), 0)).2.2 = f * normSq ψ := by
  have h1 := direction_dotProduct_self he u x hu
  simp only [linearizationSymbol, linearizationFunction]
  generalize direction he u x = n at h1 ⊢
  have hn : n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2 = 1 := by
    simp only [dotProduct, Fin.sum_univ_three] at h1
    rw [← h1]
    ring
  rw [normSq_def']
  simp [-mul_eq_mul_left_iff, spinorInner, spinorSMul, re_imQ, imI_imQ, imJ_imQ, imK_imQ]
  linear_combination (ψ.re ^ 2 * f + ψ.imI ^ 2 * f + ψ.imJ ^ 2 * f + ψ.imK ^ 2 * f) * hn

/-- At a reducible configuration, where the spinor vanishes, the constant functions are in the
kernel of the operator: they are the Lie algebra of the stabiliser. -/
theorem linearizationSymbol_zero_const (he : IsLocalFrameOn I E ∞ e univ)
    (u : (x : M) → TangentSpace I x) (x : M) (a : Fin 3 → ℝ) (f : ℝ) :
    linearizationSymbol he u x 0 a ((0, 0, f), 0) = 0 := by
  have h := linearizationSymbol_function he u x 0 a f 0
  simp only [Pi.zero_apply, mul_zero] at h
  rw [show (fun i : Fin 3 => ((0 : ℍ[ℝ]), (0 : Fin 3 → ℝ), (0 : ℝ))) = 0 from rfl] at h
  rw [h]
  simp [spinorSMul]
  rfl

/-- At an irreducible configuration the operator does not vanish on nonzero constants. -/
theorem linearizationSymbol_const_ne_zero (he : IsLocalFrameOn I E ∞ e univ)
    (u : (x : M) → TangentSpace I x) (x : M) (hu : u x ≠ 0) (ψ : ℍ[ℝ]) (hψ : ψ ≠ 0)
    (a : Fin 3 → ℝ) (f : ℝ) (hf : f ≠ 0) :
    linearizationSymbol he u x ψ a ((0, 0, f), 0) ≠ 0 := by
  intro h
  have h1 := linearizationSymbol_function he u x ψ a f 0
  rw [show (fun i : Fin 3 => ((0 : ℍ[ℝ]), (0 : Fin 3 → ℝ), (0 : Fin 3 → ℝ) i)) = 0 from rfl,
    h] at h1
  have h2 : f • spinorSMul (direction he u x) Complex.I ψ = 0 := by
    have := congrArg Prod.fst h1
    simpa using this.symm
  have h3 : spinorSMul (direction he u x) Complex.I ψ = 0 := by
    rcases smul_eq_zero.mp h2 with h | h
    · exact absurd h hf
    · exact h
  have hd := direction_dotProduct_self he u x hu
  have hn : direction he u x 0 ^ 2 + direction he u x 1 ^ 2 + direction he u x 2 ^ 2 = 1 := by
    simp only [dotProduct, Fin.sum_univ_three] at hd
    rw [← hd]
    ring
  have h4 := spinorSMul_I_I (direction he u x) hn ψ
  rw [h3] at h4
  apply hψ
  have h5 : spinorSMul (direction he u x) Complex.I 0 = 0 := by simp [spinorSMul]
  rw [h5] at h4
  exact neg_eq_zero.mp h4.symm

end General

section Flat

/-- The operator of flat space at the zero configuration: the Dirac operator on the spinor and
`(b, f) ↦ (-curl b + 2 grad f, -2 div b)` on one-forms and functions. -/
theorem linearizationSymbol_stdFrame_zero (x : Fin 3 → ℝ)
    (J : (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) × (Fin 3 → ℍ[ℝ] × (Fin 3 → ℝ) × ℝ)) :
    linearizationSymbol isLocalFrameOn_stdFrame (stdFrame 2) x 0 0 J =
      (∑ i, imQ (Pi.single i 1) * (J.2 i).1,
        fun k => -((J.2 (k + 1)).2.1 (k + 2) - (J.2 (k + 2)).2.1 (k + 1)) + 2 * (J.2 k).2.2,
        -2 * ∑ i, (J.2 i).2.1 i) := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · simp [linearizationSymbol, linearizationSpinor, dirac_stdFrame, clifford, spinorSMul]
  · funext k
    simp [linearizationSymbol, linearizationForm, quadraticPolar_apply, spinorInner, clifford,
      structureFunction_stdFrame]
  · simp [linearizationSymbol, linearizationFunction, spinorInner, spinorSMul,
      frameDivergence_stdFrame]

/-- A value: at the configuration with constant spinor `1` on flat space, the one-form dual to
the third coordinate field is taken to the spinor `1/2`, which is `(1/2) c(i e^3) 1`. -/
theorem linearizationSymbol_stdFrame_one_form (x : Fin 3 → ℝ) :
    linearizationSymbol isLocalFrameOn_stdFrame (stdFrame 2) x 1 0 ((0, Pi.single 2 1, 0), 0) =
      ((1 / 2 : ℝ) • (1 : ℍ[ℝ]), 0, 0) := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · simp only [linearizationSymbol, linearizationSpinor, dirac_stdFrame, direction_stdFrame_two]
    ext <;> simp [clifford, spinorSMul, re_imQ, imI_imQ, imJ_imQ, imK_imQ]
  · funext k
    simp [linearizationSymbol, linearizationForm, quadraticPolar_apply, spinorInner, spinorSMul,
      structureFunction_stdFrame]
  · simp [linearizationSymbol, linearizationFunction, spinorInner, spinorSMul,
      frameDivergence_stdFrame]

/-- A value: at the configuration with constant spinor `1` on flat space, the constant spinor
`1` is taken to the one-form `q(1, 1) / i`, which is one half of the dual of the third coordinate
field. -/
theorem linearizationSymbol_stdFrame_one_spinor (x : Fin 3 → ℝ) :
    linearizationSymbol isLocalFrameOn_stdFrame (stdFrame 2) x 1 0 ((1, 0, 0), 0) =
      (0, Pi.single 2 (1 / 2), 0) := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · simp [linearizationSymbol, linearizationSpinor, dirac_stdFrame, clifford_zero_left,
      spinorSMul]
  · funext k
    fin_cases k <;>
      simp [linearizationSymbol, linearizationForm, quadraticPolar_apply, spinorInner,
        spinorSMul, clifford, direction_stdFrame_two, structureFunction_stdFrame, re_imQ,
        imI_imQ, imJ_imQ, imK_imQ]
  · simp [linearizationSymbol, linearizationFunction, spinorInner, spinorSMul,
      direction_stdFrame_two, frameDivergence_stdFrame, re_imQ]

end Flat

section Hyperbolic

/-- In the frame `∂/∂(x 0), exp (x 0) ∂/∂(x 1), ∂/∂(x 2)`, with `[e 0, e 1] = e 1`, the one-forms
with constant components are not closed and not coclosed: at the zero configuration the operator
takes the form with components `b` to `(0, b 1 e², 2 b 0)`, because `d e¹ = -e⁰ ∧ e¹` and
`d^* e⁰ = -div e 0 = 1`. -/
theorem linearizationSymbol_expFrame_const (x : Fin 3 → ℝ) (b : Fin 3 → ℝ) :
    linearizationSymbol isLocalFrameOn_expFrame (expFrame 2) x 0 0 ((0, b, 0), 0) =
      (0, Pi.single 2 (b 1), 2 * b 0) := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · have hc : ∀ v : Fin 3 → ℝ, clifford v 0 = 0 := fun v => by simp [clifford]
    simp [linearizationSymbol, linearizationSpinor, dirac, spinorDeriv, hc, spinorSMul]
  · funext k
    fin_cases k <;>
      simp [linearizationSymbol, linearizationForm, quadraticPolar_apply, spinorInner, clifford,
        structureFunction_expFrame]
  · simp [linearizationSymbol, linearizationFunction, spinorInner, spinorSMul, frameDivergence,
      structureFunction_expFrame]

/-- In the same frame the differential of the coordinate `y 1`, the form with components
`(0, exp (x 0), 0)` whose derivative along `e 0` is itself, is closed and coclosed: it is in the
kernel of the operator at the zero configuration. -/
theorem linearizationSymbol_expFrame_exact (x : Fin 3 → ℝ) :
    linearizationSymbol isLocalFrameOn_expFrame (expFrame 2) x 0 0
        ((0, Pi.single 1 (Real.exp (x 0)), 0),
          Pi.single 0 (0, Pi.single 1 (Real.exp (x 0)), 0)) = 0 := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · have hc : ∀ v : Fin 3 → ℝ, clifford v 0 = 0 := fun v => by simp [clifford]
    simp [linearizationSymbol, linearizationSpinor, dirac, spinorDeriv, hc, spinorSMul,
      Fin.sum_univ_three, Pi.single_apply]
  · funext k
    fin_cases k <;>
      simp [linearizationSymbol, linearizationForm, quadraticPolar_apply, spinorInner, clifford,
        structureFunction_expFrame, Pi.single_apply]
  · simp [linearizationSymbol, linearizationFunction, spinorInner, spinorSMul,
      Fin.sum_univ_three, frameDivergence, structureFunction_expFrame, Pi.single_apply]

end Hyperbolic

end SeibergWitten
