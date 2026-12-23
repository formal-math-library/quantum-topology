/-
Tests for the principal symbol of the linearised Seiberg–Witten operator.
-/
import Canon.Geometry.Manifold.DifferentialOperator.Symbol
import Canon.Lemmas.Manifold.WeakFrameBilinear
import Canon.Lemmas.SeibergWitten.LinearizationSymbol
import Canon.Lemmas.SeibergWitten.TorusSolve
import Canon.Published3.SeibergWitten.LinearizedOperator
import Canon.SeibergWitten.LinearizationSymbol.Sanity

/-!
# Tests for `Published3.monopolePrincipalSymbol`

The principal symbol has the formula of the source and is elliptic.  It is the principal symbol of
the operator `T_(ψ,A)` on smooth triples in the sense of `Manifold.IsPrincipalSymbol`, and skew for
the scalar product.  It commutes with the gauge action on spinors.
-/

namespace Published3.SeibergWittenLinearizedOperatorSanity

open scoped Manifold ContDiff
open Set Quaternion Manifold MeasureTheory SeibergWitten

section Symbol

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {e : Fin 3 → (x : M) → TangentSpace I x} (he : IsLocalFrameOn I E ∞ e univ)
  (u : (x : M) → TangentSpace I x) (x : M) (ψ : ℍ[ℝ]) (a ξ : Fin 3 → ℝ)

/-- The principal symbol at `ξ` sends `(φ, b, f)` to `(c(ξ) φ, -ξ × b + 2 f ξ, -2 ⟨ξ, b⟩)`. -/
theorem monopolePrincipalSymbol_apply (φ : ℍ[ℝ]) (b : Fin 3 → ℝ) (f : ℝ) :
    monopolePrincipalSymbol he u x ψ a ξ (φ, b, f) =
      (clifford ξ φ, fun k => -(ξ (k + 1) * b (k + 2) - ξ (k + 2) * b (k + 1)) + 2 * (ξ k * f),
        -2 * ∑ i, ξ i * b i) := by
  change linearizationSymbol he u x ψ a (0, fun i => ξ i • (φ, b, f)) = _
  refine Prod.ext ?_ (Prod.ext (funext fun k => ?_) ?_)
  · simp only [linearizationSymbol, linearizationSpinor, dirac, spinorDeriv, clifford, spinorSMul,
      Fin.sum_univ_three]
    ext <;> simp [imQ_re, imQ_imI, imQ_imJ, imQ_imK] <;> ring
  · simp [linearizationSymbol, linearizationForm, quadraticPolar_eq, spinorInner, spinorSMul]
  · simp [linearizationSymbol, linearizationFunction, spinorInner]

/-- On every three-manifold the principal symbol is the endomorphism that describes the operator on
the Fourier modes of the flat torus. -/
theorem monopolePrincipalSymbol_eq_torusPrincipalEnd :
    monopolePrincipalSymbol he u x ψ a ξ = torusPrincipalEnd ξ :=
  LinearMap.ext fun v => monopolePrincipalSymbol_apply he u x ψ a ξ v.1 v.2.1 v.2.2

/-- The linearised operator is elliptic: its principal symbol at a covector that is not zero is
invertible. -/
theorem bijective_monopolePrincipalSymbol (hξ : ξ ≠ 0) :
    Function.Bijective (monopolePrincipalSymbol he u x ψ a ξ) := by
  rw [monopolePrincipalSymbol_eq_torusPrincipalEnd]
  have h0 : 0 < ξ 0 ^ 2 + ξ 1 ^ 2 + ξ 2 ^ 2 := by
    have h1 : 0 < ∑ i, ξ i ^ 2 := Finset.sum_pos' (fun i _ => sq_nonneg _) <| by
      obtain ⟨i, hi⟩ := Function.ne_iff.mp hξ
      exact ⟨i, Finset.mem_univ i, sq_pos_of_ne_zero hi⟩
    rwa [Fin.sum_univ_three] at h1
  have h : Function.Injective (torusPrincipalEnd ξ) := by
    refine (injective_iff_map_eq_zero _).mpr fun v hv => eq_zero_of_tripleNormSq_eq_zero ?_
    have h1 := tripleNormSq_torusPrincipal ξ v
    rw [← torusPrincipalEnd_apply, hv] at h1
    have h2 := tripleNormSq_nonneg v
    have h3 : tripleNormSq (0 : ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) = 0 := by simp [tripleNormSq]
    nlinarith [sq_nonneg (ξ 0 * v.2.1 0 + ξ 1 * v.2.1 1 + ξ 2 * v.2.1 2), sq_nonneg v.2.2]
  exact ⟨h, LinearMap.injective_iff_surjective.mp h⟩

/-- The principal symbol at the covector zero is zero. -/
theorem monopolePrincipalSymbol_zero : monopolePrincipalSymbol he u x ψ a 0 = 0 := by
  rw [monopolePrincipalSymbol_eq_torusPrincipalEnd]
  exact LinearMap.ext torusPrincipal_zero

/-- **The product rule.**  For every triple `v` and function `h` that are differentiable at `x` the
operator takes `h v` to `h T v + σ(dh) v`, where `σ` is the principal symbol. -/
theorem linearizationSymbol_mul {h : M → ℝ} {v : M → ℍ[ℝ] × (Fin 3 → ℝ) × ℝ} {x : M}
    (hh : MDifferentiableAt I 𝓘(ℝ) h x)
    (hv : MDifferentiableAt I 𝓘(ℝ, ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) v x) :
    linearizationSymbol he u x ψ a (h x • v x, fun i => frameDeriv e i (fun y => h y • v y) x) =
      h x • linearizationSymbol he u x ψ a (v x, fun i => frameDeriv e i v x)
        + monopolePrincipalSymbol he u x ψ a (fun i => frameDeriv e i h x) (v x) := by
  have hd : ∀ i, frameDeriv e i (fun y => h y • v y) x =
      frameDeriv e i h x • v x + h x • frameDeriv e i v x := fun i =>
    frameDeriv_fun_bilin e i (ContinuousLinearMap.lsmul ℝ ℝ) hh hv
  have h1 : (h x • v x, fun i => frameDeriv e i (fun y => h y • v y) x) =
      h x • (v x, fun i => frameDeriv e i v x) + (0, fun i => frameDeriv e i h x • v x) := by
    refine Prod.ext (by simp) (funext fun i => ?_)
    simp [hd, add_comm]
  rw [h1, linearizationSymbol_add, linearizationSymbol_smul]
  rfl

/-- **The link with the general notion.**  A linear map `T` of the smooth triples of a spinor, a
one-form and a function that acts by the operator `T_(ψ,A)` has the principal symbol
`monopolePrincipalSymbol`, where a covector `ξ` at `x` has the components `ξ (e i)`. -/
theorem isPrincipalSymbol_monopolePrincipalSymbol (ψ : M → ℍ[ℝ]) (a : M → Fin 3 → ℝ)
    (T : contMDiffSections I ℝ (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ)
        (Bundle.Trivial M (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ)) →ₗ[ℝ]
      contMDiffSections I ℝ (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ)
        (Bundle.Trivial M (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ)))
    (hT : ∀ v x, (T v).1 x =
      linearizationSymbol he u x (ψ x) (a x) (v.1 x, fun i => frameDeriv e i v.1 x)) :
    IsPrincipalSymbol 1 T fun x ξ =>
      monopolePrincipalSymbol he u x (ψ x) (a x) fun i => ξ (e i x) := by
  intro x h hx v
  have hv : MDifferentiableAt I 𝓘(ℝ, ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) v.1 x :=
    ((Bundle.contMDiffAt_section x).1 (v.2 x)).mdifferentiableAt (by simp)
  have h1 := linearizationSymbol_mul he u (ψ x) (a x) (h.contMDiff.mdifferentiable (by simp) x) hv
  rw [add_eq_right.2 (by rw [hx, zero_smul])] at h1
  rw [hT, pow_one, Nat.factorial_one, Nat.cast_one, one_smul]
  exact h1

/-- The symbol is skew for the scalar product of triples, as `T_(ψ,A)` is formally self-adjoint. -/
theorem monopolePrincipalSymbol_skew (v w : ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) :
    tripleInner 0 (monopolePrincipalSymbol he u x ψ a ξ v) w =
      -tripleInner 0 v (monopolePrincipalSymbol he u x ψ a ξ w) := by
  obtain ⟨φ, b, f⟩ := v
  obtain ⟨φ', b', f'⟩ := w
  rw [monopolePrincipalSymbol_apply, monopolePrincipalSymbol_apply]
  simp [tripleInner, spinorInner, clifford, imQ_re, imQ_imI, imQ_imJ, imQ_imK, dotProduct,
    Fin.sum_univ_three]
  ring

/-- The principal symbol commutes with the action of the complex numbers on spinors, and so with gauge
transformations. -/
theorem monopolePrincipalSymbol_spinorSMul (n : Fin 3 → ℝ) (w : ℂ) (φ : ℍ[ℝ]) (b : Fin 3 → ℝ)
    (f : ℝ) :
    monopolePrincipalSymbol he u x ψ a ξ (spinorSMul n w φ, b, f) =
      (spinorSMul n w (monopolePrincipalSymbol he u x ψ a ξ (φ, b, f)).1,
        (monopolePrincipalSymbol he u x ψ a ξ (φ, b, f)).2) := by
  rw [monopolePrincipalSymbol_eq_torusPrincipalEnd]
  exact Prod.ext (mul_assoc (imQ ξ) φ _).symm rfl

end Symbol

end Published3.SeibergWittenLinearizedOperatorSanity
