import Canon.Skein.CharacterVariety.GoldmanBracket
import Mathlib.Algebra.Lie.Killing
import Mathlib.Algebra.Lie.Sl2

noncomputable section

open Matrix LieAlgebra.SpecialLinear
open scoped Manifold ContDiff
open scoped MatrixGroups Pointwise
open LaurentPolynomial

namespace GoldmanBracketSanity

/-- The entry `M ↦ M i j` as a continuous linear form on `Fin 2 → Fin 2 → ℂ`. -/
def entry (i j : Fin 2) : (Fin 2 → Fin 2 → ℂ) →L[ℂ] ℂ :=
  (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) j).comp
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => Fin 2 → ℂ) i)

/-- BFK (3.5): `δ tr(A) = -a₁₂ X - ½(a₁₁ - a₂₂) H - a₂₁ Y` (entries indexed from `1` there).
Catalogue: qt-def-gradient-with-respect-to-an-invariant-bilinear-form. -/
theorem gradient_trace (A : SL(2, ℂ)) :
    Matrix.SpecialLinearGroup.gradient Matrix.trace A =
      -(A.1 0 1) • sl2X ℂ - ((A.1 0 0 - A.1 1 1) / 2) • sl2H ℂ - A.1 1 0 • sl2Y ℂ := by
  unfold Matrix.SpecialLinearGroup.gradient
  rw [LinearEquiv.symm_apply_eq]
  refine LinearMap.ext fun W => ?_
  show _ = sl2NegTraceForm ℂ
    (-(A.1 0 1) • sl2X ℂ - ((A.1 0 0 - A.1 1 1) / 2) • sl2H ℂ - A.1 1 0 • sl2Y ℂ) W
  have hF : (Matrix.trace ∘ ⇑Matrix.of : (Fin 2 → Fin 2 → ℂ) → ℂ) = ⇑(entry 0 0 + entry 1 1) := by
    funext M; simp [entry, trace_fin_two]
  have hW : W.1 1 1 = -W.1 0 0 := by
    have : W.1 0 0 + W.1 1 1 = 0 := by rw [← trace_fin_two]; exact W.2
    linear_combination this
  rw [hF, ContinuousLinearMap.fderiv]
  change (entry 0 0 + entry 1 1) (Matrix.of.symm (A.1 * W.1)) = _
  simp [entry, sl2NegTraceForm, sl2X, sl2H, sl2Y, trace_fin_two, mul_apply, hW, Fin.sum_univ_two]
  try ring

/-- Left, not right, translation: `δ(A ↦ a₁₂)(A) = ½ a₁₂ H - a₁₁ Y`.
Catalogue: qt-def-gradient-with-respect-to-an-invariant-bilinear-form. -/
theorem gradient_entry (A : SL(2, ℂ)) :
    Matrix.SpecialLinearGroup.gradient (fun M => M 0 1) A =
      (A.1 0 1 / 2) • sl2H ℂ - A.1 0 0 • sl2Y ℂ := by
  unfold Matrix.SpecialLinearGroup.gradient
  rw [LinearEquiv.symm_apply_eq]
  refine LinearMap.ext fun W => ?_
  show _ = sl2NegTraceForm ℂ ((A.1 0 1 / 2) • sl2H ℂ - A.1 0 0 • sl2Y ℂ) W
  have hF : ((fun M : Matrix (Fin 2) (Fin 2) ℂ => M 0 1) ∘ ⇑Matrix.of :
      (Fin 2 → Fin 2 → ℂ) → ℂ) = ⇑(entry 0 1) := rfl
  have hW : W.1 1 1 = -W.1 0 0 := by
    have : W.1 0 0 + W.1 1 1 = 0 := by rw [← trace_fin_two]; exact W.2
    linear_combination this
  rw [hF, ContinuousLinearMap.fderiv]
  change entry 0 1 (Matrix.of.symm (A.1 * W.1)) = _
  simp [entry, sl2NegTraceForm, sl2H, sl2Y, trace_fin_two, mul_apply, hW, Fin.sum_univ_two]
  try ring

/-- Degenerate case: `det` is constant on `SL₂(ℂ)` (not on `M₂(ℂ)`), so its gradient is `0`.
Catalogue: qt-def-gradient-with-respect-to-an-invariant-bilinear-form. -/
theorem gradient_det (A : SL(2, ℂ)) : Matrix.SpecialLinearGroup.gradient Matrix.det A = 0 := by
  have hd : Matrix.det ∘ Matrix.of =
      ⇑(entry 0 0) * ⇑(entry 1 1) - ⇑(entry 0 1) * ⇑(entry 1 0) := by
    funext m; simp [entry, Matrix.det_fin_two]
  unfold Matrix.SpecialLinearGroup.gradient
  rw [LinearEquiv.symm_apply_eq, map_zero, hd]
  ext W
  have ht : (W : Matrix (Fin 2) (Fin 2) ℂ).trace = 0 := W.2
  have hD := (((entry 0 0).hasFDerivAt.mul (entry 1 1).hasFDerivAt).sub
    ((entry 0 1).hasFDerivAt.mul (entry 1 0).hasFDerivAt) (x := Matrix.of.symm A.1))
  show (fderiv ℂ (⇑(entry 0 0) * ⇑(entry 1 1) - ⇑(entry 0 1) * ⇑(entry 1 0))
    (Matrix.of.symm A.1)) (Matrix.of.symm (A.1 * W.1)) = 0
  rw [hD.fderiv]
  simp [entry, Matrix.trace, Fin.sum_univ_two, Matrix.mul_apply, Matrix.of_symm_apply] at ht ⊢
  linear_combination ((A : Matrix (Fin 2) (Fin 2) ℂ) 0 0 * A.1 1 1 - A.1 0 1 * A.1 1 0) * ht

section Bracket

variable {R K : Type*} [CommRing R] [Ring K] [Algebra R K]

/-- For `h` a non-zero-divisor on `K` with `K / hK` commutative, `{[x], [y]} = [z]` whenever
`xy - yx = hz`.
Catalogue: qt-def-poisson-structure-on-k0-f-i. -/
theorem semiclassicalBracket_mk (h : R) (htf : ∀ z : K, h • z = 0 → z = 0)
    (hcomm : ∀ x y : K, ∃ z : K, x * y - y * x = h • z) (x y z : K)
    (hz : x * y - y * x = h • z) :
    Algebra.semiclassicalBracket h (Submodule.Quotient.mk (p := h • (⊤ : Submodule R K)) x)
      (Submodule.Quotient.mk y) = Submodule.Quotient.mk z := by
  have key : ∀ x' y' : K, Submodule.Quotient.mk (p := h • (⊤ : Submodule R K)) x' =
      Submodule.Quotient.mk x → Submodule.Quotient.mk (p := h • (⊤ : Submodule R K)) y' =
      Submodule.Quotient.mk y → ∃ z' : K, Submodule.Quotient.mk (p := h • (⊤ : Submodule R K)) z' =
      Submodule.Quotient.mk z ∧ x' * y' - y' * x' = h • z' := by
    intro x' y' hx hy
    rw [Submodule.Quotient.eq, Submodule.mem_smul_pointwise_iff_exists] at hx hy
    obtain ⟨u, -, hu⟩ := hx
    obtain ⟨v, -, hv⟩ := hy
    obtain rfl : x' = x + h • u := by rw [hu]; abel
    obtain rfl : y' = y + h • v := by rw [hv]; abel
    obtain ⟨d₁, hd₁⟩ := hcomm x v
    obtain ⟨d₂, hd₂⟩ := hcomm u y
    obtain ⟨d₃, hd₃⟩ := hcomm u v
    refine ⟨z + h • d₁ + h • d₂ + h • (h • d₃), ?_, ?_⟩
    · rw [Submodule.Quotient.eq, Submodule.mem_smul_pointwise_iff_exists]
      exact ⟨d₁ + d₂ + h • d₃, Submodule.mem_top, by simp only [smul_add]; abel⟩
    · rw [smul_add, smul_add, smul_add, ← hz, ← hd₁, ← hd₂, ← hd₃]
      simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_add, smul_sub, smul_smul]
      abel
  unfold Algebra.semiclassicalBracket
  split_ifs with H
  · obtain ⟨z'', hz''c, hz''⟩ := H.choose_spec x y rfl rfl
    have : z'' = z := sub_eq_zero.1 (htf _ (by rw [smul_sub, ← hz'', ← hz, sub_self]))
    rw [← hz''c, this]
  · exact absurd ⟨_, key⟩ H

/-- A commutative deformation has the zero bracket.
Catalogue: qt-def-poisson-structure-on-k0-f-i. -/
theorem semiclassicalBracket_of_comm {K' : Type*} [CommRing K'] [Algebra R K'] (h : R)
    (htf : ∀ z : K', h • z = 0 → z = 0) (a b : K' ⧸ h • (⊤ : Submodule R K')) :
    Algebra.semiclassicalBracket h a b = 0 := by
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ a
  obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ b
  rw [semiclassicalBracket_mk h htf (fun x y => ⟨0, by rw [mul_comm, sub_self, smul_zero]⟩) x y 0
    (by rw [mul_comm, sub_self, smul_zero]), Submodule.Quotient.mk_zero]

end Bracket

/-- The Heisenberg-type `ℤ`-algebra of upper unitriangular-shaped `3 × 3` integer matrices
`λ + α E₀₁ + 3β E₁₂ + γ E₀₂`, a deformation at `h = 3` with `K / 3K` commutative. -/
def heis : Subalgebra ℤ (Matrix (Fin 3) (Fin 3) ℤ) where
  carrier := {M | M 1 0 = 0 ∧ M 2 0 = 0 ∧ M 2 1 = 0 ∧ M 1 1 = M 0 0 ∧ M 2 2 = M 0 0 ∧
    (3 : ℤ) ∣ M 1 2}
  mul_mem' := by
    rintro a b ⟨a10, a20, a21, a11, a22, m, hm⟩ ⟨b10, b20, b21, b11, b22, n, hn⟩
    refine show _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ from ⟨?_, ?_, ?_, ?_, ?_, a 0 0 * n + m * b 0 0, ?_⟩
    all_goals simp [mul_apply, Fin.sum_univ_three, a10, a20, a21, a11, a22, hm, b10, b20, b21, b11,
      b22, hn]
    all_goals ring
  add_mem' := by
    rintro a b ⟨a10, a20, a21, a11, a22, m, hm⟩ ⟨b10, b20, b21, b11, b22, n, hn⟩
    refine show _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ from ⟨?_, ?_, ?_, ?_, ?_, m + n, ?_⟩
    all_goals simp [a10, a20, a21, a11, a22, hm, b10, b20, b21, b11, b22, hn]
    all_goals ring
  algebraMap_mem' r := show _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ from by
    refine ⟨?_, ?_, ?_, ?_, ?_, 0, ?_⟩ <;> simp [Matrix.intCast_apply]

/-- The elements `x = E₀₁`, `y = 3E₁₂`, `z = E₀₂` of `heis`. -/
def heisX : heis := ⟨single 0 1 1, by refine ⟨?_, ?_, ?_, ?_, ?_, 0, ?_⟩ <;> simp⟩

/-- `y = 3E₁₂`. -/
def heisY : heis := ⟨single 1 2 3, by refine ⟨?_, ?_, ?_, ?_, ?_, 1, ?_⟩ <;> simp⟩

/-- `z = E₀₂`. -/
def heisZ : heis := ⟨single 0 2 1, by refine ⟨?_, ?_, ?_, ?_, ?_, 0, ?_⟩ <;> simp⟩

/-- In `heis / 3 heis`, `{x, y} = z` (so `{y, x} = -z`), and `z ≠ -z`: the bracket has the order
`x̄ȳ - ȳx̄` and is nonzero.
Catalogue: qt-def-poisson-structure-on-k0-f-i. -/
theorem semiclassicalBracket_heis :
    Algebra.semiclassicalBracket (3 : ℤ) (Submodule.Quotient.mk (p := (3 : ℤ) • (⊤ : Submodule ℤ
      heis)) heisX) (Submodule.Quotient.mk heisY) = Submodule.Quotient.mk heisZ ∧
    Submodule.Quotient.mk (p := (3 : ℤ) • (⊤ : Submodule ℤ heis)) heisZ ≠
      Submodule.Quotient.mk (-heisZ) := by
  have hval : ∀ w : heis, (3 : ℤ) • w = ⟨(3 : ℤ) • w.1, heis.smul_mem w.2 3⟩ := fun _ => rfl
  have htf : ∀ w : heis, (3 : ℤ) • w = 0 → w = 0 := by
    intro w hw
    apply Subtype.ext; ext i j
    have := congrArg (fun v : heis => v.1 i j) hw
    simp only [hval] at this
    simpa using this
  have hcomm : ∀ a b : heis, ∃ d : heis, a * b - b * a = (3 : ℤ) • d := by
    rintro ⟨a, a10, a20, a21, a11, a22, m, hm⟩ ⟨b, b10, b20, b21, b11, b22, n, hn⟩
    refine ⟨⟨single 0 2 (a 0 1 * n - b 0 1 * m), by
      refine ⟨?_, ?_, ?_, ?_, ?_, 0, ?_⟩ <;> simp⟩, ?_⟩
    apply Subtype.ext; ext i j
    fin_cases i <;> fin_cases j <;>
      simp [hval, mul_apply, Fin.sum_univ_three, a10, a20, a21, a11, a22, hm, b10, b20, b21, b11,
        b22, hn] <;> ring
  refine ⟨semiclassicalBracket_mk _ htf hcomm _ _ _ ?_, fun h => ?_⟩
  · apply Subtype.ext; ext i j
    fin_cases i <;> fin_cases j <;>
      simp [hval, heisX, heisY, heisZ]
  · rw [Submodule.Quotient.eq, Submodule.mem_smul_pointwise_iff_exists] at h
    obtain ⟨d, -, hd⟩ := h
    have key : (3 : ℤ) * d.1 0 2 = 2 := by
      have := congrArg (fun v : heis => v.1 0 2) hd
      rw [hval] at this
      dsimp only at this
      rw [Matrix.smul_apply, smul_eq_mul] at this
      rw [this]
      simp [heisZ]
    omega

section Skein

open Kauffman

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {𝓝 : ModelWithCorners ℝ E H}
  (F : Type*) [TopologicalSpace F] [ChartedSpace H F] [IsManifold 𝓝 ∞ F]
  [SecondCountableTopology F] [Fact (Module.finrank ℝ E = 2)]
  (o : ManifoldOrientation (𝓝.prod 𝓘(ℝ, ℝ)) (F × Set.Ioo (-1 : ℝ) 1))

/-- The deformation parameter of `skeinPoissonBracket` is `h` itself (`HahnSeries.single 1 1`):
`K₀(F × I)` is `K(F × I) / h K(F × I)`, so the class of `h x` is `0` and the bracket with it is the
bracket with `0` (with `h²` in its place the class of `h x` need not vanish).
Catalogue: qt-def-poisson-structure-on-k0-f-i. -/
theorem skeinPoissonBracket_mk_h_smul (x : SkeinAlgebra F o (HahnSeries ℕ ℂ) (-seriesT)) :
    skeinPoissonBracket F o
      (Submodule.Quotient.mk ((HahnSeries.single 1 (1 : ℂ) : HahnSeries ℕ ℂ) • x)) =
      skeinPoissonBracket F o 0 := by
  congr 1
  exact (Submodule.Quotient.mk_eq_zero _).2 (Submodule.smul_mem_pointwise_smul x _ ⊤ trivial)

end Skein

end GoldmanBracketSanity
