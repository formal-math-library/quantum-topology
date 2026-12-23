/-
Tests for the four-dimensional Seiberg-Witten equations.
-/
import Canon.SeibergWitten.Four.Equations
import Canon.Lemmas.Manifold.HermitianLineConnection.Curvature
import Canon.Lemmas.Manifold.SpincFour.Weitzenbock.TwoForm
import Canon.Lemmas.Manifold.SpincFour.FlatTorusDiracForm
import Canon.Lemmas.Manifold.SpincFour.FlatTorusForms
import Canon.Lemmas.Manifold.SpincFour.FlatTorusTwoFrames
import Canon.Lemmas.SeibergWitten.Four.ConfigurationSpace
import Canon.Lemmas.SeibergWitten.Four.IrreducibleClasses

/-!
# Tests for the Seiberg-Witten equations in dimension four

The action of two-forms does not depend on the orthonormal basis, the curvature not on the frame,
and the curvature equation holds in every frame.  On the flat four-torus two-forms act through
their self-dual part only.  The quadratic map is Hermitian, of trace zero, invariant under
unit scalars and vanishes at zero only.  On the torus the flat configuration with zero spinor
solves the unperturbed equations and the one with a constant non-zero spinor does not; the
latter solves the equations for one constant perturbation, is an irreducible example, and stops
solving them when a harmonic one-form is added to the connection.  Configurations may be
reducible, and their spinors are smooth in every frame.  They form an affine space over one-forms
and spinors, on the torus that of the smooth one-forms with smooth maps to `ℂ²`.  The gauge
classes of those with non-zero spinor are the quotient of such pairs by a free action.
-/

namespace Manifold.SpincStructureFour.EquationsTest

noncomputable section

open Bundle Matrix Module Set
open Complex (I)
open scoped Manifold ContDiff Matrix

/-! ### The action of two-forms -/

section General

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M]
  {g : ContMDiffRiemannianMetric (𝓡 4) ∞ (EuclideanSpace ℝ (Fin 4))
    (fun x : M => TangentSpace (𝓡 4) x)}
  {o : Orientation (𝓡 4) M}

/-- Any orthonormal basis computes the action of two-forms. -/
theorem cliffordTwoForm_eq_of_orthonormal (S : SpincStructureFour g o) (i : S.Index) (x : M)
    (β : TangentSpace (𝓡 4) x [⋀^Fin 2]→L[ℝ] ℝ) (b : Basis (Fin 4) ℝ (TangentSpace (𝓡 4) x))
    (hb : ∀ k l, g.inner x (b k) (b l) = if k = l then 1 else 0) :
    S.cliffordTwoForm i x β = (1 / 2 : ℂ) • ∑ k, ∑ l,
      (β ![b k, b l] : ℂ) • -((S.clifford i x (b k))ᴴ * S.clifford i x (b l)) := by
  let _ : RiemannianBundle (fun x : M => TangentSpace (𝓡 4) x) := ⟨g.toRiemannianMetric⟩
  have : FiniteDimensional ℝ (TangentSpace (𝓡 4) x) :=
    inferInstanceAs (FiniteDimensional ℝ (EuclideanSpace ℝ (Fin 4)))
  have h := sum_cliffordProduct_eq (S.clifford i x) β (stdOrthonormalBasis ℝ _)
    (b.toOrthonormalBasis (orthonormal_iff_ite.2 hb))
  simp only [Basis.coe_toOrthonormalBasis] at h
  exact congrArg ((1 / 2 : ℂ) • ·) h

/-- The curvature is computed by the connection form of any frame at the point. -/
theorem curvature_eq_of_mem {S : SpincStructureFour g o} (A : DeterminantConnection S)
    (j : S.Index) {x : M} (hx : x ∈ S.baseSet j) : A.curvature x = extDeriv (𝓡 4) (A.form j) x :=
  A.lineConnection.extDeriv_form_eq (S.indexAt x) j (S.mem_baseSet_at x) hx

/-- The quadratic map commutes with changes of unitary frame. -/
theorem spinorQuadratic_unitary {U : Matrix (Fin 2) (Fin 2) ℂ} (hU : U ∈ unitaryGroup (Fin 2) ℂ)
    (φ : Fin 2 → ℂ) : spinorQuadratic (U *ᵥ φ) = U * spinorQuadratic φ * Uᴴ := by
  have h1 : Uᴴ * U = 1 := mem_unitaryGroup_iff'.1 hU
  have h2 : U * Uᴴ = 1 := mem_unitaryGroup_iff.1 hU
  rw [spinorQuadratic, spinorQuadratic, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul,
    Matrix.smul_mul, Matrix.mul_one, h2, star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, h1,
    one_mulVec, mul_vecMulVec, vecMulVec_mul]

/-- The curvature equation, asked in the frame chosen at each point, holds in every frame. -/
theorem equation_in_every_frame {S : SpincStructureFour g o} {c : Configuration S}
    {η : (x : M) → TangentSpace (𝓡 4) x [⋀^Fin 2]→L[ℝ] ℝ} (h : c.IsMonopole η) (j : S.Index)
    {x : M} (hx : x ∈ S.baseSet j) :
    I • S.cliffordTwoForm j x ((selfDualPart g o c.connection.curvature - η) x) =
      spinorQuadratic (S.plusCoord j c.spinor.1 x) := by
  have hi := S.mem_baseSet_at x
  have hU := S.coordPlus_mem_unitaryGroup j (S.indexAt x) x ⟨hx, hi⟩
  have hc := S.cliffordTwoForm_mul_coordPlus hx hi
    ((selfDualPart g o c.connection.curvature - η) x)
  rw [plusCoord, spinorQuadratic_unitary hU, ← h.2 x, Matrix.mul_smul, Matrix.smul_mul, ← hc,
    Matrix.mul_assoc,
    show S.coordPlus j (S.indexAt x) x * (S.coordPlus j (S.indexAt x) x)ᴴ = 1 from
      mem_unitaryGroup_iff.1 hU, Matrix.mul_one]

end General

/-- On the torus a two-form acts through `β₀₁ + β₂₃`, `β₀₂ + β₃₁` and `β₀₃ + β₁₂` alone. -/
theorem cliffordTwoForm_flatTorus (q : FlatTorus 4)
    (β : EuclideanSpace ℝ (Fin 4) [⋀^Fin 2]→L[ℝ] ℝ) :
    flatTorus.cliffordTwoForm () q β =
      !![-((β ![stdBasis 0, stdBasis 1] + β ![stdBasis 2, stdBasis 3] : ℝ) : ℂ) * I,
        -((β ![stdBasis 0, stdBasis 2] + β ![stdBasis 3, stdBasis 1] : ℝ) : ℂ) +
          ((β ![stdBasis 0, stdBasis 3] + β ![stdBasis 1, stdBasis 2] : ℝ) : ℂ) * I;
        ((β ![stdBasis 0, stdBasis 2] + β ![stdBasis 3, stdBasis 1] : ℝ) : ℂ) +
          ((β ![stdBasis 0, stdBasis 3] + β ![stdBasis 1, stdBasis 2] : ℝ) : ℂ) * I,
        ((β ![stdBasis 0, stdBasis 1] + β ![stdBasis 2, stdBasis 3] : ℝ) : ℂ) * I] :=
  sum_flatTorus_stdOrthonormalBasis q β

/-- A self-dual form `e 0 ∧ e 1 + e 2 ∧ e 3` acts as `-2 diag (i, -i)`. -/
theorem cliffordTwoForm_selfDual (q : FlatTorus 4) :
    flatTorus.cliffordTwoForm () q (coordPair 0 1 + coordPair 2 3) = !![-2 * I, 0; 0, 2 * I] := by
  rw [cliffordTwoForm_flatTorus]
  ext a c
  fin_cases a <;> fin_cases c <;>
    simp [coordPair_apply, stdBasis_apply] <;> norm_num

/-- An anti-self-dual form acts as zero. -/
theorem cliffordTwoForm_antiSelfDual (q : FlatTorus 4) :
    flatTorus.cliffordTwoForm () q (coordPair 0 2 - coordPair 3 1) = 0 := by
  rw [cliffordTwoForm_flatTorus]
  ext a c
  fin_cases a <;> fin_cases c <;>
    simp [coordPair_apply, stdBasis_apply]

/-- On the torus every traceless Hermitian matrix, and so every value of the quadratic map, is
`i ρ(β)` for some two-form `β`. -/
theorem exists_cliffordTwoForm_eq (q : FlatTorus 4) {T : Matrix (Fin 2) (Fin 2) ℂ}
    (hT : T.IsHermitian) (h0 : T.trace = 0) :
    ∃ β : EuclideanSpace ℝ (Fin 4) [⋀^Fin 2]→L[ℝ] ℝ,
      I • flatTorus.cliffordTwoForm () q β = T := by
  refine ⟨(T 0 0).re • coordPair 0 1 + (-(T 0 1).im) • coordPair 0 2 +
    (-(T 0 1).re) • coordPair 0 3, ?_⟩
  have h00 : (T 0 0).im = 0 := by
    have h := congrArg Complex.im (hT.apply 0 0)
    simp at h
    linarith
  have h11 : T 1 1 = -(T 0 0) := by
    rw [Matrix.trace_fin_two] at h0
    linear_combination h0
  have h10 : T 1 0 = star (T 0 1) := (hT.apply 1 0).symm
  rw [cliffordTwoForm_flatTorus]
  ext a c
  fin_cases a <;> fin_cases c <;>
    simp [coordPair_apply, stdBasis_apply, h11, h10, Complex.ext_iff, h00]

/-! ### The quadratic map -/

/-- The value of the quadratic map at the first unit spinor. -/
theorem spinorQuadratic_one_zero : spinorQuadratic ![1, 0] = !![1 / 2, 0; 0, -(1 / 2)] := by
  ext a c
  fin_cases a <;> fin_cases c <;>
    simp only [spinorQuadratic, Matrix.sub_apply, Matrix.smul_apply, vecMulVec_apply] <;>
    simp [dotProduct, Fin.sum_univ_two, show (1 : ℂ) - 2⁻¹ = 2⁻¹ by norm_num]

/-- The value of the quadratic map off the coordinate axes: the conjugate sits on the second
index. -/
theorem spinorQuadratic_one_I : spinorQuadratic ![1, I] = !![0, -I; I, 0] := by
  ext a c
  fin_cases a <;> fin_cases c <;>
    simp only [spinorQuadratic, Matrix.sub_apply, Matrix.smul_apply, vecMulVec_apply] <;>
    simp [dotProduct, Fin.sum_univ_two]

/-- The quadratic map takes traceless Hermitian values. -/
theorem spinorQuadratic_isHermitian_and_trace (φ : Fin 2 → ℂ) :
    (spinorQuadratic φ).IsHermitian ∧ (spinorQuadratic φ).trace = 0 := by
  refine ⟨?_, ?_⟩
  · ext a c
    fin_cases a <;> fin_cases c <;>
      simp [spinorQuadratic, vecMulVec_apply, dotProduct, Fin.sum_univ_two] <;>
      ring
  · simp [spinorQuadratic, dotProduct, Fin.sum_univ_two]
    ring

/-- The quadratic map scales by the squared modulus. -/
theorem spinorQuadratic_smul (z : ℂ) (φ : Fin 2 → ℂ) :
    spinorQuadratic (z • φ) = (z * star z) • spinorQuadratic φ := by
  ext a c
  fin_cases a <;> fin_cases c <;>
    simp [spinorQuadratic, vecMulVec_apply, dotProduct, Fin.sum_univ_two] <;>
    ring

/-- A spinor is an eigenvector of its quadratic image, for half its squared norm. -/
theorem spinorQuadratic_mulVec_self (φ : Fin 2 → ℂ) :
    spinorQuadratic φ *ᵥ φ = ((star φ ⬝ᵥ φ) / 2) • φ := by
  ext a
  fin_cases a <;>
    simp [spinorQuadratic, Matrix.mulVec, vecMulVec_apply, Matrix.one_apply, dotProduct,
      Fin.sum_univ_two] <;> ring

/-- The quadratic map vanishes at zero only. -/
theorem spinorQuadratic_eq_zero_iff (φ : Fin 2 → ℂ) : spinorQuadratic φ = 0 ↔ φ = 0 := by
  refine ⟨fun h => ?_, fun h => by subst h; simp [spinorQuadratic]⟩
  have h2 := spinorQuadratic_mulVec_self φ
  rw [h, zero_mulVec, eq_comm, smul_eq_zero, div_eq_zero_iff] at h2
  open scoped ComplexOrder in
    rcases h2 with (h2 | h2) | h2
    · exact dotProduct_star_self_eq_zero.1 h2
    · norm_num at h2
    · exact h2

/-! ### Curvature -/

/-- A constant connection form has no curvature. -/
theorem curvature_const (α : EuclideanSpace ℝ (Fin 4) [⋀^Fin 1]→L[ℝ] ℝ) :
    (flatConstConnection α).curvature = 0 :=
  funext (extDeriv_constForm α)

/-- The curvature is the exterior derivative, without a factor or a sign:
`d (sin (2 π x₀) dx₁)` is `2 π` on `(e 0, e 1)` at the origin. -/
theorem curvature_sineForm :
    (flatTorusConnection sineForm isSmoothForm_sineForm).curvature (FlatTorus.proj 0)
      ![stdBasis 0, stdBasis 1] = 2 * Real.pi := by
  refine (extDeriv_sineForm 0 1).trans ?_
  simp [coordPair_apply, stdBasis_apply]

/-! ### Solutions -/

/-- With a flat connection the curvature equation only involves the perturbation. -/
theorem isMonopole_const_iff (α : EuclideanSpace ℝ (Fin 4) [⋀^Fin 1]→L[ℝ] ℝ)
    (c : Fin 2 → ℂ) (η : EuclideanSpace ℝ (Fin 4) [⋀^Fin 2]→L[ℝ] ℝ) :
    Configuration.IsMonopole ⟨flatConstConnection α, constSpinor c⟩ (fun _ => η) ↔
      (∃ D, (flatConstConnection α).IsDiracOperator D ∧ D (constSpinor c) = 0) ∧
        ∀ q : FlatTorus 4, I • flatTorus.cliffordTwoForm () q (-η) = spinorQuadratic c := by
  refine and_congr Iff.rfl (forall_congr' fun q => ?_)
  have h : selfDualPart (FlatTorus.metric 4) (FlatTorus.orientation 4)
      (flatConstConnection α).curvature = 0 := by
    rw [curvature_const, map_zero]
  change I • flatTorus.cliffordTwoForm () q
    ((show EuclideanSpace ℝ (Fin 4) [⋀^Fin 2]→L[ℝ] ℝ from
      selfDualPart (FlatTorus.metric 4) (FlatTorus.orientation 4)
        (flatConstConnection α).curvature q) - η) = spinorQuadratic c ↔ _
  rw [h]
  change I • flatTorus.cliffordTwoForm () q ((0 : EuclideanSpace ℝ (Fin 4) [⋀^Fin 2]→L[ℝ] ℝ) - η) =
    spinorQuadratic c ↔ _
  rw [zero_sub]

/-- With trivial connection the Dirac operator kills constant spinors. -/
theorem exists_dirac_zero (c : Fin 2 → ℂ) :
    ∃ D, (flatConstConnection 0).IsDiracOperator D ∧ D (constSpinor c) = 0 := by
  refine ⟨_, isDiracOperator_flatDirac 0, ?_⟩
  ext1
  funext q
  refine (flatDirac_const 0 c q).trans ?_
  change (∑ k : Fin 4, (I / 2 * ((0 : ℝ) : ℂ)) • (flatMatrix (EuclideanSpace.single k 1) *ᵥ _) :
    Fin 2 → ℂ) = 0
  simp

/-- The flat configuration with zero spinor solves the unperturbed equations. -/
theorem isMonopole_flat_zero :
    Configuration.IsMonopole ⟨flatConstConnection 0, constSpinor 0⟩ 0 := by
  refine (isMonopole_const_iff 0 0 0).2 ⟨exists_dirac_zero 0, fun q => ?_⟩
  rw [(spinorQuadratic_eq_zero_iff 0).2 rfl, neg_zero, cliffordTwoForm_flatTorus]
  ext a b
  fin_cases a <;> fin_cases b <;> simp

/-- A constant non-zero spinor with the trivial connection does not solve the unperturbed
equations. -/
theorem not_isMonopole_flat_const {c : Fin 2 → ℂ} (hc : c ≠ 0) :
    ¬Configuration.IsMonopole ⟨flatConstConnection 0, constSpinor c⟩ 0 := by
  intro h
  have h2 := ((isMonopole_const_iff 0 c 0).1 h).2 (FlatTorus.proj 0)
  rw [neg_zero, cliffordTwoForm_flatTorus] at h2
  refine hc ((spinorQuadratic_eq_zero_iff c).1 (h2.symm.trans ?_))
  ext a b
  fin_cases a <;> fin_cases b <;> simp

/-- For the perturbation `-(e 0 ∧ e 1 + e 2 ∧ e 3) / 4` the trivial connection with the first
unit spinor is a solution with non-zero spinor. -/
theorem isMonopole_irreducible_example :
    Configuration.IsMonopole ⟨flatConstConnection 0, constSpinor ![1, 0]⟩
      (-(1 / 4 : ℝ) • selfDualForm) := by
  refine (isMonopole_const_iff 0 _ (-(1 / 4 : ℝ) • (coordPair 0 1 + coordPair 2 3))).2
    ⟨exists_dirac_zero _, fun q => ?_⟩
  rw [spinorQuadratic_one_zero, cliffordTwoForm_flatTorus]
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [coordPair_apply, stdBasis_apply, Complex.ext_iff] <;> norm_num

/-- The opposite perturbation has no such solution. -/
theorem not_isMonopole_opposite :
    ¬Configuration.IsMonopole ⟨flatConstConnection 0, constSpinor ![1, 0]⟩
      ((1 / 4 : ℝ) • selfDualForm) := by
  intro h
  have h2 := ((isMonopole_const_iff 0 _
    ((1 / 4 : ℝ) • (coordPair 0 1 + coordPair 2 3))).1 h).2 (FlatTorus.proj 0)
  rw [spinorQuadratic_one_zero, cliffordTwoForm_flatTorus] at h2
  have h00 := congrArg (fun m : Matrix (Fin 2) (Fin 2) ℂ => (m 0 0).re) h2
  simp [coordPair_apply, stdBasis_apply] at h00
  norm_num at h00

/-- The Dirac equation is part of the equations: with the connection form `dx₀` the same spinor
still satisfies the curvature equation but is not killed by the Dirac operator. -/
theorem not_isMonopole_dirac :
    ¬Configuration.IsMonopole ⟨flatConstConnection (coordForm 0), constSpinor ![1, 0]⟩
      (-(1 / 4 : ℝ) • selfDualForm) := by
  rintro ⟨⟨D, hD, h0⟩, -⟩
  have hω := isSpinConnectionAt_flatTorus (isSmoothForm_const (coordForm 0)) () (FlatTorus.proj 0)
  have hv := hD (constSpinor ![1, 0]) () (FlatTorus.proj 0) (mem_univ _) _ _ hω stdBasis
    (metric_stdBasis _)
  have hw := isDiracOperator_flatDirac (coordForm 0) (constSpinor ![1, 0]) ()
    (FlatTorus.proj 0) (mem_univ _) _ _ hω stdBasis (metric_stdBasis _)
  have he := hw.trans hv.symm
  change D (constSpinor ![1, 0]) = 0 at h0
  rw [h0] at he
  simp only [minusCoord] at he
  change (1 : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ _ = (1 : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ (0 : Fin 2 → ℂ) at he
  rw [one_mulVec, one_mulVec] at he
  erw [flatDirac_const] at he
  have h00 := congrArg (fun w : Fin 2 → ℂ => (w 0).im) he
  simp [Fin.sum_univ_four, flatMatrix_apply] at h00
  change (EuclideanSpace.single (0 : Fin 4) (1 : ℝ)) 0 = 0 at h00
  simp at h00

/-- A connection with zero spinor solves the equations perturbed by the self-dual part of its
curvature. -/
theorem isMonopole_sine :
    Configuration.IsMonopole ⟨flatTorusConnection sineForm isSmoothForm_sineForm, 0⟩
      (selfDualPart (FlatTorus.metric 4) (FlatTorus.orientation 4)
        (flatTorusConnection sineForm isSmoothForm_sineForm).curvature) := by
  refine ⟨⟨_, isDiracOperator_flatDiracForm isSmoothForm_sineForm,
    LinearMap.map_zero (flatDiracForm sineForm isSmoothForm_sineForm)⟩, fun q => ?_⟩
  rw [sub_self]
  change I • flatTorus.cliffordTwoForm () q (0 : EuclideanSpace ℝ (Fin 4) [⋀^Fin 2]→L[ℝ] ℝ) =
    spinorQuadratic 0
  rw [(spinorQuadratic_eq_zero_iff 0).2 rfl, cliffordTwoForm_flatTorus]
  ext a b
  fin_cases a <;> fin_cases b <;> simp

/-- The same configuration does not solve the unperturbed equations: its curvature has a
self-dual part. -/
theorem not_isMonopole_sine :
    ¬Configuration.IsMonopole ⟨flatTorusConnection sineForm isSmoothForm_sineForm, 0⟩ 0 := by
  intro h
  have h2 := h.2 (FlatTorus.proj 0)
  rw [sub_zero] at h2
  change I • flatTorus.cliffordTwoForm () (FlatTorus.proj 0) (show EuclideanSpace ℝ (Fin 4)
    [⋀^Fin 2]→L[ℝ] ℝ from selfDualPart (FlatTorus.metric 4) (FlatTorus.orientation 4)
      (flatTorusConnection sineForm isSmoothForm_sineForm).curvature (FlatTorus.proj 0)) =
        spinorQuadratic 0 at h2
  rw [(spinorQuadratic_eq_zero_iff 0).2 rfl, cliffordTwoForm_flatTorus] at h2
  obtain ⟨⟨a1, a2⟩, -, -⟩ := hodgeStar_two_form_four_values (FlatTorus.metric 4)
    (FlatTorus.orientation 4) finrank_euclideanSpace_fin stdBasis
    (metric_stdBasis (FlatTorus.proj 0)) (orientation_stdBasis _)
    (flatTorusConnection sineForm isSmoothForm_sineForm).curvature
  have key : ∀ x y : ℝ, I * (-((x + y : ℝ) : ℂ) * I) = 0 → x + y = 0 := by
    intro x y hxy
    have := congrArg Complex.re hxy
    simpa using this
  have h3 := key _ _ (congrFun (congrFun h2 0) 0)
  change (2 : ℝ)⁻¹ * (Manifold.extDeriv (𝓡 4) sineForm (FlatTorus.proj 0)
      ![stdBasis 0, stdBasis 1] + _) + (2 : ℝ)⁻¹ * (Manifold.extDeriv (𝓡 4) sineForm
      (FlatTorus.proj 0) ![stdBasis 2, stdBasis 3] + _) = 0 at h3
  erw [a1, a2] at h3
  have h4 : ∀ a b : ℝ, a = 2 * Real.pi * coordPair 0 1 ![stdBasis 0, stdBasis 1] →
      b = 2 * Real.pi * coordPair 0 1 ![stdBasis 2, stdBasis 3] →
        (2 : ℝ)⁻¹ * (a + b) + (2 : ℝ)⁻¹ * (b + a) = 0 → False := fun a b ha hb h => by
    simp [coordPair_apply, stdBasis_apply] at ha hb
    subst ha hb
    have := Real.pi_pos
    linarith
  exact h4 _ _ (extDeriv_sineForm 0 1) (extDeriv_sineForm 2 3) h3

/-! ### Configurations -/

/-- Every connection forms a configuration with the zero spinor: reducible pairs are allowed. -/
theorem exists_configuration_zero :
    ∀ A : DeterminantConnection flatTorus,
      ∃ c : Configuration flatTorus, c.connection = A ∧ c.spinor = 0 :=
  fun A => ⟨⟨A, 0⟩, rfl, rfl⟩

/-- The spinor of a configuration is smooth: the continuous spinor `(|Im χ|, 0)`, with
`χ = exp (2 π i x₀)`, belongs to no configuration. -/
theorem not_configuration_of_kink :
    ¬∃ c : Configuration flatTorus,
      c.spinor.1 = fun x => ![((|(FlatTorus.winding 0 x).im| : ℝ) : ℂ), 0] := by
  rintro ⟨c, hc⟩
  set L : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 4) :=
    (ContinuousLinearMap.id ℝ ℝ).smulRight (EuclideanSpace.single (0 : Fin 4) (1 : ℝ)) with hL
  have hψ : ContMDiff 𝓘(ℝ) 𝓘(ℝ, Fin 2 → ℂ) ∞ fun t => c.spinor.1 (FlatTorus.proj (L t)) :=
    (contMDiff_of_mem_plusSections_flatTorus c.spinor.2).comp
      ((FlatTorus.contMDiff_proj ∞).comp L.contMDiff)
  have hf : DifferentiableAt ℝ (fun t : ℝ => |Real.sin (2 * Real.pi * t)|) 0 := by
    have h := Complex.reCLM.differentiableAt.comp (0 : ℝ)
      (differentiableAt_pi.1 ((contMDiff_iff_contDiff.1 hψ).differentiable (by simp) 0) 0)
    refine h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)
    simp [hc, hL, FlatTorus.winding_proj, Complex.exp_im]
  have hsin : HasDerivAt (fun t : ℝ => Real.sin (2 * Real.pi * t)) (2 * Real.pi) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).const_mul (2 * Real.pi)).sin
  have hmin : deriv (fun t : ℝ => |Real.sin (2 * Real.pi * t)|) 0 = 0 :=
    IsLocalMin.deriv_eq_zero (Filter.Eventually.of_forall fun t => by simp)
  have hd := hf.hasDerivAt
  rw [hmin, hasDerivAt_iff_isLittleO] at hd
  have h0 : HasDerivAt (fun t : ℝ => Real.sin (2 * Real.pi * t)) 0 0 := by
    rw [hasDerivAt_iff_isLittleO]
    simpa [← Real.norm_eq_abs] using hd
  exact mul_ne_zero two_ne_zero Real.pi_ne_zero (h0.unique hsin).symm

/-- On the flat torus a configuration is a smooth real one-form `θ`, for the connection `d + i θ` of
the trivial line, with a smooth map to `ℂ²`. -/
theorem exists_configuration_flatTorus_iff
    {θ : (q : FlatTorus 4) → TangentSpace (𝓡 4) q [⋀^Fin 1]→L[ℝ] ℝ} {ψ : FlatTorus 4 → Fin 2 → ℂ} :
    (∃ c : Configuration flatTorus, c.connection.form () = θ ∧ c.spinor.1 = ψ) ↔
      IsSmoothForm (𝓡 4) θ ∧ ContMDiff (𝓡 4) 𝓘(ℝ, Fin 2 → ℂ) ∞ ψ :=
  Configuration.exists_flatTorus_iff

/-- One connection has different forms in two frames of `S⁺`: if they differ by a map to the circle
that winds once along the first coordinate, the forms are `α` and `α - 2π dx₀`. -/
theorem exists_configuration_twoFrameTorus (α : EuclideanSpace ℝ (Fin 4) [⋀^Fin 1]→L[ℝ] ℝ)
    (ψ : twoFrameTorus.plusSections) :
    ∃ c : Configuration twoFrameTorus, c.spinor = ψ ∧
      ∀ x, c.connection.form true x = α ∧
        c.connection.form false x = α - (2 * Real.pi) • coordForm 0 :=
  ⟨⟨twoFrameConnection α, ψ⟩, rfl, fun _ => ⟨rfl, rfl⟩⟩

section General

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M]
  {g : ContMDiffRiemannianMetric (𝓡 4) ∞ (EuclideanSpace ℝ (Fin 4))
    (fun x : M => TangentSpace (𝓡 4) x)}
  {o : Orientation (𝓡 4) M} {S : SpincStructureFour g o}

/-- The coordinates of the spinor are smooth in every frame of the positive spinors. -/
theorem contMDiffOn_plusCoord_spinor (c : Configuration S) (i : S.Index) :
    ContMDiffOn (𝓡 4) 𝓘(ℝ, Fin 2 → ℂ) ∞ (S.plusCoord i c.spinor.1) (S.baseSet i) :=
  c.spinor.2 i

/-- Configurations may be moved by a smooth real one-form, the same in all frames, and a smooth
positive spinor. -/
theorem exists_configuration_add (c : Configuration S)
    {a : (x : M) → TangentSpace (𝓡 4) x [⋀^Fin 1]→L[ℝ] ℝ} (ha : IsSmoothForm (𝓡 4) a)
    (φ : S.plusSections) :
    ∃ c' : Configuration S, (∀ i x, c'.connection.form i x = c.connection.form i x + a x) ∧
      c'.spinor = c.spinor + φ :=
  c.exists_add ha φ

/-- Any two configurations differ so. -/
theorem exists_eq_configuration_add (c c' : Configuration S) :
    ∃ (a : (x : M) → TangentSpace (𝓡 4) x [⋀^Fin 1]→L[ℝ] ℝ) (φ : S.plusSections),
      IsSmoothForm (𝓡 4) a ∧ c'.spinor = c.spinor + φ ∧
        ∀ i, ∀ x ∈ S.baseSet i, c'.connection.form i x = c.connection.form i x + a x :=
  c.exists_eq_add c'

/-- **The space of gauge classes of pairs `(A, ψ)` with `ψ ≠ 0`** is a quotient of configurations:
relative to a connection `A` on a connected manifold its points are the pairs of a smooth one-form
and a non-zero positive spinor up to the maps to the circle, which act freely on them. -/
theorem exists_classes_of_irreducible_pairs [PreconnectedSpace M] (A : DeterminantConnection S) :
    ∃ f : {p : ((x : M) → TangentSpace (𝓡 4) x [⋀^Fin 1]→L[ℝ] ℝ) × S.plusSections //
          IsSmoothForm (𝓡 4) p.1 ∧ p.2 ≠ 0} →
        Quot fun c c' : {c : Configuration S // c.IsIrreducible} => c.1.GaugeEquivalent c'.1,
      Function.Surjective f ∧
      (∀ p, ∃ c, f p = Quot.mk _ c ∧ c.1.spinor = p.1.2 ∧
        ∀ i, ∀ x ∈ S.baseSet i, c.1.connection.form i x = A.form i x + p.1.1 x) ∧
      ∀ p q, f p = f q ↔ ∃! u : M → ℂ, ContMDiff (𝓡 4) 𝓘(ℝ, ℂ) ∞ u ∧ (∀ x, ‖u x‖ = 1) ∧
        (∀ x, q.1.2.1 x = (u x)⁻¹ • p.1.2.1 x) ∧ ∀ x, ∀ v : TangentSpace (𝓡 4) x,
          q.1.1 x ![v] = p.1.1 x ![v] +
            2 * ((u x)⁻¹ * (show ℂ from mfderiv (𝓡 4) 𝓘(ℝ, ℂ) u x v)).im :=
  exists_irreducible_classes A

end General

end

end Manifold.SpincStructureFour.EquationsTest
