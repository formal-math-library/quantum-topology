import Canon.RepresentationTheory.GeometricLanglands.Oper.Definition
import Mathlib.LinearAlgebra.Matrix.Cartan
import Canon.AffineGroup.GaugeTransform
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra

noncomputable section

open Matrix Polynomial

attribute [local instance 100] LieRing.ofAssociativeRing

namespace OperDefinitionSanity

variable {S : Type*} [CommRing S] [Algebra ℚ S]

/-- The upper triangular Borel `𝔟 ⊆ 𝔤𝔩₂(ℚ)`. -/
def upperTwo : Submodule ℚ (Matrix (Fin 2) (Fin 2) ℚ) where
  carrier := {M | M 1 0 = 0}
  add_mem' {a b} (ha : a 1 0 = 0) (hb : b 1 0 = 0) := by
    show (a + b) 1 0 = 0; rw [Matrix.add_apply, ha, hb, add_zero]
  zero_mem' := rfl
  smul_mem' c M (hM : M 1 0 = 0) := by
    show (c • M) 1 0 = 0; rw [Matrix.smul_apply, hM, smul_zero]

/-- `𝔰𝔩₂(ℚ) ⊆ 𝔤𝔩₂(ℚ)`, the traceless matrices. -/
def slTwo : Submodule ℚ (Matrix (Fin 2) (Fin 2) ℚ) where
  carrier := {M | M 0 0 + M 1 1 = 0}
  add_mem' {a b} (ha : a 0 0 + a 1 1 = 0) (hb : b 0 0 + b 1 1 = 0) := by
    show (a + b) 0 0 + (a + b) 1 1 = 0
    simp only [Matrix.add_apply]; linear_combination ha + hb
  zero_mem' := by simp
  smul_mem' c M (hM : M 0 0 + M 1 1 = 0) := by
    show (c • M) 0 0 + (c • M) 1 1 = 0
    simp only [Matrix.smul_apply, smul_eq_mul]; linear_combination c * hM

/-- `f = E₂₁`. -/ def eLow : Matrix (Fin 2) (Fin 2) ℚ := !![0, 0; 1, 0]
/-- `e = E₁₂`. -/ def eUp : Matrix (Fin 2) (Fin 2) ℚ := !![0, 1; 0, 0]
/-- `E₁₁`. -/ def eOne : Matrix (Fin 2) (Fin 2) ℚ := !![1, 0; 0, 0]
/-- `E₂₂`. -/ def eTwo : Matrix (Fin 2) (Fin 2) ℚ := !![0, 0; 0, 1]
/-- `h = E₁₁ - E₂₂`. -/ def hDiag : Matrix (Fin 2) (Fin 2) ℚ := !![1, 0; 0, -1]

/-- `V(S)`, the `S`-span of the image of `V ⊆ 𝔤𝔩₂(ℚ)` in `M₂(S)`. -/
abbrev spanOf (S : Type*) [CommRing S] [Algebra ℚ S] (V : Submodule ℚ (Matrix (Fin 2) (Fin 2) ℚ)) :
    Submodule S (Matrix (Fin 2) (Fin 2) S) :=
  Submodule.span S ((fun x : Matrix (Fin 2) (Fin 2) ℚ => x.map (algebraMap ℚ S)) '' V)

theorem entry_one_zero_of_mem {M : Matrix (Fin 2) (Fin 2) S} (hM : M ∈ spanOf S upperTwo) :
    M 1 0 = 0 := by
  induction hM using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨y, hy, rfl⟩ := hx
    simp [show y 1 0 = 0 from hy]
  | zero => rfl
  | add x y _ _ hx hy => simp [hx, hy]
  | smul a x _ hx => simp [hx]

theorem trace_eq_zero_of_mem {M : Matrix (Fin 2) (Fin 2) S} (hM : M ∈ spanOf S slTwo) :
    M 0 0 + M 1 1 = 0 := by
  induction hM using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨y, hy, rfl⟩ := hx
    have hy' : y 0 0 + y 1 1 = 0 := hy
    simp only [Matrix.map_apply, ← map_add, hy', map_zero]
  | zero => simp
  | add x y _ _ hx hy => simp only [Matrix.add_apply]; linear_combination hx + hy
  | smul a x _ hx => simp only [Matrix.smul_apply, smul_eq_mul]; linear_combination a * hx

theorem mem_spanOf_upperTwo (M : Matrix (Fin 2) (Fin 2) S) (h : M 1 0 = 0) :
    M ∈ spanOf S upperTwo := by
  have hM : M = M 0 0 • eOne.map (algebraMap ℚ S) + M 0 1 • eUp.map (algebraMap ℚ S) +
      M 1 1 • eTwo.map (algebraMap ℚ S) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [eOne, eUp, eTwo, h]
  rw [hM]
  refine add_mem (add_mem ?_ ?_) ?_ <;> refine Submodule.smul_mem _ _ (Submodule.subset_span ?_)
  exacts [⟨eOne, rfl, rfl⟩, ⟨eUp, rfl, rfl⟩, ⟨eTwo, rfl, rfl⟩]

theorem mem_spanOf_slTwo (M : Matrix (Fin 2) (Fin 2) S) (h : M 0 0 + M 1 1 = 0) :
    M ∈ spanOf S slTwo := by
  have hM : M = M 0 0 • hDiag.map (algebraMap ℚ S) + M 0 1 • eUp.map (algebraMap ℚ S) +
      M 1 0 • eLow.map (algebraMap ℚ S) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [hDiag, eUp, eLow]
    linear_combination h
  rw [hM]
  refine add_mem (add_mem ?_ ?_) ?_ <;> refine Submodule.smul_mem _ _ (Submodule.subset_span ?_)
  exacts [⟨hDiag, show (1 : ℚ) + -1 = 0 by norm_num, rfl⟩, ⟨eUp, show (0 : ℚ) + 0 = 0 by norm_num,
    rfl⟩, ⟨eLow, show (0 : ℚ) + 0 = 0 by norm_num, rfl⟩]

/-- The upper triangular gauge group `B(S) ≤ GL₂(S)`. -/
def upperGroup : Subgroup (GeneralLinearGroup (Fin 2) S) where
  carrier := {g | (g : Matrix (Fin 2) (Fin 2) S) 1 0 = 0}
  mul_mem' {g h} (hg : (g : Matrix (Fin 2) (Fin 2) S) 1 0 = 0)
      (hh : (h : Matrix (Fin 2) (Fin 2) S) 1 0 = 0) := by
    show ((g * h : GeneralLinearGroup (Fin 2) S) : Matrix (Fin 2) (Fin 2) S) 1 0 = 0
    rw [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, hg, hh]; ring
  one_mem' := by simp
  inv_mem' {g} (hg : (g : Matrix (Fin 2) (Fin 2) S) 1 0 = 0) := by
    have h00 := congrFun (congrFun g.inv_mul 0) 0
    have h10 := congrFun (congrFun g.inv_mul 1) 0
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply] at h00 h10
    show (↑g⁻¹ : Matrix (Fin 2) (Fin 2) S) 1 0 = 0
    simp only [Fin.isValue, ↓reduceIte, one_ne_zero] at h00 h10
    linear_combination (-(↑g⁻¹ : Matrix (Fin 2) (Fin 2) S) 1 0) * h00 +
      (↑g⁻¹ : Matrix (Fin 2) (Fin 2) S) 0 0 * h10 +
      ((↑g⁻¹ : Matrix (Fin 2) (Fin 2) S) 1 0 * (↑g⁻¹ : Matrix (Fin 2) (Fin 2) S) 0 1 -
        (↑g⁻¹ : Matrix (Fin 2) (Fin 2) S) 0 0 * (↑g⁻¹ : Matrix (Fin 2) (Fin 2) S) 1 1) * hg

/-- The unipotent gauge transformation `g = [[1, a], [0, 1]] ∈ B(S)`. -/
def unipotentTwo (a : S) : GeneralLinearGroup (Fin 2) S :=
  ⟨!![1, a; 0, 1], !![1, -a; 0, 1],
    by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply],
    by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]⟩

/-- The torus gauge transformation `g = diag(1, c) ∈ B(S)`. -/
def torusTwo (c : Sˣ) : GeneralLinearGroup (Fin 2) S :=
  ⟨!![1, 0; 0, (c : S)], !![1, 0; 0, ((c⁻¹ : Sˣ) : S)],
    by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply],
    by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]⟩

/-- The coordinate basis of the one-dimensional abelian Lie algebra `ℚ = 𝔤𝔩₁`. -/
abbrev basisQ : Module.Basis Unit ℚ ℚ := Module.Basis.singleton Unit ℚ

omit [Algebra ℚ S] in
theorem drinfeldSokolov_two (u : S) : drinfeldSokolov ![u] = !![0, u; 1, 0] := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

theorem isTransversal_of (A : Matrix (Fin 2) (Fin 2) S) (hA : IsUnit (A 1 0)) :
    IsTransversal upperTwo ![eLow] A := by
  refine ⟨fun _ => hA.unit, ?_⟩
  simp only [relativePosition, Submodule.mkQ_apply, Submodule.Quotient.eq]
  exact mem_spanOf_upperTwo _ (by simp [eLow])

theorem isOperForm_of (A : Matrix (Fin 2) (Fin 2) S) (htr : A 0 0 + A 1 1 = 0)
    (hA : IsUnit (A 1 0)) : IsOperForm slTwo upperTwo ![eLow] A :=
  ⟨mem_spanOf_slTwo A htr, isTransversal_of A hA⟩

/-- With `∂ = 0` the gauge action is conjugation, so it preserves `det`. -/
theorem det_gaugeTransform_zero {n : Type*} [Fintype n] [DecidableEq n]
    (g : GeneralLinearGroup n S) (A : Matrix n n S) :
    (gaugeTransform (0 : Derivation ℚ S S) g A).det = A.det := by
  have h0 : (g : Matrix n n S).map (0 : Derivation ℚ S S) = 0 := by ext i j; simp
  rw [gaugeTransform, h0, Matrix.zero_mul, sub_zero, Matrix.det_mul, Matrix.det_mul, mul_comm,
    ← mul_assoc, ← Matrix.det_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one,
    Matrix.det_one, one_mul]

theorem isAdInvariantPolynomial_rat (P : MvPolynomial Unit ℚ) :
    LieAlgebra.IsAdInvariantPolynomial basisQ P := by
  intro x
  have key : ∀ D : Derivation ℚ (MvPolynomial Unit ℚ) (MvPolynomial Unit ℚ),
      (∀ i, D (MvPolynomial.X i) = 0) → D P = 0 := fun D hD => by
    have hD0 : D = 0 := MvPolynomial.derivation_ext fun i => by rw [hD i, Derivation.zero_apply]
    rw [hD0, Derivation.zero_apply]
  exact key _ fun i => by
    simp [MvPolynomial.mkDerivation_X, LieRing.of_associative_ring_bracket, mul_comm]

/-- Test (Riccati/Miura): the gauge transformation of the Drinfeld–Sokolov `sl₂`-form
`∂ + [[0, u], [1, 0]]` by `g = [[1, a], [0, 1]]` is `∂ + [[a, u - a² - ∂a], [1, -a]]`.
Catches the sign of `(∂g) g⁻¹` and the order `g⁻¹ A g`.
Catalogue: rt-con-space-general-matrix-differential-operators-gauge-action-upp. -/
theorem gaugeTransform_unipotent_drinfeldSokolov (D : Derivation ℚ S S) (a u : S) :
    gaugeTransform D (unipotentTwo a) !![0, u; 1, 0] = !![a, u - a ^ 2 - D a; 1, -a] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [gaugeTransform, unipotentTwo, Matrix.mul_apply, Fin.sum_univ_two]
  ring

/-- Degenerate: the identity gauge transformation fixes every form.
Catalogue: rt-con-space-general-matrix-differential-operators-gauge-action-upp. -/
theorem gaugeTransform_one {n : Type*} [Fintype n] [DecidableEq n] (D : Derivation ℚ S S)
    (A : Matrix n n S) : gaugeTransform D 1 A = A := by
  have h : (1 : Matrix n n S).map D = 0 := by
    ext i j; rw [Matrix.map_apply, Matrix.one_apply]; split_ifs <;> simp
  simp [gaugeTransform, h]

/-- Agreement in rank one with the gauge transformation `AffineGroup.gauge` of `G_m`: for a
point with value `u` on the coordinate it is the `1 × 1` matrix gauge transformation by `u`.
Catalogue: rt-con-space-general-matrix-differential-operators-gauge-action-upp. -/
theorem gaugeTransform_gl_one (D : Derivation ℚ S S)
    (g : AffineGroup.Points ℚ (LaurentPolynomial ℚ) S) (u : Sˣ)
    (hu : g.hom (LaurentPolynomial.T 1) = u)
    (A : AffineGroup.lieForms ℚ (LaurentPolynomial ℚ) S) :
    (AffineGroup.gauge D g A).1 (LaurentPolynomial.T 1) =
      gaugeTransform D (Units.map (Matrix.scalar (Fin 1) : S →+* _).toMonoidHom u)
        (Matrix.of fun _ _ => A.1 (LaurentPolynomial.T 1)) 0 0 := by
  have hinv : g⁻¹.hom (LaurentPolynomial.T 1) = ((u⁻¹ : Sˣ) : S) := by
    refine Units.eq_inv_of_mul_eq_one_left ?_
    rw [← hu, AffineGroup.Points.inv_hom_apply, LaurentPolynomial.antipode_T, ← map_mul,
      ← LaurentPolynomial.T_add]
    simp
  change (g.toLinear * WithConv.toConv A.1 * g⁻¹.toLinear -
    AffineGroup.logDerivative D g).ofConv (LaurentPolynomial.T 1) = _
  simp only [AffineGroup.logDerivative, WithConv.ofConv_sub, LinearMap.sub_apply,
    LinearMap.convMul_apply, LaurentPolynomial.comul_T, TensorProduct.map_tmul,
    LinearMap.mul'_apply]
  change g.hom (LaurentPolynomial.T 1) * A.1 (LaurentPolynomial.T 1) *
    g⁻¹.hom (LaurentPolynomial.T 1) -
      D (g.hom (LaurentPolynomial.T 1)) * g⁻¹.hom (LaurentPolynomial.T 1) = _
  rw [hu, hinv]
  simp [gaugeTransform, Matrix.mul_apply]

omit [Algebra ℚ S] in
/-- The Drinfeld–Sokolov `sl₃` matrix lies in the space (8.8).
Catalogue: rt-con-space-general-matrix-differential-operators-gauge-action-upp. -/
theorem isGeneralOperMatrix_drinfeldSokolov_three (u₁ u₂ : S) :
    IsGeneralOperMatrix (drinfeldSokolov ![u₁, u₂]) := by
  refine ⟨fun i j h => ?_, fun i j h => ?_⟩ <;> fin_cases i <;> fin_cases j <;>
    simp_all [drinfeldSokolov]

/-- Non-instance: over `ℚ[X]` the subdiagonal entry `X` is nonzero but vanishes at `0`, so
`[[0, 0], [X, 0]]` is not in (8.8). Catches ⸢nonzero⸣ in place of ⸢nowhere vanishing⸣.
Catalogue: rt-con-space-general-matrix-differential-operators-gauge-action-upp. -/
theorem not_isGeneralOperMatrix_X :
    ¬ IsGeneralOperMatrix (!![0, 0; X, 0] : Matrix (Fin 2) (Fin 2) ℚ[X]) := by
  rintro ⟨-, h⟩
  exact not_isUnit_X (by simpa using h 1 0 rfl)

/-- Non-instance: an entry below the subdiagonal (`(3, 1)`) is not allowed in (8.8).
Catalogue: rt-con-space-general-matrix-differential-operators-gauge-action-upp. -/
theorem not_isGeneralOperMatrix_corner :
    ¬ IsGeneralOperMatrix (!![0, 0, 0; 1, 0, 0; 1, 1, 0] : Matrix (Fin 3) (Fin 3) ℚ) := by
  rintro ⟨h, -⟩
  simpa using h 2 0 (by decide)

omit [Algebra ℚ S] in
/-- For `sl₃` the matrix (8.7) is `[[0, u₁, u₂], [1, 0, 0], [0, 1, 0]]`. Catches the
transpose and an off-by-one in the top row.
Catalogue: rt-con-drinfeld-sokolov-construction. -/
theorem drinfeldSokolov_three (u₁ u₂ : S) :
    drinfeldSokolov ![u₁, u₂] = !![0, u₁, u₂; 1, 0, 0; 0, 1, 0] := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

omit [Algebra ℚ S] in
/-- Degenerate (`sl₁`): the `1 × 1` matrix is zero, the operator `∂_t`.
Catalogue: rt-con-drinfeld-sokolov-construction. -/
theorem drinfeldSokolov_zero : drinfeldSokolov (![] : Fin 0 → S) = 0 := by
  ext i j; fin_cases i; fin_cases j; rfl

/-- Test (agreement with `Submodule.mkQ`): the relative position of the Drinfeld–Sokolov form
`∂ + [[0, u], [1, 0]]` and the upper triangular reduction is the class of `f = E₂₁`, as `u E₁₂`
lies in `𝔟(S)`. Catches the opposite (lower triangular) Borel convention.
Catalogue: rt-con-relative-position-connection-borel-reduction. -/
theorem relativePosition_drinfeldSokolov (u : S) :
    relativePosition upperTwo (!![0, u; 1, 0] : Matrix (Fin 2) (Fin 2) S) =
      Submodule.mkQ (spanOf S upperTwo) (eLow.map (algebraMap ℚ S)) := by
  simp only [relativePosition, Submodule.mkQ_apply, Submodule.Quotient.eq]
  exact mem_spanOf_upperTwo _ (by simp [eLow])

/-- Non-instance: `∂ + f` does not preserve the upper triangular reduction: `∇/F_B ≠ 0`.
Catalogue: rt-con-relative-position-connection-borel-reduction. -/
theorem relativePosition_eLow_ne_zero [Nontrivial S] :
    relativePosition upperTwo (eLow.map (algebraMap ℚ S)) ≠ 0 := by
  intro h
  rw [relativePosition, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at h
  simpa [eLow] using entry_one_zero_of_mem h

/-- Degenerate: `∇ = ∂ + A` preserves the upper triangular reduction iff `∇/F_B = 0`, i.e. iff
`A ∈ 𝔟(S)` (`∇' = ∂` preserves `F_B`). Catches a fixed `𝔟`-external term added to `∇ - ∇'`.
Catalogue: rt-con-relative-position-connection-borel-reduction. -/
theorem relativePosition_eq_zero_iff (A : Matrix (Fin 2) (Fin 2) S) :
    relativePosition upperTwo A = 0 ↔ A ∈ spanOf S upperTwo := by
  rw [relativePosition, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]

/-- The upper triangular reduction is transversal to the Drinfeld–Sokolov `sl₂`-connection.
Catalogue: rt-def-transversality-borel-reduction-connection. -/
theorem isTransversal_drinfeldSokolov (u : S) :
    IsTransversal upperTwo ![eLow] (drinfeldSokolov ![u]) :=
  isTransversal_of _ (by simp [drinfeldSokolov_two])

/-- Non-instance: over `ℚ[X]`, `∂ + X f` is not transversal (`X` vanishes at `0`). Catches
⸢`ψ_i ≠ 0`⸣ in place of ⸢`ψ_i` nowhere vanishing⸣.
Catalogue: rt-def-transversality-borel-reduction-connection. -/
theorem not_isTransversal_X :
    ¬ IsTransversal upperTwo ![eLow] (!![0, 0; X, 0] : Matrix (Fin 2) (Fin 2) ℚ[X]) := by
  rintro ⟨ψ, h⟩
  simp only [relativePosition, Submodule.mkQ_apply, Submodule.Quotient.eq] at h
  have h10 : (X : ℚ[X]) = ψ 0 := by
    simpa [eLow, sub_eq_zero] using entry_one_zero_of_mem h
  exact not_isUnit_X (h10 ▸ (ψ 0).isUnit)

/-- Degenerate (`ι` empty, a torus): `F_B` is transversal to `∂ + A` iff `A ∈ 𝔟(S)`, i.e. iff
`∇` preserves `F_B`.
Catalogue: rt-def-transversality-borel-reduction-connection. -/
theorem isTransversal_elim0_iff (A : Matrix (Fin 2) (Fin 2) S) :
    IsTransversal upperTwo (Fin.elim0 : Fin 0 → Matrix (Fin 2) (Fin 2) ℚ) A ↔
      A ∈ spanOf S upperTwo := by
  simp [IsTransversal, relativePosition]

/-- The Drinfeld–Sokolov form is an `𝔰𝔩₂`-oper form (a projective connection).
Catalogue: rt-def-oper-4. -/
theorem isOperForm_drinfeldSokolov (u : S) :
    IsOperForm slTwo upperTwo ![eLow] (drinfeldSokolov ![u]) :=
  isOperForm_of _ (by simp [drinfeldSokolov_two]) (by simp [drinfeldSokolov_two])

/-- Non-instance: `∂ + [[1, 0], [1, 0]]` is transversal but not `𝔰𝔩₂`-valued. Catches a
definition forgetting `A ∈ 𝔤(S)`.
Catalogue: rt-def-oper-4. -/
theorem not_isOperForm_trace [Nontrivial S] :
    ¬ IsOperForm slTwo upperTwo ![eLow] (!![1, 0; 1, 0] : Matrix (Fin 2) (Fin 2) S) := by
  rintro ⟨h, -⟩
  simpa using trace_eq_zero_of_mem h

/-- Test (Riccati): `∂ + [[a, u - a² - ∂a], [1, -a]]` is the gauge transform of the
Drinfeld–Sokolov form `∂ + [[0, u], [1, 0]]` by `[[1, a], [0, 1]] ∈ B(S)`.
Catalogue: rt-def-oper-8. -/
theorem gaugeRel_riccati (D : Derivation ℚ S S) (a u : S) :
    CoordOper.GaugeRel slTwo upperTwo ![eLow] upperGroup D
      ⟨drinfeldSokolov ![u], isOperForm_drinfeldSokolov u⟩
      ⟨!![a, u - a ^ 2 - D a; 1, -a], isOperForm_of _ (by simp) (by simp)⟩ :=
  ⟨unipotentTwo a, rfl, by
    show gaugeTransform D (unipotentTwo a) (drinfeldSokolov ![u]) = !![a, u - a ^ 2 - D a; 1, -a]
    rw [drinfeldSokolov_two, gaugeTransform_unipotent_drinfeldSokolov]⟩

/-- Test (the gauge relation decided): over `S = ℚ` with `∂ = 0`, the Drinfeld–Sokolov forms
`∂ + [[0, u], [1, 0]]` and `∂ + [[0, u'], [1, 0]]` are gauge related iff `u = u'` (`det` is
invariant under conjugation). Catches a relation that relates everything.
Catalogue: rt-def-oper-8. -/
theorem gaugeRel_drinfeldSokolov_iff (u u' : ℚ) :
    CoordOper.GaugeRel slTwo upperTwo ![eLow] upperGroup (0 : Derivation ℚ ℚ ℚ)
      ⟨drinfeldSokolov ![u], isOperForm_drinfeldSokolov u⟩
      ⟨drinfeldSokolov ![u'], isOperForm_drinfeldSokolov u'⟩ ↔ u = u' := by
  constructor
  · rintro ⟨g, -, hg⟩
    have := congrArg Matrix.det hg
    simp only [det_gaugeTransform_zero, drinfeldSokolov_two, Matrix.det_fin_two_of] at this
    linarith
  · rintro rfl
    exact ⟨1, one_mem _, gaugeTransform_one _ _⟩

/-- Test (Riccati): in `Op_{𝔰𝔩₂}` the classes of `∂ + [[0, u], [1, 0]]` and of
`∂ + [[a, u - a² - ∂a], [1, -a]]` coincide. Catches a carrier recording forms, not classes.
Catalogue: rt-def-oper-8. -/
theorem coordOper_riccati (D : Derivation ℚ S S) (a u : S) :
    CoordOper.mk upperGroup D (drinfeldSokolov ![u]) (isOperForm_drinfeldSokolov u) =
      CoordOper.mk upperGroup D !![a, u - a ^ 2 - D a; 1, -a]
        (isOperForm_of _ (by simp) (by simp)) :=
  Quot.sound (gaugeRel_riccati D a u)

/-- Agreement of `CoordOper.mk` with `Quot.mk` for the gauge relation, on the Riccati example:
the class of the Drinfeld–Sokolov form is the `Quot.mk` class of its gauge transform
`[[a, u - a² - ∂a], [1, -a]]`. Catches a quotient by equality of forms.
Catalogue: rt-def-oper-8. -/
theorem coordOper_mk_riccati_eq_quot_mk (D : Derivation ℚ S S) (a u : S) :
    CoordOper.mk upperGroup D (drinfeldSokolov ![u]) (isOperForm_drinfeldSokolov u) =
      Quot.mk (CoordOper.GaugeRel slTwo upperTwo ![eLow] upperGroup D)
        ⟨!![a, u - a ^ 2 - D a; 1, -a], isOperForm_of _ (by simp) (by simp)⟩ :=
  coordOper_riccati D a u

/-- Test (`ψ`-normalisation, `B₊`- not `N₊`-gauge): for a horizontal unit `c` (`∂c = 0`) the
forms `∂ + f` and `∂ + c f` define the same `𝔰𝔩₂`-oper, via `diag(1, c) ∈ B(S)`. Catches a carrier
recording forms, not classes.
Catalogue: rt-def-oper-8. -/
theorem coordOper_torus (D : Derivation ℚ S S) (c : Sˣ) (hc : D c = 0) :
    CoordOper.mk upperGroup D (drinfeldSokolov ![0]) (isOperForm_drinfeldSokolov 0) =
      CoordOper.mk upperGroup D !![0, 0; (c : S), 0] (isOperForm_of _ (by simp) (by simp)) :=
  Quot.sound ⟨torusTwo c, rfl, by
    show gaugeTransform D (torusTwo c) (drinfeldSokolov ![0]) = !![0, 0; (c : S), 0]
    rw [drinfeldSokolov_two]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [gaugeTransform, torusTwo, Matrix.mul_apply, Fin.sum_univ_two, hc]⟩

/-- Class separation: over `S = ℚ` with `∂ = 0` the gauge action is conjugation, so `det` is a
class invariant, and distinct Drinfeld–Sokolov forms `∂ + [[0, u], [1, 0]]`,
`∂ + [[0, u'], [1, 0]]` (`u ≠ u'`) give distinct opers. Catches a carrier collapsing classes.
Catalogue: rt-def-oper-8. -/
theorem coordOper_mk_ne (u u' : ℚ) (h : u ≠ u') :
    CoordOper.mk upperGroup (0 : Derivation ℚ ℚ ℚ) (drinfeldSokolov ![u])
        (isOperForm_drinfeldSokolov u) ≠
      CoordOper.mk upperGroup 0 (drinfeldSokolov ![u']) (isOperForm_drinfeldSokolov u') := by
  intro heq
  have key : ∀ A A' : {A : Matrix (Fin 2) (Fin 2) ℚ // IsOperForm slTwo upperTwo ![eLow] A},
      CoordOper.GaugeRel slTwo upperTwo ![eLow] upperGroup 0 A A' → A.1.det = A'.1.det := by
    rintro A A' ⟨g, -, hg⟩
    rw [← hg, det_gaugeTransform_zero]
  have := congrArg (Quot.lift (fun A => A.1.det) key) heq
  simp [CoordOper.mk, drinfeldSokolov_two, Matrix.det_fin_two] at this
  exact h this

/-- Test (agreement of (64) with (8.7)): for `𝔰𝔩₂` with `i(f) = E₂₁`, `e₁ = E₁₂`, the form
`i(f) + u e₁` is the Drinfeld–Sokolov matrix `[[0, u], [1, 0]]`. Catches dropping `i(f)`.
Catalogue: rt-con-drinfeld-sokolov-coordinates-space-opers. -/
theorem drinfeldSokolovForm_sl2 (u : S) :
    drinfeldSokolovForm eLow ![eUp] ![u] = drinfeldSokolov ![u] := by
  rw [drinfeldSokolov_two]
  ext i j; fin_cases i <;> fin_cases j <;> simp [drinfeldSokolovForm, eLow, eUp]

/-- Degenerate (`r = 0`): the canonical form is `i(f)` itself.
Catalogue: rt-con-drinfeld-sokolov-coordinates-space-opers. -/
theorem drinfeldSokolovForm_zero :
    drinfeldSokolovForm eLow ![] (![] : Fin 0 → S) = eLow.map (algebraMap ℚ S) := by
  simp [drinfeldSokolovForm]

/-- Test (`𝔤𝔩₁`): the abelian Lie algebra `ℚ` has the single exponent `0` (its invariants are
generated by `X`, of order `0 + 1`). Catches exponents taken as the degrees themselves.
Catalogue: rt-def-exponents-simple-lie-algebra. -/
theorem isExponents_rat : LieAlgebra.IsExponents basisQ {0} := by
  show LieAlgebra.IsFundamentalDegrees basisQ {1}
  refine ⟨1, fun _ => 1, fun _ => MvPolynomial.X (), by simp,
    fun _ => MvPolynomial.isHomogeneous_X ℚ (), fun _ => isAdInvariantPolynomial_rat _, ?_,
    fun Q _ => ?_⟩
  · exact (MvPolynomial.algebraicIndependent_X Unit ℚ).comp (fun _ => ())
      (Function.injective_of_subsingleton _)
  · have : Set.range (fun _ : Fin 1 => (MvPolynomial.X () : MvPolynomial Unit ℚ)) =
        Set.range MvPolynomial.X := by
      rw [Set.range_const, Set.range_unique]
    rw [this, MvPolynomial.adjoin_range_X]; exact Algebra.mem_top

/-- Non-instance: `𝔤𝔩₁` has an exponent: `X` is invariant but not a constant.
Catalogue: rt-def-exponents-simple-lie-algebra. -/
theorem not_isExponents_rat_zero : ¬ LieAlgebra.IsExponents basisQ 0 := by
  rintro ⟨r, deg, P, hd, -, -, -, hgen⟩
  have hr : r = 0 := by simpa using congrArg Multiset.card hd
  subst hr
  have hX := hgen _ (isAdInvariantPolynomial_rat (MvPolynomial.X ()))
  rw [Set.range_eq_empty, Algebra.adjoin_empty, Algebra.mem_bot] at hX
  obtain ⟨c, hc⟩ := hX
  have := congrArg MvPolynomial.totalDegree hc
  rw [MvPolynomial.algebraMap_eq, MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X] at this
  exact zero_ne_one this

/-- `r^∨(G₂) = 3`.
Catalogue: rt-def-lacing-number. -/
theorem lacingNumber_G₂ : CartanMatrix.lacingNumber CartanMatrix.G₂ = 3 := by decide

/-- `r^∨(F₄) = 2`.
Catalogue: rt-def-lacing-number. -/
theorem lacingNumber_F₄ : CartanMatrix.lacingNumber CartanMatrix.F₄ = 2 := by decide

/-- Degenerate (`A₁`, one vertex, no edge): `r^∨ = 1`, the simply laced value. Catches the
empty maximum `0`.
Catalogue: rt-def-lacing-number. -/
theorem lacingNumber_A_one : CartanMatrix.lacingNumber (CartanMatrix.A 1) = 1 := by decide

end OperDefinitionSanity
