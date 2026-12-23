import Canon.SU2Rep.LieAlgebra
import Canon.Lemmas.SU2Rep.Coordinates
import Canon.Lemmas.SU2Rep.CoordinateRing
import Canon.Lemmas.FurtherNotions.MathlibLinks.MatrixTraces

/-!
# Tests for `su(2)`

Dimension three, the basis `iσ₁`, `iσ₂`, `iσ₃` of Pauli matrices multiplied by `i` with its
commutation relations, matrices that fail each of the two defining conditions, the coordinate
description, closure under the commutator and under conjugation by `SU(2)`, the invariant form
`tr (X Yᴴ) / 2` for which the basis is orthonormal, the complexification `sl(2, ℂ)`, in which
`su(2)` consists of the skew-adjoint elements, and the
identification with the tangent space of `SU(2)` at the identity: `su(2)` is the set of
velocities at `1` of the differentiable curves in `SU(2)`.
-/

namespace SU2Rep.LieAlgebraSanity

open Matrix Complex

/-- `su(2)` has real dimension three. -/
theorem finrank_eq_three : Module.finrank ℝ su2 = 3 := finrank_su2

/-- The diagonal matrix `diag(i, -i)` lies in `su(2)`. -/
theorem diag_mem : (!![I, 0; 0, -I] : Matrix (Fin 2) (Fin 2) ℂ) ∈ su2 := by
  refine ⟨?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp
  · simp [Matrix.trace_fin_two]

/-- The real rotation generator lies in `su(2)`. -/
theorem rotation_mem : (!![0, 1; -1, 0] : Matrix (Fin 2) (Fin 2) ℂ) ∈ su2 := by
  refine ⟨?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp
  · simp [Matrix.trace_fin_two]

/-- The matrix with `i` off the diagonal lies in `su(2)`. -/
theorem antidiag_mem : (!![0, I; I, 0] : Matrix (Fin 2) (Fin 2) ℂ) ∈ su2 := by
  refine ⟨?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp
  · simp [Matrix.trace_fin_two]

/-- The identity matrix is not in `su(2)`: it is neither skew-Hermitian nor traceless. -/
theorem one_not_mem : (1 : Matrix (Fin 2) (Fin 2) ℂ) ∉ su2 := by
  rintro ⟨-, h2⟩
  simp at h2

/-- The scalar matrix `i` is skew-Hermitian but not traceless, so it is not in `su(2)`. -/
theorem scalar_not_mem : (!![I, 0; 0, I] : Matrix (Fin 2) (Fin 2) ℂ) ∉ su2 := by
  rintro ⟨-, h2⟩
  simp [Matrix.trace_fin_two] at h2

/-- The matrix `diag(1, -1)` is traceless but Hermitian, so it is not in `su(2)`. -/
theorem real_diag_not_mem : (!![1, 0; 0, -1] : Matrix (Fin 2) (Fin 2) ℂ) ∉ su2 := by
  rintro ⟨h1, -⟩
  have := congrFun (congrFun h1 0) 0
  simp at this
  norm_num at this

/-- The matrices of `su(2)` are exactly those of the form `!![a i, b + c i; -b + c i, -a i]`
with `a`, `b`, `c` real. -/
theorem mem_iff_exists_coordinates {X : Matrix (Fin 2) (Fin 2) ℂ} :
    X ∈ su2 ↔ ∃ a b c : ℝ,
      X = !![(a : ℂ) * I, (b : ℂ) + (c : ℂ) * I; -(b : ℂ) + (c : ℂ) * I, -((a : ℂ) * I)] :=
  mem_su2_iff_exists

/-- `su(2)` is closed under the commutator of matrices. -/
theorem commutator_mem {X Y : Matrix (Fin 2) (Fin 2) ℂ} (hX : X ∈ su2) (hY : Y ∈ su2) :
    X * Y - Y * X ∈ su2 := by
  obtain ⟨hX1, hX2⟩ := hX
  obtain ⟨hY1, hY2⟩ := hY
  refine ⟨?_, ?_⟩
  · rw [conjTranspose_sub, conjTranspose_mul, conjTranspose_mul, hX1, hY1]
    simp
  · rw [trace_sub, trace_mul_comm, sub_self]

/-- `su(2)` is stable under conjugation by every matrix of `SU(2)`. -/
theorem conj_mem (A : specialUnitaryGroup (Fin 2) ℂ) {X : Matrix (Fin 2) (Fin 2) ℂ}
    (hX : X ∈ su2) : A.1 * X * (A⁻¹).1 ∈ su2 :=
  conj_mem_su2 A hX

/-- The square of a matrix of `su(2)` is a non-positive real multiple of the identity. -/
theorem sq_eq_smul_one {X : Matrix (Fin 2) (Fin 2) ℂ} (hX : X ∈ su2) :
    ∃ r : ℝ, 0 ≤ r ∧ X * X = (-r) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  obtain ⟨a, b, c, rfl⟩ := mem_su2_iff_exists.mp hX
  refine ⟨a * a + b * b + c * c, by nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg c], ?_⟩
  rw [su2Mat_mul]
  have h0 : su2Mat (b * c - c * b) (c * a - a * c) (a * b - b * a) = 0 := by
    rw [su2Mat_eq_zero_iff]
    refine ⟨by ring, by ring, by ring⟩
  rw [h0, add_zero]

/-- The trace form `X ↦ tr (X X)` is negative definite on `su(2)`. -/
theorem trace_mul_self_neg {X : Matrix (Fin 2) (Fin 2) ℂ} (hX : X ∈ su2) (h0 : X ≠ 0) :
    ((X * X).trace).re < 0 := by
  obtain ⟨a, b, c, rfl⟩ := mem_su2_iff_exists.mp hX
  have hne : ¬ (a = 0 ∧ b = 0 ∧ c = 0) := fun h => h0 (su2Mat_eq_zero_iff.mpr h)
  rw [su2Mat_mul]
  have hz : su2Mat (b * c - c * b) (c * a - a * c) (a * b - b * a) = 0 := by
    rw [su2Mat_eq_zero_iff]
    refine ⟨by ring, by ring, by ring⟩
  rw [hz, add_zero]
  simp only [trace_smul, Matrix.trace_one, Fintype.card_fin, Complex.real_smul]
  simp only [Nat.cast_ofNat, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
    sub_zero, Complex.re_ofNat]
  by_contra hcon
  rw [not_lt] at hcon
  apply hne
  refine ⟨?_, ?_, ?_⟩ <;> nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg c]

/-! ### The basis of Pauli matrices multiplied by `i` -/

/-- The matrices `iσ₁`, `iσ₂`, `iσ₃`, the Pauli matrices multiplied by `i`, span `su(2)`. -/
theorem span_pauli :
    Submodule.span ℝ {(!![0, 1; -1, 0] : Matrix (Fin 2) (Fin 2) ℂ), !![0, I; I, 0],
      !![I, 0; 0, -I]} = su2 := by
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro X (rfl | rfl | rfl)
    · exact rotation_mem
    · exact antidiag_mem
    · exact diag_mem
  · intro X hX
    obtain ⟨a, b, c, rfl⟩ := mem_su2_iff_exists.mp hX
    have e : su2Mat a b c = b • (!![0, 1; -1, 0] : Matrix (Fin 2) (Fin 2) ℂ) +
        c • (!![0, I; I, 0] : Matrix (Fin 2) (Fin 2) ℂ) +
        a • (!![I, 0; 0, -I] : Matrix (Fin 2) (Fin 2) ℂ) := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [su2Mat]
    rw [e]
    refine Submodule.add_mem _ (Submodule.add_mem _ (Submodule.smul_mem _ _
      (Submodule.subset_span ?_)) (Submodule.smul_mem _ _ (Submodule.subset_span ?_)))
      (Submodule.smul_mem _ _ (Submodule.subset_span ?_)) <;> simp

/-- The Pauli matrices multiplied by `i` are a basis of `su(2)`: every matrix of `su(2)` is a
combination of `iσ₁`, `iσ₂`, `iσ₃` with real coefficients in exactly one way. -/
theorem existsUnique_coordinates_pauli {X : Matrix (Fin 2) (Fin 2) ℂ} (hX : X ∈ su2) :
    ∃! c : Fin 3 → ℝ, X = c 0 • (!![0, 1; -1, 0] : Matrix (Fin 2) (Fin 2) ℂ) +
      c 1 • (!![0, I; I, 0] : Matrix (Fin 2) (Fin 2) ℂ) +
      c 2 • (!![I, 0; 0, -I] : Matrix (Fin 2) (Fin 2) ℂ) := by
  obtain ⟨a, b, c, rfl⟩ := mem_su2_iff_exists.mp hX
  have key : ∀ x y z : ℝ, x • (!![0, 1; -1, 0] : Matrix (Fin 2) (Fin 2) ℂ) +
      y • (!![0, I; I, 0] : Matrix (Fin 2) (Fin 2) ℂ) +
      z • (!![I, 0; 0, -I] : Matrix (Fin 2) (Fin 2) ℂ) = su2Mat z x y := by
    intro x y z
    ext i j; fin_cases i <;> fin_cases j <;> simp [su2Mat]
  refine ⟨![b, c, a], ?_, ?_⟩
  · exact (key b c a).symm
  · intro d hd
    rw [key] at hd
    obtain ⟨h1, h2, h3⟩ := su2Mat_injective hd
    funext i
    fin_cases i
    · exact h2.symm
    · exact h3.symm
    · exact h1.symm

/-- The matrices `iσ₁`, `iσ₂`, `iσ₃` lie in `su(2)` and satisfy the commutation relations
`[iσ₁, iσ₂] = 2 iσ₃`, `[iσ₂, iσ₃] = 2 iσ₁`, `[iσ₃, iσ₁] = 2 iσ₂`. -/
theorem commutator_pauli :
    ((!![0, 1; -1, 0] : Matrix (Fin 2) (Fin 2) ℂ) ∈ su2 ∧
      (!![0, I; I, 0] : Matrix (Fin 2) (Fin 2) ℂ) ∈ su2 ∧
      (!![I, 0; 0, -I] : Matrix (Fin 2) (Fin 2) ℂ) ∈ su2) ∧
    (!![0, 1; -1, 0] : Matrix (Fin 2) (Fin 2) ℂ) * !![0, I; I, 0] -
      !![0, I; I, 0] * !![0, 1; -1, 0] = (2 : ℝ) • !![I, 0; 0, -I] ∧
    (!![0, I; I, 0] : Matrix (Fin 2) (Fin 2) ℂ) * !![I, 0; 0, -I] -
      !![I, 0; 0, -I] * !![0, I; I, 0] = (2 : ℝ) • !![0, 1; -1, 0] ∧
    (!![I, 0; 0, -I] : Matrix (Fin 2) (Fin 2) ℂ) * !![0, 1; -1, 0] -
      !![0, 1; -1, 0] * !![I, 0; 0, -I] = (2 : ℝ) • !![0, I; I, 0] := by
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · refine ⟨?_, ?_⟩
    · ext i j
      fin_cases i <;> fin_cases j <;> simp
    · simp [Matrix.trace_fin_two]
  · refine ⟨?_, ?_⟩
    · ext i j
      fin_cases i <;> fin_cases j <;> simp
    · simp [Matrix.trace_fin_two]
  · refine ⟨?_, ?_⟩
    · ext i j
      fin_cases i <;> fin_cases j <;> simp
    · simp [Matrix.trace_fin_two]
  · ext i j
    fin_cases i <;> fin_cases j <;> simp <;> ring
  · ext i j
    fin_cases i <;> fin_cases j <;> simp <;> ring
  · ext i j
    fin_cases i <;> fin_cases j <;> simp <;> ring

/-- The form `(X, Y) = tr (X Yᴴ) / 2` on `su(2)` in the coordinates of the basis `iσ₁`, `iσ₂`,
`iσ₃`: it is the standard inner product of the coordinate vectors.  So it is real, symmetric
and positive definite, and the basis is orthonormal for it. -/
theorem trace_mul_conjTranspose_div_two {X Y : Matrix (Fin 2) (Fin 2) ℂ} (hX : X ∈ su2)
    (hY : Y ∈ su2) :
    ∃ c d : Fin 3 → ℝ,
      X = c 0 • (!![0, 1; -1, 0] : Matrix (Fin 2) (Fin 2) ℂ) +
        c 1 • (!![0, I; I, 0] : Matrix (Fin 2) (Fin 2) ℂ) +
        c 2 • (!![I, 0; 0, -I] : Matrix (Fin 2) (Fin 2) ℂ) ∧
      Y = d 0 • (!![0, 1; -1, 0] : Matrix (Fin 2) (Fin 2) ℂ) +
        d 1 • (!![0, I; I, 0] : Matrix (Fin 2) (Fin 2) ℂ) +
        d 2 • (!![I, 0; 0, -I] : Matrix (Fin 2) (Fin 2) ℂ) ∧
      (X * Yᴴ).trace / 2 = ((c 0 * d 0 + c 1 * d 1 + c 2 * d 2 : ℝ) : ℂ) := by
  obtain ⟨a, b, c, rfl⟩ := mem_su2_iff_exists.mp hX
  obtain ⟨a', b', c', rfl⟩ := mem_su2_iff_exists.mp hY
  have key : ∀ x y z : ℝ, x • (!![0, 1; -1, 0] : Matrix (Fin 2) (Fin 2) ℂ) +
      y • (!![0, I; I, 0] : Matrix (Fin 2) (Fin 2) ℂ) +
      z • (!![I, 0; 0, -I] : Matrix (Fin 2) (Fin 2) ℂ) = su2Mat z x y := by
    intro x y z
    ext i j; fin_cases i <;> fin_cases j <;> simp [su2Mat]
  refine ⟨![b, c, a], ![b', c', a'], (key b c a).symm, (key b' c' a').symm, ?_⟩
  · rw [(su2Mat_mem a' b' c').1, mul_neg, su2Mat_mul]
    have h0 : (su2Mat (b * c' - c * b') (c * a' - a * c') (a * b' - b * a')).trace = 0 :=
      (su2Mat_mem _ _ _).2
    change _ = ((b * b' + c * c' + a * a' : ℝ) : ℂ)
    simp only [trace_neg, trace_add, trace_smul, Matrix.trace_one, Fintype.card_fin, h0,
      add_zero, Complex.real_smul]
    push_cast
    ring

/-- The form `(X, Y) = tr (X Yᴴ) / 2` on `su(2)` is invariant under the adjoint action of
`SU(2)`. -/
theorem trace_conj_mul_conjTranspose (A : specialUnitaryGroup (Fin 2) ℂ)
    {X Y : Matrix (Fin 2) (Fin 2) ℂ} (_ : X ∈ su2) (hY : Y ∈ su2) :
    ((A.1 * X * (A⁻¹).1) * (A.1 * Y * (A⁻¹).1)ᴴ).trace = (X * Yᴴ).trace := by
  rw [(conj_mem_su2 A hY).1, hY.1, mul_neg, mul_neg, trace_neg, trace_neg]
  have hA : (A⁻¹).1 * A.1 = 1 := congrArg Subtype.val (inv_mul_cancel A)
  congr 1
  calc (A.1 * X * (A⁻¹).1 * (A.1 * Y * (A⁻¹).1)).trace
      = (A.1 * X * ((A⁻¹).1 * A.1) * Y * (A⁻¹).1).trace := by simp only [Matrix.mul_assoc]
    _ = (A.1 * (X * Y) * (A⁻¹).1).trace := by rw [hA, Matrix.mul_one, Matrix.mul_assoc A.1 X Y]
    _ = ((A⁻¹).1 * (A.1 * (X * Y))).trace := trace_mul_comm _ _
    _ = (X * Y).trace := by rw [← Matrix.mul_assoc, hA, Matrix.one_mul]
  
/-- The complexification of `su(2)` is `sl(2, ℂ)`: every traceless complex matrix is `X + i Y`
for exactly one pair of matrices `X`, `Y` of `su(2)`. -/
theorem existsUnique_add_I_smul {Z : Matrix (Fin 2) (Fin 2) ℂ} (hZ : Z.trace = 0) :
    ∃! p : su2 × su2, Z = (p.1 : Matrix (Fin 2) (Fin 2) ℂ) + I • (p.2 : Matrix (Fin 2) (Fin 2) ℂ) := by
  have hZ' : Zᴴ.trace = 0 := by rw [trace_conjTranspose, hZ, star_zero]
  have hX : (1 / 2 : ℂ) • (Z - Zᴴ) ∈ su2 := by
    refine ⟨?_, ?_⟩
    · have h2 : star (1 / 2 : ℂ) = 1 / 2 := by simp
      rw [conjTranspose_smul, conjTranspose_sub, conjTranspose_conjTranspose, h2, ← smul_neg,
        neg_sub]
    · rw [trace_smul, trace_sub, hZ, hZ', sub_zero, smul_zero]
  have hY : (-I / 2 : ℂ) • (Z + Zᴴ) ∈ su2 := by
    refine ⟨?_, ?_⟩
    · have h2 : star (-I / 2 : ℂ) = -(-I / 2) := by
        simp [Complex.ext_iff]
        norm_num
      rw [conjTranspose_smul, conjTranspose_add, conjTranspose_conjTranspose, h2, neg_smul,
        add_comm Zᴴ Z]
    · rw [trace_smul, trace_add, hZ, hZ', add_zero, smul_zero]
  refine ⟨(⟨_, hX⟩, ⟨_, hY⟩), ?_, ?_⟩
  · change Z = (1 / 2 : ℂ) • (Z - Zᴴ) + I • ((-I / 2 : ℂ) • (Z + Zᴴ))
    rw [smul_smul]
    have : I * (-I / 2) = (1 / 2 : ℂ) := by
      rw [mul_div_assoc', mul_neg, Complex.I_mul_I]; norm_num
    rw [this, ← smul_add]
    have h2 : Z - Zᴴ + (Z + Zᴴ) = (2 : ℂ) • Z := by rw [two_smul]; abel
    rw [h2, smul_smul]
    norm_num
  · rintro ⟨⟨X, hX'⟩, ⟨Y, hY'⟩⟩ hp
    change Z = X + I • Y at hp
    have hc : Zᴴ = -X + I • Y := by
      rw [hp, conjTranspose_add, conjTranspose_smul, hX'.1, hY'.1]
      simp
    have e1 : Z - Zᴴ = (2 : ℂ) • X := by rw [hc, hp, two_smul]; abel
    have e2 : Z + Zᴴ = (2 * I : ℂ) • Y := by
      rw [hc, hp, mul_smul, two_smul]; abel
    refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
    · change X = (1 / 2 : ℂ) • (Z - Zᴴ)
      rw [e1, smul_smul]; norm_num
    · change Y = (-I / 2 : ℂ) • (Z + Zᴴ)
      rw [e2, smul_smul]
      have : (-I / 2) * (2 * I) = (1 : ℂ) := by
        rw [div_mul_eq_mul_div, show -I * (2 * I) = -(2 * (I * I)) by ring, Complex.I_mul_I]
        norm_num
      rw [this, one_smul]

/-! ### The tangent space of `SU(2)` at the identity -/

/-- `su(2)` contains the velocity at the identity of every differentiable curve in `SU(2)`: if
`γ 0 = 1` and the entries of `γ` have the derivatives `D p q` at `0`, then `D` lies in `su(2)`. -/
theorem velocity_mem {γ : ℝ → specialUnitaryGroup (Fin 2) ℂ} (h0 : γ 0 = 1)
    {D : Matrix (Fin 2) (Fin 2) ℂ}
    (hD : ∀ p q, HasDerivAt (fun t => (γ t).1 p q) (D p q) 0) : D ∈ su2 := by
  have h11 : D 1 1 = star (D 0 0) := by
    have h : HasDerivAt (fun t => (γ t).1 1 1) (star (D 0 0)) 0 :=
      (hD 0 0).star.congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun t => (su2_normal_form (γ t)).1)
    exact (hD 1 1).unique h
  have h10 : D 1 0 = -star (D 0 1) := by
    have h : HasDerivAt (fun t => (γ t).1 1 0) (-star (D 0 1)) 0 :=
      (hD 0 1).star.neg.congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun t => (su2_normal_form (γ t)).2.1)
    exact (hD 1 0).unique h
  have hre : (D 0 0).re = 0 := by
    have hn : ∀ t, ((γ t).1 0 0).re ^ 2 + ((γ t).1 0 0).im ^ 2 +
        (((γ t).1 0 1).re ^ 2 + ((γ t).1 0 1).im ^ 2) = 1 := by
      intro t
      have := (su2_normal_form (γ t)).2.2
      simp only [Complex.normSq_apply] at this
      nlinarith [this]
    have hre00 := Complex.reCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) (hD 0 0)
    have him00 := Complex.imCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) (hD 0 0)
    have hre01 := Complex.reCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) (hD 0 1)
    have him01 := Complex.imCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) (hD 0 1)
    have hsum := ((hre00.pow 2).add (him00.pow 2)).add ((hre01.pow 2).add (him01.pow 2))
    have hconst : HasDerivAt (fun t : ℝ => ((γ t).1 0 0).re ^ 2 + ((γ t).1 0 0).im ^ 2 +
        (((γ t).1 0 1).re ^ 2 + ((γ t).1 0 1).im ^ 2)) 0 0 := by
      simp_rw [hn]
      exact hasDerivAt_const _ _
    have h := hsum.unique hconst
    simp [h0] at h
    linarith
  rw [mem_su2_iff_exists]
  refine ⟨(D 0 0).im, (D 0 1).re, (D 0 1).im, ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;> simp [su2Mat, h11, h10, Complex.ext_iff, hre]

/-- Every matrix of `su(2)` is the velocity at the identity of a differentiable curve in
`SU(2)`: with `velocity_mem`, `su(2)` is the tangent space of `SU(2)` at the identity. -/
theorem exists_curve_of_mem {X : Matrix (Fin 2) (Fin 2) ℂ} (hX : X ∈ su2) :
    ∃ γ : ℝ → specialUnitaryGroup (Fin 2) ℂ, γ 0 = 1 ∧
      ∀ p q, HasDerivAt (fun t => (γ t).1 p q) (X p q) 0 := by
  obtain ⟨a, b, c, rfl⟩ := mem_su2_iff_exists.mp hX
  refine ⟨fun t => cayley (t * a / 2) (t * b / 2) (t * c / 2), ?_, ?_⟩
  · simp [cayley_zero]
  · have hx : ∀ u : ℝ, HasDerivAt (fun t : ℝ => t * u / 2) (u / 2) 0 := fun u => by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const u).div_const 2
    have hr : HasDerivAt
        (fun t : ℝ => (t * a / 2) ^ 2 + (t * b / 2) ^ 2 + (t * c / 2) ^ 2) 0 0 := by
      simpa using (((hx a).fun_pow 2).fun_add ((hx b).fun_pow 2)).fun_add ((hx c).fun_pow 2)
    have hden : HasDerivAt
        (fun t : ℝ => 1 + ((t * a / 2) ^ 2 + (t * b / 2) ^ 2 + (t * c / 2) ^ 2)) 0 0 :=
      hr.const_add 1
    have hf : HasDerivAt
        (fun t : ℝ => (1 - ((t * a / 2) ^ 2 + (t * b / 2) ^ 2 + (t * c / 2) ^ 2)) /
          (1 + ((t * a / 2) ^ 2 + (t * b / 2) ^ 2 + (t * c / 2) ^ 2))) 0 0 := by
      simpa using (hr.const_sub 1).fun_div hden (by simp)
    have hg : ∀ u : ℝ, HasDerivAt (fun t : ℝ => 2 * (t * u / 2) /
        (1 + ((t * a / 2) ^ 2 + (t * b / 2) ^ 2 + (t * c / 2) ^ 2))) u 0 := fun u => by
      have := ((hx u).const_mul 2).fun_div hden (by simp)
      refine this.congr_deriv ?_
      simp
      ring
    have hmk : ∀ (f g : ℝ → ℝ) (f' g' : ℝ), HasDerivAt f f' 0 → HasDerivAt g g' 0 →
        HasDerivAt (fun t : ℝ => (⟨f t, g t⟩ : ℂ)) ⟨f', g'⟩ 0 := by
      intro f g f' g' hf hg
      have h := hf.ofReal_comp.add (hg.ofReal_comp.mul_const I)
      refine (h.congr_deriv ?_).congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)
      · apply Complex.ext <;> simp
      · apply Complex.ext <;> simp
    intro p q
    simp only [coe_cayley]
    fin_cases p <;> fin_cases q
    · refine (hmk _ _ _ _ hf (hg a)).congr_deriv ?_
      apply Complex.ext <;> simp [su2Mat]
    · refine (hmk _ _ _ _ (hg b) (hg c)).congr_deriv ?_
      apply Complex.ext <;> simp [su2Mat]
    · refine (hmk _ _ _ _ (hg b).neg (hg c)).congr_deriv ?_
      apply Complex.ext <;> simp [su2Mat]
    · refine (hmk _ _ _ _ hf (hg a).neg).congr_deriv ?_
      apply Complex.ext <;> simp [su2Mat]

/-! ### Mathlib's `sl₂(ℂ)` -/

/-- `su(2)` consists of the skew-adjoint elements of Mathlib's Lie algebra `sl₂(ℂ)`. -/
theorem mem_su2_iff_skewAdjoint {X : Matrix (Fin 2) (Fin 2) ℂ} :
    X ∈ su2 ↔ X ∈ skewAdjoint (Matrix (Fin 2) (Fin 2) ℂ) ∧
      X ∈ LieAlgebra.SpecialLinear.sl (Fin 2) ℂ :=
  FurtherNotions.mem_su2_iff_skewAdjoint

end SU2Rep.LieAlgebraSanity
