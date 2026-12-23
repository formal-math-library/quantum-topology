import Canon.Published3.Riemannian.CurvatureOperator
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.Symmetric
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic

/-!
# Tests of curvature operators

* the symmetries: antisymmetry also in the second pair; the curvature tensor of the unit sphere has
  them, and the volume form of a four-dimensional space has them without satisfying the first
  Bianchi identity;
* the Kulkarni–Nomizu product of two symmetric forms is a curvature operator that satisfies the
  Bianchi identity, it is symmetric in its factors, and half the square of the Euclidean metric has
  the components of the curvature tensor of the unit sphere;
* the quadratic form at the bivector `u ∧ v` is four times the numerator of the sectional curvature
  of the plane of `u` and `v`; on the unit sphere it is twice the squared norm of the bivector;
* the unit sphere has a positive curvature operator; the product of a round 2-sphere and a line has
  a non-negative one that is not positive; hyperbolic space has no non-negative one.
-/

namespace Published3.Riemannian

variable {ι R : Type*}

/-- Property. A curvature operator is antisymmetric also in the last two indices. -/
theorem IsCurvatureOperator.antisymm_right [Neg R] {T : (Fin 4 → ι) → R}
    (h : IsCurvatureOperator T) (i j k l : ι) : T ![i, j, l, k] = -T ![i, j, k, l] := by
  rw [← h.pair_symm i j l k, h.antisymm k l i j, h.pair_symm]

/-- Non-example. The square `T_{ijkl} = δ_{ij} δ_{kl}` of a metric is symmetric under the exchange
of the two pairs of indices, and is no curvature operator, as it is not antisymmetric in `i`, `j`.
-/
theorem not_isCurvatureOperator_metric_mul_metric :
    ¬ IsCurvatureOperator fun I : Fin 4 → Fin 2 =>
      if I 0 = I 1 ∧ I 2 = I 3 then (1 : ℤ) else 0 := by
  intro h
  exact absurd (h.antisymm 0 0 0 0) (by decide)

/-- Non-example. The product `T_{ijkl} = ω_{ij} δ_{kl}` of an antisymmetric and a symmetric form is
antisymmetric in `i`, `j`, and is no curvature operator, as the two pairs of indices cannot be
exchanged. -/
theorem not_isCurvatureOperator_form_mul_metric :
    ¬ IsCurvatureOperator fun I : Fin 4 → Fin 2 =>
      if I 2 = I 3 then ((I 1).val : ℤ) - (I 0).val else 0 := by
  intro h
  exact absurd (h.pair_symm 0 1 0 0) (by decide)

/-- Property. The components of a Kulkarni–Nomizu product, written out. -/
theorem kulkarniNomizu_apply [CommRing R] (h k : Matrix ι ι R) (a b c d : ι) :
    kulkarniNomizu h k ![a, b, c, d] =
      h a d * k b c + h b c * k a d - h a c * k b d - h b d * k a c := rfl

/-- Property. The Kulkarni–Nomizu product does not depend on the order of its factors. -/
theorem kulkarniNomizu_comm [CommRing R] (h k : Matrix ι ι R) :
    kulkarniNomizu h k = kulkarniNomizu k h := by
  funext I
  simp only [kulkarniNomizu]
  ring

/-- Property. The Kulkarni–Nomizu product of two symmetric forms has the symmetries of a curvature
operator. -/
theorem isCurvatureOperator_kulkarniNomizu [CommRing R] {h k : Matrix ι ι R} (hh : h.IsSymm)
    (hk : k.IsSymm) : IsCurvatureOperator (kulkarniNomizu h k) := by
  constructor
  · intro a b c d
    simp only [kulkarniNomizu_apply]
    ring
  · intro a b c d
    simp only [kulkarniNomizu_apply]
    rw [hh.apply a d, hk.apply b c, hh.apply b c, hk.apply a d, hh.apply a c, hk.apply b d,
      hh.apply b d, hk.apply a c]
    ring

/-- Property. The Kulkarni–Nomizu product of two symmetric forms satisfies the first Bianchi
identity. -/
theorem kulkarniNomizu_bianchi [CommRing R] {h k : Matrix ι ι R} (hh : h.IsSymm) (hk : k.IsSymm)
    (a b c d : ι) :
    kulkarniNomizu h k ![a, b, c, d] + kulkarniNomizu h k ![b, c, a, d] +
      kulkarniNomizu h k ![c, a, b, d] = 0 := by
  simp only [kulkarniNomizu_apply]
  rw [hh.apply a b, hk.apply a b, hh.apply a c, hk.apply a c, hh.apply b c, hk.apply b c]
  ring

/-- Value. Half the square of the Euclidean metric has the components
`δ_{ad} δ_{bc} - δ_{ac} δ_{bd}` of the curvature tensor `R(u, v) w = ⟨v, w⟩ u - ⟨u, w⟩ v` of the
unit sphere. -/
theorem half_kulkarniNomizu_one [DecidableEq ι] (a b c d : ι) :
    (1 / 2 : ℝ) * kulkarniNomizu (1 : Matrix ι ι ℝ) 1 ![a, b, c, d] =
      (if a = d then 1 else 0) * (if b = c then 1 else 0) -
        (if a = c then 1 else 0) * (if b = d then 1 else 0) := by
  rw [kulkarniNomizu_apply]
  simp only [Matrix.one_apply]
  ring

/-- Property. At the bivector `u ∧ v` the quadratic form of a curvature operator `T` is four times
`T(u, v, v, u)`. For the curvature tensor this is the numerator `g(R(u, v) v, u)` of the sectional
curvature of the plane spanned by `u` and `v`. -/
theorem curvatureQuadraticForm_plane [Fintype ι] [CommRing R] {T : (Fin 4 → ι) → R}
    (hT : IsCurvatureOperator T) (u v : ι → R) :
    curvatureQuadraticForm T (Matrix.of fun i j => u i * v j - v i * u j) =
      4 * ∑ i, ∑ j, ∑ k, ∑ l, T ![i, j, k, l] * u i * v j * v k * u l := by
  have key : ∀ f : ι → ι → ι → ι → R,
      ∑ i, ∑ j, ∑ k, ∑ l, f i j k l = ∑ i, ∑ j, ∑ k, ∑ l, f j i k l :=
    fun f => Finset.sum_comm
  have key' : ∀ f : ι → ι → ι → ι → R,
      ∑ i, ∑ j, ∑ k, ∑ l, f i j k l = ∑ i, ∑ j, ∑ k, ∑ l, f i j l k :=
    fun f => Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => Finset.sum_comm
  have s1 : ∑ i, ∑ j, ∑ k, ∑ l, T ![i, j, k, l] * v i * u j * v k * u l =
      -∑ i, ∑ j, ∑ k, ∑ l, T ![i, j, k, l] * u i * v j * v k * u l := by
    rw [key]
    simp only [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    rw [hT.antisymm]
    ring
  have s2 : ∑ i, ∑ j, ∑ k, ∑ l, T ![i, j, k, l] * u i * v j * u k * v l =
      -∑ i, ∑ j, ∑ k, ∑ l, T ![i, j, k, l] * u i * v j * v k * u l := by
    rw [key']
    simp only [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    rw [hT.antisymm_right]
    ring
  have s3 : ∑ i, ∑ j, ∑ k, ∑ l, T ![i, j, k, l] * v i * u j * u k * v l =
      ∑ i, ∑ j, ∑ k, ∑ l, T ![i, j, k, l] * u i * v j * v k * u l := by
    rw [key, key']
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    rw [hT.antisymm, hT.antisymm_right]
    ring
  have h : curvatureQuadraticForm T (Matrix.of fun i j => u i * v j - v i * u j) =
      ∑ i, ∑ j, ∑ k, ∑ l, T ![i, j, k, l] * u i * v j * v k * u l -
        ∑ i, ∑ j, ∑ k, ∑ l, T ![i, j, k, l] * u i * v j * u k * v l -
        ∑ i, ∑ j, ∑ k, ∑ l, T ![i, j, k, l] * v i * u j * v k * u l +
        ∑ i, ∑ j, ∑ k, ∑ l, T ![i, j, k, l] * v i * u j * u k * v l := by
    simp only [curvatureQuadraticForm, Matrix.of_apply, ← Finset.sum_sub_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    ring
  rw [h, s1, s2, s3]
  ring

/-- Property. A space with a non-negative curvature operator has no plane of negative sectional
curvature. -/
theorem IsNonnegCurvatureOperator.sectional_nonneg [Fintype ι] {T : (Fin 4 → ι) → ℝ}
    (hT : IsNonnegCurvatureOperator T) (u v : ι → ℝ) :
    0 ≤ ∑ i, ∑ j, ∑ k, ∑ l, T ![i, j, k, l] * u i * v j * v k * u l := by
  have h := hT.nonneg (Matrix.of fun i j => u i * v j - v i * u j) (by
    ext i j
    simp only [Matrix.transpose_apply, Matrix.of_apply, Matrix.neg_apply]
    ring)
  rw [curvatureQuadraticForm_plane hT.toIsCurvatureOperator] at h
  linarith

/-- Property. A positive curvature operator is non-negative. -/
theorem IsPosCurvatureOperator.isNonneg [Fintype ι] {T : (Fin 4 → ι) → ℝ}
    (hT : IsPosCurvatureOperator T) : IsNonnegCurvatureOperator T := by
  refine ⟨hT.toIsCurvatureOperator, fun φ hφ => ?_⟩
  by_cases h : φ = 0
  · subst h
    simp [curvatureQuadraticForm]
  · exact (hT.pos φ hφ h).le

/-- Property. The quadratic form of the Kulkarni–Nomizu square of a form `h`, in terms of matrix
products. -/
theorem curvatureQuadraticForm_kulkarniNomizu_self [Fintype ι] [CommRing R] (h φ : Matrix ι ι R)
    (hφ : φ.transpose = -φ) :
    curvatureQuadraticForm (kulkarniNomizu h h) φ = 4 * ∑ i, ∑ k, (φ * h) i k * (h * φ) i k := by
  have hanti : ∀ a b, φ a b = -φ b a := fun a b => congrFun (congrFun hφ b) a
  have h1 : ∀ i k, (φ * h) i k * (h * φ) i k = ∑ j, ∑ l, h i l * h j k * φ i j * φ l k := by
    intro i k
    rw [Matrix.mul_apply, Matrix.mul_apply, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => by ring
  have h2 : ∑ i, ∑ j, ∑ k, ∑ l, h i l * h j k * φ i j * φ l k =
      ∑ i, ∑ k, (φ * h) i k * (h * φ) i k := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ => (h1 i k).symm
  have h3 : ∑ i, ∑ j, ∑ k, ∑ l, h i k * h j l * φ i j * φ l k =
      -∑ i, ∑ k, (φ * h) i k * (h * φ) i k := by
    rw [← h2, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [hanti k l]
    ring
  have h4 : curvatureQuadraticForm (kulkarniNomizu h h) φ =
      2 * ∑ i, ∑ j, ∑ k, ∑ l, h i l * h j k * φ i j * φ l k -
        2 * ∑ i, ∑ j, ∑ k, ∑ l, h i k * h j l * φ i j * φ l k := by
    simp only [curvatureQuadraticForm, kulkarniNomizu_apply, Finset.mul_sum,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    ring
  rw [h4, h2, h3]
  ring

/-- Property. The Kulkarni–Nomizu square of the form `x ↦ |B x|²` is a non-negative curvature
operator, for every matrix `B`. -/
theorem isNonnegCurvatureOperator_kulkarniNomizu_self [Fintype ι] (B : Matrix ι ι ℝ) :
    IsNonnegCurvatureOperator (kulkarniNomizu (B.transpose * B) (B.transpose * B)) := by
  refine ⟨isCurvatureOperator_kulkarniNomizu (Matrix.isSymm_transpose_mul_self B)
    (Matrix.isSymm_transpose_mul_self B), fun φ hφ => ?_⟩
  rw [curvatureQuadraticForm_kulkarniNomizu_self _ φ hφ]
  have e1 : ∀ X Y : Matrix ι ι ℝ, ∑ i, ∑ k, X i k * Y i k = (X * Y.transpose).trace := by
    intro X Y
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply]
  have e2 : ∑ i, ∑ k, (B * φ * B.transpose) i k ^ 2 =
      ((B * φ * B.transpose) * (B * φ * B.transpose).transpose).trace := by
    rw [← e1]
    simp only [pow_two]
  have h1 : ∑ i, ∑ k, (φ * (B.transpose * B)) i k * (B.transpose * B * φ) i k =
      ∑ i, ∑ k, (B * φ * B.transpose) i k ^ 2 := by
    rw [e1, e2]
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
    rw [Matrix.trace_mul_comm B]
    simp only [Matrix.mul_assoc]
  rw [h1]
  positivity

/-- Property. The quadratic form of a multiple of a four-tensor. -/
theorem curvatureQuadraticForm_smul [Fintype ι] (c : ℝ) (T : (Fin 4 → ι) → ℝ) (φ : Matrix ι ι ℝ) :
    curvatureQuadraticForm (fun I => c * T I) φ = c * curvatureQuadraticForm T φ := by
  simp only [curvatureQuadraticForm, Finset.mul_sum, mul_assoc]

/-- Value. On the unit sphere the quadratic form is twice the squared norm of the bivector. -/
theorem curvatureQuadraticForm_sphere [Fintype ι] [DecidableEq ι] (φ : Matrix ι ι ℝ)
    (hφ : φ.transpose = -φ) :
    curvatureQuadraticForm (fun I => (1 / 2 : ℝ) * kulkarniNomizu (1 : Matrix ι ι ℝ) 1 I) φ =
      2 * ∑ i, ∑ k, φ i k ^ 2 := by
  rw [curvatureQuadraticForm_smul, curvatureQuadraticForm_kulkarniNomizu_self _ φ hφ, mul_one,
    one_mul]
  simp only [pow_two]
  ring

/-- Example. The unit sphere has a positive curvature operator. -/
theorem isPosCurvatureOperator_sphere [Fintype ι] [DecidableEq ι] :
    IsPosCurvatureOperator fun I => (1 / 2 : ℝ) * kulkarniNomizu (1 : Matrix ι ι ℝ) 1 I := by
  have hs := isCurvatureOperator_kulkarniNomizu (h := (1 : Matrix ι ι ℝ)) (k := 1)
    Matrix.isSymm_one Matrix.isSymm_one
  refine ⟨⟨fun i j k l => ?_, fun i j k l => ?_⟩, fun φ hφ h0 => ?_⟩
  · rw [hs.antisymm, mul_neg]
  · rw [hs.pair_symm]
  · rw [curvatureQuadraticForm_sphere φ hφ]
    obtain ⟨a, b, hab⟩ : ∃ a b, φ a b ≠ 0 := by
      by_contra h
      push Not at h
      exact h0 (Matrix.ext h)
    have h1 : 0 < ∑ i, ∑ k, φ i k ^ 2 :=
      Finset.sum_pos' (fun i _ => Finset.sum_nonneg fun k _ => sq_nonneg _)
        ⟨a, Finset.mem_univ a, Finset.sum_pos' (fun k _ => sq_nonneg _)
          ⟨b, Finset.mem_univ b, by positivity⟩⟩
    linarith

/-- Non-example. In dimension two, hyperbolic space, whose curvature tensor is the negative of that
of the unit sphere, has no non-negative curvature operator. -/
theorem not_isNonnegCurvatureOperator_hyperbolic :
    ¬ IsNonnegCurvatureOperator fun I =>
      (-1 / 2 : ℝ) * kulkarniNomizu (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 I := by
  intro h
  have h1 := h.nonneg !![0, 1; -1, 0] (by ext i j; fin_cases i <;> fin_cases j <;> simp)
  rw [curvatureQuadraticForm_smul, curvatureQuadraticForm_kulkarniNomizu_self _ _
    (by ext i j; fin_cases i <;> fin_cases j <;> simp), mul_one, one_mul] at h1
  simp only [Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val', Matrix.cons_val_fin_one] at h1
  norm_num at h1

/-- Example. The product of the round 2-sphere and a line has a non-negative curvature operator that
is not positive: its curvature tensor is half the square of the form `x₀² + x₁²` on `ℝ³`. -/
theorem isNonnegCurvatureOperator_cylinder (p : Matrix (Fin 3) (Fin 3) ℝ)
    (hp : p = Matrix.diagonal ![1, 1, 0]) :
    (IsNonnegCurvatureOperator fun I => (1 / 2 : ℝ) * kulkarniNomizu p p I) ∧
      ¬ IsPosCurvatureOperator fun I => (1 / 2 : ℝ) * kulkarniNomizu p p I := by
  have hB : p = p.transpose * p := by
    rw [hp, Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal]
    congr 1
    ext i
    fin_cases i <;> simp
  have h0 := isNonnegCurvatureOperator_kulkarniNomizu_self p
  rw [← hB] at h0
  refine ⟨⟨⟨fun i j k l => ?_, fun i j k l => ?_⟩, fun φ hφ => ?_⟩, fun h => ?_⟩
  · rw [h0.antisymm, mul_neg]
  · rw [h0.pair_symm]
  · rw [curvatureQuadraticForm_smul]
    have := h0.nonneg φ hφ
    positivity
  · have h1 := h.pos !![0, 0, 1; 0, 0, 0; -1, 0, 0]
      (by ext i j; fin_cases i <;> fin_cases j <;> simp)
      (fun h2 => by simpa using congrFun (congrFun h2 0) 2)
    rw [curvatureQuadraticForm_smul, curvatureQuadraticForm_kulkarniNomizu_self _ _
      (by ext i j; fin_cases i <;> fin_cases j <;> simp), hp] at h1
    simp [Fin.sum_univ_three, Matrix.mul_apply] at h1

/-- Example. The Bianchi identity is not part of the notion: the volume form of `ℝ⁴`, whose value at
`I` is the determinant of the vectors `e_{I 0}, …, e_{I 3}`, has the symmetries of a curvature
operator and does not satisfy the first Bianchi identity. -/
theorem isCurvatureOperator_volumeForm (vol : (Fin 4 → Fin 4) → ℤ)
    (h : ∀ I, vol I = ((1 : Matrix (Fin 4) (Fin 4) ℤ).submatrix I id).det) :
    IsCurvatureOperator vol ∧ vol ![0, 1, 2, 3] + vol ![1, 2, 0, 3] + vol ![2, 0, 1, 3] ≠ 0 := by
  have hperm : ∀ (σ : Equiv.Perm (Fin 4)) (I : Fin 4 → Fin 4),
      vol (I ∘ σ) = Equiv.Perm.sign σ * vol I := by
    intro σ I
    rw [h, h]
    exact (Matrix.det_permute σ ((1 : Matrix (Fin 4) (Fin 4) ℤ).submatrix I id)).trans
      (by rw [Int.cast_id])
  refine ⟨⟨fun i j k l => ?_, fun i j k l => ?_⟩, ?_⟩
  · have e : (![j, i, k, l] : Fin 4 → Fin 4) = ![i, j, k, l] ∘ Equiv.swap (0 : Fin 4) 1 := by
      ext a
      fin_cases a <;> rfl
    rw [e, hperm, Equiv.Perm.sign_swap (by decide), Units.val_neg, Units.val_one, neg_one_mul]
  · have e : (![k, l, i, j] : Fin 4 → Fin 4) =
        ![i, j, k, l] ∘ (Equiv.swap (0 : Fin 4) 2 * Equiv.swap (1 : Fin 4) 3) := by
      ext a
      fin_cases a <;> rfl
    rw [e, hperm, Equiv.Perm.sign_mul, Equiv.Perm.sign_swap (by decide),
      Equiv.Perm.sign_swap (by decide), neg_one_mul, neg_neg, Units.val_one, one_mul]
  · rw [h, h, h]
    decide

end Published3.Riemannian
