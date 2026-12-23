/-
Tests for points of the quantum special linear group.
-/
import Canon.Published3.QuantumGroup.SLPoint
import Canon.Lemmas.QuantumMatrix.Inverse
import Canon.QuantumGroup.GlRMatrix
import Canon.QuantumGroup.OqSL.Sanity

/-!
# Tests for points of the quantum special linear group
-/

namespace Published3.SLPointSanity

open QuantumGroup

variable {R : Type*} [CommRing R] {q : Rˣ} {n : ℕ} {B : Type*} [Ring B] [Algebra R B]

/-- The points are the matrices that satisfy the defining relations of `O_q(SL_n)`. -/
theorem isQuantumSLPoint_iff {X : Fin n → Fin n → B} :
    IsQuantumSLPoint q X ↔ ∀ ⦃a b : B⦄, Rel q X a b → a = b :=
  ⟨fun h => rel_iff.2 ⟨h.1, h.2⟩, fun h => ⟨(rel_iff.1 h).1, (rel_iff.1 h).2⟩⟩

/-- The points of `SL_q(2)`. -/
theorem isQuantumSLPoint_two_iff (a b c d : B) : IsQuantumSLPoint q ![![a, b], ![c, d]] ↔
    c * a = (q : R) • (a * c) ∧ d * b = (q : R) • (b * d) ∧ b * a = (q : R) • (a * b) ∧
      d * c = (q : R) • (c * d) ∧ b * c = c * b ∧ a * d - ((q⁻¹ : Rˣ) : R) • (b * c) = 1 ∧
        d * a - (q : R) • (c * b) = 1 :=
  isQuantumSLPoint_iff.trans (OqSL.Sanity.rel_two_iff q a b c d)

/-- The quantum matrices are given by the R-matrix of quantum `gl(n)`: in the notation of Faddeev,
Reshetikhin and Takhtajan they satisfy `R X₂ X₁ = X₁ X₂ R`. -/
theorem isQuantumSLPoint_iff_rMatrix {X : Fin n → Fin n → B} : IsQuantumSLPoint q X ↔
    (glRMatrix q n).map (algebraMap R B) * .of (fun x y => X x.2 y.2 * X x.1 y.1) =
      .of (fun x y => X x.1 y.1 * X x.2 y.2) * (glRMatrix q n).map (algebraMap R B) ∧
    qdet q X = 1 := by
  have hl : ∀ (i j : Fin n) (f : Fin n × Fin n → B),
      ∑ y, algebraMap R B (glRMatrix q n (i, j) y) * f y =
        (if i = j then (q : R) else 1) • f (i, j) +
          (if j < i then (q : R) - ↑q⁻¹ else 0) • f (j, i) := by
    intro i j f
    simp only [glRMatrix, Matrix.of_apply, map_add, add_mul, Finset.sum_add_distrib,
      ← Algebra.smul_def]
    congr 1
    · rw [Finset.sum_eq_single (i, j) (fun y _ hy => by rw [if_neg hy, zero_smul]) (by simp),
        if_pos rfl]
    · rw [Finset.sum_eq_single (j, i) (fun y _ hy => ?_) (by simp)]
      · simp
      · rw [if_neg (fun h => hy (Prod.ext h.2.1.symm h.2.2)), zero_smul]
  have hr : ∀ (k l : Fin n) (f : Fin n × Fin n → B),
      ∑ y, f y * algebraMap R B (glRMatrix q n y (k, l)) =
        (if l = k then (q : R) else 1) • f (k, l) +
          (if k < l then (q : R) - ↑q⁻¹ else 0) • f (l, k) := by
    intro k l f
    simp only [eq_comm (a := l)]
    simp only [glRMatrix, Matrix.of_apply, map_add, mul_add, Finset.sum_add_distrib,
      ← Algebra.commutes, ← Algebra.smul_def]
    congr 1
    · rw [Finset.sum_eq_single (k, l) (fun y _ hy => by rw [if_neg (Ne.symm hy), zero_smul])
        (by simp), if_pos rfl]
    · rw [Finset.sum_eq_single (l, k) (fun y _ hy => ?_) (by simp)]
      · simp
      · rw [if_neg (fun h => hy (Prod.ext h.2.2.symm h.2.1)), zero_smul]
  refine ⟨fun h => ⟨?_, h.2⟩, fun h => ⟨isQMatrix_iff_forall.2 fun i j k l => ?_, h.2⟩⟩
  · ext ⟨i, j⟩ ⟨k, l⟩
    simpa only [Matrix.mul_apply, Matrix.map_apply, Matrix.of_apply, hl, hr] using
      isQMatrix_iff_forall.1 h.1 i j l k
  · have h1 := congrFun₂ h.1 (i, j) (l, k)
    simpa only [Matrix.mul_apply, Matrix.map_apply, Matrix.of_apply, hl, hr, eq_comm] using h1

/-- For `q = 1` and commuting entries the points are the matrices of determinant one. -/
theorem isQuantumSLPoint_one_iff {B : Type*} [CommRing B] [Algebra R B]
    {X : Fin n → Fin n → B} : IsQuantumSLPoint (1 : Rˣ) X ↔ Matrix.det (.of X) = 1 :=
  isQuantumSLPoint_iff.trans (OqSL.Sanity.rel_one_iff_det X)

/-- The generators of `O_q(SL_n)` are the entries of a point. -/
theorem isQuantumSLPoint_x :
    IsQuantumSLPoint q (fun i j : Fin n => (OqSL.x i j : (OqSL R q n).1)) :=
  ⟨OqSL.isQMatrix_x, OqSL.qdet_x⟩

/-- If `q` is not one, a unipotent matrix is not a point of `SL_q(2)`: the relation `b a = q a b`
fails. -/
theorem not_isQuantumSLPoint_unipotent {q : ℚˣ} (hq : q ≠ 1) :
    ¬ IsQuantumSLPoint q ![![1, 1], ![0, (1 : ℚ)]] := by
  intro h
  have h1 := ((isQuantumSLPoint_two_iff _ _ _ _).1 h).2.2.1
  exact hq (Units.ext (by simpa using h1.symm))

end Published3.SLPointSanity
