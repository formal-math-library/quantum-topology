/-
Tests for the reaction terms of the curvature operator.
-/
import Canon.Published3.Riemannian.CurvatureOperator
import Canon.Published3.Riemannian.CurvatureReaction
import Canon.Published3.Riemannian.InverseMetric
import Canon.Published3.Riemannian.ScalarCurvature.Sanity
import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Tests for the reaction terms of the curvature operator

* The Ricci contraction of the curvature tensor of a metric is its Ricci tensor.
* The square of a sum of squares of bivectors `ψ_α` is the sum of the `⟨ψ_α, ψ_β⟩ ψ_α ⊗ ψ_β`, and
  its sharp is the sum of the squares of the brackets `[ψ_α, ψ_β]`.
* Both terms together keep the symmetries of a curvature operator.
* Constant curvature `K` gives `2 (n - 1) K` times the curvature tensor.
* In dimension three, sectional curvatures `a`, `b`, `c` of the coordinate planes give the
  component `2 (a² + b c)` at the plane of `a`, with `2 a²` from the square and `2 b c` from the
  sharp.
-/

namespace Published3.Riemannian.CurvatureReactionSanity

section Algebra

variable {ι κ R : Type*} [Fintype ι] [Fintype κ] [CommRing R]

/-- Two double sums may be exchanged. -/
theorem sum_comm_pairs {A B C D : Type*} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    (F : A → B → C → D → R) :
    ∑ a, ∑ b, ∑ c, ∑ d, F a b c d = ∑ c, ∑ d, ∑ a, ∑ b, F a b c d := by
  have h := Finset.sum_comm (s := (Finset.univ : Finset (A × B)))
    (t := (Finset.univ : Finset (C × D))) (f := fun x y => F x.1 x.2 y.1 y.2)
  simpa [Fintype.sum_prod_type] using h

/-- The order within both pairs of indices may be exchanged. -/
theorem sum_comm_within (F : ι → ι → ι → ι → R) :
    ∑ a, ∑ b, ∑ c, ∑ d, F a b c d = ∑ a, ∑ b, ∑ c, ∑ d, F b a d c := by
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm

/-- Equality of fourfold sums. -/
theorem sum_congr4 {F G : ι → ι → ι → ι → R} (h : ∀ e f p q, F e f p q = G e f p q) :
    ∑ e, ∑ f, ∑ p, ∑ q, F e f p q = ∑ e, ∑ f, ∑ p, ∑ q, G e f p q := by
  simp only [h]

/-- The reaction term has the symmetries of a curvature operator. -/
theorem isCurvatureOperator_curvatureReaction {H : Matrix ι ι R} (hH : H.transpose = H)
    {T : (Fin 4 → ι) → R} (hT : IsCurvatureOperator T) :
    IsCurvatureOperator (curvatureReaction H T) := by
  have hs : ∀ i j, H i j = H j i := fun i j => congrFun (congrFun hH.symm i) j
  have hp := hT.pair_symm
  refine ⟨fun i j k l => ?_, fun i j k l => ?_⟩
  · have h1 : curvatureSquare H T ![j, i, k, l] = -curvatureSquare H T ![i, j, k, l] := by
      simp [curvatureSquare, hT.antisymm i j]
    have h2 : curvatureSharp H T ![j, i, k, l] = -curvatureSharp H T ![i, j, k, l] := by
      rw [curvatureSharp, curvatureSharp, sum_comm_pairs, ← mul_neg]
      simp only [← Finset.sum_neg_distrib]
      refine congrArg (2 * ·) (sum_congr4 fun e f p q => ?_)
      rw [hs p, hs q]
      simp
      ring
    rw [curvatureReaction, h1, h2, curvatureReaction, neg_add]
  · have h1 : curvatureSquare H T ![k, l, i, j] = curvatureSquare H T ![i, j, k, l] := by
      rw [curvatureSquare, curvatureSquare, sum_comm_pairs, sum_comm_within]
      refine sum_congr4 fun e f p q => ?_
      rw [hs q, hs p]
      simp [hp k l, hp i j]
      ring
    have e1 : ∑ e, ∑ f, ∑ p, ∑ q, H e p * H f q * (T ![k, e, j, f] * T ![l, p, i, q]) =
        ∑ e, ∑ f, ∑ p, ∑ q, H e p * H f q * (T ![i, e, l, f] * T ![j, p, k, q]) := by
      rw [sum_comm_pairs, sum_comm_within]
      refine sum_congr4 fun e f p q => ?_
      rw [hs q, hs p, hp j p k q, hp i e l f]
      ring
    have e2 : ∑ e, ∑ f, ∑ p, ∑ q, H e p * H f q * (T ![k, e, i, f] * T ![l, p, j, q]) =
        ∑ e, ∑ f, ∑ p, ∑ q, H e p * H f q * (T ![i, e, k, f] * T ![j, p, l, q]) := by
      rw [sum_comm_within]
      refine sum_congr4 fun e f p q => ?_
      rw [hp i e k f, hp j p l q]
      ring
    have h2 : curvatureSharp H T ![k, l, i, j] = curvatureSharp H T ![i, j, k, l] := by
      simp only [curvatureSharp, Matrix.cons_val, mul_sub, Finset.sum_sub_distrib, e1, e2]
    rw [curvatureReaction, h1, h2, curvatureReaction]

variable [DecidableEq ι]

/-- Contraction of two pairs of indices by the unit matrix. -/
theorem sum_one (F : ι → ι → ι → ι → R) :
    ∑ e, ∑ f, ∑ p, ∑ q, (1 : Matrix ι ι R) e p * (1 : Matrix ι ι R) f q * F e f p q =
      ∑ e, ∑ f, F e f e f := by
  refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun f _ => ?_
  rw [Finset.sum_eq_single e (fun p _ hp => by simp [Matrix.one_apply_ne' hp]) (by simp),
    Finset.sum_eq_single f (fun q _ hq => by simp [Matrix.one_apply_ne' hq]) (by simp)]
  simp

/-- If `T` is the sum of the squares of bivectors `ψ_α`, then `T²` is the sum of the products
`⟨ψ_α, ψ_β⟩ ψ_α ⊗ ψ_β`. -/
theorem curvatureSquare_sum (ψ : κ → Matrix ι ι R) (I : Fin 4 → ι) :
    curvatureSquare 1 (fun J => ∑ α, ψ α (J 0) (J 1) * ψ α (J 3) (J 2)) I =
      ∑ α, ∑ β, (ψ α * (ψ β).transpose).trace * (ψ α (I 0) (I 1) * ψ β (I 3) (I 2)) := by
  rw [curvatureSquare, sum_one, Finset.sum_comm]
  simp only [Finset.sum_mul_sum]
  rw [sum_comm_pairs]
  refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => ?_
  simp only [Matrix.trace, Matrix.mul_apply, Matrix.diag_apply, Matrix.transpose_apply,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun f _ => ?_
  simp
  ring

/-- If `T` is the sum of the squares of bivectors `ψ_α`, then `T^♯` is the sum of the squares of the
brackets `[ψ_α, ψ_β]`. -/
theorem curvatureSharp_sum (ψ : κ → Matrix ι ι R) (hψ : ∀ α, (ψ α).transpose = -ψ α)
    (I : Fin 4 → ι) :
    curvatureSharp 1 (fun J => ∑ α, ψ α (J 0) (J 1) * ψ α (J 3) (J 2)) I =
      ∑ α, ∑ β, (⁅ψ α, ψ β⁆ : Matrix ι ι R) (I 0) (I 1) *
        (⁅ψ α, ψ β⁆ : Matrix ι ι R) (I 3) (I 2) := by
  have ha : ∀ α i j, ψ α i j = -ψ α j i := fun α i j => by
    have := congrFun (congrFun (hψ α) j) i
    simpa using this
  have hm : ∀ i j k l, ∑ e, ∑ f, (∑ α, ψ α i e * ψ α f l) * (∑ α, ψ α j e * ψ α f k) =
      ∑ α, ∑ β, (ψ α * ψ β) i j * (ψ β * ψ α) k l := fun i j k l => by
    simp only [Finset.sum_mul_sum]
    rw [sum_comm_pairs]
    refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => ?_
    simp only [Matrix.mul_apply, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun f _ => ?_
    rw [ha β j e, ha β f k]
    ring
  have ht : ∀ α β i j, (ψ β * ψ α) i j = (ψ α * ψ β) j i := fun α β i j => by
    rw [← Matrix.transpose_apply (ψ α * ψ β), Matrix.transpose_mul, hψ, hψ, neg_mul_neg]
  have h1 : ∀ i j k l, ∑ α, ∑ β, (ψ α * ψ β) i j * (⁅ψ α, ψ β⁆ : Matrix ι ι R) l k =
      -∑ α, ∑ β, (ψ β * ψ α) i j * (⁅ψ α, ψ β⁆ : Matrix ι ι R) l k := fun i j k l => by
    rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun β _ => ?_
    rw [Ring.lie_def, Ring.lie_def, Matrix.sub_apply, Matrix.sub_apply]
    ring
  have h2 : curvatureSharp 1 (fun J => ∑ α, ψ α (J 0) (J 1) * ψ α (J 3) (J 2)) I =
      2 * ∑ α, ∑ β, (ψ α * ψ β) (I 0) (I 1) * (⁅ψ α, ψ β⁆ : Matrix ι ι R) (I 3) (I 2) := by
    rw [curvatureSharp, sum_one]
    simp only [Finset.sum_sub_distrib]
    refine (congrArg₂ (fun x y => 2 * (x - y)) (hm (I 0) (I 1) (I 2) (I 3))
      (hm (I 0) (I 1) (I 3) (I 2))).trans ?_
    simp only [← Finset.sum_sub_distrib, ← mul_sub]
    refine congrArg (2 * ·) (Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => ?_)
    rw [ht α β (I 2), Ring.lie_def, Matrix.sub_apply]
  rw [h2, two_mul]
  nth_rw 2 [h1]
  simp only [← sub_eq_add_neg, ← Finset.sum_sub_distrib, ← sub_mul]
  exact Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => by
    rw [Ring.lie_def, Matrix.sub_apply, Matrix.sub_apply]

/-- Constant curvature `K` in an orthonormal frame of dimension `n` has the reaction term
`2 (n - 1) K` times the curvature tensor: the curvature of a shrinking sphere obeys
`K' = 2 (n - 1) K²`. -/
theorem curvatureReaction_constant (K : R) (I : Fin 4 → ι) :
    curvatureReaction 1 (fun J => K *
        ((1 : Matrix ι ι R) (J 0) (J 3) * (1 : Matrix ι ι R) (J 1) (J 2) -
          (1 : Matrix ι ι R) (J 0) (J 2) * (1 : Matrix ι ι R) (J 1) (J 3))) I =
      2 * (Fintype.card ι - 1) * K * (K *
        ((1 : Matrix ι ι R) (I 0) (I 3) * (1 : Matrix ι ι R) (I 1) (I 2) -
          (1 : Matrix ι ι R) (I 0) (I 2) * (1 : Matrix ι ι R) (I 1) (I 3))) := by
  set δ : ι → ι → R := fun i j => (1 : Matrix ι ι R) i j with hδ
  have hc : ∀ i j, δ i j = δ j i := fun i j => by simp [hδ, Matrix.one_apply, eq_comm]
  have h1 : ∀ (F : ι → R) i, ∑ e, δ i e * F e = F i := fun F i => by simp [hδ, Matrix.one_apply]
  have k1 : ∀ a b c d, ∑ e, ∑ f, δ a f * (δ b e * (δ c f * δ d e)) = δ a c * δ b d :=
    fun a b c d => by
      simp only [h1 fun f => δ b _ * (δ c f * δ d _)]
      rw [h1 fun e => δ c a * δ d e, hc c, hc d]
  have k2 : ∀ a b, ∑ e, ∑ f, δ a f * (δ b e * δ e f) = δ a b := fun a b => by
    simp only [h1 fun f => δ b _ * δ _ f]
    rw [h1 fun e => δ e a, hc]
  have k3 : ∑ e, ∑ f, δ e f * δ e f = Fintype.card ι := by
    simp only [h1 fun f => δ _ f]
    simp [hδ]
  set a := I 0
  set b := I 1
  set c := I 2
  set d := I 3
  have hsq : curvatureSquare 1 (fun J => K * (δ (J 0) (J 3) * δ (J 1) (J 2) -
      δ (J 0) (J 2) * δ (J 1) (J 3))) I = 2 * K ^ 2 * (δ a d * δ b c - δ a c * δ b d) := by
    rw [curvatureSquare, sum_one]
    refine Eq.trans (Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun f _ =>
      show _ = K ^ 2 * (δ a f * (δ b e * (δ d f * δ c e))) -
        K ^ 2 * (δ a f * (δ b e * (δ c f * δ d e))) -
        K ^ 2 * (δ b f * (δ a e * (δ d f * δ c e))) +
        K ^ 2 * (δ b f * (δ a e * (δ c f * δ d e))) from ?_) ?_
    · simp only [Matrix.cons_val, hc f, hc e]
      ring
    · simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, k1]
      ring
  have hx : ∀ a b c d, ∑ e, ∑ f, K * (δ a f * δ e d - δ a d * δ e f) *
      (K * (δ b f * δ e c - δ b c * δ e f)) =
        K ^ 2 * (δ a b * δ d c + (Fintype.card ι - 2) * (δ a d * δ b c)) := fun a b c d => by
    refine Eq.trans (Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun f _ =>
      show _ = K ^ 2 * (δ a f * (δ d e * (δ b f * δ c e))) -
        K ^ 2 * δ b c * (δ a f * (δ d e * δ e f)) - K ^ 2 * δ a d * (δ b f * (δ c e * δ e f)) +
        K ^ 2 * (δ a d * δ b c) * (δ e f * δ e f) from ?_) ?_
    · rw [hc e d, hc e c]
      ring
    · simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, k1, k2, k3]
      ring
  have hsh : curvatureSharp 1 (fun J => K * (δ (J 0) (J 3) * δ (J 1) (J 2) -
      δ (J 0) (J 2) * δ (J 1) (J 3))) I =
        2 * (K ^ 2 * (Fintype.card ι - 2) * (δ a d * δ b c - δ a c * δ b d)) := by
    rw [curvatureSharp, sum_one]
    simp only [Finset.sum_sub_distrib]
    refine (congrArg₂ (fun x y => 2 * (x - y)) (hx a b c d) (hx a b d c)).trans ?_
    rw [hc d c]
    ring
  rw [curvatureReaction, hsq, hsh]
  ring

end Algebra

/-- In dimension three, with the sectional curvatures `a`, `b`, `c` of the coordinate planes, the
Ricci contraction has the diagonal entries `a + b`, `a + c`, `b + c`. -/
theorem ricciContraction_three (a b c : ℝ) :
    ricciContraction 1 (fun I => !![0, a, b; a, 0, c; b, c, 0] (I 0) (I 1) *
      ((if I 0 = I 3 ∧ I 1 = I 2 then 1 else 0) - if I 0 = I 2 ∧ I 1 = I 3 then 1 else 0)) =
      !![a + b, 0, 0; 0, a + c, 0; 0, 0, b + c] := by
  ext j k
  fin_cases j <;> fin_cases k <;>
    simp [ricciContraction, Fin.sum_univ_three, Matrix.one_apply]

/-- In dimension three, with the sectional curvatures `a`, `b`, `c` of the coordinate planes, the
square has the component `2 a²` at the plane of `a`. -/
theorem curvatureSquare_three (a b c : ℝ) :
    curvatureSquare 1 (fun I => !![0, a, b; a, 0, c; b, c, 0] (I 0) (I 1) *
      ((if I 0 = I 3 ∧ I 1 = I 2 then 1 else 0) - if I 0 = I 2 ∧ I 1 = I 3 then 1 else 0))
      ![0, 1, 1, 0] = 2 * a ^ 2 := by
  rw [curvatureSquare, sum_one]
  simp [Fin.sum_univ_three]
  ring

/-- In dimension three, with the sectional curvatures `a`, `b`, `c` of the coordinate planes, the
sharp has the component `2 b c` at the plane of `a`. -/
theorem curvatureSharp_three (a b c : ℝ) :
    curvatureSharp 1 (fun I => !![0, a, b; a, 0, c; b, c, 0] (I 0) (I 1) *
      ((if I 0 = I 3 ∧ I 1 = I 2 then 1 else 0) - if I 0 = I 2 ∧ I 1 = I 3 then 1 else 0))
      ![0, 1, 1, 0] = 2 * (b * c) := by
  rw [curvatureSharp, sum_one]
  simp [Fin.sum_univ_three]

/-- In dimension three the reaction term has the component `2 (a² + b c)` at the plane of `a`. -/
theorem curvatureReaction_three (a b c : ℝ) :
    curvatureReaction 1 (fun I => !![0, a, b; a, 0, c; b, c, 0] (I 0) (I 1) *
      ((if I 0 = I 3 ∧ I 1 = I 2 then 1 else 0) - if I 0 = I 2 ∧ I 1 = I 3 then 1 else 0))
      ![0, 1, 1, 0] = 2 * (a ^ 2 + b * c) := by
  rw [curvatureReaction, curvatureSquare_three, curvatureSharp_three]
  ring

/-- The Ricci contraction of the curvature tensor of a metric is its Ricci tensor. -/
theorem ricciContraction_curvature {n : ℕ}
    {g : EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ}
    {U : Set (EuclideanSpace ℝ (Fin n))} {y : EuclideanSpace ℝ (Fin n)}
    (hg : _root_.Riemannian.IsMetricOn g U) (hy : y ∈ U) (j k : Fin n) :
    ricciContraction (inverseMetric g y) (fun I => g y (_root_.Riemannian.curvature g y
        (EuclideanSpace.single (I 0) 1) (EuclideanSpace.single (I 1) 1)
        (EuclideanSpace.single (I 2) 1)) (EuclideanSpace.single (I 3) 1)) j k =
      _root_.Riemannian.ricci g y (EuclideanSpace.single j 1) (EuclideanSpace.single k 1) := by
  simp only [_root_.Riemannian.ricci, ScalarCurvatureSanity.apply_eq_sum_inv hg hy]
  rfl

end Published3.Riemannian.CurvatureReactionSanity
