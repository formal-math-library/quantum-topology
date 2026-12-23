/-
Tests for the covariant derivative of covariant tensor fields for an affine connection.
-/
import Canon.Published3.Riemannian.ConnectionDerivative
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# Tests for the covariant derivative for an affine connection

* For the Levi-Civita connection of a metric it is the covariant derivative of the metric.
* On functions it is the differential; on one-forms it satisfies the product rule
  `∂_a (S(w)) = (∇_a S)(w) + S(∇_a w)`.
* The second derivatives of a function commute up to the torsion.
* Values for a connection with torsion, and for the flat connection.
-/

namespace Published3.Riemannian.ConnectionDerivativeSanity

variable {n m : ℕ}
  {Γ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →
    EuclideanSpace ℝ (Fin n)} {y : EuclideanSpace ℝ (Fin n)}

/-- For the Christoffel symbols of a metric it is the covariant derivative of the metric. -/
theorem connectionDerivative_christoffel
    (g : EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
    (S : CovariantTensor n m) :
    connectionDerivative (_root_.Riemannian.christoffel g) S = covariantDerivative g S :=
  rfl

/-- On functions the covariant derivative is the differential. -/
theorem connectionDerivative_function (f : EuclideanSpace ℝ (Fin n) → ℝ) (a : Fin n) :
    connectionDerivative Γ (fun _ : Fin 0 → Fin n => f) ![a] y =
      fderiv ℝ f y (EuclideanSpace.single a 1) := by
  simp [connectionDerivative]

/-- On one-forms `∇_a S_i = ∂_a S_i − ∑ Γ^k_{ai} S_k`. -/
theorem connectionDerivative_oneForm (S : CovariantTensor n 1) (a i : Fin n) :
    connectionDerivative Γ S ![a, i] y = fderiv ℝ (S ![i]) y (EuclideanSpace.single a 1) -
      ∑ k, Γ y (EuclideanSpace.single a 1) (EuclideanSpace.single i 1) k * S ![k] y := by
  have ht : Fin.tail ![a, i] = ![i] := funext fun s => by fin_cases s; rfl
  have hu : ∀ k, Function.update ![i] 0 k = ![k] := fun k => funext fun s => by fin_cases s; simp
  simp [connectionDerivative, ht, hu]

/-- For the flat connection the covariant derivatives are the partial derivatives. -/
theorem connectionDerivative_flat (S : CovariantTensor n m) (I : Fin (m + 1) → Fin n) :
    connectionDerivative (fun _ _ _ => 0) S I y =
      fderiv ℝ (S (Fin.tail I)) y (EuclideanSpace.single (I 0) 1) := by
  simp [connectionDerivative]

/-- The product rule for a one-form `S` and a vector field `w`:
`∂_a (S(w)) = (∇_a S)(w) + S(∇_a w)` with `∇_a w = ∂_a w + Γ(∂_a, w)`. -/
theorem connectionDerivative_product_rule
    (B : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →L[ℝ]
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    {S : CovariantTensor n 1} {w : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hS : ∀ i, DifferentiableAt ℝ (S ![i]) y) (hw : DifferentiableAt ℝ w y) (a : Fin n) :
    fderiv ℝ (fun z => ∑ i, S ![i] z * w z i) y (EuclideanSpace.single a 1) =
      ∑ i, connectionDerivative (fun z u v => B z u v) S ![a, i] y * w y i +
        ∑ i, S ![i] y * (fderiv ℝ w y (EuclideanSpace.single a 1) +
          B y (EuclideanSpace.single a 1) (w y)) i := by
  have hwi : ∀ i, HasFDerivAt (fun z => w z i)
      ((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).comp (fderiv ℝ w y)) y :=
    fun i => (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp y hw.hasFDerivAt
  have hd := HasFDerivAt.fun_sum (u := Finset.univ) fun i _ => (hS i).hasFDerivAt.mul (hwi i)
  have hB : ∀ i, B y (EuclideanSpace.single a 1) (w y) i =
      ∑ k, w y k * B y (EuclideanSpace.single a 1) (EuclideanSpace.single k 1) i := fun i => by
    have hs : w y = ∑ k, w y k • EuclideanSpace.single k (1 : ℝ) := by
      ext k
      simp [Pi.single_apply]
    conv_lhs => rw [hs]
    simp
  have hc : ∑ i, ∑ k, S ![i] y *
        (w y k * B y (EuclideanSpace.single a 1) (EuclideanSpace.single k 1) i) =
      ∑ i, ∑ k, B y (EuclideanSpace.single a 1) (EuclideanSpace.single i 1) k * S ![k] y *
        w y i := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by ring
  refine (congrArg (fun L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ => L (EuclideanSpace.single a 1))
    hd.fderiv).trans ?_
  simp only [connectionDerivative_oneForm, sub_mul, Finset.sum_sub_distrib, WithLp.ofLp_add,
    Pi.add_apply, mul_add, Finset.sum_add_distrib, hB, Finset.mul_sum, Finset.sum_mul, hc]
  simp [mul_comm]
  ring

/-- The second covariant derivatives of a function commute up to the torsion. -/
theorem connectionDerivative_comm {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContDiffAt ℝ 2 f y)
    (a b : Fin n) :
    connectionDerivative Γ (connectionDerivative Γ fun _ : Fin 0 → Fin n => f) ![a, b] y -
        connectionDerivative Γ (connectionDerivative Γ fun _ : Fin 0 → Fin n => f) ![b, a] y =
      -fderiv ℝ f y (Γ y (EuclideanSpace.single a 1) (EuclideanSpace.single b 1) -
        Γ y (EuclideanSpace.single b 1) (EuclideanSpace.single a 1)) := by
  have h1 : ∀ c, connectionDerivative Γ (fun _ : Fin 0 → Fin n => f) ![c] =
      fun z => fderiv ℝ f z (EuclideanSpace.single c 1) := fun c =>
    funext fun z => connectionDerivative_function f c
  have h2 : ∀ c d, fderiv ℝ (fun z => fderiv ℝ f z (EuclideanSpace.single c 1)) y
      (EuclideanSpace.single d 1) =
        fderiv ℝ (fderiv ℝ f) y (EuclideanSpace.single d 1) (EuclideanSpace.single c 1) :=
    fun c d => by
      have hd := ((hf.fderiv_right (m := 1) (by norm_num)).differentiableAt
        (by simp)).hasFDerivAt.clm_apply (hasFDerivAt_const (EuclideanSpace.single c (1 : ℝ)) y)
      simp [hd.fderiv]
  have h3 : ∀ v, fderiv ℝ f y v = ∑ k, v k * fderiv ℝ f y (EuclideanSpace.single k 1) :=
    fun v => by
      have hs : v = ∑ k, v k • EuclideanSpace.single k (1 : ℝ) := by
        ext k
        simp [Pi.single_apply]
      conv_lhs => rw [hs]
      simp
  rw [connectionDerivative_oneForm, connectionDerivative_oneForm, h1, h1, h2, h2,
    (hf.isSymmSndFDerivAt (by simp)).eq (EuclideanSpace.single a 1), map_sub, h3, h3]
  simp only [connectionDerivative_function]
  ring

/-- For a connection on the plane with the only symbol `Γ⁰₀₁ = 1` the form `dx⁰` has
`∇₀ (dx⁰)₁ = -1` and `∇₁ (dx⁰)₀ = 0`. -/
theorem connectionDerivative_torsion :
    connectionDerivative (fun _ u v => (u 0 * v 1) • EuclideanSpace.single 0 1)
        (fun I _ => if I 0 = 0 then 1 else 0) ![0, 1] (0 : EuclideanSpace ℝ (Fin 2)) = -1 ∧
      connectionDerivative (fun _ u v => (u 0 * v 1) • EuclideanSpace.single 0 1)
        (fun I _ => if I 0 = 0 then 1 else 0) ![1, 0] (0 : EuclideanSpace ℝ (Fin 2)) = 0 := by
  constructor <;> simp [connectionDerivative_oneForm]

end Published3.Riemannian.ConnectionDerivativeSanity
