/-
The universal R-matrix of `U_q(sl_(n+1))` in the completed tensor square of the Drinfeld double.
-/
import Canon.QuantumGroup.BorelDouble.Coproduct
import Canon.QuantumGroup.ClusterRealisation.Embedding.Rescaled
import Canon.QuantumGroup.ClusterRealisation.UniversalRMatrix

/-!
# The universal R-matrix in the completed tensor square

The universal R-matrix is the product of the quasi R-matrix and the Cartan factor in the Laurent
series over the extension of `D_q(𝔟) ⊗ D_q(𝔟)` by the logarithms of the `K i ⊗ 1` and `1 ⊗ K' i`.

## Main definitions

* `StatementNotions.ClusterRealisation.ofTensorSquare`: the tensor square in these series.
* `StatementNotions.ClusterRealisation.quasiR`, `StatementNotions.ClusterRealisation.cartanR`,
  `StatementNotions.ClusterRealisation.universalR`: the quasi R-matrix, the Cartan factor and the
  universal R-matrix.
* `StatementNotions.ClusterRealisation.ofDoubleTorus`: `D_n ⊗ D_n` in its extension by logarithms.
-/

namespace StatementNotions.ClusterRealisation

open Matrix QuantumGroup QuantumGroup.ClusterRealisation TensorProduct

section Graded

variable {k : Type*} [Field k] {q : kˣ} {n : ℕ} {A : Type*} [Ring A] [Algebra k A]

/-- The height of the weight of a generator of `D_q(𝔟)`. -/
def genHeight : BorelDouble.Gen n → ℤ
  | .E _ => 1
  | .F _ => -1
  | _ => 0

/-- The values of an algebra map at the generators, put in the degrees `d` times the height, satisfy
the relations of `D_q(𝔟)`. -/
theorem lift_single_genHeight_rel (d : ℤ) (f : BorelDouble k q n →ₐ[k] A)
    ⦃x y : FreeAlgebra k (BorelDouble.Gen n)⦄ (h : BorelDouble.Rel k q n x y) :
    FreeAlgebra.lift k (fun a => HahnSeries.single (d * genHeight a)
        (f (BorelDouble.mk k q n (FreeAlgebra.ι k a)))) x =
      FreeAlgebra.lift k (fun a => HahnSeries.single (d * genHeight a)
        (f (BorelDouble.mk k q n (FreeAlgebra.ι k a)))) y := by
  have h' := congrArg f (BorelDouble.mk_rel k q n h)
  have hs : ∀ (e : ℤ) (c : k) (x : A), c • HahnSeries.single e x = HahnSeries.single e (c • x) :=
    fun e c x => by
      ext i
      by_cases hi : i = e <;> simp [HahnSeries.coeff_single_of_ne, hi]
  cases h <;>
  simp only [map_mul, map_add, map_sub, map_smul, map_one, FreeAlgebra.lift_ι_apply, genHeight,
    HahnSeries.single_mul_single, pow_two, mul_one, mul_neg, mul_zero, zero_add, add_zero,
    add_neg_cancel, neg_add_cancel, hs, ← HahnSeries.single_sub, ← add_assoc,
    ← HahnSeries.single_add] at h' ⊢ <;>
  exact congrArg (HahnSeries.single _) h'

/-- An algebra map from `D_q(𝔟)` with its values in Laurent series: that at an element with a weight
of height `h` stands in the degree `d h`. -/
noncomputable def gradedMap (d : ℤ) (f : BorelDouble k q n →ₐ[k] A) :
    BorelDouble k q n →ₐ[k] HahnSeries ℤ A :=
  RingQuot.liftAlgHom k ⟨FreeAlgebra.lift k fun a => HahnSeries.single (d * genHeight a)
    (f (BorelDouble.mk k q n (FreeAlgebra.ι k a))), lift_single_genHeight_rel d f⟩

/-- The value at a generator. -/
theorem gradedMap_gen (d : ℤ) (f : BorelDouble k q n →ₐ[k] A) (a : BorelDouble.Gen n) :
    gradedMap d f (BorelDouble.mk k q n (FreeAlgebra.ι k a)) =
      HahnSeries.single (d * genHeight a) (f (BorelDouble.mk k q n (FreeAlgebra.ι k a))) :=
  (RingQuot.liftAlgHom_mkAlgHom_apply k _ (lift_single_genHeight_rel d f) _).trans
    (FreeAlgebra.lift_ι_apply _ a)

/-- Algebra maps from `D_q(𝔟)` commute if their values at the generators do. -/
theorem commute_of_forall_gen {f g : BorelDouble k q n →ₐ[k] A}
    (h : ∀ a b, Commute (f (BorelDouble.mk k q n (FreeAlgebra.ι k a)))
      (g (BorelDouble.mk k q n (FreeAlgebra.ι k b)))) (x y : BorelDouble k q n) :
    Commute (f x) (g y) := by
  have hmk : Function.Surjective (BorelDouble.mk k q n) := RingQuot.mkAlgHom_surjective k _
  obtain ⟨x, rfl⟩ := hmk x
  obtain ⟨y, rfl⟩ := hmk y
  induction x using FreeAlgebra.induction with
  | grade0 c =>
    rw [AlgHom.commutes, AlgHom.commutes]
    exact Algebra.commutes c _
  | grade1 a =>
    induction y using FreeAlgebra.induction with
    | grade0 c =>
      rw [AlgHom.commutes, AlgHom.commutes]
      exact (Algebra.commutes c _).symm
    | grade1 b => exact h a b
    | mul y y' hy hy' =>
      rw [map_mul, map_mul]
      exact hy.mul_right hy'
    | add y y' hy hy' =>
      rw [map_add, map_add]
      exact hy.add_right hy'
  | mul x x' hx hx' =>
    rw [map_mul, map_mul]
    exact hx.mul_left hx'
  | add x x' hx hx' =>
    rw [map_add, map_add]
    exact hx.add_left hx'

/-- Commuting algebra maps from `D_q(𝔟)` still commute with their values in series. -/
theorem commute_gradedMap {f g : BorelDouble k q n →ₐ[k] A} (h : ∀ x y, Commute (f x) (g y))
    (d e : ℤ) (x y : BorelDouble k q n) : Commute (gradedMap d f x) (gradedMap e g y) :=
  commute_of_forall_gen (fun a b => by
    rw [gradedMap_gen, gradedMap_gen, Commute, SemiconjBy, HahnSeries.single_mul_single,
      HahnSeries.single_mul_single, h, add_comm]) x y

end Graded

section RMatrix

variable (k : Type*) [Field k] (q : kˣ) (n : ℕ)

/-- The completion of the tensor square `D_q(𝔟) ⊗ D_q(𝔟)`: the Laurent series over its extension by
the logarithms of the `K i ⊗ 1` and the `1 ⊗ K' i`. -/
abbrev TensorCompletion : Type _ :=
  HahnSeries ℤ (LogExtension q (fun i : Fin n => BorelDouble.K k q n i ⊗ₜ[k] 1)
    fun i => (1 : BorelDouble k q n) ⊗ₜ[k] BorelDouble.K' k q n i)

/-- The tensor square in its completion: `E i ⊗ 1` and `1 ⊗ F i` stand in the degree `1`, `F i ⊗ 1`
and `1 ⊗ E i` in the degree `-1`, and the `K`s in the degree `0`, so that the degree is the height
of the weight of the first factor minus that of the second. -/
noncomputable def ofTensorSquare :
    BorelDouble k q n ⊗[k] BorelDouble k q n →ₐ[k] TensorCompletion k q n :=
  Algebra.TensorProduct.lift
    (gradedMap 1 ((LogExtension.of q _ _).comp Algebra.TensorProduct.includeLeft))
    (gradedMap (-1) ((LogExtension.of q _ _).comp Algebra.TensorProduct.includeRight))
    (commute_gradedMap (fun x y => by simp [Commute, SemiconjBy, ← map_mul]) _ _)

/-- The quasi R-matrix `R̄` of `U_q(sl_(n+1))` in the completion of `D_q(𝔟) ⊗ D_q(𝔟)`: the product
of the quantum dilogarithms `Ψ^q(-E_α ⊗ F_α)` over the positive roots, in the normal ordering and
from left to right.

See more: schrader-shapiro-cluster-realization-u p.21
Convention: formed in the double `D_q(𝔟)`, of which `U_q` is the quotient by `K i K' i = 1` and on whose tensor square p.21 lets `R̄` act; the normal ordering is that of p.27; `q` is no root of unity, elsewhere the defaults of `quantumDilog` enter. -/
noncomputable def quasiR : TensorCompletion k q n :=
  ((normalOrdering n).map fun r => quantumDilog q (ofTensorSquare k q n
    (-(intervalRootVectorE q (BorelDouble.E k q n) r.1 r.2 ⊗ₜ[k]
      intervalRootVectorF q (BorelDouble.F k q n) r.1 r.2)))).prod

/-- The Cartan factor `𝒦 = q ^ (∑ c i j H i ⊗ H' j)` of the universal R-matrix, where `(c i j)` is
the inverse of the Cartan matrix, `K i ⊗ 1 = q ^ (H i ⊗ 1)` and `1 ⊗ K' j = q ^ (1 ⊗ H' j)`: this
function of the logarithms, as a series with a constant term alone.

See more: schrader-shapiro-cluster-realization-u p.21
Convention: p.21 introduces `H'` for this exponent, and the factor uses `H' j`; the values of the logarithms lie in the root lattice, where the sum is an integer, so nothing is rounded. -/
noncomputable def cartanR : TensorCompletion k q n :=
  HahnSeries.C (LogExtension.ofFun q _ _ fun h =>
    ((q ^ ⌊∑ i, ∑ j, inverseCartan n i j * ((CartanMatrix.A n *ᵥ h.1) i : ℚ) *
      ((CartanMatrix.A n *ᵥ h.2) j : ℚ)⌋ : kˣ) : k))

/-- The universal R-matrix `R = R̄ 𝒦` of `U_q(sl_(n+1))` in the completion of `D_q(𝔟) ⊗ D_q(𝔟)`:
the quasi R-matrix times the Cartan factor `𝒦 = q ^ (∑ c i j H i ⊗ H' j)`.

See more: schrader-shapiro-cluster-realization-u p.21
Convention: as for `quasiR` the tensor square is that of the double `D_q(𝔟)`, in whose completion the `K i ⊗ 1`, `1 ⊗ K' i` have logarithms; for the coproduct of p.9. -/
noncomputable def universalR : TensorCompletion k q n :=
  quasiR k q n * cartanR k q n

end RMatrix

section Torus

open FurtherTheory.ClusterRealisation (rescaledEmbedding)

variable {k : Type*} [Field k] (v z : kˣ) {n : ℕ}

/-- The quantum torus `D_n ⊗ D_n` in its extension by the logarithms `H i` and `H' i` of the Cartan
elements `K i ⊗ 1 = q ^ H i` and `1 ⊗ K' i = q ^ H' i` of `D_q(𝔟) ⊗ D_q(𝔟)`, which is contained in
`D_n ⊗ D_n` by the tensor square of the Schrader–Shapiro embedding with generators rescaled by `z`.

See more: schrader-shapiro-cluster-realization-u p.21
Convention: `q` no root of unity is meant, where `D_n ⊗ D_n` embeds (else a default); `z = √(-1)` is the page's embedding, any unit `z` is allowed; p.21 leaves the extension open: `LogExtension`, as for `D_q(𝔟) ⊗ D_q(𝔟)`, over which the completion consists of series in the height of weights. -/
noncomputable def ofDoubleTorus : DoubleTorus k v n →ₐ[k] LogExtension (v ^ 2)
    (tensorEmbedding v (rescaledEmbedding v z).1 ∘ fun i : Fin n => BorelDouble.K k _ n i ⊗ₜ[k] 1)
    (tensorEmbedding v (rescaledEmbedding v z).1 ∘ fun i => 1 ⊗ₜ[k] BorelDouble.K' k _ n i) :=
  LogExtension.of (v ^ 2) _ _

end Torus

end StatementNotions.ClusterRealisation
