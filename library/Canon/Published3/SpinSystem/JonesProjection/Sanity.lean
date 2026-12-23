/-
Tests for the matrix units and Jones projections of the infinite tensor power of matrices.
-/
import Canon.Lemmas.Links3.SpinSystem.JonesProjection
import Canon.Published3.SpinSystem.JonesProjection

/-!
# Tests for the Jones projections

* The matrix units of a site satisfy the relations of matrix units and span the algebra of the site.
  Those of different sites commute.
* The element of two sites is the orthogonal projection onto the line of `∑ e_k ⊗ e_k`.
* The Jones projections satisfy the relations of Temperley and Lieb for the index `n ^ 2`, and have
  the trace `n ^ (-2)`. They implement the conditional expectations and commute only for `n = 1`.
-/

namespace Published3.JonesProjectionSanity

open LocalObservables TensorPower

variable {V : Type*} [DecidableEq V] {n : ℕ} {x y : V}

/-- Property. The matrix units of a site satisfy the relations of matrix units. -/
theorem matrixUnit_relations (x : V) (k l p q : Fin n) :
    matrixUnit x k l * matrixUnit x p q = (if l = p then matrixUnit x k q else 0) ∧
      star (matrixUnit x k l) = matrixUnit x l k ∧ ∑ j : Fin n, matrixUnit x j j = 1 :=
  ⟨matrixUnit_mul x k l p q, star_matrixUnit x k l, sum_matrixUnit x⟩

/-- Property. The matrix units of a site span the algebra of this site. -/
theorem span_range_matrixUnit (x : V) :
    Submodule.span ℂ (Set.range fun p : Fin n × Fin n => matrixUnit x p.1 p.2) =
      (supportedOn (d := fun _ : V => n) {x}).toSubalgebra.toSubmodule :=
  span_matrixUnit x

/-- Property. Matrix units of different sites commute. -/
theorem matrixUnit_comm (h : x ≠ y) (k l p q : Fin n) :
    matrixUnit x k l * matrixUnit y p q = matrixUnit y p q * matrixUnit x k l :=
  (commute_matrixUnit h k l p q).eq

/-- Property. The element of two sites is the orthogonal projection onto the line of the vector
`∑ e_k ⊗ e_k`. -/
theorem entangledProjection_eq (h : x ≠ y) :
    entangledProjection x y = of (d := fun _ : V => n) {x, y} (Submodule.starProjection
      (ℂ ∙ ∑ k : Fin n, EuclideanSpace.single (fun _ : ({x, y} : Finset V) => k) (1 : ℂ))) :=
  entangledProjection_eq_starProjection h

/-- Degenerate case. The formula gives a scalar for equal sites. -/
theorem entangledProjection_self (x : V) :
    entangledProjection (n := n) x x = (n : ℂ)⁻¹ • 1 := by
  simp [entangledProjection, matrixUnit_mul, ← sum_matrixUnit (n := n) x]

/-- Property. The Jones projections satisfy the relations of Temperley and Lieb for the index
`n ^ 2`. -/
theorem jonesProjection_relations [NeZero n] (k : ℕ) :
    IsStarProjection (jonesProjection k : TensorPower n) ∧
      jonesProjection k * jonesProjection (k + 1) * jonesProjection k =
        ((n : ℂ) ^ 2)⁻¹ • (jonesProjection k : TensorPower n) ∧
      jonesProjection (k + 1) * jonesProjection k * jonesProjection (k + 1) =
        ((n : ℂ) ^ 2)⁻¹ • (jonesProjection (k + 1) : TensorPower n) ∧
      ∀ j, k + 2 ≤ j → jonesProjection k * jonesProjection j =
        (jonesProjection j * jonesProjection k : TensorPower n) :=
  ⟨isStarProjection_jonesProjection k, jonesProjection_mul_succ_mul k,
    jonesProjection_succ_mul_mul k, fun _ h => (commute_jonesProjection h).eq⟩

/-- Property. The Jones projection `e_k` lies in the algebra of the sites `k` and `k + 1`. -/
theorem jonesProjection_mem_supportedOn (k : ℕ) :
    (jonesProjection k : TensorPower n) ∈ supportedOn {k, k + 1} :=
  jonesProjection_mem k

/-- Property. The Jones projection `e_k` implements the conditional expectation from the algebra of
the first `k + 1` sites onto that of the first `k` sites. -/
theorem jonesProjection_mul_mul [NeZero n] (k : ℕ) {a : TensorPower n}
    (ha : a ∈ supportedOn (Finset.range (k + 1))) :
    jonesProjection k * a * jonesProjection k = condExp (Finset.range k) a * jonesProjection k :=
  jonesProjection_mul_mem_mul k ha

/-- Value. The expectation of a Jones projection onto the algebra of the preceding sites is the
inverse of the index. -/
theorem condExp_jonesProjection [NeZero n] (k : ℕ) :
    condExp (Finset.range (k + 1)) (jonesProjection k : TensorPower n) = ((n : ℂ) ^ 2)⁻¹ • 1 :=
  condExp_entangledProjection (by simp) (by simp)

/-- Value. For qubits a Jones projection has trace `1 / 4`. -/
theorem normalizedTrace_jonesProjection_two (k : ℕ) :
    normalizedTrace (jonesProjection k : TensorPower 2) = 1 / 4 := by
  rw [normalizedTrace_jonesProjection]
  norm_num

/-- Non-example. Neighbouring Jones projections do not commute, except if there is one level at each
site. -/
theorem jonesProjection_comm_iff [NeZero n] (k : ℕ) :
    jonesProjection k * jonesProjection (k + 1) =
      (jonesProjection (k + 1) * jonesProjection k : TensorPower n) ↔ n = 1 :=
  jonesProjection_mul_succ_comm_iff k

end Published3.JonesProjectionSanity
