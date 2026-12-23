import Canon.Published.Quantum.MeasurementProbability
import Canon.Quantum.Entropy.Sanity
import Canon.Anyon.MeasurementOnly.Measurement

/-!
# Tests for measurements in the computational basis

* for a unit vector the value is a probability measure on the bit strings
  (`measurementProbability_nonneg`, `measurementProbability_univ`, `measurementProbability_union`);
* a basis state gives its own bits with certainty (`measurementProbability_single`);
* the probabilities for fewer qubits are the marginals (`measurementProbability_of_subset`);
* they are the sums of the diagonal entries of the reduced density matrix
  (`measurementProbability_eq_sum_reducedState`), and the Born rule `⟨ψ, P ψ⟩` for the projection
  `P` to the basis states with outcome in `S` (`measurementProbability_eq_outcomeProbability`);
* values for the states `(3 |0⟩ + 4i |1⟩) / 5` and `(3 |0⟩ + 4 |1⟩) / 5` of one qubit
  (`measurementProbability_one`, `measurementProbability_total`);
* values for a Bell pair: each bit is `0` with probability `1 / 2`, and the two bits never differ
  (`measurementProbability_bell_fst`, `measurementProbability_bell_ne`).
-/

namespace Published.Quantum

open _root_.Quantum

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Probabilities are not negative. -/
theorem measurementProbability_nonneg (A : Finset ι) (S : Set (A → ZMod 2)) (ψ : QubitSpace ι) :
    0 ≤ measurementProbability A S ψ :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- Some outcome occurs: for a unit vector the total probability is `1`. -/
theorem measurementProbability_univ (A : Finset ι) {ψ : QubitSpace ι} (h : ‖ψ‖ = 1) :
    measurementProbability A Set.univ ψ = 1 := by
  have h2 := EuclideanSpace.norm_sq_eq ψ
  rw [h, one_pow] at h2
  simp [measurementProbability, ← h2]

/-- The probabilities of disjoint sets of outcomes add up. -/
theorem measurementProbability_union (A : Finset ι) {S T : Set (A → ZMod 2)} (h : Disjoint S T)
    (ψ : QubitSpace ι) :
    measurementProbability A (S ∪ T) ψ =
      measurementProbability A S ψ + measurementProbability A T ψ := by
  classical
  simp only [measurementProbability, Finset.sum_filter, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases hS : (fun i : A => x i) ∈ S
  · simp [hS, Set.disjoint_left.1 h hS]
  · simp [hS]

/-- A basis state gives its own bits with certainty. -/
theorem measurementProbability_single (A : Finset ι) (S : Set (A → ZMod 2))
    [DecidablePred (· ∈ S)] (x : ι → ZMod 2) :
    measurementProbability A S (EuclideanSpace.single x 1) =
      if (fun i : A => x i) ∈ S then 1 else 0 := by
  classical
  rw [measurementProbability, Finset.sum_filter, Finset.sum_eq_single x]
  · simp
  · intro y _ hy
    simp [hy]
  · simp

/-- Measuring fewer qubits gives the marginal distribution. -/
theorem measurementProbability_of_subset {A B : Finset ι} (h : A ⊆ B) (S : Set (A → ZMod 2))
    (ψ : QubitSpace ι) :
    measurementProbability A S ψ =
      measurementProbability B ((fun (y : B → ZMod 2) (i : A) => y ⟨i, h i.2⟩) ⁻¹' S) ψ :=
  rfl

/-- The probabilities are the sums of diagonal entries of the reduced density matrix. -/
theorem measurementProbability_eq_sum_reducedState (A : Finset ι) (S : Finset (A → ZMod 2))
    (ψ : QubitSpace ι) :
    (measurementProbability A S ψ : ℂ) =
      ∑ a ∈ S, (reducedState A ψ : Matrix (A → ZMod 2) (A → ZMod 2) ℂ) a a := by
  classical
  rw [measurementProbability, Finset.sum_filter,
    ← (Equiv.piEquivPiSubtypeProd (· ∈ A) fun _ => ZMod 2).symm.sum_comp, Fintype.sum_prod_type,
    ← Fintype.sum_ite_mem S]
  push_cast
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases ha : a ∈ S
  · simp [ha, EntropyTest.reducedState_apply, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  · simp [ha]

/-- The **Born rule**: the value is `⟨ψ, P ψ⟩` for the projection `P` that keeps the coefficients
of the basis states with outcome in `S`. -/
theorem measurementProbability_eq_outcomeProbability (A : Finset ι) (S : Set (A → ZMod 2))
    [DecidablePred (· ∈ S)] (ψ : QubitSpace ι) :
    measurementProbability A S ψ =
      Anyon.outcomeProbability (fun v w : QubitSpace ι => inner ℂ v w)
        (fun v => WithLp.toLp 2 fun x => if (fun i : A => x i) ∈ S then v x else 0) ψ := by
  classical
  rw [measurementProbability, Finset.sum_filter, Anyon.outcomeProbability, PiLp.inner_apply,
    Complex.re_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases h : (fun i : A => x i) ∈ S
  · simp [h, ← Complex.ofReal_pow]
  · simp [h]

/-- In the state `(3 |0⟩ + 4i |1⟩) / 5` of one qubit the outcome `1` has probability `16 / 25`. -/
theorem measurementProbability_one :
    measurementProbability (Finset.univ : Finset (Fin 1)) {fun _ => 1}
      (EuclideanSpace.single 0 (3 / 5) + EuclideanSpace.single 1 (4 / 5 * Complex.I)) =
        16 / 25 := by
  classical
  rw [measurementProbability, Finset.sum_filter, Finset.sum_eq_single 1]
  · simp
    norm_num
  · intro x _ hx
    have : ¬ (fun i : (Finset.univ : Finset (Fin 1)) => x i) = fun _ => 1 := fun h =>
      hx (funext fun i => congrFun h ⟨i, Finset.mem_univ i⟩)
    simp [this]
  · simp

/-- In the state `(3 |0⟩ + 4 |1⟩) / 5` of one qubit some outcome occurs. -/
theorem measurementProbability_total :
    measurementProbability (Finset.univ : Finset (Fin 1)) Set.univ
      (EuclideanSpace.single 0 (3 / 5) + EuclideanSpace.single 1 (4 / 5)) = 1 := by
  refine measurementProbability_univ _ ?_
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, EuclideanSpace.norm_sq_eq,
    Fintype.sum_eq_add 0 1 zero_ne_one fun x hx => by simp [hx.1, hx.2]]
  simp
  norm_num

/-- The Bell pair `(|00⟩ + |11⟩) / √2`. -/
noncomputable def bellPair : QubitSpace (Fin 2) :=
  ((√2 : ℝ)⁻¹ : ℂ) • (EuclideanSpace.single 0 1 + EuclideanSpace.single 1 1)

/-- Each bit of a Bell pair is `0` with probability `1 / 2`. -/
theorem measurementProbability_bell_fst :
    measurementProbability {0} {fun _ => 0} bellPair = 1 / 2 := by
  classical
  rw [measurementProbability, Finset.sum_filter, Finset.sum_eq_single 0]
  · simp [bellPair]
  · intro x _ hx
    by_cases h1 : x = 1
    · simp [h1, funext_iff]
    · simp [bellPair, hx, h1]
  · simp

/-- The two bits of a Bell pair never differ. -/
theorem measurementProbability_bell_ne :
    measurementProbability Finset.univ {y | y ⟨0, by simp⟩ ≠ y ⟨1, by simp⟩} bellPair = 0 := by
  classical
  refine Finset.sum_eq_zero fun x hx => ?_
  have h0 : x ≠ 0 := by
    rintro rfl
    simp at hx
  have h1 : x ≠ 1 := by
    rintro rfl
    simp at hx
  simp [bellPair, h0, h1]

end Published.Quantum
