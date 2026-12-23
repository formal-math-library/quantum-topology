import Canon.Published2.SymmetricPowerStates
import Canon.Lemmas.Links2.QuantumSymmetricPower.Values
import Mathlib.LinearAlgebra.PiTensorProduct.Basis

/-!
# Tests of the states of a given weight

* In a tensor product of quantum symmetric powers, the tensor products of the monomials of the
  states of weight `μ` span the weight space of weight `μ`.
* The states are the matrices with the given row sums and column sums.
* There are two states of weight `(1, 1)` for two factors of degree one in two variables.
-/

namespace Published2.SymmetricPowerStatesSanity

open QuantumGroup QuantumSymmetricPower
open scoped TensorProduct

variable {k : Type*} [Field k] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The weight space of weight `μ`, the common eigenspace of the torus, is spanned by the states of
weight `μ`. -/
theorem mem_span_weightStates (q : kˣ) (hq : q ^ 2 ≠ 1) (h : ∀ m : ℤ, q ^ m = 1 → m = 0) (N : ℕ)
    (n : ι → ℕ) (μ : Fin N → ℕ) (x : ⨂[k] i, (Finset.finAntidiagonal N (n i) →₀ k)) :
    x ∈ Submodule.span k ((fun s : ∀ i, Finset.finAntidiagonal N (n i) =>
      ⨂ₜ[k] i, Finsupp.single (s i) (1 : k)) '' weightStates N n μ) ↔
    ∀ l : Fin N → ℤ, PiTensorProduct.map
      (fun i => rep q N (n i) hq (Uq.K k q (glLattice N) l)) x =
        ((q ^ ∑ j, l j * μ j : kˣ) : k) • x := by
  let b := Basis.piTensorProduct (R := k) fun i =>
    (Finsupp.basisSingleOne (ι := Finset.finAntidiagonal N (n i)) (R := k))
  let w : (∀ i, Finset.finAntidiagonal N (n i)) → Fin N → ℤ := fun s j => ∑ i, ((s i).1 j : ℤ)
  have hb : ⇑b = fun s => ⨂ₜ[k] i, Finsupp.single (s i) (1 : k) := funext fun s => by
    simp [b]
  have hT : ∀ l s, PiTensorProduct.map
      (fun i => rep q N (n i) hq (Uq.K k q (glLattice N) l)) (b s) =
        ((q ^ ∑ j, l j * w s j : kˣ) : k) • b s := fun l s => by
    have h1 : ∀ i, rep q N (n i) hq (Uq.K k q (glLattice N) l) (Finsupp.single (s i) 1) =
        ((q ^ ∑ j, l j * (s i).1 j : kˣ) : k) • Finsupp.single (s i) 1 := fun i => by
      rw [rep_K, torus_single, one_mul, Finsupp.smul_single, smul_eq_mul, mul_one]
    rw [hb, PiTensorProduct.map_tprod]
    simp only [h1]
    rw [MultilinearMap.map_smul_univ, ← Units.coe_prod]
    congr 2
    simp only [w, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact (map_sum (zmultiplesHom (Additive kˣ) (Additive.ofMul q)) _ _).symm
  have hc : ∀ l s, b.repr (PiTensorProduct.map
      (fun i => rep q N (n i) hq (Uq.K k q (glLattice N) l)) x) s =
        ((q ^ ∑ j, l j * w s j : kˣ) : k) * b.repr x s := fun l s => by
    refine LinearMap.congr_fun (f := (b.coord s).comp (PiTensorProduct.map fun i =>
      rep q N (n i) hq (Uq.K k q (glLattice N) l))) (g := ((q ^ ∑ j, l j * w s j : kˣ) : k) •
        b.coord s) (b.ext fun t => ?_) x
    rw [LinearMap.comp_apply, hT, map_smul, LinearMap.smul_apply]
    rcases eq_or_ne t s with rfl | hts
    · rfl
    · simp [hts]
  rw [← hb, b.mem_span_image]
  constructor
  · intro hx l
    refine b.repr.injective (Finsupp.ext fun s => ?_)
    rw [hc, map_smul, Finsupp.smul_apply, smul_eq_mul]
    by_cases hs : b.repr x s = 0
    · rw [hs, mul_zero, mul_zero]
    · have hs' := hx (Finsupp.mem_support_iff.2 hs)
      rw [weightStates, Finset.mem_coe, Finset.mem_filter] at hs'
      simp [w, ← hs'.2]
  · intro hx s hs
    rw [Finset.mem_coe, Finsupp.mem_support_iff] at hs
    rw [weightStates, Finset.mem_coe, Finset.mem_filter]
    refine ⟨Finset.mem_univ _, funext fun j => ?_⟩
    have h1 := congrArg (fun y => b.repr y s) (hx (Pi.single j 1))
    simp only [hc, map_smul, Finsupp.smul_apply, smul_eq_mul] at h1
    have h2 := Units.ext (mul_right_cancel₀ hs h1)
    have h3 := h (w s j - μ j) (by
      rw [zpow_sub, mul_inv_eq_one]
      simpa [Pi.single_apply] using h2)
    simp only [w] at h3
    rw [Finset.sum_apply]
    exact_mod_cast sub_eq_zero.1 h3

/-- The states are the matrices of natural numbers with the row sums `n` and the column sums `μ`. -/
theorem exists_mem_weightStates_iff {N : ℕ} {n : ι → ℕ} {μ : Fin N → ℕ} (A : ι → Fin N → ℕ) :
    (∃ s ∈ weightStates N n μ, ∀ i, (s i : Fin N → ℕ) = A i) ↔
      (∀ i, ∑ j, A i j = n i) ∧ ∀ j, ∑ i, A i j = μ j := by
  simp only [weightStates, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨s, rfl, h⟩
    refine ⟨fun i => ?_, fun j => ?_⟩
    · rw [← h]
      exact Finset.mem_finAntidiagonal.1 (s i).2
    · simp [h]
  · rintro ⟨h1, h2⟩
    refine ⟨fun i => ⟨A i, Finset.mem_finAntidiagonal.2 (h1 i)⟩, funext fun j => ?_, fun _ => rfl⟩
    rw [Finset.sum_apply]
    exact h2 j

/-- There are no states if the sum of the entries of the weight is not the total degree. -/
theorem weightStates_eq_empty {N : ℕ} {n : ι → ℕ} {μ : Fin N → ℕ} (h : ∑ j, μ j ≠ ∑ i, n i) :
    weightStates N n μ = ∅ := by
  refine Finset.eq_empty_of_forall_notMem fun s hs => h ?_
  obtain ⟨h1, h2⟩ := (exists_mem_weightStates_iff fun i => (s i).1).1 ⟨s, hs, fun _ => rfl⟩
  simp only [← h1, ← h2]
  exact Finset.sum_comm

/-- Two factors of degree one in two variables: the states of weight `(1, 1)` are `x_1 ⊗ x_2` and
`x_2 ⊗ x_1`. -/
theorem card_weightStates_two : (weightStates 2 ![1, 1] ![1, 1]).card = 2 := by decide

end Published2.SymmetricPowerStatesSanity
