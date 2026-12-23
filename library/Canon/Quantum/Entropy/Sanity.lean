import Canon.Quantum.Entropy
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus

/-!
# Tests for the reduced state and the von Neumann entropy

The entropy of a diagonal matrix is the Shannon entropy of its diagonal and is unchanged by a
unitary change of basis, which determines it on Hermitian matrices. The values on a pure state, on
the maximally mixed state and on a distribution `1/3, 2/3` are computed. The reduced state has the
entries of a partial trace of `|ψ⟩⟨ψ|`, is Hermitian with trace `‖ψ‖²`, has entropy `0` on a product
basis state and `log 2` on one half of a Bell pair.
-/

namespace Quantum.EntropyTest

open Real (negMulLog)

section Entropy

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- On a Hermitian matrix the entropy is read off the roots of the characteristic polynomial. -/
theorem vonNeumannEntropy_eq_roots {ρ : Matrix n n ℂ} (h : ρ.IsHermitian) :
    vonNeumannEntropy ρ = (ρ.charpoly.roots.map fun z => negMulLog z.re).sum := by
  rw [vonNeumannEntropy, dif_pos h, h.roots_charpoly_eq_eigenvalues, Multiset.map_map]
  rfl

/-- On a diagonal matrix it is the Shannon entropy of the diagonal. -/
theorem vonNeumannEntropy_diagonal (p : n → ℝ) :
    vonNeumannEntropy (Matrix.diagonal fun i => (p i : ℂ)) = ∑ i, negMulLog (p i) := by
  rw [vonNeumannEntropy_eq_roots (Matrix.isHermitian_diagonal_of_self_adjoint _
    (funext fun i => Complex.conj_ofReal (p i))), Matrix.charpoly_diagonal,
    Polynomial.roots_prod _ _ (Finset.prod_ne_zero_iff.2 fun i _ => Polynomial.X_sub_C_ne_zero _)]
  simp [Polynomial.roots_X_sub_C, Multiset.bind_singleton, Multiset.map_map, Finset.sum_map_val]

open scoped ComplexOrder in
/-- On a density matrix it is `-Tr (ρ log ρ)`, with the logarithm of the functional calculus. -/
theorem vonNeumannEntropy_eq_neg_trace {ρ : Matrix n n ℂ} (h : ρ.PosSemidef) (_ : ρ.trace = 1) :
    vonNeumannEntropy ρ = -(ρ * h.1.cfc Real.log).trace.re := by
  have e : ρ * h.1.cfc Real.log = Unitary.conjStarAlgAut ℂ _ h.1.eigenvectorUnitary
      (Matrix.diagonal (RCLike.ofReal ∘ h.1.eigenvalues) *
        Matrix.diagonal (RCLike.ofReal ∘ Real.log ∘ h.1.eigenvalues)) := by
    rw [map_mul, ← h.1.spectral_theorem, Matrix.IsHermitian.cfc]
  rw [vonNeumannEntropy_eq_roots h.1, h.1.roots_charpoly_eq_eigenvalues, Multiset.map_map, e,
    Unitary.conjStarAlgAut_apply, Matrix.trace_mul_cycle, Unitary.coe_star_mul_self, one_mul,
    Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal, Complex.re_sum, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ => by simp [negMulLog]

/-- It is unchanged by a unitary change of basis. -/
theorem vonNeumannEntropy_conj {ρ : Matrix n n ℂ} (h : ρ.IsHermitian)
    (U : Matrix.unitaryGroup n ℂ) :
    vonNeumannEntropy ((U : Matrix n n ℂ) * ρ * star (U : Matrix n n ℂ)) = vonNeumannEntropy ρ := by
  have h' : ((U : Matrix n n ℂ) * ρ * star (U : Matrix n n ℂ)).IsHermitian :=
    Matrix.isHermitian_mul_mul_conjTranspose _ h
  rw [vonNeumannEntropy_eq_roots h', vonNeumannEntropy_eq_roots h]
  have hc : ((U : Matrix n n ℂ) * ρ * star (U : Matrix n n ℂ)).charpoly = ρ.charpoly := by
    rw [Matrix.charpoly_mul_comm, ← mul_assoc, Unitary.coe_star_mul_self, one_mul]
  rw [hc]

/-- The maximally mixed state on `d` levels has entropy `log d`. -/
theorem vonNeumannEntropy_maximallyMixed [Nonempty n] :
    vonNeumannEntropy (Matrix.diagonal fun _ : n => (((Fintype.card n : ℝ)⁻¹ : ℝ) : ℂ)) =
      Real.log (Fintype.card n) := by
  rw [vonNeumannEntropy_diagonal]
  simp [negMulLog, Real.log_inv]

/-- A pure state has entropy `0`. -/
theorem vonNeumannEntropy_pure (i : n) :
    vonNeumannEntropy (Matrix.diagonal fun j => (((if j = i then 1 else 0 : ℝ)) : ℂ)) = 0 := by
  rw [vonNeumannEntropy_diagonal]
  exact Finset.sum_eq_zero fun j _ => by split <;> simp

/-- The natural logarithm: the weights `1/3, 2/3` have entropy `log 3 - 2/3 log 2`. -/
theorem vonNeumannEntropy_third :
    vonNeumannEntropy (Matrix.diagonal fun i : Fin 2 => ((![1/3, 2/3] i : ℝ) : ℂ)) =
      Real.log 3 - 2/3 * Real.log 2 := by
  rw [vonNeumannEntropy_diagonal, Fin.sum_univ_two]
  simp [negMulLog, Real.log_div]
  ring

/-- Outside the domain: the Hermitian matrix `diag(2, -2)`, which is not a density matrix, has
the value `0`, its two terms `-2 log 2` and `2 log |-2|` cancelling. -/
theorem vonNeumannEntropy_not_density :
    vonNeumannEntropy (Matrix.diagonal fun i : Fin 2 => ((![2, -2] i : ℝ) : ℂ)) = 0 := by
  rw [vonNeumannEntropy_diagonal, Fin.sum_univ_two]
  simp [negMulLog, Real.log_neg_eq_log]

/-- Outside the domain: a matrix that is not Hermitian has the value `0`. -/
theorem vonNeumannEntropy_of_not_isHermitian :
    vonNeumannEntropy (!![1, 1; 0, 1] : Matrix (Fin 2) (Fin 2) ℂ) = 0 := by
  rw [vonNeumannEntropy, dif_neg]
  intro h
  have := congrFun (congrFun h 0) 1
  simp [Matrix.conjTranspose_apply] at this

end Entropy

section Reduced

variable {X : Type*} [Fintype X] [DecidableEq X] {L : X → Type*} [∀ x, Fintype (L x)]
  [∀ x, DecidableEq (L x)]

/-- The entries are `∑ z, ψ (a, z) * conj (ψ (b, z))`, over configurations `z` outside. -/
theorem reducedState_apply (A : Finset X) (ψ : EuclideanSpace ℂ (∀ x, L x))
    (a b : ∀ i : A, L i) :
    reducedState A ψ a b = ∑ z : ∀ i : {x // x ∉ A}, L i,
      ψ ((Equiv.piEquivPiSubtypeProd (· ∈ A) L).symm (a, z)) *
        star (ψ ((Equiv.piEquivPiSubtypeProd (· ∈ A) L).symm (b, z))) := by
  have h : (Matrix.toEuclideanCLM (𝕜 := ℂ)).symm (InnerProductSpace.rankOne ℂ ψ ψ) =
      Matrix.vecMulVec ψ.ofLp (star ψ.ofLp) := by
    rw [StarAlgEquiv.symm_apply_eq]
    ext v i
    simp [Matrix.vecMulVec, Matrix.mulVec, dotProduct, PiLp.inner_apply, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => by ring
  simp [reducedState, partialTraceOut, h, Matrix.vecMulVec_apply]

/-- The reduced state is Hermitian. -/
theorem isHermitian_reducedState (A : Finset X) (ψ : EuclideanSpace ℂ (∀ x, L x)) :
    (reducedState A ψ).IsHermitian := by
  ext a b
  simp [Matrix.conjTranspose_apply, reducedState_apply, mul_comm]

/-- Its trace is `‖ψ‖²`, hence `1` for a unit vector. -/
theorem trace_reducedState (A : Finset X) (ψ : EuclideanSpace ℂ (∀ x, L x)) :
    (reducedState A ψ).trace = ((‖ψ‖ ^ 2 : ℝ) : ℂ) := by
  simp only [Matrix.trace, Matrix.diag_apply, reducedState_apply, EuclideanSpace.norm_sq_eq,
    ← Complex.normSq_eq_norm_sq, Complex.ofReal_sum, ← Complex.mul_conj, Complex.star_def]
  rw [← Fintype.sum_prod_type']
  exact (Equiv.piEquivPiSubtypeProd (· ∈ A) L).symm.sum_comp
    fun x => ψ x * (starRingEnd ℂ) (ψ x)

/-- A product basis state restricts to a pure state. -/
theorem reducedState_single (A : Finset X) (x : ∀ x, L x) :
    reducedState A (EuclideanSpace.single x (1 : ℂ)) =
      Matrix.diagonal fun a => ((if a = fun i : A => x i then 1 else 0 : ℝ) : ℂ) := by
  ext a b
  rw [reducedState_apply]
  let e := Equiv.piEquivPiSubtypeProd (· ∈ A) L
  have he : ∀ a z, e.symm (a, z) = x ↔
      a = (fun i : A => x i) ∧ z = fun i : {y // y ∉ A} => x i := fun a z => by
    rw [Equiv.symm_apply_eq]; exact Prod.ext_iff
  by_cases ha : a = fun i : A => x i <;> by_cases hb : b = fun i : A => x i <;>
    simp [ha, hb, Matrix.diagonal_apply, PiLp.single_apply, e, he]
  exact Ne.symm hb

/-- A product basis state is not entangled. -/
theorem vonNeumannEntropy_reducedState_single (A : Finset X) (x : ∀ x, L x) :
    vonNeumannEntropy (reducedState A (EuclideanSpace.single x (1 : ℂ))) = 0 := by
  rw [reducedState_single, vonNeumannEntropy_pure]

/-- A phase between the two basis states of a qubit is kept, not conjugated. -/
theorem reducedState_phase :
    reducedState (Finset.univ : Finset (Fin 1))
        (EuclideanSpace.single (fun _ => (0 : Fin 2)) (1 : ℂ) +
          EuclideanSpace.single (fun _ => (1 : Fin 2)) Complex.I)
        (fun _ => 1) (fun _ => 0) = Complex.I := by
  rw [reducedState_apply]
  simp [Equiv.piEquivPiSubtypeProd, funext_iff]

/-- Half a Bell pair is maximally mixed, with entropy `log 2`. -/
theorem vonNeumannEntropy_bell :
    vonNeumannEntropy (reducedState ({0} : Finset (Fin 2))
      (((Real.sqrt 2)⁻¹ : ℂ) • (EuclideanSpace.single (fun _ => (0 : Fin 2)) (1 : ℂ) +
        EuclideanSpace.single (fun _ => (1 : Fin 2)) (1 : ℂ)))) = Real.log 2 := by
  have hu : Unique {x : Fin 2 // x ∉ ({0} : Finset (Fin 2))} :=
    ⟨⟨⟨1, by simp⟩⟩, fun i => Subtype.ext (by have := i.2; revert this; fin_cases i <;> simp)⟩
  have hc : Fintype.card (∀ _ : ({0} : Finset (Fin 2)), Fin 2) = 2 := by simp
  have h : reducedState ({0} : Finset (Fin 2))
      (((Real.sqrt 2)⁻¹ : ℂ) • (EuclideanSpace.single (fun _ => (0 : Fin 2)) (1 : ℂ) +
        EuclideanSpace.single (fun _ => (1 : Fin 2)) (1 : ℂ))) =
      Matrix.diagonal fun _ : (∀ _ : ({0} : Finset (Fin 2)), Fin 2) =>
        (((Fintype.card (∀ _ : ({0} : Finset (Fin 2)), Fin 2) : ℝ)⁻¹ : ℝ) : ℂ) := by
    have hs : (((Real.sqrt 2 : ℝ) : ℂ))⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ = 2⁻¹ := by
      rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
      norm_num
    ext a b
    obtain ⟨p, rfl⟩ : ∃ p : Fin 2, a = fun _ => p :=
      ⟨a ⟨0, by simp⟩, funext fun i => congrArg a (Subtype.ext (Finset.mem_singleton.mp i.2))⟩
    obtain ⟨q, rfl⟩ : ∃ q : Fin 2, b = fun _ => q :=
      ⟨b ⟨0, by simp⟩, funext fun i => congrArg b (Subtype.ext (Finset.mem_singleton.mp i.2))⟩
    rw [reducedState_apply,
      ← (Equiv.funUnique {x : Fin 2 // x ∉ ({0} : Finset (Fin 2))} (Fin 2)).symm.sum_comp, hc]
    fin_cases p <;> fin_cases q <;>
      simp [Equiv.piEquivPiSubtypeProd, funext_iff, hs]
  rw [h, vonNeumannEntropy_maximallyMixed, hc]
  norm_num

end Reduced

end Quantum.EntropyTest
