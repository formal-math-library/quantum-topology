import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.IntegralCore.Braided
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.IntegralCore.Lattice
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.IntegralDual.HalfExchange

/-!
# The mixed integral form

The lattice `U` of Habiro and Lê, Section 8.7, between Lusztig's integral form and De
Concini–Procesi's: the span over `ℤ[v, v⁻¹]` of the monomials `F^(m) K_γ (q; q)_n E^(n)` with
divided powers below and scaled ones above, and its tensor powers over the legs.

## Main definitions

* `Canon.FormalQuantumGroup.mixedMonomial`, `mixedLattice`: the monomials and their span.
* `Canon.FormalQuantumGroup.mixedPower`: the tensor powers of the lattice.

## Main statements

* `Canon.FormalQuantumGroup.IsStandardData.K_mul_mem_mixedLattice`,
  `mul_positiveHalf_mem_mixedLattice`: it is stable under the `K` and under `V⁺` on the right.
* `Canon.FormalQuantumGroup.legTensor_mem_mixedPower`: tensors of elements of the lattice.
-/

noncomputable section

open scoped LaurentPolynomial
open LaurentPolynomial (T)

namespace Canon.FormalQuantumGroup

open NegativeHalf (halfScale)

/-- Indices `(m, γ, n)` of the monomials `F^(m) K_γ (q; q)_n E^(n)`. -/
abbrev MixedIndex {I : Type*} (w : List I) : Type _ :=
  (Fin w.length → ℕ) × (I →₀ ℤ) × (Fin w.length → ℕ)

variable {I : Type*} [Fintype I] [DecidableEq I] (D : CartanDatum I) (d : I → ℂˣ) (w : List I)

/-- The monomial `F^(m) K_m K_γ (q; q)_n E^(n)`; as `γ` runs over the root lattice so does the
exponent of `K`. -/
def mixedMonomial (J : MixedIndex w) : FormalQuantumGroup D.a d :=
  pbwMonomial D d w J.1 0 0 * K D.a d J.2.1 *
    formalParameterHom (halfScale D J.2.2) • pbwMonomial D d w 0 0 J.2.2

/-- The mixed lattice `U`, spanned over `ℤ[v, v⁻¹]` by the monomials. -/
def mixedLattice : Submodule ↥formalParameterHom.range (FormalQuantumGroup D.a d) :=
  Submodule.span _ (Set.range (mixedMonomial D d w))

/-- The tensor power `Uₙ` of the mixed lattice, without tails, in a completed tensor power. -/
def mixedPower (n : ℕ) : Submodule ↥parameterHom.range (RootPower D.a d n) :=
  parameterSpan fun J : Fin n → MixedIndex w ↦
    legTensor D.a d n fun i ↦ rootLeg D.a d 0 (mixedMonomial D d w (J i))

variable {D d w}

/-- The monomials lie in the lattice. -/
theorem mixedMonomial_mem (J : MixedIndex w) : mixedMonomial D d w J ∈ mixedLattice D d w :=
  Submodule.subset_span ⟨J, rfl⟩

/-- The `K γ` lie in the mixed lattice. -/
theorem K_mem_mixedLattice (γ : I →₀ ℤ) : K D.a d γ ∈ mixedLattice D d w :=
  Submodule.subset_span ⟨(0, γ, 0), by
    simp only [mixedMonomial, formalParameterHom_halfScale_zero, pbwMonomial_zero, one_smul,
      one_mul, mul_one]⟩

/-- The unit lies in the mixed lattice. -/
theorem one_mem_mixedLattice : (1 : FormalQuantumGroup D.a d) ∈ mixedLattice D d w := by
  simpa using K_mem_mixedLattice (D := D) (d := d) (w := w) 0

/-- The monomials `F^(m) K_m` lie in the mixed lattice. -/
theorem pbwMonomial_mem_mixedLattice (m : Fin w.length → ℕ) :
    pbwMonomial D d w m 0 0 ∈ mixedLattice D d w :=
  Submodule.subset_span ⟨(m, 0, 0), by
    simp only [mixedMonomial, formalParameterHom_halfScale_zero, pbwMonomial_zero, K_zero_eq_one,
      one_smul, mul_one]⟩

/-- `V⁺` lies in the mixed lattice. -/
theorem positiveHalf_le_mixedLattice : positiveHalf D d w ≤ mixedLattice D d w :=
  Submodule.span_le.2 <| by
    rintro _ ⟨n, rfl⟩
    exact Submodule.subset_span ⟨(0, 0, n), by
      simp only [mixedMonomial, pbwMonomial_zero, K_zero_eq_one, one_mul]⟩

/-- The mixed lattice lies in the integral form. -/
theorem IsStandardData.mem_integralForm_of_mem_mixedLattice (h : IsStandardData D d w)
    {x : FormalQuantumGroup D.a d} (hx : x ∈ mixedLattice D d w) : x ∈ integralForm D.a d := by
  have hm := fun m n : Fin w.length → ℕ ↦
    pbwMonomial_zero_mem_integralForm (d := d) h.isFiniteType h.coe_scaling m n
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨J, rfl⟩ := hy
    exact mul_mem (mul_mem (hm J.1 0) (K_mem_integralForm _))
      (formalParameterHom_smul_mem_integralForm _ (hm 0 J.2.2))
  | zero => exact zero_mem _
  | add y z _ _ hy hz => exact add_mem hy hz
  | smul r y _ hy =>
    obtain ⟨_, c, rfl⟩ := r
    exact formalParameterHom_smul_mem_integralForm c hy

/-- Passing `K γ` over `F^(m) K_m` gives a power of `v`. -/
theorem IsStandardData.K_mul_pbwMonomial (h : IsStandardData D d w) (γ : I →₀ ℤ)
    (m : Fin w.length → ℕ) :
    K D.a d γ * pbwMonomial D d w m 0 0 =
      formalParameterHom (T (-D.form γ (∑ r, m r • D.wordRoot w r))) •
        (pbwMonomial D d w m 0 0 * K D.a d γ) := by
  apply h.toLaurent_injective
  rw [toLaurent_smul, map_mul, map_mul, ← genericHom_pbwDividedF h.coe_scaling,
    ← genericHom_K h.coe_scaling γ, ← map_mul, ← map_mul]
  rw [show algebraMap (PowerSeries ℂ) (LaurentSeries ℂ) (formalParameterHom
      (T (-D.form γ (∑ r, m r • D.wordRoot w r)))) = _ from
    (genericScalar_integralLaurentHom (k := ℂ) _).symm, ← genericHom_smul]
  congr 1
  rw [← mul_assoc, QuantumGroup.K_mul_pbwDividedF h.isFiniteType h.isLongestWord.1,
    integralLaurentHom_T, smul_mul_assoc, mul_assoc, mul_assoc, QuantumGroup.K_mul_K,
    QuantumGroup.K_mul_K, add_comm γ]

/-- The mixed lattice is stable under the `K` on the left. -/
theorem IsStandardData.K_mul_mem_mixedLattice (h : IsStandardData D d w) (γ : I →₀ ℤ)
    {x : FormalQuantumGroup D.a d} (hx : x ∈ mixedLattice D d w) :
    K D.a d γ * x ∈ mixedLattice D d w := by
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨J, rfl⟩ := hy
    rw [mixedMonomial, ← mul_assoc, ← mul_assoc, h.K_mul_pbwMonomial, smul_mul_assoc,
      smul_mul_assoc, mul_assoc (pbwMonomial D d w J.1 0 0), K_mul_K]
    exact Submodule.smul_mem _ (⟨_, _, rfl⟩ : ↥formalParameterHom.range)
      (mixedMonomial_mem (J.1, γ + J.2.1, J.2.2))
  | zero => rw [mul_zero]; exact zero_mem _
  | add y z _ _ hy hz => rw [mul_add]; exact add_mem hy hz
  | smul r y _ hy => rw [Subring.smul_def, mul_smul_comm]; exact Submodule.smul_mem _ r hy

/-- The mixed lattice is stable under `V⁺` on the right. -/
theorem IsStandardData.mul_positiveHalf_mem_mixedLattice (h : IsStandardData D d w)
    {x y : FormalQuantumGroup D.a d} (hx : x ∈ mixedLattice D d w) (hy : y ∈ positiveHalf D d w) :
    x * y ∈ mixedLattice D d w := by
  induction hx using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨J, rfl⟩ := hu
    have he := h.mul_mem_positiveHalf (Submodule.subset_span ⟨J.2.2, rfl⟩) hy
    rw [mixedMonomial, mul_assoc (pbwMonomial D d w J.1 0 0 * _)]
    generalize formalParameterHom (halfScale D J.2.2) • pbwMonomial D d w 0 0 J.2.2 * y = e at he ⊢
    induction he using Submodule.span_induction with
    | mem e he =>
      obtain ⟨n, rfl⟩ := he
      exact mixedMonomial_mem (J.1, J.2.1, n)
    | zero => rw [mul_zero]; exact zero_mem _
    | add a b _ _ ha hb => rw [mul_add]; exact add_mem ha hb
    | smul r a _ ha => rw [Subring.smul_def, mul_smul_comm]; exact Submodule.smul_mem _ r ha
  | zero => rw [zero_mul]; exact zero_mem _
  | add a b _ _ ha hb => rw [add_mul]; exact add_mem ha hb
  | smul r a _ ha => rw [Subring.smul_def, smul_mul_assoc]; exact Submodule.smul_mem _ r ha

/-- Tensors over the legs of elements of the mixed lattice lie in its power. -/
theorem legTensor_mem_mixedPower {n : ℕ} {x : Fin n → FormalQuantumGroup D.a d}
    (hx : ∀ i, x i ∈ mixedLattice D d w) :
    (legTensor D.a d n fun i ↦ rootLeg D.a d 0 (x i)) ∈ mixedPower D d w n :=
  multilinearMap_mem_span (legTensor D.a d n) _
    (fun _ J ↦ rootLeg D.a d 0 (mixedMonomial D d w J))
    fun i ↦ rootLeg_mem_parameterSpan (f := mixedMonomial D d w) (hx i)

/-- The unit lies in the powers. -/
theorem one_mem_mixedPower (n : ℕ) : (1 : RootPower D.a d n) ∈ mixedPower D d w n := by
  have h := legTensor_mem_mixedPower (n := n) (x := fun _ ↦ (1 : FormalQuantumGroup D.a d))
    fun _ ↦ one_mem_mixedLattice (w := w)
  simpa [legTensor_apply] using h

end Canon.FormalQuantumGroup

end
