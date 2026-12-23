/-
Tests for the positively ordered parallel arcs of the bigon.
-/
import Canon.Skein.Bigon.GeometricBasis
import Canon.Skein.Bigon.GeometricBasis.Sanity
import Canon.Skein.Bigon.Sanity
import Canon.StandardForms.BigonBases
import Mathlib.Algebra.Polynomial.Laurent

/-!
# Tests for the elements `β_{η, μ}`

The heights and the states of their ends, the values with at most two arcs, the links with the two
geometric bases of the library, and the difference from the elements with the reversed height
order.
-/



namespace StandardForms.BigonBases.Sanity

open Skein Skein.Bigon
open scoped Manifold
open Skein.BigonTest (arcs_mem_diagrams_iff arcs_fin_zero arcs_one_eq arcs_pair_neg_pos
  arcs_pair_eq_smul arcs_bb_notMem_positiveBasis)

variable (R : Type*) [CommRing R] (r : Rˣ) {n : ℕ}

/-- Link and value. `β_{η, μ}` is the class of a tangle whose left end at the height `k + 1 - n`
has the state `η k` and whose right end at the height `k` has the state `μ k`: both sequences
list the states by increasing height, and the higher left ends lie further down the edge. -/
theorem exists_tangle_ends (η μ : Fin n → ℤˣ) :
    ∃ T, positiveArcs R r η μ = StatedSkein.mk orientation R r T ∧ ∀ k : Fin n,
      ((((⟨0, Set.left_mem_Icc.2 zero_le_one⟩ : Set.Icc (0 : ℝ) 1), (n : ℝ) - 1 - ((k : ℕ) : ℝ)),
          ((k : ℕ) : ℝ) + 1 - (n : ℝ)) ∈ T.1.2 (η k)) ∧
        ((((⟨1, Set.right_mem_Icc.2 zero_le_one⟩ : Set.Icc (0 : ℝ) 1), ((k : ℕ) : ℝ)),
          ((k : ℕ) : ℝ)) ∈ T.1.2 (μ k)) :=
  ⟨geometricBasis.diagram η μ, rfl, fun k =>
    ⟨BigonGeometricBasisTest.left_end_mem_diagram_ends η μ k,
      (BigonGeometricBasisTest.mem_diagram_ends η μ _ _).2
        ⟨k, Or.inr ⟨rfl, rfl, rfl, by norm_num⟩⟩⟩⟩

/-- Link. The elements with weakly increasing sequences form the library's basis `B(o₊)`. -/
theorem range_monotone_eq_positiveBasis :
    {z | ∃ (n : ℕ) (η μ : Fin n → ℤˣ), Monotone η ∧ Monotone μ ∧ z = positiveArcs R r η μ} =
      positiveBasis R r := by
  ext z
  constructor
  · rintro ⟨n, η, μ, hη, hμ, rfl⟩
    exact ⟨_, ⟨n, _, μ, fun _ _ h => hη (Fin.rev_le_rev.2 h), hμ, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨n, η, μ, hη, hμ, rfl⟩, rfl⟩
    refine ⟨n, fun j => η j.rev, μ, fun _ _ h => hη (Fin.rev_le_rev.2 h), hμ, ?_⟩
    simp [positiveArcs, Fin.rev_rev]

/-- Link. Reversing the height order on the left edge and keeping the states gives the library's
canonical basis. -/
theorem range_reversed_eq_canonicalBasis :
    {z | ∃ (n : ℕ) (η μ : Fin n → ℤˣ), Monotone η ∧ Monotone μ ∧
      z = arcs R r (fun j => η j.rev) μ} = canonicalBasis R r := by
  ext z
  constructor
  · rintro ⟨n, η, μ, hη, hμ, rfl⟩
    exact ⟨_, ⟨n, _, μ, ⟨n, _, μ, fun _ _ h => hη (Fin.rev_le_rev.2 h), hμ, rfl⟩, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨n, η, μ, h, rfl⟩, rfl⟩
    obtain ⟨hη, hμ⟩ := (arcs_mem_diagrams_iff η μ).2.1 h
    refine ⟨n, fun j => η j.rev, μ, fun _ _ h => hη (Fin.rev_le_rev.2 h), hμ, ?_⟩
    simp [arcs, Fin.rev_rev]

/-- Value. With no arc the element is the unit. -/
theorem positiveArcs_zero (η μ : Fin 0 → ℤˣ) : positiveArcs R r η μ = 1 := by
  rw [← arcs_fin_zero R r η μ, positiveArcs, arcs]
  rw [arcs_zero (-1) _ μ, arcs_zero 1 η μ]

/-- Value. With one arc there is no height order to choose. -/
theorem positiveArcs_single (s t : ℤˣ) :
    positiveArcs R r ![s] ![t] = arcs R r ![s] ![t] := by
  rw [positiveArcs, arcs, ← arcs_one_eq (-1) 1 s t]
  congr 3
  funext j
  fin_cases j
  rfl

/-- Value. For two arcs with the states `-` below `+` in height on each edge, exchanging the
heights on the left gives `q⁻¹` times the element, plus the unit. -/
theorem arcs_eq_one_add_smul_positiveArcs :
    arcs R r ![-1, 1] ![-1, 1] =
      1 + (((r ^ 2)⁻¹ : Rˣ) : R) • positiveArcs R r ![-1, 1] ![-1, 1] := by
  have e : (fun j : Fin 2 => (![-1, 1] : Fin 2 → ℤˣ) j.rev) = ![1, -1] := by
    funext j
    fin_cases j <;> rfl
  rw [positiveArcs, e, arcs_pair_neg_pos R r (μ₀ := -1) (μ₁ := 1) (by decide),
    if_neg (by decide)]

/-- Value. For two arcs with equal states on the left edge the height exchange costs `q⁻¹`. -/
theorem arcs_eq_smul_positiveArcs (s : ℤˣ) (μ : Fin 2 → ℤˣ) :
    arcs R r ![s, s] μ = (((r ^ 2)⁻¹ : Rˣ) : R) • positiveArcs R r ![s, s] μ := by
  have e : (fun j : Fin 2 => (![s, s] : Fin 2 → ℤˣ) j.rev) = ![s, s] := by
    funext j
    fin_cases j <;> rfl
  rw [positiveArcs, e, arcs_pair_eq_smul]

/-- Value. For the states `-` below `+` by height on the left edge the element is `q⁻¹` times that
of two arcs with the reversed height order, in which the state `-` is on the upper arc. -/
theorem positiveArcs_eq_inv_smul_arcs (μ₀ μ₁ : ℤˣ) :
    positiveArcs R r ![-1, 1] ![μ₀, μ₁] =
      (((r ^ 2)⁻¹ : Rˣ) : R) • arcs R r ![1, -1] ![μ₀, μ₁] := by
  obtain ⟨φ, hφ⟩ := Bigon.exists_algEquiv_oqSL2 R r
  obtain ⟨Δ, hΔ⟩ := Bigon.exists_isCoproduct R r
  have e : (fun j : Fin 2 => (![-1, 1] : Fin 2 → ℤˣ) j.rev) = ![1, -1] := by
    funext j
    fin_cases j <;> rfl
  rw [positiveArcs, e, BigonTest.mk_arcs_neg_one_pair R r φ hφ Δ hΔ 1 (-1) μ₀ μ₁ (by decide),
    if_neg (by decide)]

/-- Non-example. For `q ≠ 1` an element with the positive height order is no element of the
canonical basis. -/
theorem positiveArcs_notMem_canonicalBasis (hq : ((r ^ 2 : Rˣ) : R) ≠ 1) :
    positiveArcs R r ![1, 1] ![-1, -1] ∉ canonicalBasis R r := by
  obtain ⟨φ, hφ⟩ := Bigon.exists_algEquiv_oqSL2 R r
  obtain ⟨Δ, hΔ⟩ := Bigon.exists_isCoproduct R r
  have e : (fun j : Fin 2 => (![1, 1] : Fin 2 → ℤˣ) j.rev) = ![1, 1] := by
    funext j
    fin_cases j <;> rfl
  rw [positiveArcs, e]
  exact (arcs_bb_notMem_positiveBasis R r φ hφ Δ hΔ hq).2

/-- Non-example. In particular it differs from the element with the reversed height order. -/
theorem positiveArcs_ne_arcs (hq : ((r ^ 2 : Rˣ) : R) ≠ 1) :
    positiveArcs R r ![1, 1] ![-1, -1] ≠ arcs R r ![1, 1] ![-1, -1] := fun h =>
  positiveArcs_notMem_canonicalBasis R r hq
    (h ▸ (BigonTest.mk_arcs_mem_basis R r (η := ![1, 1]) (μ := ![-1, -1])
      (fun i j _ => by fin_cases i <;> fin_cases j <;> decide)
      (fun i j _ => by fin_cases i <;> fin_cases j <;> decide)).1)

/-- Example. In `ℤ[q^{±1/2}]` we have `q ≠ 1`, so the two height orders differ there. -/
theorem positiveArcs_ne_arcs_laurent :
    let r := (LaurentPolynomial.isUnit_T (R := ℤ) 1).unit
    positiveArcs (LaurentPolynomial ℤ) r ![1, 1] ![-1, -1] ≠
      arcs (LaurentPolynomial ℤ) r ![1, 1] ![-1, -1] := by
  intro r
  refine positiveArcs_ne_arcs _ r fun h => ?_
  rw [Units.val_pow_eq_pow_val, IsUnit.unit_spec, LaurentPolynomial.T_pow,
    ← LaurentPolynomial.T_zero] at h
  have h' := congrArg (fun f : LaurentPolynomial ℤ => f.coeff 2) h
  simp only [LaurentPolynomial.T_apply] at h'
  norm_num at h'

end StandardForms.BigonBases.Sanity
