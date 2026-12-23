import Canon.Topology.Knot.Kontsevich.AssociatorFormula
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases

noncomputable section

open Filter Topology NoncommPowerSeries

namespace AssociatorFormulaSanity

/-- The unit monomial `1` is convergent (degenerate case). Catches a definition that drops the
unit clause and keeps only the remaining clause of the definition.
Catalogue: qt-def-convergent-divergent-monomial-in-the-drinfeld-associator-exp. -/
theorem isConvergentMonomial_one : IsConvergentMonomial 1 :=
  Or.inl rfl

/-- The monomial `A` is divergent. Catches a test of the first letter only, or an
⸢or⸣ in place of ⸢and⸣.
Catalogue: qt-def-convergent-divergent-monomial-in-the-drinfeld-associator-exp. -/
theorem not_isConvergentMonomial_A : ¬ IsConvergentMonomial (FreeMonoid.of 0) := by
  rintro (h | ⟨-, h⟩)
  · exact FreeMonoid.of_ne_one _ h
  · simp [FreeMonoid.toList_of] at h

/-- The monomial `B` is divergent. Catches a test of the last letter only.
Catalogue: qt-def-convergent-divergent-monomial-in-the-drinfeld-associator-exp. -/
theorem not_isConvergentMonomial_B : ¬ IsConvergentMonomial (FreeMonoid.of 1) := by
  rintro (h | ⟨h, -⟩)
  · exact FreeMonoid.of_ne_one _ h
  · simp [FreeMonoid.toList_of] at h

/-- The monomial `AB` is convergent. Catches `A = 1`, `B = 0` (letters swapped).
Catalogue: qt-def-convergent-divergent-monomial-in-the-drinfeld-associator-exp. -/
theorem isConvergentMonomial_AB : IsConvergentMonomial (FreeMonoid.of 0 * FreeMonoid.of 1) :=
  Or.inr ⟨rfl, rfl⟩

/-- Non-instance: `BA` is divergent. Catches a definition symmetric in the two ends, or with the
letters swapped.
Catalogue: qt-def-convergent-divergent-monomial-in-the-drinfeld-associator-exp. -/
theorem not_isConvergentMonomial_BA :
    ¬ IsConvergentMonomial (FreeMonoid.of 1 * FreeMonoid.of 0) := by
  rintro (h | ⟨h, -⟩)
  · simpa using congrArg FreeMonoid.length h
  · simp [FreeMonoid.toList_mul, FreeMonoid.toList_of] at h

/-- Degenerate case: the series `1` lies in `Â_conv`. Catches the hypothesis inverted (vanishing
on convergent monomials) and a unit monomial counted as divergent.
Catalogue: qt-def-the-subspaces-conv-and-div-of-convergent-and-divergent-monom. -/
theorem one_mem_convergentSubspace :
    (1 : FreeAlgebra.powerSeriesCompletion ℂ (Fin 2)) ∈ convergentSubspace := by
  intro w hw
  have hl : w.length ≠ 0 := fun h => hw (Or.inl (FreeMonoid.length_eq_zero.1 h))
  simp [PowerSeries.coeff_one, hl]

/-- The series `AB` lies in `Â_conv`. Catches the hypothesis inverted in `Â_conv`.
Catalogue: qt-def-the-subspaces-conv-and-div-of-convergent-and-divergent-monom. -/
theorem AB_mem_convergentSubspace :
    FreeAlgebra.toCompletion ℂ (Fin 2) (FreeAlgebra.ι ℂ 0 * FreeAlgebra.ι ℂ 1) ∈
      convergentSubspace := by
  classical
  intro w hw
  simp only [map_mul, Subalgebra.coe_mul, FreeAlgebra.toCompletion_ι,
    PowerSeries.monomial_mul_monomial, PowerSeries.coeff_monomial]
  split_ifs
  · simp only [FreeAlgebra.equivMonoidAlgebraFreeMonoid, AlgEquiv.ofAlgHom_apply, map_mul,
      FreeAlgebra.lift_ι_apply, MonoidAlgebra.of_apply, MonoidAlgebra.single_mul_single,
      MonoidAlgebra.coeff_single, mul_one]
    rw [Finsupp.single_apply, if_neg]
    rintro rfl
    exact hw isConvergentMonomial_AB
  · simp

/-- The series `A` lies in `Â_div`. Catches `Â_div` defined as a copy of `Â_conv`.
Catalogue: qt-def-the-subspaces-conv-and-div-of-convergent-and-divergent-monom. -/
theorem A_mem_divergentSubspace :
    FreeAlgebra.toCompletion ℂ (Fin 2) (FreeAlgebra.ι ℂ 0) ∈ divergentSubspace := by
  classical
  intro w hw
  simp only [FreeAlgebra.toCompletion_ι, PowerSeries.coeff_monomial]
  split_ifs
  · simp only [FreeAlgebra.equivMonoidAlgebraFreeMonoid, AlgEquiv.ofAlgHom_apply,
      FreeAlgebra.lift_ι_apply, MonoidAlgebra.of_apply, MonoidAlgebra.coeff_single]
    rw [Finsupp.single_apply, if_neg]
    rintro rfl
    exact not_isConvergentMonomial_A hw
  · simp

/-- Non-instance: `A ∉ Â_conv`. Catches a carrier that is all of `Â` (a vacuous condition).
Catalogue: qt-def-the-subspaces-conv-and-div-of-convergent-and-divergent-monom. -/
theorem A_notMem_convergentSubspace :
    FreeAlgebra.toCompletion ℂ (Fin 2) (FreeAlgebra.ι ℂ 0) ∉ convergentSubspace := by
  intro h
  have h0 := h (FreeMonoid.of 0) not_isConvergentMonomial_A
  simp [FreeAlgebra.equivMonoidAlgebraFreeMonoid, MonoidAlgebra.of_apply,
    MonoidAlgebra.coeff_single] at h0

/-- Non-instance: `1 ∉ Â_div` (the unit monomial is convergent). Catches a carrier that is all of
`Â` (a vacuous condition) and a unit monomial counted as divergent.
Catalogue: qt-def-the-subspaces-conv-and-div-of-convergent-and-divergent-monom. -/
theorem one_notMem_divergentSubspace :
    (1 : FreeAlgebra.powerSeriesCompletion ℂ (Fin 2)) ∉ divergentSubspace := by
  intro h
  have h1 := h 1 isConvergentMonomial_one
  simp [FreeAlgebra.equivMonoidAlgebraFreeMonoid, PowerSeries.coeff_one] at h1

section LieInstance

attribute [local instance 100] LieRing.ofAssociativeRing

/-- The representation `A ↦ E₀₀`, `B ↦ E₀₁` by upper triangular `2 × 2` matrices,
whose commutator Lie algebra is metabelian. -/
def triangularRep : FreeAlgebra ℂ (Fin 2) →ₐ[ℂ] Matrix (Fin 2) (Fin 2) ℂ :=
  FreeAlgebra.lift ℂ ![!![1, 0; 0, 0], !![0, 1; 0, 0]]

/-- Every `triangularRep x` is upper triangular. -/
theorem triangularRep_one_zero (x : FreeAlgebra ℂ (Fin 2)) : triangularRep x 1 0 = 0 := by
  induction x using FreeAlgebra.induction with
  | grade0 r => simp [Matrix.algebraMap_matrix_apply]
  | grade1 i => fin_cases i <;> simp [triangularRep]
  | mul a b ha hb => simp [Matrix.mul_apply, Fin.sum_univ_two, ha, hb]
  | add a b ha hb => simp [ha, hb]

/-- `[L, L]` goes to strictly upper triangular matrices. -/
theorem triangularRep_diag_of_mem {y : FreeLieAlgebra ℂ (Fin 2)}
    (hy : y ∈ LieAlgebra.derivedSeriesOfIdeal ℂ (FreeLieAlgebra ℂ (Fin 2)) 1 ⊤) :
    triangularRep (FreeLieAlgebra.lift ℂ (FreeAlgebra.ι ℂ) y) 0 0 = 0 ∧
      triangularRep (FreeLieAlgebra.lift ℂ (FreeAlgebra.ι ℂ) y) 1 1 = 0 := by
  rw [LieAlgebra.derivedSeriesOfIdeal_succ, LieAlgebra.derivedSeriesOfIdeal_zero] at hy
  have hy' : y ∈ (⁅(⊤ : LieIdeal ℂ (FreeLieAlgebra ℂ (Fin 2))), ⊤⁆ :
    LieIdeal ℂ (FreeLieAlgebra ℂ (Fin 2))).toSubmodule := hy
  rw [LieSubmodule.lieIdeal_oper_eq_linear_span] at hy'
  clear hy
  induction hy' using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨u, v, rfl⟩ := hx
    constructor <;>
    simp only [LieHom.map_lie, LieRing.of_associative_ring_bracket, map_sub, map_mul,
      Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_two, triangularRep_one_zero, mul_zero,
      zero_mul, add_zero, zero_add] <;> ring
  | zero => simp
  | add x z _ _ hx hz => simp [hx.1, hx.2, hz.1, hz.2]
  | smul c x _ hx => simp [hx.1, hx.2]

/-- `[[L, L], [L, L]]` goes to `0`. -/
theorem triangularRep_of_mem {y : FreeLieAlgebra ℂ (Fin 2)}
    (hy : y ∈ LieAlgebra.derivedSeries ℂ (FreeLieAlgebra ℂ (Fin 2)) 2) :
    triangularRep (FreeLieAlgebra.lift ℂ (FreeAlgebra.ι ℂ) y) = 0 := by
  rw [LieAlgebra.derivedSeries_def, LieAlgebra.derivedSeriesOfIdeal_succ] at hy
  have hy' : y ∈ (⁅LieAlgebra.derivedSeriesOfIdeal ℂ (FreeLieAlgebra ℂ (Fin 2)) 1 ⊤,
    LieAlgebra.derivedSeriesOfIdeal ℂ (FreeLieAlgebra ℂ (Fin 2)) 1 ⊤⁆ :
      LieIdeal ℂ (FreeLieAlgebra ℂ (Fin 2))).toSubmodule := hy
  rw [LieSubmodule.lieIdeal_oper_eq_linear_span] at hy'
  clear hy
  induction hy' using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨⟨u, hu⟩, ⟨v, hv⟩, rfl⟩ := hx
    obtain ⟨hu0, hu1⟩ := triangularRep_diag_of_mem hu
    obtain ⟨hv0, hv1⟩ := triangularRep_diag_of_mem hv
    ext i j
    fin_cases i <;> fin_cases j <;>
    simp [LieRing.of_associative_ring_bracket, Matrix.mul_apply, Fin.sum_univ_two,
      triangularRep_one_zero, hu0, hu1, hv0, hv1]
  | zero => simp
  | add x z _ _ hx hz => simp [hx, hz]
  | smul c x _ hx => simp [hx]

/-- Non-instance: `[A, [A, B]] ∉ L''` (it lies in `[L, L]` and in `[L, [L, L]]`, but not in
`[[L, L], [L, L]]`). Catches the first derived algebra or the lower central series in place
of the second derived algebra.
Catalogue: qt-def-the-second-commutant-l-of-the-free-lie-algebra-l. -/
theorem lie_A_lie_A_B_notMem_secondCommutant :
    ⁅FreeAlgebra.toCompletion ℂ (Fin 2) (FreeAlgebra.ι ℂ 0),
      ⁅FreeAlgebra.toCompletion ℂ (Fin 2) (FreeAlgebra.ι ℂ 0),
        FreeAlgebra.toCompletion ℂ (Fin 2) (FreeAlgebra.ι ℂ 1)⁆⁆ ∉
      FreeLieAlgebra.secondCommutant ℂ (Fin 2) := by
  intro h
  change ∀ n : ℕ, _ at h
  obtain ⟨y, hy, hyx⟩ := (LieSubalgebra.mem_map _ _ _).1 (h 3)
  have h0 := congrFun (congrFun (triangularRep_of_mem hy) 0) 1
  rw [hyx] at h0
  simp [LieRing.of_associative_ring_bracket, mul_sub, sub_mul, PowerSeries.monomial_mul_monomial,
    triangularRep] at h0

/-- `⁅[A, B], [A, [A, B]]⁆ ∈ L''` (degree 5, the lowest degree of `L''`). Catches a
carrier that is `⊥` or too small (a higher derived ideal, or membership demanded of the series
rather than degreewise), and brackets not read in the commutator Lie algebra.
Catalogue: qt-def-the-second-commutant-l-of-the-free-lie-algebra-l. -/
theorem lie_lie_A_B_lie_A_lie_A_B_mem_secondCommutant :
    ⁅⁅FreeAlgebra.toCompletion ℂ (Fin 2) (FreeAlgebra.ι ℂ 0),
        FreeAlgebra.toCompletion ℂ (Fin 2) (FreeAlgebra.ι ℂ 1)⁆,
      ⁅FreeAlgebra.toCompletion ℂ (Fin 2) (FreeAlgebra.ι ℂ 0),
        ⁅FreeAlgebra.toCompletion ℂ (Fin 2) (FreeAlgebra.ι ℂ 0),
          FreeAlgebra.toCompletion ℂ (Fin 2) (FreeAlgebra.ι ℂ 1)⁆⁆⁆ ∈
      FreeLieAlgebra.secondCommutant ℂ (Fin 2) := by
  set y : FreeLieAlgebra ℂ (Fin 2) :=
    ⁅⁅FreeLieAlgebra.of ℂ (0 : Fin 2), FreeLieAlgebra.of ℂ (1 : Fin 2)⁆,
      ⁅FreeLieAlgebra.of ℂ (0 : Fin 2), ⁅FreeLieAlgebra.of ℂ (0 : Fin 2),
        FreeLieAlgebra.of ℂ (1 : Fin 2)⁆⁆⁆ with hy_def
  have hy : y ∈ LieAlgebra.derivedSeries ℂ (FreeLieAlgebra ℂ (Fin 2)) 2 := by
    rw [hy_def, LieAlgebra.derivedSeries_def, LieAlgebra.derivedSeriesOfIdeal_succ]
    refine LieSubmodule.lie_mem_lie ?_ ?_
    · rw [LieAlgebra.derivedSeriesOfIdeal_succ, LieAlgebra.derivedSeriesOfIdeal_zero]
      exact LieSubmodule.lie_mem_lie (LieSubmodule.mem_top _) (LieSubmodule.mem_top _)
    · rw [LieAlgebra.derivedSeriesOfIdeal_succ, LieAlgebra.derivedSeriesOfIdeal_zero]
      exact LieSubmodule.lie_mem_lie (LieSubmodule.mem_top _) (LieSubmodule.mem_top _)
  intro n
  have hc : PowerSeries.coeff n ((⁅⁅FreeAlgebra.toCompletion ℂ (Fin 2) (FreeAlgebra.ι ℂ 0),
        FreeAlgebra.toCompletion ℂ (Fin 2) (FreeAlgebra.ι ℂ 1)⁆,
      ⁅FreeAlgebra.toCompletion ℂ (Fin 2) (FreeAlgebra.ι ℂ 0),
        ⁅FreeAlgebra.toCompletion ℂ (Fin 2) (FreeAlgebra.ι ℂ 0),
          FreeAlgebra.toCompletion ℂ (Fin 2) (FreeAlgebra.ι ℂ 1)⁆⁆⁆ :
        FreeAlgebra.powerSeriesCompletion ℂ (Fin 2)) : PowerSeries (FreeAlgebra ℂ (Fin 2))) =
      PowerSeries.coeff n
        (PowerSeries.monomial 5 (FreeLieAlgebra.lift ℂ (FreeAlgebra.ι ℂ) y)) := by
    simp only [hy_def, LieRing.of_associative_ring_bracket, LieHom.map_lie,
      FreeLieAlgebra.lift_of_apply, Subalgebra.coe_sub, Subalgebra.coe_mul,
      FreeAlgebra.toCompletion_ι, PowerSeries.monomial_mul_monomial, map_sub, mul_sub, sub_mul,
      mul_assoc, Nat.reduceAdd]
  rw [hc, PowerSeries.coeff_monomial]
  split_ifs
  · exact (LieSubalgebra.mem_map _ _ _).2 ⟨y, hy, rfl⟩
  · exact zero_mem _

/-- Characterisation: `L'' ≤ L`. Catches a carrier whose homogeneous parts are not Lie
elements (for instance the associative ideal generated by commutators).
Catalogue: qt-def-the-second-commutant-l-of-the-free-lie-algebra-l. -/
theorem secondCommutant_le_completion (R : Type*) [CommRing R] (X : Type*) :
    FreeLieAlgebra.secondCommutant R X ≤ FreeLieAlgebra.completion R X := by
  intro f hf
  rw [FreeLieAlgebra.mem_completion]
  intro n
  change ∀ n : ℕ, _ at hf
  obtain ⟨y, -, hy⟩ := (LieSubalgebra.mem_map _ _ _).1 (hf n)
  exact (LieHom.mem_range _ _).2 ⟨y, hy⟩

end LieInstance

/-- Characterisation: `j (β^p c α^q) = B^p c A^q`. Catches the opposite placement
(`A^q c B^p`) and `α`, `β` read as the inner and outer variable the wrong way round.
Catalogue: qt-def-the-regularization-map-f-on-chha-bii. -/
theorem sandwich_monomial (p q : ℕ) (c : FreeAlgebra ℂ (Fin 2)) :
    sandwich (Polynomial.monomial q (Polynomial.monomial p c)) =
      FreeAlgebra.ι ℂ 1 ^ p * c * FreeAlgebra.ι ℂ 0 ^ q := by
  simp [sandwich, Polynomial.sum_monomial_index]

/-- Degenerate case: `j` is the identity on constants, `j(c) = c`. Catches an off-by-one power
(`B^(p+1)`, `A^(q+1)`).
Catalogue: qt-def-the-regularization-map-f-on-chha-bii. -/
theorem sandwich_C_C (c : FreeAlgebra ℂ (Fin 2)) :
    sandwich (Polynomial.C (Polynomial.C c)) = c := by
  simp only [← Polynomial.monomial_zero_left, sandwich_monomial]
  simp

/-- `j` commutes with subtraction, derived from additivity (`map_sub` does not unify with
the subtraction of `(Â₀[β])[α]` that the ring lemmas produce). -/
theorem sandwich_sub (a b : Polynomial (Polynomial (FreeAlgebra ℂ (Fin 2)))) :
    sandwich (a - b) = sandwich a - sandwich b :=
  eq_sub_of_add_eq ((map_add sandwich _ _).symm.trans (congrArg sandwich (sub_add_cancel a b)))

/-- `f(B) = j(B - β) = B - B = 0`. Catches the sign of the shift flipped
(`Γ(A + α, B + β)`).
Catalogue: qt-def-the-regularization-map-f-on-chha-bii. -/
theorem regularization_B :
    regularization (PowerSeries.monomial 1 (FreeAlgebra.ι ℂ 1)) = 0 := by
  ext n
  simp only [regularization, LinearMap.coe_mk, AddHom.coe_mk, PowerSeries.coeff_mk,
    PowerSeries.coeff_monomial, map_zero]
  split_ifs
  · simp only [LinearMap.coe_comp, Function.comp_apply, AlgHom.toLinearMap_apply,
      FreeAlgebra.lift_ι_apply, Matrix.cons_val_one, Matrix.cons_val_zero,
      ← Polynomial.monomial_zero_left, ← Polynomial.monomial_one_one_eq_X, map_sub,
      sandwich_monomial]
    simp
  · exact map_zero _

/-- `f(A) = j(A - α) = A - A = 0`. Catches the sign of the shift flipped and `α` sent to `B`.
Catalogue: qt-def-the-regularization-map-f-on-chha-bii. -/
theorem regularization_A :
    regularization (PowerSeries.monomial 1 (FreeAlgebra.ι ℂ 0)) = 0 := by
  ext n
  simp only [regularization, LinearMap.coe_mk, AddHom.coe_mk, PowerSeries.coeff_mk,
    PowerSeries.coeff_monomial, map_zero]
  split_ifs
  · simp only [LinearMap.coe_comp, Function.comp_apply, AlgHom.toLinearMap_apply,
      FreeAlgebra.lift_ι_apply, Matrix.cons_val_zero]
    refine (sandwich.map_sub (Polynomial.monomial 0 (Polynomial.monomial 0 (FreeAlgebra.ι ℂ 0)))
      (Polynomial.monomial 1 (Polynomial.monomial 0 1))).trans ?_
    rw [sandwich_monomial, sandwich_monomial]
    simp
  · exact map_zero _

/-- Degenerate case: `f(1) = j(1) = 1`. Catches the zero map and an off-by-one degree shift.
Catalogue: qt-def-the-regularization-map-f-on-chha-bii. -/
theorem regularization_one : regularization 1 = 1 := by
  ext n
  simp only [regularization, LinearMap.coe_mk, AddHom.coe_mk, PowerSeries.coeff_mk,
    PowerSeries.coeff_one]
  split_ifs
  · rw [LinearMap.comp_apply, AlgHom.toLinearMap_apply, map_one]
    simpa using sandwich_monomial 0 0 1
  · exact map_zero _

/-- `f(AB) = j((A - α)(B - β)) = AB - BA - BA + BA = AB - BA`, since
`j(Aβ) = j(αB) = j(αβ) = BA`. Catches the zero map, the shift sign flipped, and `j` with the
opposite placement.
Catalogue: qt-def-the-regularization-map-f-on-chha-bii. -/
theorem regularization_AB :
    regularization (PowerSeries.monomial 2 (FreeAlgebra.ι ℂ 0 * FreeAlgebra.ι ℂ 1)) =
      PowerSeries.monomial 2
        (FreeAlgebra.ι ℂ 0 * FreeAlgebra.ι ℂ 1 - FreeAlgebra.ι ℂ 1 * FreeAlgebra.ι ℂ 0) := by
  ext n
  simp only [regularization, LinearMap.coe_mk, AddHom.coe_mk, PowerSeries.coeff_mk,
    PowerSeries.coeff_monomial]
  split_ifs
  · rw [LinearMap.comp_apply, AlgHom.toLinearMap_apply, map_mul, FreeAlgebra.lift_ι_apply,
      FreeAlgebra.lift_ι_apply]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Polynomial.C_sub]
    refine ((congrArg sandwich (sub_mul _ _ _)).trans (sandwich_sub _ _)).trans ?_
    refine (congrArg₂ (· - ·)
      ((congrArg sandwich (mul_sub _ _ _)).trans (sandwich_sub _ _))
      ((congrArg sandwich (mul_sub _ _ _)).trans (sandwich_sub _ _))).trans ?_
    rw [← Polynomial.C_mul, ← Polynomial.C_mul, ← Polynomial.C_mul,
      Polynomial.C_mul_X_eq_monomial, Polynomial.X_mul_C, Polynomial.C_mul_X_eq_monomial,
      Polynomial.X_mul_C, Polynomial.C_mul_X_eq_monomial, ← Polynomial.monomial_one_one_eq_X]
    simp only [← Polynomial.monomial_zero_left, sandwich_monomial]
    simp
  · exact map_zero _

/-- `η((1); (1)) = ζ(2)`. Catches `qᵢ` in place of `qᵢ + 1` and an extra `1` in each block.
Catalogue: qt-def-multi-index-notation-and-p-q-used-to-define-the-associator. -/
theorem eta_one_one : MultipleZeta.eta ![1] ![1] = multipleZeta [2] := by
  unfold MultipleZeta.eta
  rw [if_neg (by decide)]
  exact congrArg multipleZeta (by decide)

/-- `η((2); (1)) = ζ(1, 2)`: the block of `1`s precedes `q₁ + 1`. Catches the block placed
after its entry.
Catalogue: qt-def-multi-index-notation-and-p-q-used-to-define-the-associator. -/
theorem eta_two_one : MultipleZeta.eta ![2] ![1] = multipleZeta [1, 2] := by
  unfold MultipleZeta.eta
  rw [if_neg (by decide)]
  exact congrArg multipleZeta (by decide)

/-- Degenerate case: `η((0); (1)) = 0`. Catches a dropped zero-entry clause (which would give
`ζ(2)` by truncated subtraction).
Catalogue: qt-def-multi-index-notation-and-p-q-used-to-define-the-associator. -/
theorem eta_zero_one : MultipleZeta.eta ![0] ![1] = 0 := by
  unfold MultipleZeta.eta
  rw [if_pos (by decide)]

/-- CDM's `η((1, 2), (1, 1)) = ζ(3, 2)` (10.2.13.1). Catches reversal without the swap of `p` and
`q`, and the swap without reversal.
Catalogue: qt-not-the-quantity-p-q. -/
theorem etaRev_one_two : MultipleZeta.etaRev ![1, 2] ![1, 1] = multipleZeta [3, 2] := by
  unfold MultipleZeta.etaRev MultipleZeta.eta
  rw [if_neg (by decide)]
  exact congrArg multipleZeta (by decide)

/-- CDM's `η((1), (2)) = ζ(1, 2)`: `q` sets the block length. Catches `p` and `q` not swapped.
Catalogue: qt-not-the-quantity-p-q. -/
theorem etaRev_one_two' : MultipleZeta.etaRev ![1] ![2] = multipleZeta [1, 2] := by
  unfold MultipleZeta.etaRev MultipleZeta.eta
  rw [if_neg (by decide)]
  exact congrArg multipleZeta (by decide)

/-- Degenerate case: CDM's `η((1), (0)) = 0` (a zero entry in `q`). Catches a dropped zero-entry
clause (which would give `ζ(2)` by truncated subtraction, after the swap).
Catalogue: qt-not-the-quantity-p-q. -/
theorem etaRev_one_zero : MultipleZeta.etaRev ![1] ![0] = 0 := by
  unfold MultipleZeta.etaRev MultipleZeta.eta
  rw [if_pos (by decide)]

/-- `(A, B)^{((1), (1))} = AB`. Catches each block written `B^{qᵢ} A^{pᵢ}`.
Catalogue: qt-def-multi-index-notation-and-p-q-used-to-define-the-associator. -/
theorem multiIndexWord_one_one :
    multiIndexWord ![1] ![1] = FreeAlgebra.ι ℂ 0 * FreeAlgebra.ι ℂ 1 := by
  simp [multiIndexWord]

/-- `(A, B)^{((2, 0), (1, 1))} = A²B · B`. Catches the blocks in reverse order and `B^{qᵢ} A^{pᵢ}`.
Catalogue: qt-def-multi-index-notation-and-p-q-used-to-define-the-associator. -/
theorem multiIndexWord_two_zero :
    multiIndexWord ![2, 0] ![1, 1] =
      FreeAlgebra.ι ℂ 0 ^ 2 * FreeAlgebra.ι ℂ 1 * FreeAlgebra.ι ℂ 1 := by
  simp [multiIndexWord, List.ofFn_succ, mul_assoc]

/-- `((3, 2) choose (1, 2)) = 3`. Catches the binomials transposed (`qᵢ choose pᵢ`) and a sum in
place of the product.
Catalogue: qt-def-multi-index-notation-and-p-q-used-to-define-the-associator. -/
theorem multiIndexChoose_eq : multiIndexChoose ![3, 2] ![1, 2] = 3 := by
  simp [multiIndexChoose, Fin.prod_univ_two]

/-- Degenerate case: `(∅ choose ∅) = 1`. Catches a sum in place of the product.
Catalogue: qt-def-multi-index-notation-and-p-q-used-to-define-the-associator. -/
theorem multiIndexChoose_nil : multiIndexChoose ![] ![] = 1 := by
  simp [multiIndexChoose]

section LieInstance

attribute [local instance 100] LieRing.ofAssociativeRing

/-- `C^1_1 = [A, B]`. Catches exponents `k`, `l` in place of `k - 1`, `l - 1`, and `[B, A]`.
Catalogue: qt-not-shorthand-n-and-c-l-k-for-the-degree-7-log-associator-formul. -/
theorem iteratedAdBracket_one_one :
    ((FreeLieAlgebra.iteratedAdBracket 1 1 : FreeAlgebra.powerSeriesCompletion ℂ (Fin 2)) :
      PowerSeries (FreeAlgebra ℂ (Fin 2))) = PowerSeries.monomial 2
        (FreeAlgebra.ι ℂ 0 * FreeAlgebra.ι ℂ 1 - FreeAlgebra.ι ℂ 1 * FreeAlgebra.ι ℂ 0) := by
  simp [FreeLieAlgebra.iteratedAdBracket, LieRing.of_associative_ring_bracket,
    PowerSeries.monomial_mul_monomial]

/-- `C^2_1 = [A, [A, B]]`. Catches the roles of `ad_A` and `ad_B` (or of `l` and `k`) swapped.
Catalogue: qt-not-shorthand-n-and-c-l-k-for-the-degree-7-log-associator-formul. -/
theorem iteratedAdBracket_two_one :
    ((FreeLieAlgebra.iteratedAdBracket 2 1 : FreeAlgebra.powerSeriesCompletion ℂ (Fin 2)) :
      PowerSeries (FreeAlgebra ℂ (Fin 2))) = PowerSeries.monomial 3
        (FreeAlgebra.ι ℂ 0 * (FreeAlgebra.ι ℂ 0 * FreeAlgebra.ι ℂ 1 -
          FreeAlgebra.ι ℂ 1 * FreeAlgebra.ι ℂ 0) - (FreeAlgebra.ι ℂ 0 * FreeAlgebra.ι ℂ 1 -
          FreeAlgebra.ι ℂ 1 * FreeAlgebra.ι ℂ 0) * FreeAlgebra.ι ℂ 0) := by
  simp [FreeLieAlgebra.iteratedAdBracket, LieRing.of_associative_ring_bracket,
    PowerSeries.monomial_mul_monomial, mul_sub, sub_mul, mul_assoc]

end LieInstance

/-- `ε logᴺ ε → 0` as `ε → 0⁺`. -/
theorem tendsto_mul_log_pow (N : ℕ) :
    Tendsto (fun ε : ℝ => ε * Real.log ε ^ N) (𝓝[>] 0) (𝓝 0) := by
  rcases N with _ | N
  · simp only [pow_zero, mul_one]
    exact tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  · have h := (tendsto_log_mul_rpow_nhdsGT_zero
      (r := (((N + 1 : ℕ) : ℝ))⁻¹) (by positivity)).pow (N + 1)
    rw [zero_pow (by omega : N + 1 ≠ 0)] at h
    refine h.congr' (eventually_mem_nhdsWithin.mono fun ε hε => ?_)
    show (Real.log ε * ε ^ (((N + 1 : ℕ) : ℝ))⁻¹) ^ (N + 1) = ε * Real.log ε ^ (N + 1)
    rw [mul_pow, Real.rpow_inv_natCast_pow (n := N + 1) (le_of_lt hε) (by omega), mul_comm]

/-- `ε ∼ 0` as `ε → 0⁺` (in `ℂ`, with its one coordinate). Catches a scale `ε² logᴺ ε`, or `o`
in place of `O`.
Catalogue: qt-not-asymptotic-equivalence-as-0. -/
theorem eps_isEquivalentUpToEpsLog_zero :
    Asymptotics.IsEquivalentUpToEpsLog (fun _ : Unit => LinearMap.id) (fun ε : ℝ => (ε : ℂ))
      fun _ => 0 := by
  intro _
  refine ⟨0, Asymptotics.IsBigO.of_bound 1 (Eventually.of_forall fun ε => ?_)⟩
  simp

/-- Non-instance: the constant `1` is not `∼ 0`. Catches the factor `ε` dropped from the scale
(`O(logᴺ ε)`), and the limit taken at `∞`.
Catalogue: qt-not-asymptotic-equivalence-as-0. -/
theorem not_one_isEquivalentUpToEpsLog_zero :
    ¬ Asymptotics.IsEquivalentUpToEpsLog (fun _ : Unit => LinearMap.id) (fun _ : ℝ => (1 : ℂ))
      fun _ => 0 := by
  intro h
  obtain ⟨N, hN⟩ := h ()
  have := tendsto_nhds_unique (hN.trans_tendsto (tendsto_mul_log_pow N)) tendsto_const_nhds
  simp at this

/-- On the infinite-dimensional `ℕ → ℂ` with its coordinates, `x ε = (ε logⁿ ε)ₙ` is `∼ 0`: each
coordinate has its own `N`. Catches the relation tested against every linear functional (under
which this family is not `∼ 0`) and a single `N` for all coordinates.
Catalogue: qt-not-asymptotic-equivalence-as-0. -/
theorem eps_log_pow_isEquivalentUpToEpsLog_zero :
    Asymptotics.IsEquivalentUpToEpsLog (fun n : ℕ => LinearMap.proj (R := ℂ) (φ := fun _ => ℂ) n)
      (fun ε : ℝ => fun n : ℕ => ((ε * Real.log ε ^ n : ℝ) : ℂ)) fun _ => 0 := by
  intro n
  refine ⟨n, Asymptotics.IsBigO.of_bound 1 (Eventually.of_forall fun ε => ?_)⟩
  simp

end AssociatorFormulaSanity

end
