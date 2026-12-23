/-
Tests for the unitary group of the sum of a Heisenberg pair.
-/
import Canon.Analysis.InnerProductSpace.EssentiallySelfAdjoint.Sanity
import Canon.Published3.Analysis.HeisenbergSum

/-!
# Tests for the unitary group of the sum of a Heisenberg pair

* The sum of the two operators is essentially self-adjoint.  At the vectors `x` of both domains the
  group has the derivative `i (P x + X x)`, and it is the only unitary group with this derivative.
* By the relation of Weyl the group is the product `exp (i c² / 4π) exp (i c X) exp (i c P)`.  The
  product in the other order has the opposite phase, and the product without a phase is another
  family.
* With either member of the pair the group forms a Heisenberg pair again.
* For momentum and position it acts on a function by a translation and a phase.
-/

namespace Published3.HeisenbergSumSanity

open Complex MeasureTheory
open scoped Real LinearPMap

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {P X : ℝ → H →L[ℂ] H}

/-- The sum of a Heisenberg pair generates a unitary group. -/
theorem unitaryGroup_heisenbergSum (h : IsHeisenbergPair P X) : UnitaryGroup (heisenbergSum h) :=
  (existsUnique_heisenbergSum h).choose_spec.1.1

/-- The generator of the group is the closure of the sum. -/
theorem generator_heisenbergSum (h : IsHeisenbergPair P X) :
    UnitaryGroup.generator (heisenbergSum h) =
      (UnitaryGroup.generator P + UnitaryGroup.generator X).closure :=
  (existsUnique_heisenbergSum h).choose_spec.1.2

/-- The sum of a Heisenberg pair is essentially self-adjoint. -/
theorem isEssentiallySelfAdjoint_add (h : IsHeisenbergPair P X) :
    (UnitaryGroup.generator P + UnitaryGroup.generator X).IsEssentiallySelfAdjoint := by
  refine ⟨(closure_add_generator h).1, ?_⟩
  rw [← generator_heisenbergSum h]
  exact (unitaryGroup_heisenbergSum h).isSelfAdjoint_generator'

/-- At a vector `x` of both domains the group has the derivative `i (P x + X x)`. -/
theorem hasDerivAt_heisenbergSum (h : IsHeisenbergPair P X)
    (x : (UnitaryGroup.generator P + UnitaryGroup.generator X).domain) :
    HasDerivAt (fun c => heisenbergSum h c (x : H))
      (I • (UnitaryGroup.generator P + UnitaryGroup.generator X) x) 0 := by
  rw [← UnitaryGroup.mem_graph_generator, generator_heisenbergSum]
  exact LinearPMap.le_graph_of_le (LinearPMap.le_closure _) (LinearPMap.mem_graph _ x)

/-- The group is the only unitary group with the derivative `i (P x + X x)` at the vectors `x` of
both domains. -/
theorem eq_heisenbergSum (h : IsHeisenbergPair P X) {S : ℝ → H →L[ℂ] H} (hS : UnitaryGroup S)
    (hd : ∀ x : (UnitaryGroup.generator P + UnitaryGroup.generator X).domain,
      HasDerivAt (fun c => S c (x : H))
        (I • (UnitaryGroup.generator P + UnitaryGroup.generator X) x) 0) :
    S = heisenbergSum h := by
  refine hS.eq_of_generator_eq (unitaryGroup_heisenbergSum h) ?_
  rw [generator_heisenbergSum]
  refine LinearPMap.EssentiallySelfAdjointSanity.eq_closure_of_le (isEssentiallySelfAdjoint_add h)
    hS.isSelfAdjoint_generator' (LinearPMap.le_of_le_graph ?_)
  rintro ⟨x, z⟩ hz
  obtain ⟨y, rfl, rfl⟩ := (LinearPMap.mem_graph_iff _).1 hz
  exact (UnitaryGroup.mem_graph_generator _ _).2 (hd y)

/-- **The group as a product**: by the relation of Weyl `exp (i c (P + X))` is
`exp (i c² / 4π) exp (i c X) exp (i c P)`. -/
theorem heisenbergSum_apply (h : IsHeisenbergPair P X) (c : ℝ) :
    heisenbergSum h c = exp (((c ^ 2 / (4 * π) : ℝ) : ℂ) * I) • (X c * P c) :=
  congrFun ((existsUnique_heisenbergSum h).unique (existsUnique_heisenbergSum h).choose_spec.1
    ⟨unitaryGroup_weylProduct h, (closure_add_generator h).2.symm⟩) c

/-- The product in the other order has the opposite phase. -/
theorem heisenbergSum_apply' (h : IsHeisenbergPair P X) (c : ℝ) :
    heisenbergSum h c = exp (((-(c ^ 2 / (4 * π)) : ℝ) : ℂ) * I) • (P c * X c) := by
  rw [heisenbergSum_apply, weylProduct_eq h]

/-- At `c = 2π` the phase is `-1`. -/
theorem heisenbergSum_two_pi (h : IsHeisenbergPair P X) :
    heisenbergSum h (2 * π) = -(X (2 * π) * P (2 * π)) := by
  rw [heisenbergSum_apply, show (2 * π) ^ 2 / (4 * π) = π by field_simp; norm_num, exp_pi_mul_I,
    neg_one_smul]

/-- On a space other than zero the product without the phase is another family. -/
theorem heisenbergSum_ne_mul [Nontrivial H] (h : IsHeisenbergPair P X) :
    heisenbergSum h ≠ fun c => X c * P c := by
  intro he
  obtain ⟨v, hv⟩ := exists_ne (0 : H)
  have : IsAddTorsionFree H := .of_isTorsionFree ℂ H
  have h1 := DFunLike.congr_fun ((heisenbergSum_two_pi h).symm.trans (congrFun he (2 * π))) v
  refine hv (norm_eq_zero.1 ?_)
  rw [← h.fst.norm_map (2 * π) v, ← h.snd.norm_map (2 * π), norm_eq_zero]
  exact self_eq_neg.1 h1.symm

/-- The operators `P` and `P + X` form a Heisenberg pair, and so do `P + X` and `X`. -/
theorem isHeisenbergPair_heisenbergSum (h : IsHeisenbergPair P X) :
    IsHeisenbergPair P (heisenbergSum h) ∧ IsHeisenbergPair (heisenbergSum h) X := by
  refine ⟨⟨h.fst, unitaryGroup_heisenbergSum h, fun s t => ?_⟩,
    ⟨unitaryGroup_heisenbergSum h, h.snd, fun s t => ?_⟩⟩
  · rw [heisenbergSum_apply, mul_smul_comm, ← mul_assoc, h.weyl, smul_mul_assoc, smul_mul_assoc,
      mul_assoc, mul_assoc, ← h.fst.map_add, ← h.fst.map_add, add_comm s t, smul_comm]
  · rw [heisenbergSum_apply, smul_mul_assoc, mul_smul_comm, mul_assoc, h.weyl, mul_smul_comm,
      ← mul_assoc, ← mul_assoc, ← h.snd.map_add, ← h.snd.map_add, add_comm s t, smul_comm]

/-- **Momentum and position**: on `L²(ℝ^I)` the group of `p + q` is given by
`f ↦ exp (i (c x + c² / 4π)) f (x + c / 2π)` in the chosen variable. -/
theorem heisenbergSum_momentum_position {I : Type*} [Fintype I] [DecidableEq I] (i : I) (c : ℝ)
    (f : Schrodinger.L2 I) :
    heisenbergSum (isHeisenbergPair_momentum_position i) c f =ᵐ[volume]
      fun x => exp (((c * x i + c ^ 2 / (4 * π) : ℝ) : ℂ) * Complex.I) *
        f (x + Pi.single i (c / (2 * π))) := by
  rw [heisenbergSum_apply, smul_apply, mul_apply_eq_comp]
  filter_upwards [Lp.coeFn_smul (exp (((c ^ 2 / (4 * π) : ℝ) : ℂ) * Complex.I))
      (Schrodinger.positionGroup i c (Schrodinger.momentumGroup i c f)),
    Schrodinger.coeFn_phase ⟨fun x => c * x i, by fun_prop⟩ (Schrodinger.momentumGroup i c f),
    Schrodinger.coeFn_translation (Pi.single i (c / (2 * π))) f] with x h1 h2 h3
  rw [h1, Pi.smul_apply, smul_eq_mul, show (Schrodinger.positionGroup i c
    (Schrodinger.momentumGroup i c f) : (I → ℝ) → ℂ) x = _ from h2,
    show (Schrodinger.momentumGroup i c f : (I → ℝ) → ℂ) x = _ from h3, ← mul_assoc, ← exp_add]
  congr 2
  simp only [ContinuousMap.coe_mk]
  push_cast
  ring

end Published3.HeisenbergSumSanity
