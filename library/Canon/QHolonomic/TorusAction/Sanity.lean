import Canon.QHolonomic.TorusAction
import Canon.QHolonomic.QTorusAlgebra
import Canon.Lemmas.SharedLemmasB.LatticeRecursionIdeals
import Canon.Lemmas.QHolonomic.CharacteristicVarietyRecurrence
import Canon.Lemmas.QHolonomic.RecurrenceGenerators
import Canon.Lemmas.Skein.QuantumTorusRankTwo
import Mathlib.Algebra.Module.Torsion.Basic

/-!
# Tests for the action of the quantum torus on discrete functions and for recurrence ideals

* Values of `QHolonomic.torusAction`: the shift `L`, the multiplication `M` by `t ^ (2 * n)`,
  their inverses, a general generator `e (a, b)`, polynomials in `M`, the relation `L M = t² M L`
  between the operators, faithfulness of the action when `t` is not a root of unity and its
  failure at `t = -1`, and numerical values over `ℚ` at `t = 2`.
* `QHolonomic.recurrenceIdeal`: membership, agreement with `Ideal.torsionOf`, the zero function,
  transport along an operator, geometric sequences and the operator `L - c`, the function supported
  at `0` and `M - 1`, the first-order recurrence of the quantum integers (the unknot), the
  second-order recurrence of the trefoil, which with the values at `0` and `1` determines the
  function, polynomials in `M` alone annihilating no function with infinitely many nonzero values,
  a function whose recurrence ideal is zero; operators that do not annihilate, among them the
  trefoil operator on the trefoil function with the sign `(-1) ^ (n - 1)`, and the failure of the
  right ideal property.
* Agreement with the `q`-torus algebra `QHolonomic.QTorusAlgebra` in one variable and its action,
  and with the recursion ideal `QHolonomic.latticeRecursionIdeal` of the `q`-Weyl algebra.
-/

namespace QHolonomic

open Polynomial Skein

section Values

variable {R : Type*} [CommRing R]

/-- The generator `e (a, b)` sends `f` to `n ↦ t ^ (2 * b * n + a * b) * f (n + a)`. -/
theorem torusAction_e_apply (t : Rˣ) (a b : ℤ) (f : ℤ → R) (n : ℤ) :
    torusAction t (QuantumTorus.e t detForm (a, b)) f n =
      ((t ^ (2 * b * n + a * b) : Rˣ) : R) * f (n + a) :=
  torusAction_e t (a, b) f n

/-- The generator `L = e (1, 0)` is the shift: `(L f)(n) = f (n + 1)`. -/
theorem torusAction_shift_apply (t : Rˣ) (f : ℤ → R) (n : ℤ) :
    torusAction t (QuantumTorus.e t detForm (1, 0)) f n = f (n + 1) :=
  torusAction_L t f n

/-- The generator `M = e (0, 1)` multiplies by `t ^ (2 * n)`: `(M f)(n) = t ^ (2 * n) * f n`. -/
theorem torusAction_scale_apply (t : Rˣ) (f : ℤ → R) (n : ℤ) :
    torusAction t (QuantumTorus.e t detForm (0, 1)) f n = ((t ^ (2 * n) : Rˣ) : R) * f n :=
  torusAction_M t f n

/-- The inverse of `L` shifts back: `(L⁻¹ f)(n) = f (n - 1)`. -/
theorem torusAction_shift_inv_apply (t : Rˣ) (f : ℤ → R) (n : ℤ) :
    torusAction t (QuantumTorus.e t detForm (-1, 0)) f n = f (n - 1) := by
  rw [torusAction_e]
  simp [sub_eq_add_neg]

/-- The inverse of `M` divides by `t ^ (2 * n)`: `(M⁻¹ f)(n) = t ^ (-(2 * n)) * f n`. -/
theorem torusAction_scale_inv_apply (t : Rˣ) (f : ℤ → R) (n : ℤ) :
    torusAction t (QuantumTorus.e t detForm (0, -1)) f n = ((t ^ (-(2 * n)) : Rˣ) : R) * f n := by
  rw [torusAction_e]
  simp

/-- As operators on functions, `L M = t² M L`. -/
theorem torusAction_shift_mul_scale (t : Rˣ) :
    torusAction t (QuantumTorus.e t detForm (1, 0)) *
        torusAction t (QuantumTorus.e t detForm (0, 1)) =
      ((t ^ 2 : Rˣ) : R) • (torusAction t (QuantumTorus.e t detForm (0, 1)) *
        torusAction t (QuantumTorus.e t detForm (1, 0))) := by
  apply LinearMap.ext
  intro f
  funext n
  rw [LinearMap.smul_apply, Pi.smul_apply, Module.End.mul_apply, Module.End.mul_apply,
    torusAction_L, torusAction_M, torusAction_M, torusAction_L, smul_eq_mul, ← mul_assoc,
    ← Units.val_mul, ← zpow_natCast t 2, ← zpow_add]
  congr 3
  push_cast
  ring

/-- A polynomial `s` in `M` acts by multiplication by its values at the points `t ^ (2 * n)`. -/
theorem torusAction_aeval_scale_apply (t : Rˣ) (s : R[X]) (f : ℤ → R) (n : ℤ) :
    torusAction t (Polynomial.aeval (QuantumTorus.e t detForm (0, 1)) s) f n =
      s.eval ((t ^ (2 * n) : Rˣ) : R) * f n :=
  torusAction_opM t s f n

/-- The action is faithful when `t` is not a root of unity: an operator that sends every function
to `0` is `0`, so the operators `L^±1` and `M^±1` generate a copy of the quantum torus. -/
theorem torusAction_injective [IsDomain R] (t : Rˣ) (ht : ∀ k : ℤ, t ^ k = 1 → k = 0) :
    Function.Injective (torusAction t) := by
  rw [injective_iff_map_eq_zero]
  intro P hP
  set c := (QuantumTorus.basis t detForm).repr P with hc
  have hsum : ∀ (f : ℤ → R) (n : ℤ),
      (c.sum fun p r => r * (((t ^ (2 * p.2 * n + p.1 * p.2) : Rˣ) : R) * f (n + p.1))) = 0 := by
    intro f n
    have h := congrFun (LinearMap.congr_fun hP f) n
    rw [← (QuantumTorus.basis t detForm).linearCombination_repr P,
      Finsupp.linearCombination_apply, map_finsuppSum, Finsupp.sum, LinearMap.sum_apply,
      Finset.sum_apply] at h
    simpa only [Finsupp.sum, map_smul, LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul,
      QuantumTorus.basis_apply, torusAction_e, LinearMap.zero_apply, Pi.zero_apply] using h
  have hrow : ∀ a n : ℤ,
      ((c.curry a).sum fun b r => r * ((t ^ (2 * b * n + a * b) : Rˣ) : R)) = 0 := by
    intro a n
    have h := hsum (Pi.single (n + a) 1) n
    rw [← Finsupp.sum_curry_index c (fun a' b r => r * (((t ^ (2 * b * n + a' * b) : Rˣ) : R) *
      (Pi.single (n + a) (1 : R) : ℤ → R) (n + a'))), Finsupp.sum, Finset.sum_eq_single a] at h
    · simpa using h
    · intro a' _ ha'
      have hne : n + a' ≠ n + a := fun h => ha' (add_left_cancel h)
      simp [Pi.single_eq_of_ne hne]
    · intro ha
      rw [Finsupp.notMem_support_iff.mp ha, Finsupp.sum_zero_index]
  have hli : LinearIndependent R (fun b : ℤ =>
      ((Units.coeHom R).comp (zpowersHom Rˣ (t ^ (2 * b))) : Multiplicative ℤ → R)) :=
    (linearIndependent_monoidHom (Multiplicative ℤ) R).comp
      (fun b : ℤ => (Units.coeHom R).comp (zpowersHom Rˣ (t ^ (2 * b)))) (by
        intro b b' h
        have h1 := DFunLike.congr_fun h (Multiplicative.ofAdd 1)
        simp only [MonoidHom.comp_apply, zpowersHom_apply, toAdd_ofAdd, zpow_one,
          Units.coeHom_apply] at h1
        have h2 : t ^ (2 * b - 2 * b') = 1 := by
          rw [zpow_sub, Units.ext h1, mul_inv_cancel]
        have := ht _ h2
        omega)
  have hc0 : ∀ a b : ℤ, c (a, b) = 0 := by
    intro a b
    by_contra hne
    have hb : b ∈ (c.curry a).support := by
      rw [Finsupp.mem_support_iff, Finsupp.curry_apply]
      exact hne
    have hzero := (linearIndependent_iff'.mp hli) (c.curry a).support
      (fun b => c.curry a b * ((t ^ (a * b) : Rˣ) : R)) (by
        funext m
        have h := hrow a (Multiplicative.toAdd m)
        rw [Finsupp.sum] at h
        rw [Finset.sum_apply, Pi.zero_apply, ← h]
        refine Finset.sum_congr rfl fun b _ => ?_
        simp only [Pi.smul_apply, smul_eq_mul, MonoidHom.comp_apply, zpowersHom_apply,
          Units.coeHom_apply]
        rw [mul_assoc, ← Units.val_mul, ← zpow_mul, ← zpow_add]
        congr 3
        ring) b hb
    rw [Finsupp.curry_apply] at hzero
    exact hne ((Units.mul_left_eq_zero _).mp hzero)
  have hzero : c = 0 := Finsupp.ext fun ⟨a, b⟩ => hc0 a b
  exact (QuantumTorus.basis t detForm).repr.map_eq_zero_iff.mp hzero

/-- At the root of unity `t = -1` the action is not faithful: `M` acts as the identity, because
`(-1) ^ (2 * n) = 1`, although `M ≠ 1` in the quantum torus. -/
theorem torusAction_neg_one_not_injective [Nontrivial R] :
    ¬ Function.Injective (torusAction (-1 : Rˣ)) := by
  intro h
  have h1 : torusAction (-1 : Rˣ) (QuantumTorus.e (-1 : Rˣ) detForm (0, 1)) =
      torusAction (-1 : Rˣ) 1 := by
    apply LinearMap.ext
    intro f
    funext n
    rw [torusAction_M, map_one, Module.End.one_apply, zpow_mul, zpow_ofNat, neg_one_sq, one_zpow,
      Units.val_one, one_mul]
  have h2 := h h1
  rw [← QuantumTorus.e_zero (q := (-1 : Rˣ)) (ω := detForm)] at h2
  have h3 := QuantumTorus.e_injective h2
  simp at h3

end Values

section RecurrenceIdeal

variable {R : Type*} [CommRing R]

/-- An operator lies in the recurrence ideal of `f` exactly when it annihilates `f`. -/
theorem mem_recurrenceIdeal_iff (t : Rˣ) (f : ℤ → R) (P : QuantumTorus R t detForm) :
    P ∈ recurrenceIdeal t f ↔ ∀ n : ℤ, torusAction t P f n = 0 := by
  rw [mem_recurrenceIdeal]
  exact funext_iff

/-- The recurrence ideal of `f` is `Ideal.torsionOf` at `f`, the functions being a module over the
quantum torus through its action. -/
theorem recurrenceIdeal_eq_torsionOf (t : Rˣ) (f : ℤ → R) :
    letI := Module.compHom (ℤ → R) (torusAction t).toRingHom
    recurrenceIdeal t f = Ideal.torsionOf (QuantumTorus R t detForm) (ℤ → R) f :=
  rfl

/-- The recurrence ideal is the whole quantum torus exactly for the zero function. -/
theorem recurrenceIdeal_eq_top_iff (t : Rˣ) (f : ℤ → R) : recurrenceIdeal t f = ⊤ ↔ f = 0 := by
  constructor
  · intro h
    have h1 : (1 : QuantumTorus R t detForm) ∈ recurrenceIdeal t f := by
      rw [h]
      exact Submodule.mem_top
    rw [mem_recurrenceIdeal, map_one] at h1
    exact h1
  · rintro rfl
    exact recurrenceIdeal_zero t

/-- Transport: `P` annihilates `Q f` exactly when `P * Q` annihilates `f`. -/
theorem mem_recurrenceIdeal_torusAction_iff (t : Rˣ) (f : ℤ → R)
    (P Q : QuantumTorus R t detForm) :
    P ∈ recurrenceIdeal t (torusAction t Q f) ↔ P * Q ∈ recurrenceIdeal t f := by
  rw [mem_recurrenceIdeal, mem_recurrenceIdeal, map_mul, Module.End.mul_apply]

/-- A geometric sequence `n ↦ c ^ n` is annihilated by `L - c`. -/
theorem shift_sub_mem_recurrenceIdeal_geometric (t c : Rˣ) :
    QuantumTorus.e t detForm (1, 0) - algebraMap R _ (c : R) ∈
      recurrenceIdeal t (fun n : ℤ => ((c ^ n : Rˣ) : R)) := by
  rw [mem_recurrenceIdeal_iff]
  intro n
  rw [map_sub, LinearMap.sub_apply, Pi.sub_apply, torusAction_L, AlgHom.commutes,
    Module.algebraMap_end_apply, Pi.smul_apply, smul_eq_mul, zpow_add_one, Units.val_mul,
    mul_comm, sub_self]

/-- The function with the single nonzero value `1` at `0` is annihilated by `M - 1`. -/
theorem scale_sub_one_mem_recurrenceIdeal_single (t : Rˣ) :
    QuantumTorus.e t detForm (0, 1) - 1 ∈ recurrenceIdeal t (Pi.single 0 1 : ℤ → R) := by
  rw [mem_recurrenceIdeal_iff]
  intro n
  rw [map_sub, LinearMap.sub_apply, Pi.sub_apply, torusAction_M, map_one, Module.End.one_apply]
  by_cases hn : n = 0
  · subst hn
    simp
  · rw [Pi.single_eq_of_ne hn, mul_zero, sub_zero]

/-- The unknot: the operator `t² (M² - 1) L - (t⁴ M² - 1)` annihilates the sequence `n ↦ [n]` of
quantum integers in `t²`, the coloured Jones function of the unknot, where
`[n] = t ^ (2 * (n - 1)) + t ^ (2 * (n - 3)) + ⋯ + t ^ (-2 * (n - 1))` for `n ≥ 0` and
`[-n] = -[n]`; that is, `t² (t ^ (4 * n) - 1) [n + 1] = (t ^ (4 * n + 4) - 1) [n]`. -/
theorem unknot_mem_recurrenceIdeal (t : Rˣ) :
    algebraMap R _ ((t ^ 2 : Rˣ) : R) * (QuantumTorus.e t detForm (0, 2) - 1) *
          QuantumTorus.e t detForm (1, 0) -
        (algebraMap R _ ((t ^ 4 : Rˣ) : R) * QuantumTorus.e t detForm (0, 2) - 1) ∈
      recurrenceIdeal t (fun n : ℤ => (n.sign : R) * ∑ k ∈ Finset.range n.natAbs,
        (((t ^ 2) ^ ((n.natAbs : ℤ) - 1 - 2 * (k : ℤ)) : Rˣ) : R)) := by
  have hf : (fun n : ℤ => (n.sign : R) * ∑ k ∈ Finset.range n.natAbs,
      (((t ^ 2) ^ ((n.natAbs : ℤ) - 1 - 2 * (k : ℤ)) : Rˣ) : R)) = unknotSeq t := rfl
  rw [hf, mem_recurrenceIdeal_iff]
  intro n
  have h := (mem_recurrenceIdeal_iff t _ _).mp (polyOp_unknotPoly_mem t) n
  rw [torusAction_polyOp_range t _ _ n 2
      (lt_of_le_of_lt (natDegree_unknotPoly_le t) (by norm_num)),
    Finset.sum_range_succ, Finset.sum_range_one, unknotPoly_coeff_zero, unknotPoly_coeff_one] at h
  simp only [eval_neg, eval_sub, eval_mul, eval_C, eval_pow, eval_X, eval_one, Nat.cast_zero,
    add_zero, Nat.cast_one] at h
  have e1 : ((t ^ (2 * 2 * n) : Rˣ) : R) = ((t ^ (2 * n) : Rˣ) : R) ^ 2 := by
    rw [← Units.val_pow_eq_pow_val, ← zpow_natCast, ← zpow_mul]
    congr 2
    push_cast
    ring
  simp only [map_sub, map_mul, map_one, AlgHom.commutes, LinearMap.sub_apply,
    Module.End.mul_apply, Module.algebraMap_end_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
    Module.End.one_apply, torusAction_e, mul_zero, zero_mul, add_zero, zpow_zero, Units.val_one,
    one_mul, e1]
  linear_combination h

/-- The operator `(t⁴ M¹⁰ - M⁶) L² - (t² M¹⁰ + t⁻¹⁸ - t⁻¹⁰ M⁶ - t⁻¹⁴ M⁴) L + (t⁻¹⁶ - t⁻⁴ M⁴)` of
the quantum torus, with `M = e (0, 1)` and `L = e (1, 0)`: the recurrence operator of the source
for the right-handed trefoil. -/
noncomputable abbrev trefoilOperator (t : Rˣ) : QuantumTorus R t detForm :=
  (algebraMap R _ ((t ^ (4 : ℤ) : Rˣ) : R) * QuantumTorus.e t detForm (0, 10) -
        QuantumTorus.e t detForm (0, 6)) * QuantumTorus.e t detForm (2, 0) -
      (algebraMap R _ ((t ^ (2 : ℤ) : Rˣ) : R) * QuantumTorus.e t detForm (0, 10) +
          algebraMap R _ ((t ^ (-18 : ℤ) : Rˣ) : R) -
          algebraMap R _ ((t ^ (-10 : ℤ) : Rˣ) : R) * QuantumTorus.e t detForm (0, 6) -
          algebraMap R _ ((t ^ (-14 : ℤ) : Rˣ) : R) * QuantumTorus.e t detForm (0, 4)) *
        QuantumTorus.e t detForm (1, 0) +
    (algebraMap R _ ((t ^ (-16 : ℤ) : Rˣ) : R) -
      algebraMap R _ ((t ^ (-4 : ℤ) : Rˣ) : R) * QuantumTorus.e t detForm (0, 4))

/-- The odd function `ℤ → R` whose value at `n ≥ 0` is
`t ^ (2 - 2 * n) * (1 + t⁻⁴ + ⋯ + t ^ (-4 * (n - 1))) *
  ∑_{k < n} t ^ (-4 * n * k) * ∏_{i = 1}^{k} (1 - t ^ (4 * i - 4 * n))`:
the coloured Jones function of the right-handed trefoil without the sign `(-1) ^ (n - 1)`. -/
abbrev trefoilFunction (t : Rˣ) : ℤ → R := fun n : ℤ =>
  (n.sign : R) * (((t ^ (2 - 2 * (n.natAbs : ℤ)) : Rˣ) : R) *
    (∑ j ∈ Finset.range n.natAbs, ((t ^ (-4 * (j : ℤ)) : Rˣ) : R)) *
    ∑ k ∈ Finset.range n.natAbs, ((t ^ (-4 * (n.natAbs : ℤ) * (k : ℤ)) : Rˣ) : R) *
      ∏ i ∈ Finset.range k,
        (1 - ((t ^ (4 * ((i : ℤ) + 1) - 4 * (n.natAbs : ℤ)) : Rˣ) : R)))

/-- The trefoil example of the source: the operator `trefoilOperator t` annihilates the function
`trefoilFunction t`. -/
theorem trefoil_mem_recurrenceIdeal (t : Rˣ) :
    trefoilOperator t ∈ recurrenceIdeal t (trefoilFunction t) := by
  rw [mem_recurrenceIdeal]
  funext n
  rw [torusAction_trefoilOp]
  simp only [← trefoilSeq_eq]
  exact trefoilSeq_recurrence t n

/-- The trefoil recurrence with the initial values `f 0 = 0` and `f 1 = 1` determines the
function, when `t` is not a root of unity: a function with these values that the operator
`trefoilOperator t` annihilates is the function `trefoilFunction t`. -/
theorem eq_trefoil_of_mem_recurrenceIdeal [IsDomain R] (t : Rˣ)
    (ht : ∀ k : ℤ, t ^ k = 1 → k = 0) {f : ℤ → R}
    (hf : trefoilOperator t ∈ recurrenceIdeal t f) (h0 : f 0 = 0) (h1 : f 1 = 1) :
    f = trefoilFunction t := by
  rw [mem_recurrenceIdeal] at hf
  have h : f = trefoilSeq t := by
    refine eq_trefoilSeq_of_recurrence t ht (fun n => ?_) h0 h1
    have h2 := congrFun hf n
    rw [torusAction_trefoilOp] at h2
    rw [h2]
    rfl
  rw [h]
  exact funext fun n => trefoilSeq_eq t n

/-- A nonzero polynomial in `M` alone annihilates no function with infinitely many nonzero
values, when `t` is not a root of unity: if `s(M) f = 0` then `s = 0`. -/
theorem aeval_scale_mem_recurrenceIdeal_iff [IsDomain R] (t : Rˣ)
    (ht : ∀ k : ℤ, t ^ k = 1 → k = 0) {f : ℤ → R} (hf : {n : ℤ | f n ≠ 0}.Infinite) (s : R[X]) :
    Polynomial.aeval (QuantumTorus.e t detForm (0, 1)) s ∈ recurrenceIdeal t f ↔ s = 0 := by
  constructor
  · intro h
    rw [mem_recurrenceIdeal] at h
    apply Polynomial.eq_zero_of_infinite_isRoot
    have hinj : Set.InjOn (fun n : ℤ => ((t ^ (2 * n) : Rˣ) : R)) {n : ℤ | f n ≠ 0} := by
      intro a _ b _ hab
      have h1 : t ^ (2 * a - 2 * b) = 1 := by
        rw [zpow_sub, Units.ext hab, mul_inv_cancel]
      have := ht _ h1
      omega
    refine (hf.image hinj).mono ?_
    rintro _ ⟨n, hn, rfl⟩
    have h2 : s.eval ((t ^ (2 * n) : Rˣ) : R) * f n = 0 :=
      (torusAction_aeval_scale_apply t s f n).symm.trans (congrFun h n)
    exact (mul_eq_zero.mp h2).resolve_right hn
  · rintro rfl
    rw [map_zero]
    exact zero_mem _

/-- A function without any recurrence: the recurrence ideal of the indicator function of the powers
of two is zero, when `t` is not a root of unity. -/
theorem recurrenceIdeal_indicator_pow_two [IsDomain R] (t : Rˣ)
    (ht : ∀ k : ℤ, t ^ k = 1 → k = 0) :
    recurrenceIdeal t (Set.indicator {n : ℤ | ∃ k : ℕ, n = 2 ^ k} fun _ => (1 : R)) = ⊥ := by
  refine (Submodule.eq_bot_iff _).2 fun P hP => ?_
  obtain ⟨N, hN⟩ := exists_forall_shift_mul_eq_polyOp t P
  obtain ⟨δ, hδ⟩ := hN N le_rfl
  have h0 : δ = 0 := by
    by_contra hne
    refine leadingCoeff_ne_zero.2 hne (eq_zero_of_infinite_isRoot _ ?_)
    let n (k : ℕ) : ℤ := 2 ^ (k + δ.natDegree + 1) - δ.natDegree
    refine (Set.infinite_range_of_injective (f := fun k => ((t ^ (2 * n k) : Rˣ) : R)) ?_).mono ?_
    · intro k k' h
      have h1 : t ^ (2 * n k - 2 * n k') = 1 := by rw [zpow_sub, Units.ext h, mul_inv_cancel]
      have h2 : (2 : ℤ) ^ (k + δ.natDegree + 1) = 2 ^ (k' + δ.natDegree + 1) := by
        have := ht _ h1
        simp only [n] at this
        omega
      have h3 := pow_right_injective₀ (a := (2 : ℤ)) (by norm_num) (by norm_num) h2
      omega
    · rintro _ ⟨k, rfl⟩
      have h1 := congrFun ((mem_recurrenceIdeal t _ _).1 (hδ ▸ Ideal.mul_mem_left _ _ hP)) (n k)
      rw [torusAction_polyOp_range t _ _ _ _ (Nat.lt_succ_self _), Finset.sum_range_succ,
        Finset.sum_eq_zero fun j hj => ?_, zero_add] at h1
      · have hk : n k + δ.natDegree ∈ {n : ℤ | ∃ k : ℕ, n = 2 ^ k} :=
          ⟨k + δ.natDegree + 1, sub_add_cancel _ _⟩
        rwa [Set.indicator_of_mem hk, mul_one] at h1
      · rw [Set.indicator_of_notMem, mul_zero]
        rintro ⟨i, hi⟩
        have h2 : (δ.natDegree : ℤ) < 2 ^ (k + δ.natDegree) := by
          exact_mod_cast Nat.lt_two_pow_self.trans_le
            (Nat.pow_le_pow_right two_pos (Nat.le_add_left _ _))
        have h3 := Finset.mem_range.1 hj
        simp only [n] at hi
        rcases le_or_gt i (k + δ.natDegree) with h | h
        · have := pow_le_pow_right₀ (one_le_two (α := ℤ)) h
          omega
        · have := pow_le_pow_right₀ (one_le_two (α := ℤ)) (Nat.succ_le_of_lt h)
          omega
  rw [h0, polyOp_zero] at hδ
  exact (QuantumTorus.isUnit_e _).mul_right_eq_zero.1 hδ

end RecurrenceIdeal

section Links

open SharedLemmasB.LatticeRecursionIdeals

variable {R : Type*} [CommRing R]

/-- The quantum torus is the `q`-torus algebra `QHolonomic.QTorusAlgebra` in one variable for
`q = t ^ 2`, with `M` as the generator `Q` and `L` as the generator `E`, and the two actions on
functions on `ℤ` agree. -/
theorem exists_algEquiv_qTorusAlgebra (t : Rˣ) :
    ∃ φ : QTorusAlgebra R ((t ^ 2 : Rˣ) : R) Unit ≃ₐ[R] QuantumTorus R t detForm,
      φ (QTorusAlgebra.Q _ ()) = QuantumTorus.e t detForm (0, 1) ∧
      φ (QTorusAlgebra.E _ ()) = QuantumTorus.e t detForm (1, 0) ∧
      ∀ (P : QTorusAlgebra R ((t ^ 2 : Rˣ) : R) Unit) (f : ℤ → R) (n : Unit → ℤ),
        torusAction t (φ P) f (n ()) = QTorusAlgebra.act (t ^ 2) R P (fun k => f (k ())) n := by
  let B := QTorusAlgebra R ((t ^ 2 : Rˣ) : R) Unit
  let g : (Unit ⊕ Unit) ⊕ (Unit ⊕ Unit) → QuantumTorus R t detForm :=
    Sum.elim (Sum.elim (fun _ => .e t detForm (0, 1)) fun _ => .e t detForm (1, 0))
      (Sum.elim (fun _ => .e t detForm (0, -1)) fun _ => .e t detForm (-1, 0))
  have hg₁ (x) : g (.inl x) * g (.inr x) = 1 := by
    rcases x with x | x <;>
      simp [g, QuantumTorus.e_mul_e, detForm_apply, ← Prod.zero_eq_mk, QuantumTorus.e_zero]
  have hg₂ (x) : g (.inr x) * g (.inl x) = 1 := by
    rcases x with x | x <;>
      simp [g, QuantumTorus.e_mul_e, detForm_apply, ← Prod.zero_eq_mk, QuantumTorus.e_zero]
  let φ : B →ₐ[R] QuantumTorus R t detForm :=
    RingQuot.liftAlgHom R ⟨FreeAlgebra.lift R g, fun x y h => by
      rcases h with ⟨a, b, hab, rfl, rfl⟩ | ⟨x, rfl, rfl⟩ | ⟨x, rfl, rfl⟩
      · rcases hab with ⟨i, rfl, rfl⟩ | ⟨i, j, hij, rfl, rfl⟩ | ⟨i, j, rfl, rfl⟩ | ⟨i, j, rfl, rfl⟩
        · simp only [map_mul, map_smul, FreeAlgebra.lift_ι_apply]
          exact QuantumTorus.l_mul_m
        · exact (hij rfl).elim
        · rfl
        · rfl
      · simpa using hg₁ x
      · simpa using hg₂ x⟩
  let l (x) : B := RingQuot.mkAlgHom R _ (FreeAlgebra.ι R x)
  have hφ (x) : φ (l x) = g x :=
    (RingQuot.liftAlgHom_mkAlgHom_apply R _ _ _).trans (FreeAlgebra.lift_ι_apply _ _)
  have h₁ (x) : l (.inl x) * l (.inr x) = 1 :=
    (map_mul _ _ _).symm.trans ((RingQuot.mkAlgHom_rel R (.inr (.inl ⟨x, rfl, rfl⟩))).trans
      (map_one _))
  have h₂ (x) : l (.inr x) * l (.inl x) = 1 :=
    (map_mul _ _ _).symm.trans ((RingQuot.mkAlgHom_rel R (.inr (.inr ⟨x, rfl, rfl⟩))).trans
      (map_one _))
  let u (x) : Bˣ := ⟨l (.inl x), l (.inr x), h₁ x, h₂ x⟩
  have hu : (u (.inr ()) : B) * u (.inl ()) =
      ((t ^ (2 : ℤ) : Rˣ) : R) • ((u (.inl ()) : B) * u (.inr ())) := by
    have h := RingQuot.mkAlgHom_rel R (s := QTorusAlgebra.Rel ((t ^ 2 : Rˣ) : R) Unit)
      (.inl ⟨_, _, .inl ⟨(), rfl, rfl⟩, rfl, rfl⟩)
    simp only [map_mul, map_smul, FreeAlgebra.lift_ι_apply] at h
    exact h
  let ψ : QuantumTorus R t detForm →ₐ[R] B := QuantumTorus.liftLM (u (.inr ())) (u (.inl ())) hu
  have hψ (x) : ψ (g (.inl x)) = l (.inl x) := by
    rcases x with x | x
    · exact QuantumTorus.liftLM_m _ _ hu
    · exact QuantumTorus.liftLM_l _ _ hu
  have hψφ (x) : ψ (φ (l x)) = l x := by
    rw [hφ]
    rcases x with x | x
    · exact hψ x
    · refine left_inv_eq_right_inv ?_ (h₁ x)
      rw [← hψ, ← map_mul, hg₂, map_one]
  let e : B ≃ₐ[R] QuantumTorus R t detForm := AlgEquiv.ofAlgHom φ ψ
    (QuantumTorus.algHom_ext_lm ((congrArg φ (QuantumTorus.liftLM_l _ _ hu)).trans (hφ _))
      ((congrArg φ (QuantumTorus.liftLM_m _ _ hu)).trans (hφ _)))
    (RingQuot.ringQuot_ext' R _ _ (FreeAlgebra.hom_ext (funext hψφ)))
  refine ⟨e, hφ _, hφ _, fun P f n => ?_⟩
  let T : (ℤ → R) ≃ₗ[R] (Unit → ℤ) → R := LinearEquiv.funCongrLeft R R (Equiv.funUnique Unit ℤ)
  have h : (T.conjAlgEquiv R).toAlgHom.comp ((torusAction t).comp φ) =
      QTorusAlgebra.act (t ^ 2) R := by
    refine RingQuot.ringQuot_ext' R _ _ (FreeAlgebra.hom_ext (funext fun x => ?_))
    refine LinearMap.ext fun f => funext fun n => ?_
    have hx : QTorusAlgebra.act (t ^ 2) R (l x) = QTorusAlgebra.letterOp (t ^ 2) R x :=
      (RingQuot.liftAlgHom_mkAlgHom_apply R _ _ _).trans (FreeAlgebra.lift_ι_apply _ _)
    change torusAction t (φ (l x)) (T.symm f) (n ()) = QTorusAlgebra.act (t ^ 2) R (l x) f n
    rw [hφ, hx]
    have hT (k : ℤ) : T.symm f k = f fun _ => k := rfl
    have hn (k : ℤ) : n + Pi.single () k = fun _ => n () + k := funext fun _ => by simp
    rcases x with (⟨⟩ | ⟨⟩) | (⟨⟩ | ⟨⟩) <;>
      simp [g, torusAction_e, hT, hn, QTorusAlgebra.letterOp, QTorusAlgebra.scaleOp,
        QTorusAlgebra.shiftOp, zpow_mul]
  exact congrFun (LinearMap.congr_fun (DFunLike.congr_fun h P) (T f)) n

/-- The recursion ideal of `f` in the `q`-Weyl algebra for `q = t ^ 2`, whose generators `Q` and
`E` have no inverses, is the preimage of the recurrence ideal under the map with `Q ↦ M` and
`E ↦ L`, and it generates the recurrence ideal. -/
theorem exists_algHom_latticeRecursionIdeal_eq_comap (t : Rˣ) {χ : Multiplicative ℤ →* Rˣ}
    (hχ : χ (Multiplicative.ofAdd 1) = t ^ 2) :
    ∃ φ : QWeylAlgebra R ((t ^ 2 : Rˣ) : R) Unit →ₐ[R] QuantumTorus R t detForm,
      φ (QWeylAlgebra.Q _ ()) = QuantumTorus.e t detForm (0, 1) ∧
      φ (QWeylAlgebra.E _ ()) = QuantumTorus.e t detForm (1, 0) ∧ ∀ f : ℤ → R,
        latticeRecursionIdeal (t ^ 2) χ hχ (fun k : Unit → ℤ => f (k ())) =
          (recurrenceIdeal t f).comap φ ∧
        recurrenceIdeal t f = Ideal.span
          (φ '' latticeRecursionIdeal (t ^ 2) χ hχ fun k : Unit → ℤ => f (k ())) :=
  ⟨toTorus t, toTorus_Q t, toTorus_E t, fun f =>
    ⟨Ideal.ext fun _ => mem_latticeRecursionIdeal_iff hχ, recurrenceIdeal_eq_span hχ f⟩⟩

end Links

section Rational

/-- Over `ℚ` at `t = 2`: the shift `L` sends the identity function to `n ↦ n + 1`, with value
`1` at `0`. -/
theorem torusAction_two_shift :
    torusAction (Units.mk0 (2 : ℚ) two_ne_zero) (QuantumTorus.e _ detForm (1, 0))
      (fun n : ℤ => (n : ℚ)) 0 = 1 := by
  rw [torusAction_L]
  norm_num

/-- Over `ℚ` at `t = 2`: `M` multiplies the value at `n = 1` by `2 ^ 2 = 4`. -/
theorem torusAction_two_scale :
    torusAction (Units.mk0 (2 : ℚ) two_ne_zero) (QuantumTorus.e _ detForm (0, 1))
      (fun _ : ℤ => (1 : ℚ)) 1 = 4 := by
  rw [torusAction_M]
  norm_num

/-- Over `ℚ` at `t = 2`: the generator `e (1, 1) = t⁻¹ L M` sends the identity function to a
function with value `2 ^ 3 * 2 = 16` at `n = 1`. -/
theorem torusAction_two_e_one_one :
    torusAction (Units.mk0 (2 : ℚ) two_ne_zero) (QuantumTorus.e _ detForm (1, 1))
      (fun n : ℤ => (n : ℚ)) 1 = 16 := by
  rw [torusAction_e]
  norm_num

/-- Over `ℚ` at `t = 2`: the geometric sequence `n ↦ 3 ^ n` is annihilated by `L - 3`. -/
theorem shift_sub_three_mem_recurrenceIdeal :
    QuantumTorus.e (Units.mk0 (2 : ℚ) two_ne_zero) detForm (1, 0) - algebraMap ℚ _ 3 ∈
      recurrenceIdeal (Units.mk0 (2 : ℚ) two_ne_zero) (fun n : ℤ => (3 : ℚ) ^ n) := by
  rw [mem_recurrenceIdeal]
  funext n
  rw [map_sub, LinearMap.sub_apply, Pi.sub_apply, torusAction_L, AlgHom.commutes,
    Module.algebraMap_end_apply, Pi.smul_apply, smul_eq_mul, zpow_add_one₀ (by norm_num)]
  simp [mul_comm]

/-- Over `ℚ` at `t = 2`: the operator `L - 2` does not annihilate `n ↦ 3 ^ n`. -/
theorem shift_sub_two_notMem_recurrenceIdeal :
    QuantumTorus.e (Units.mk0 (2 : ℚ) two_ne_zero) detForm (1, 0) - algebraMap ℚ _ 2 ∉
      recurrenceIdeal (Units.mk0 (2 : ℚ) two_ne_zero) (fun n : ℤ => (3 : ℚ) ^ n) := by
  rw [mem_recurrenceIdeal]
  intro h
  have h0 := congrFun h 0
  rw [map_sub, LinearMap.sub_apply, Pi.sub_apply, torusAction_L, AlgHom.commutes,
    Module.algebraMap_end_apply, Pi.smul_apply, smul_eq_mul] at h0
  norm_num at h0

/-- The recurrence ideal is a left ideal but not a right ideal: over `ℚ` at `t = 2`, the product
`(L - 3) * M` does not annihilate `n ↦ 3 ^ n`, although `L - 3` does. -/
theorem shift_sub_three_mul_scale_notMem_recurrenceIdeal :
    (QuantumTorus.e (Units.mk0 (2 : ℚ) two_ne_zero) detForm (1, 0) - algebraMap ℚ _ 3) *
        QuantumTorus.e (Units.mk0 (2 : ℚ) two_ne_zero) detForm (0, 1) ∉
      recurrenceIdeal (Units.mk0 (2 : ℚ) two_ne_zero) (fun n : ℤ => (3 : ℚ) ^ n) := by
  rw [mem_recurrenceIdeal]
  intro h
  have h0 := congrFun h 0
  rw [map_mul, Module.End.mul_apply, map_sub, LinearMap.sub_apply, Pi.sub_apply, torusAction_L,
    AlgHom.commutes, Module.algebraMap_end_apply, Pi.smul_apply, smul_eq_mul, torusAction_M,
    torusAction_M] at h0
  norm_num at h0

/-- Over `ℚ` at `t = 2`: the unit `1` does not annihilate `n ↦ 3 ^ n`, so the recurrence ideal
is a proper ideal. -/
theorem one_notMem_recurrenceIdeal :
    (1 : QuantumTorus ℚ (Units.mk0 (2 : ℚ) two_ne_zero) detForm) ∉
      recurrenceIdeal (Units.mk0 (2 : ℚ) two_ne_zero) (fun n : ℤ => (3 : ℚ) ^ n) := by
  rw [mem_recurrenceIdeal, map_one]
  intro h
  have h0 := congrFun h 0
  norm_num at h0

/-- The sign matters in the trefoil example: over `ℚ` at `t = 2`, the operator
`trefoilOperator t` does not annihilate the function `n ↦ (-1) ^ (n - 1) * trefoilFunction t n`. -/
theorem trefoilOperator_notMem_recurrenceIdeal_signed :
    trefoilOperator (Units.mk0 (2 : ℚ) two_ne_zero) ∉
      recurrenceIdeal (Units.mk0 (2 : ℚ) two_ne_zero)
        (fun n : ℤ => (-1) ^ (n - 1) * trefoilFunction (Units.mk0 (2 : ℚ) two_ne_zero) n) := by
  intro h
  have h0 := congrFun ((mem_recurrenceIdeal _ _ _).mp h) 0
  have h1 := congrFun ((mem_recurrenceIdeal _ _ _).mp
    (trefoil_mem_recurrenceIdeal (Units.mk0 (2 : ℚ) two_ne_zero))) 0
  rw [torusAction_trefoilOp] at h0 h1
  have v0 : trefoilFunction (Units.mk0 (2 : ℚ) two_ne_zero) 0 = 0 := by simp
  have v1 : trefoilFunction (Units.mk0 (2 : ℚ) two_ne_zero) 1 = 1 :=
    (trefoilSeq_eq _ 1).symm.trans (trefoilSeq_one _)
  simp only [zero_add, v0, v1, Pi.zero_apply, Units.val_zpow_eq_zpow_val, Units.val_mk0] at h0 h1
  norm_num at h0 h1
  linarith

end Rational

end QHolonomic
