/-
Tests for the arrow polynomial and the bracket of virtual link diagrams.
-/
import Canon.Virtual.ArrowPolynomial
import Canon.Virtual.CuspReduction.Sanity
import Canon.Virtual.DiagramMoves
import Canon.Virtual.KauffmanBracket
import Canon.Lemmas.Virtual.DiagramExamples
import Canon.Lemmas.Virtual.Arrow.LinkInvariance
import Canon.Lemmas.Virtual.Arrow.DiagramLoops
import Canon.Lemmas.Virtual.OrientationMatters
import Canon.Lemmas.FurtherTheory.VirtualBracket
import Canon.LinkPoly.KauffmanBracket
import Canon.Diagram.TuraevGenus.Bracket
import Mathlib.Algebra.MonoidAlgebra.MapDomain
import Mathlib.Data.Multiset.Sort
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Tests: the arrow polynomial

The values of the source for the virtual Hopf link, the virtualised trefoil and the knot of
Kishino; the starting dart on a loop and the direction of travel do not matter; on classical
diagrams the bracket, unreduced and reduced, gives back the two brackets of the library, in which a
circle counts `d` and 1, and on every virtual diagram it obeys the three rules that define it: one
circle, a further circle, the crossing.
-/

namespace Virtual.ArrowPolynomialSanity

open Witnesses OrientedDiagram Diagram CuspReductionSanity LaurentPolynomial Function

/-- What a state contributes: the power of `A`, the number of loops and the arrow numbers. -/
def stateData (X : OrientedDiagram) : Multiset (ℤ × ℕ × Multiset ℕ) :=
  (Finset.univ : Finset X.State).val.map fun s =>
    (X.stateExponent s, X.numCircles s,
      (X.loopBases s).val.map fun d => arrowNumber (X.cuspSides s d))

/-- The arrow bracket from the data of the states. -/
theorem arrowBracket_eq_stateData (X : OrientedDiagram) :
    X.arrowBracket = ((stateData X).map fun t =>
      MvPolynomial.C (T t.1 * delta ^ (t.2.1 - 1)) * (t.2.2.map loopValue).prod).sum := by
  rw [stateData, Multiset.map_map]
  refine Finset.sum_congr rfl fun s _ => ?_
  show _ = MvPolynomial.C (T (X.stateExponent s) * delta ^ (X.numCircles s - 1)) *
    (((X.loopBases s).val.map fun d => arrowNumber (X.cuspSides s d)).map loopValue).prod
  rw [Multiset.map_map]
  rfl

theorem stateData_virtualHopf : stateData virtualHopf = {(-1, 1, {0}), (1, 1, {1})} := by
  decide +kernel

theorem stateData_virtualTrefoil :
    stateData virtualTrefoil = {(-2, 2, {0, 1}), (0, 1, {1}), (0, 1, {1}), (2, 1, {0})} := by
  decide +kernel

theorem stateData_virtualisedTrefoil :
    stateData virtualisedTrefoil = {(-3, 2, {0, 0}), (-1, 3, {0, 1, 1}), (-1, 1, {0}),
      (1, 2, {1, 1}), (-1, 1, {0}), (1, 2, {1, 1}), (1, 2, {0, 0}), (3, 1, {0})} := by
  decide +kernel

theorem stateData_kishino :
    stateData kishino = {(-4, 1, {0}), (-2, 2, {1, 1}), (-2, 1, {1}), (0, 1, {2}), (-2, 2, {1, 1}),
      (0, 3, {1, 0, 1}), (0, 2, {1, 0}), (2, 2, {1, 1}), (-2, 1, {1}), (0, 2, {0, 1}), (0, 1, {0}),
      (2, 1, {1}), (0, 1, {2}), (2, 2, {1, 1}), (2, 1, {1}), (4, 1, {0})} := by
  decide +kernel

/-- The loops counted by their least darts, with the free circles, are the loops of the state. -/
theorem card_loopBases_examples :
    (∀ s : kishino.State, (kishino.loopBases s).card + kishino.code.loops = kishino.numCircles s) ∧
      ∀ s : virtualisedTrefoil.State,
        (virtualisedTrefoil.loopBases s).card + virtualisedTrefoil.code.loops =
          virtualisedTrefoil.numCircles s := by
  decide +kernel

theorem writheFactor_eq (X : OrientedDiagram) :
    X.writheFactor = (((-(isUnit_T (R := ℤ) 3).unit) ^ (-X.writhe) : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) := rfl

theorem loopValue_zero : loopValue 0 = 1 := dif_neg (Nat.lt_irrefl 0)

theorem loopValue_succ (n : ℕ) : loopValue (n + 1) = MvPolynomial.X ⟨n + 1, n.succ_pos⟩ :=
  dif_pos n.succ_pos

theorem inv_negT : ((-(isUnit_T (R := ℤ) 3).unit)⁻¹ : ℤ[T;T⁻¹]ˣ) = (-T (-3) : ℤ[T;T⁻¹]) :=
  Units.inv_eq_of_mul_eq_one_right (by
    rw [Units.val_neg, IsUnit.unit_spec, neg_mul_neg, ← T_add, add_neg_cancel, T_zero])

/-- The source's value for the virtual Hopf link: `-A³ (A⁻¹ + K₁ A)`. -/
theorem arrowPolynomial_virtualHopf :
    virtualHopf.arrowPolynomial =
      MvPolynomial.C (-T 3) * (MvPolynomial.C (T (-1)) + MvPolynomial.X 1 * MvPolynomial.C (T 1)) := by
  have hw : virtualHopf.writhe = -1 := by decide +kernel
  rw [OrientedDiagram.arrowPolynomial, writheFactor_eq, arrowBracket_eq_stateData,
    stateData_virtualHopf, hw, neg_neg, zpow_one]
  simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton, Multiset.sum_cons,
    Multiset.sum_singleton, Multiset.prod_singleton, loopValue_zero,
    show loopValue 1 = MvPolynomial.X 1 from loopValue_succ 0, pow_zero, mul_one, Nat.reduceSub,
    Units.val_neg, IsUnit.unit_spec]
  ring

/-- The source's value for the virtualised trefoil: `-A⁻³ (-A⁻⁵ + K₁² A⁻⁵ - K₁² A³)`. -/
theorem arrowPolynomial_virtualisedTrefoil :
    virtualisedTrefoil.arrowPolynomial =
      MvPolynomial.C (-T (-3)) * (MvPolynomial.C (-T (-5)) +
        MvPolynomial.X 1 ^ 2 * MvPolynomial.C (T (-5)) -
        MvPolynomial.X 1 ^ 2 * MvPolynomial.C (T 3)) := by
  have hw : virtualisedTrefoil.writhe = 1 := by decide +kernel
  rw [OrientedDiagram.arrowPolynomial, writheFactor_eq, arrowBracket_eq_stateData,
    stateData_virtualisedTrefoil, hw, zpow_neg, zpow_one, inv_negT]
  congr 1
  simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton, Multiset.sum_cons,
    Multiset.sum_singleton, Multiset.prod_cons, Multiset.prod_singleton, loopValue_zero,
    show loopValue 1 = MvPolynomial.X 1 from loopValue_succ 0, mul_one, one_mul, pow_zero, pow_one,
    Nat.reduceSub, delta]
  simp only [show (T (-3) : ℤ[T;T⁻¹]) = T (-1) ^ 3 by simp [T_pow],
    show (T 3 : ℤ[T;T⁻¹]) = T 1 ^ 3 by simp [T_pow],
    show (T (-5) : ℤ[T;T⁻¹]) = T (-1) ^ 5 by simp [T_pow],
    show (T 2 : ℤ[T;T⁻¹]) = T 1 ^ 2 by simp [T_pow],
    show (T (-2) : ℤ[T;T⁻¹]) = T (-1) ^ 2 by simp [T_pow], map_mul, map_sub, map_neg, map_pow]
  have h : (MvPolynomial.C (T 1) * MvPolynomial.C (T (-1)) : MvPolynomial ℕ+ ℤ[T;T⁻¹]) = 1 := by
    rw [← map_mul, ← T_add]; simp
  generalize (MvPolynomial.C (T 1) : MvPolynomial ℕ+ ℤ[T;T⁻¹]) = A,
    (MvPolynomial.C (T (-1)) : MvPolynomial ℕ+ ℤ[T;T⁻¹]) = B at h ⊢
  linear_combination (-(B * (A * B + 2)) + MvPolynomial.X 1 ^ 2 * (A ^ 3 + 2 * A * B ^ 2)) * h

/-- The source's value for the knot of Kishino, which the bracket does not tell from the unknot:
`d² - 1 - d² K₁² + 2 K₂`. -/
theorem arrowPolynomial_kishino :
    kishino.arrowPolynomial =
      MvPolynomial.C (delta ^ 2 - 1) - MvPolynomial.C (delta ^ 2) * MvPolynomial.X 1 ^ 2 +
        2 * MvPolynomial.X 2 := by
  have hw : kishino.writhe = 0 := by decide +kernel
  rw [OrientedDiagram.arrowPolynomial, writheFactor_eq, arrowBracket_eq_stateData,
    stateData_kishino, hw, neg_zero, zpow_zero]
  simp only [Units.val_one, map_one, one_mul, Multiset.insert_eq_cons, Multiset.map_cons,
    Multiset.map_singleton, Multiset.sum_cons, Multiset.sum_singleton, Multiset.prod_cons,
    Multiset.prod_singleton, loopValue_zero,
    show loopValue 1 = MvPolynomial.X 1 from loopValue_succ 0,
    show loopValue 2 = MvPolynomial.X 2 from loopValue_succ 1, mul_one, pow_zero, pow_one,
    Nat.reduceSub, delta, T_zero]
  simp only [show (T (-4) : ℤ[T;T⁻¹]) = T (-2) ^ 2 by simp [T_pow],
    show (T 4 : ℤ[T;T⁻¹]) = T 2 ^ 2 by simp [T_pow],
    map_mul, map_sub, map_neg, map_pow, map_one]
  have h : (MvPolynomial.C (T 2) * MvPolynomial.C (T (-2)) : MvPolynomial ℕ+ ℤ[T;T⁻¹]) = 1 := by
    rw [← map_mul, ← T_add]; simp
  generalize (MvPolynomial.C (T 2) : MvPolynomial ℕ+ ℤ[T;T⁻¹]) = A,
    (MvPolynomial.C (T (-2)) : MvPolynomial ℕ+ ℤ[T;T⁻¹]) = B at h ⊢
  linear_combination (-2 : MvPolynomial ℕ+ ℤ[T;T⁻¹]) * h

/-- A virtual curl changes nothing; a classical one multiplies `⟨K⟩_A` by `-A^(±3)`. -/
theorem stateData_kinks :
    stateData kinkVirtual = {(0, 1, {0})} ∧
      stateData kinkPositive = {(-1, 1, {0}), (1, 2, {0, 0})} ∧
      stateData kinkNegative = {(-1, 2, {0, 0}), (1, 1, {0})} := by
  decide +kernel

theorem arrowBracket_kinks :
    kinkVirtual.arrowBracket = 1 ∧ kinkPositive.arrowBracket = MvPolynomial.C (-T 3) := by
  constructor
  · rw [arrowBracket_eq_stateData, stateData_kinks.1]
    simp [loopValue_zero]
  · rw [arrowBracket_eq_stateData, stateData_kinks.2.1]
    simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton,
      Multiset.sum_cons, Multiset.sum_singleton, Multiset.prod_cons, Multiset.prod_singleton,
      loopValue_zero, mul_one, pow_zero, pow_one, Nat.reduceSub, delta, ← map_add]
    congr 1
    rw [mul_sub, mul_neg, ← T_add, ← T_add]
    norm_num

/-- `m + 1` circles without crossings: `d ^ m`, so one circle has the value 1. -/
theorem bracket_circles (m : ℕ) :
    (circles (m + 1)).bracket = delta ^ m ∧
      (circles (m + 1)).arrowBracket = MvPolynomial.C (delta ^ m) ∧
      (circles (m + 1)).arrowPolynomial = MvPolynomial.C (delta ^ m) := by
  have : IsEmpty (circles (m + 1)).ClassicalCrossing := ⟨fun c => c.1.elim0⟩
  have : IsEmpty (circles (m + 1)).code.Dart := ⟨fun d => d.1.elim0⟩
  have hc : ∀ s, (circles (m + 1)).numCircles s = m + 1 := fun s => by
    rw [LinkDiagram.numCircles, numCycles]
    simp only [Fintype.card_eq_zero_iff.2 inferInstance, Nat.zero_div, Nat.zero_add]
    rfl
  have he : ∀ s, (circles (m + 1)).stateExponent s = 0 := fun s => by
    simp [LinkDiagram.stateExponent, Finset.univ_eq_empty]
  have hw : (circles (m + 1)).writhe = 0 := Fintype.sum_empty _
  refine ⟨?_, ?_, ?_⟩
  · simp [LinkDiagram.bracket, hc, he]
  · simp [OrientedDiagram.arrowBracket, OrientedDiagram.stateValue, hc, he, OrientedDiagram.loopBases]
  · simp [OrientedDiagram.arrowPolynomial, writheFactor_eq, hw, OrientedDiagram.arrowBracket,
      OrientedDiagram.stateValue, hc, he, OrientedDiagram.loopBases]

/-- The normalised bracket is `f = (-A³)^(-w) ⟨K⟩`, here on a positive curl: it is 1. -/
theorem normalizedBracket_kinkPositive : kinkPositive.normalizedBracket = 1 := by
  have hw : kinkPositive.writhe = 1 := by decide +kernel
  have hs : (Finset.univ : Finset kinkPositive.State).val.map
      (fun s => (kinkPositive.stateExponent s, kinkPositive.numCircles s)) =
        {(-1, 1), (1, 2)} := by decide +kernel
  have hb : kinkPositive.bracket = -T 3 := by
    have : kinkPositive.bracket = (({(-1, 1), (1, 2)} : Multiset (ℤ × ℕ)).map
        fun t => (T t.1 * delta ^ (t.2 - 1) : ℤ[T;T⁻¹])).sum := by
      rw [← hs, Multiset.map_map]; rfl
    rw [this]
    simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton,
      Multiset.sum_cons, Multiset.sum_singleton, pow_zero, pow_one, Nat.reduceSub, delta, mul_one]
    rw [mul_sub, mul_neg, ← T_add, ← T_add]
    norm_num
  rw [OrientedDiagram.normalizedBracket, writheFactor_eq, hw, hb, zpow_neg, zpow_one,
    show (-T 3 : ℤ[T;T⁻¹]) = ((-(isUnit_T (R := ℤ) 3).unit : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) by simp,
    Units.inv_mul]

/-- The `k`-degree of `A^m K₁^a K₃^b` is `a + 3 b`; constants and 0 have degree 0. -/
theorem kDegree_examples :
    kDegree (MvPolynomial.monomial (Finsupp.single 1 2 + Finsupp.single 3 1) (T (-5))) = 5 ∧
      kDegree (MvPolynomial.C (T 7)) = 0 ∧ kDegree 0 = 0 := by
  refine ⟨?_, ?_, by simp [kDegree, MvPolynomial.weightedTotalDegree]⟩
  · rw [kDegree, MvPolynomial.weightedTotalDegree, MvPolynomial.support_monomial,
      if_neg (isUnit_T (R := ℤ) (-5)).ne_zero, Finset.sup_singleton, map_add,
      Finsupp.weight_single, Finsupp.weight_single]
    rfl
  · rw [kDegree, MvPolynomial.weightedTotalDegree, MvPolynomial.C_apply,
      MvPolynomial.support_monomial, if_neg (isUnit_T (R := ℤ) 7).ne_zero]
    simp

/-- Following an arc reverses the direction of travel along a loop. -/
theorem edge_loopStep (X : OrientedDiagram) (s : X.State) (d : X.code.Dart) :
    X.loopStep s (X.code.edge (X.loopStep s d)) = X.code.edge d := by
  show X.smooth s (X.code.edge (X.code.edge (X.smooth s (X.code.edge d)))) = _
  rw [X.code.edge_edge, X.smooth_involutive s]

theorem iterate_edge_iterate (X : OrientedDiagram) (s : X.State) (n : ℕ) (d : X.code.Dart) :
    (X.loopStep s)^[n] (X.code.edge ((X.loopStep s)^[n] d)) = X.code.edge d := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply' (X.loopStep s) n d, Function.iterate_succ_apply,
      edge_loopStep, ih]

theorem mem_periodicPts (X : OrientedDiagram) (s : X.State) (d : X.code.Dart) :
    d ∈ Function.periodicPts (X.loopStep s) :=
  (X.loopStep s).injective.mem_periodicPts d

/-- The number of steps of the walk is the length of the loop. -/
theorem card_sameCycle (X : OrientedDiagram) (s : X.State) (d : X.code.Dart) :
    (Finset.univ.filter fun x => (X.loopStep s).SameCycle d x).card =
      minimalPeriod (X.loopStep s) d := by
  have : (Finset.univ.filter fun x => (X.loopStep s).SameCycle d x) =
      (Finset.range (minimalPeriod (X.loopStep s) d)).image fun k => (X.loopStep s)^[k] d := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_range]
    constructor
    · intro h
      obtain ⟨i, hi⟩ := h.exists_nat_pow_eq
      refine ⟨i % minimalPeriod (X.loopStep s) d,
        Nat.mod_lt _ (minimalPeriod_pos_of_mem_periodicPts (mem_periodicPts X s d)), ?_⟩
      rw [iterate_mod_minimalPeriod_eq, Equiv.Perm.iterate_eq_pow, hi]
    · rintro ⟨i, -, rfl⟩
      exact ⟨i, by rw [zpow_natCast, Equiv.Perm.iterate_eq_pow]⟩
  rw [this, Finset.card_image_of_injOn, Finset.card_range]
  intro i hi j hj h
  exact (iterate_eq_iterate_iff_of_lt_minimalPeriod (Finset.mem_range.1 hi)
    (Finset.mem_range.1 hj)).1 h

/-- The darts at which the loop from `d` arrives, in the order met. -/
noncomputable def arrivals (X : OrientedDiagram) (s : X.State) (d : X.code.Dart) : List X.code.Dart :=
  (List.range (minimalPeriod (X.loopStep s) d)).map fun k => X.code.edge ((X.loopStep s)^[k] d)

theorem cuspSides_eq (X : OrientedDiagram) (s : X.State) (d : X.code.Dart) :
    X.cuspSides s d = ((arrivals X s d).filter fun e =>
      X.orientation.out (X.smooth s e) == X.orientation.out e).map
        fun e => X.smooth s e == X.code.rot e := by
  rw [arrivals, ← card_sameCycle]
  rfl

/-- Each cusp reverses the orientation, so a closed loop has an even number of cusps. -/
theorem even_cuspSides (X : OrientedDiagram) (s : X.State) (d : X.code.Dart) :
    Even (X.cuspSides s d).length := by
  rw [cuspSides_eq, List.length_map, arrivals]
  set f := X.loopStep s with hf
  set c := fun e => X.orientation.out (X.smooth s e) == X.orientation.out e
  have key : ∀ n, (X.orientation.out (f^[n] d) = X.orientation.out d ↔
      Even (((List.range n).map fun k => X.code.edge (f^[k] d)).filter c).length) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [List.range_succ, List.map_append, List.filter_append, List.length_append,
        List.map_singleton, Function.iterate_succ_apply']
      have h1 := X.orientation.out_edge (f^[n] d)
      rw [show f (f^[n] d) = X.smooth s (X.code.edge (f^[n] d)) from rfl]
      by_cases hc : c (X.code.edge (f^[n] d)) = true
      · rw [List.filter_singleton, hc]
        simp only [c, beq_iff_eq] at hc
        simp only [cond_true, List.length_singleton, Nat.even_add_one, ← ih, hc, h1]
        cases X.orientation.out (f^[n] d) <;> cases X.orientation.out d <;> decide
      · rw [List.filter_singleton, Bool.eq_false_iff.2 hc]
        simp only [c, beq_iff_eq] at hc
        simp only [cond_false, List.length_nil, Nat.add_zero, ← ih]
        rw [h1] at hc
        revert hc
        cases X.orientation.out (f^[n] d) <;>
          cases X.orientation.out (X.smooth s (X.code.edge (f^[n] d))) <;> simp
  have h := key (minimalPeriod f d)
  rw [iterate_minimalPeriod] at h
  exact h.1 rfl

theorem isRotated_filter {α : Type*} (p : α → Bool) {l l' : List α} (h : l ~r l') :
    l.filter p ~r l'.filter p := by
  obtain ⟨k, rfl⟩ := h
  rw [List.rotate_eq_drop_append_take_mod, List.filter_append]
  conv_lhs => rw [← List.take_append_drop (k % l.length) l, List.filter_append]
  exact List.isRotated_append

/-- One step further along the loop changes nothing. -/
theorem arrowNumber_cuspSides_step (X : OrientedDiagram) (s : X.State) (d : X.code.Dart) :
    arrowNumber (X.cuspSides s (X.loopStep s d)) = arrowNumber (X.cuspSides s d) := by
  have hr : arrivals X s (X.loopStep s d) = (arrivals X s d).rotate 1 := by
    refine List.ext_getElem ?_ fun k h1 h2 => ?_
    · simp [arrivals, minimalPeriod_apply (mem_periodicPts X s d)]
    · simp only [arrivals, List.getElem_rotate, List.getElem_map, List.getElem_range,
        List.length_map, List.length_range]
      rw [iterate_mod_minimalPeriod_eq, Function.iterate_succ_apply]
  obtain ⟨k, hk⟩ := ((isRotated_filter (fun e =>
    X.orientation.out (X.smooth s e) == X.orientation.out e)
      (List.IsRotated.forall (arrivals X s d) 1).symm).map fun e => X.smooth s e == X.code.rot e)
  rw [cuspSides_eq X s (X.loopStep s d), hr, ← hk, arrowNumber_rotate (l := List.map _ _)
    (cuspSides_eq X s d ▸ even_cuspSides X s d), ← cuspSides_eq]

theorem minimalPeriod_edge (X : OrientedDiagram) (s : X.State) (d : X.code.Dart) :
    minimalPeriod (X.loopStep s) (X.code.edge d) = minimalPeriod (X.loopStep s) d := by
  refine minimalPeriod_eq_minimalPeriod_iff.2 fun n => ⟨fun h => ?_, fun h => ?_⟩
  · have := iterate_edge_iterate X s n (X.code.edge d)
    rwa [show (X.loopStep s)^[n] (X.code.edge d) = X.code.edge d from h, X.code.edge_edge] at this
  · have := iterate_edge_iterate X s n d
    rwa [show (X.loopStep s)^[n] d = d from h] at this

/-- Following the loop the other way round changes nothing. -/
theorem arrowNumber_cuspSides_edge (X : OrientedDiagram) (s : X.State) (d : X.code.Dart) :
    arrowNumber (X.cuspSides s (X.code.edge d)) = arrowNumber (X.cuspSides s d) := by
  set f := X.loopStep s with hf
  set p := minimalPeriod f d with hp
  have hb : arrivals X s (X.code.edge d) = (arrivals X s d).reverse.map (X.smooth s) := by
    refine List.ext_getElem (by simp [arrivals, minimalPeriod_edge]) fun k h1 h2 => ?_
    have hk : k < p := by simpa [arrivals, minimalPeriod_edge] using h1
    simp only [arrivals, List.getElem_map, List.getElem_range, List.getElem_reverse,
      List.length_map, List.length_range]
    have h3 := iterate_edge_iterate X s k (f^[p - k] d)
    rw [← Function.iterate_add_apply, show k + (p - k) = p by omega,
      iterate_minimalPeriod] at h3
    show X.code.edge (f^[k] (X.code.edge d)) = _
    rw [h3, X.code.edge_edge, show p - k = (p - 1 - k) + 1 by omega, Function.iterate_succ_apply']
    rfl
  have hpred : ∀ e, (X.orientation.out (X.smooth s (X.smooth s e)) ==
      X.orientation.out (X.smooth s e)) = (X.orientation.out (X.smooth s e) == X.orientation.out e) :=
    fun e => by rw [X.smooth_involutive s]; exact BEq.comm
  have hside : ∀ e, (X.orientation.out (X.smooth s e) == X.orientation.out e) = true →
      (X.smooth s (X.smooth s e) == X.code.rot (X.smooth s e)) =
        !(X.smooth s e == X.code.rot e) := fun e he => by
    rw [X.smooth_involutive s]
    simp only [beq_iff_eq] at he
    obtain ⟨c, i⟩ := e
    by_cases hc : X.isVirtual c = false
    · rw [show X.smooth s (c, i) = X.code.smooth (fun _ => s ⟨c, hc⟩) (c, i) from dif_pos hc,
        PD.smooth]
      have k1 : ∀ i : ZMod 4, i ≠ i + 1 + 1 ∧ i - 1 ≠ i + 1 ∧ i - 1 + 1 = i := by decide
      split <;> simp [PD.rot, (k1 i).1, (k1 i).2.1, (k1 i).2.2]
    · rw [show X.smooth s (c, i) = X.code.opp (c, i) from dif_neg hc, X.orientation.out_opp] at he
      exact absurd he (by cases X.orientation.out (c, i) <;> decide)
  rw [cuspSides_eq X s (X.code.edge d), hb, List.filter_map, List.map_map, List.filter_reverse,
    List.map_reverse]
  simp only [Function.comp_def, hpred]
  rw [List.map_congr_left fun e he => hside e (List.mem_filter.1 he).2,
    show (fun e => !(X.smooth s e == X.code.rot e)) =
      not ∘ fun e => X.smooth s e == X.code.rot e from rfl,
    ← List.map_map, ← cuspSides_eq, arrowNumber_reverse_not (even_cuspSides X s d)]

/-- The arrow number belongs to the loop: neither the starting dart nor the direction of travel
matters. -/
theorem arrowNumber_cuspSides_of_onSameLoop (X : OrientedDiagram) (s : X.State) (d x : X.code.Dart)
    (h : X.OnSameLoop s d x) :
    arrowNumber (X.cuspSides s x) = arrowNumber (X.cuspSides s d) := by
  have key : ∀ y, (X.loopStep s).SameCycle d y →
      arrowNumber (X.cuspSides s y) = arrowNumber (X.cuspSides s d) := fun y hy => by
    obtain ⟨i, rfl⟩ := hy.exists_nat_pow_eq
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, arrowNumber_cuspSides_step]
      exact ih ⟨i, by rw [zpow_natCast]⟩
  rcases h with h | h
  · exact key x h
  · rw [← key _ h, arrowNumber_cuspSides_edge]

/-- A loop does not run back along itself: a dart and the other end of its arc are passed in
different directions. -/
theorem not_sameCycle_edge (X : OrientedDiagram) (s : X.State) (d : X.code.Dart) :
    ¬ (X.loopStep s).SameCycle d (X.code.edge d) := by
  intro h
  obtain ⟨k, hk⟩ := h.exists_nat_pow_eq
  rw [← Equiv.Perm.iterate_eq_pow] at hk
  set f := X.loopStep s with hf
  have mid : ∀ j, j ≤ k → X.code.edge (f^[j] d) = f^[k - j] d := fun j hj => by
    apply f.injective.iterate j
    rw [iterate_edge_iterate, ← Function.iterate_add_apply, show j + (k - j) = k by omega, hk]
  rcases Nat.even_or_odd' k with ⟨m, rfl | rfl⟩
  · have := mid m (by omega)
    rw [show 2 * m - m = m by omega] at this
    exact X.code.edge_ne _ this
  · have := mid m (by omega)
    rw [show 2 * m + 1 - m = m + 1 by omega, Function.iterate_succ_apply'] at this
    obtain ⟨c, i⟩ := X.code.edge (f^[m] d)
    generalize he : X.code.edge (f^[m] d) = e at this
    replace this : e = X.smooth s e := by
      conv_lhs => rw [this]
      rw [← he]; rfl
    obtain ⟨c, i⟩ := e
    have k1 : ∀ i : ZMod 4, i ≠ i + 1 ∧ i ≠ i - 1 ∧ i ≠ i + 2 := by decide
    by_cases hc : X.isVirtual c = false
    · rw [show X.smooth s (c, i) = X.code.smooth (fun _ => s ⟨c, hc⟩) (c, i) from dif_pos hc,
        PD.smooth] at this
      split at this
      · exact (k1 i).1 (congrArg Prod.snd this)
      · exact (k1 i).2.1 (congrArg Prod.snd this)
    · rw [show X.smooth s (c, i) = X.code.opp (c, i) from dif_neg hc] at this
      exact (k1 i).2.2 (congrArg Prod.snd this)

/-- A state of a diagram with a component has at least one loop, so `d ^ (|S| - 1)` is what it
says. -/
theorem one_le_numCircles (X : OrientedDiagram) (hX : 0 < X.code.numComponentsB) (s : X.State) :
    1 ≤ X.numCircles s := by
  rw [LinkDiagram.numCircles]
  rcases isEmpty_or_nonempty X.code.Dart with h | ⟨⟨d⟩⟩
  · have h0 : ∀ σ : Equiv.Perm X.code.Dart, numCycles σ = 0 := fun σ => by
      let _ : DecidableRel (Equiv.Perm.SameCycle.setoid σ).r := fun a b =>
        inferInstanceAs (Decidable (σ.SameCycle a b))
      rw [numCycles, Fintype.card_eq_zero_iff]
      exact ⟨fun q => Quotient.inductionOn q fun d => h.false d⟩
    rw [PD.numComponentsB, h0] at hX
    rw [h0]
    omega
  · suffices h : 1 < numCycles (X.smoothPerm s * X.code.edgePerm) by omega
    let _ : DecidableRel (Equiv.Perm.SameCycle.setoid (X.smoothPerm s * X.code.edgePerm)).r :=
      fun a b => inferInstanceAs (Decidable ((X.smoothPerm s * X.code.edgePerm).SameCycle a b))
    rw [numCycles]
    refine Fintype.one_lt_card_iff.2 ⟨Quotient.mk _ d, Quotient.mk _ (X.code.edge d),
      fun e => not_sameCycle_edge X s d (Quotient.exact e)⟩

theorem T_pow_mul (a b : ℕ) :
    (T 1 : ℤ[T;T⁻¹]) ^ a * T (-1) ^ b = T ((a : ℤ) - b) := by
  rw [T_pow, T_pow, ← T_add]
  congr 1
  ring

/-- Without virtual crossings the unreduced bracket is the Kauffman bracket of the library, in which
each curve of a state carries a factor `d`. -/
theorem bracket_false_of_classical (X : OrientedDiagram) (h : ∀ c, X.isVirtual c = false) :
    X.bracket false = LinkPoly.kauffmanBracket X.code := by
  have hinv : (((isUnit_T (R := ℤ) 1).unit⁻¹ : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) = T (-1) :=
    Units.inv_eq_of_mul_eq_one_right (by rw [IsUnit.unit_spec, ← T_add, add_neg_cancel, T_zero])
  let e : X.State ≃ X.code.State :=
    Equiv.arrowCongr (Equiv.subtypeUnivEquiv h) (Equiv.refl Bool)
  rw [LinkDiagram.bracket, LinkPoly.kauffmanBracket, LinkPoly.bracketAt, hinv, IsUnit.unit_spec]
  refine Fintype.sum_equiv e _ _ fun s => ?_
  have hsm : X.smoothPerm s = X.code.smoothPerm (e s) := by
    ext d : 1
    show X.smooth s d = X.code.smooth (e s) d
    rw [show X.smooth s d = X.code.smooth (fun _ => s ⟨d.1, h _⟩) d from dif_pos (h _)]
    rfl
  have hn : X.numCircles s = X.code.numCircles (e s) := by
    rw [LinkDiagram.numCircles, PD.numCircles, hsm]
  have hcount : ∀ b, (Finset.univ.filter fun c => s c = b).card =
      (Finset.univ.filter fun c => e s c = b).card := fun b =>
    Finset.card_equiv (Equiv.subtypeUnivEquiv h) fun c => by
      simp [e, Equiv.arrowCongr, Equiv.subtypeUnivEquiv]
  rw [LinkDiagram.stateExponent, hcount, hcount, T_pow_mul, ← hn, Nat.sub_zero,
    show (-T 1 ^ 2 - T (-1) ^ 2 : ℤ[T;T⁻¹]) = delta by simp [delta, T_pow]]

/-- On a diagram with a curve and without virtual crossings `d` times the reduced bracket is the
Kauffman bracket of the library. -/
theorem delta_mul_bracket_of_classical (X : OrientedDiagram) (h : ∀ c, X.isVirtual c = false)
    (hX : 0 < X.code.numCrossings ∨ 0 < X.code.loops) :
    delta * X.bracket = LinkPoly.kauffmanBracket X.code :=
  (FurtherTheory.VirtualBracket.delta_mul_bracket hX).trans (bracket_false_of_classical X h)

/-- A diagram without virtual crossings gives back the bracket of the library that is one on a
circle. -/
theorem bracket_eq_unitCircleBracket_of_classical (X : OrientedDiagram)
    (h : ∀ c, X.isVirtual c = false) :
    X.bracket = LinkPoly.unitCircleBracket X.code := by
  let e : X.State ≃ X.code.State :=
    Equiv.arrowCongr (Equiv.subtypeUnivEquiv h) (Equiv.refl Bool)
  rw [LinkDiagram.bracket, LinkPoly.unitCircleBracket]
  refine Fintype.sum_equiv e _ _ fun s => ?_
  have hsm : X.smoothPerm s = X.code.smoothPerm (e s) := by
    ext d : 1
    show X.smooth s d = X.code.smooth (e s) d
    rw [show X.smooth s d = X.code.smooth (fun _ => s ⟨d.1, h _⟩) d from dif_pos (h _)]
    rfl
  have hcount : ∀ b, (Finset.univ.filter fun c => s c = b).card =
      (Finset.univ.filter fun c => e s c = b).card := fun b =>
    Finset.card_equiv (Equiv.subtypeUnivEquiv h) fun c => by
      simp [e, Equiv.arrowCongr, Equiv.subtypeUnivEquiv]
  rw [LinkDiagram.stateExponent, hcount, hcount, delta, LinkDiagram.numCircles, PD.numCircles, hsm]

/-- The one-variable bracket is the three-variable one at `B = A⁻¹`, `d = -A² - A⁻²`, read term by
term: both are sums over the same states with the same exponents. -/
theorem bracket_bracketABd (D : LinkDiagram) :
    D.bracket = (D.bracketABd.coeff.sum fun t k =>
      (k : ℤ[T;T⁻¹]) * (T ((t.1.1 : ℤ) - t.1.2) * delta ^ t.2.toNat)) := by
  rw [LinkDiagram.bracketABd, AddMonoidAlgebra.coeff_sum, ← Finsupp.sum_finsetSum_index (by simp)
    (by intro a b₁ b₂; push_cast; ring)]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [AddMonoidAlgebra.coeff_single, Finsupp.sum_single_index (by simp), Int.cast_one, one_mul,
    LinkDiagram.stateExponent]
  congr 2
  show D.numCircles s - 1 = _
  omega

/-- The maximum over the monomials is taken: `A K₂ + A⁻¹ K₁⁵` has degree 5. -/
theorem kDegree_maximum :
    kDegree (MvPolynomial.monomial (Finsupp.single (2 : ℕ+) 1) (T 1) +
      MvPolynomial.monomial (Finsupp.single 1 5) (T (-1))) = 5 := by
  have hne : (Finsupp.single (2 : ℕ+) 1) ≠ Finsupp.single (1 : ℕ+) 5 := by
    simp [Finsupp.single_eq_single_iff]
  rw [kDegree, MvPolynomial.weightedTotalDegree,
    Finset.sup_congr (show _ = ({Finsupp.single (2 : ℕ+) 1, Finsupp.single 1 5} : Finset (ℕ+ →₀ ℕ)) from ?_)
      fun _ _ => rfl]
  · simp [Finsupp.weight_single]
  · ext m
    simp only [MvPolynomial.mem_support_iff, MvPolynomial.coeff_add, MvPolynomial.coeff_monomial,
      Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro h
      by_contra h'
      push Not at h'
      exact h (by simp [Ne.symm h'.1, Ne.symm h'.2])
    · rintro (rfl | rfl)
      · rw [if_pos rfl, if_neg (Ne.symm hne), add_zero]
        exact (isUnit_T (R := ℤ) 1).ne_zero
      · rw [if_neg hne, if_pos rfl, zero_add]
        exact (isUnit_T (R := ℤ) (-1)).ne_zero

/-- The virtual Hopf link has `k`-degree 1, as the source says. -/
theorem kDegree_virtualHopf : kDegree virtualHopf.arrowPolynomial = 1 := by
  have h : virtualHopf.arrowPolynomial = MvPolynomial.monomial 0 (-T 3 * T (-1)) +
      MvPolynomial.monomial (Finsupp.single 1 1) (-T 3 * T 1) := by
    rw [arrowPolynomial_virtualHopf, mul_add, MvPolynomial.monomial_zero',
      ← MvPolynomial.C_mul_X_eq_monomial, map_mul, map_mul]
    ring
  have hne : (0 : ℕ+ →₀ ℕ) ≠ Finsupp.single 1 1 :=
    Ne.symm (Finsupp.single_ne_zero.2 (Nat.one_ne_zero))
  have hu : ∀ n : ℤ, (-T 3 * T n : ℤ[T;T⁻¹]) ≠ 0 := fun n =>
    mul_ne_zero (neg_ne_zero.2 (isUnit_T (R := ℤ) 3).ne_zero) (isUnit_T (R := ℤ) n).ne_zero
  rw [h, kDegree, MvPolynomial.weightedTotalDegree,
    Finset.sup_congr (show _ = ({0, Finsupp.single 1 1} : Finset (ℕ+ →₀ ℕ)) from ?_) fun _ _ => rfl]
  · simp [Finsupp.weight_single]
  · ext m
    simp only [MvPolynomial.mem_support_iff, MvPolynomial.coeff_add, MvPolynomial.coeff_monomial,
      Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro h
      by_contra h'
      push Not at h'
      exact h (by simp [Ne.symm h'.1, Ne.symm h'.2])
    · rintro (rfl | rfl)
      · rw [if_pos rfl, if_neg (Ne.symm hne), add_zero]
        exact hu (-1)
      · rw [if_neg hne, if_pos rfl, zero_add]
        exact hu 1

theorem stateData_virtualTorus :
    stateData virtualTorus = {(-3, 3, {0, 1, 0}), (-1, 2, {0, 1}), (-1, 2, {0, 1}), (1, 1, {1}),
      (-1, 2, {1, 0}), (1, 1, {1}), (1, 1, {1}), (3, 1, {0})} := by
  decide +kernel

theorem stateData_virtualTorusReversed :
    stateData virtualTorusReversed = {(-3, 3, {0, 0, 0}), (-1, 2, {0, 0}), (-1, 2, {0, 0}),
      (1, 1, {0}), (-1, 2, {0, 0}), (1, 1, {0}), (1, 1, {0}), (3, 1, {1})} := by
  decide +kernel

/-- The source's values for its two virtual torus links, which differ in the direction of one
component: `K₁ (A⁻⁷ - A⁻³) + A³ + K₁ A` and `A⁻⁷ - A⁻³ + A + K₁ A³`. -/
theorem arrowBracket_virtualTorus :
    virtualTorus.arrowBracket =
        MvPolynomial.X 1 * (MvPolynomial.C (T (-7)) - MvPolynomial.C (T (-3))) +
          MvPolynomial.C (T 3) + MvPolynomial.X 1 * MvPolynomial.C (T 1) ∧
      virtualTorusReversed.arrowBracket =
        MvPolynomial.C (T (-7)) - MvPolynomial.C (T (-3)) + MvPolynomial.C (T 1) +
          MvPolynomial.X 1 * MvPolynomial.C (T 3) := by
  have h : (MvPolynomial.C (T 1) * MvPolynomial.C (T (-1)) : MvPolynomial ℕ+ ℤ[T;T⁻¹]) = 1 := by
    rw [← map_mul, ← T_add]; simp
  constructor <;> rw [arrowBracket_eq_stateData]
  all_goals
    simp only [stateData_virtualTorus, stateData_virtualTorusReversed, Multiset.insert_eq_cons,
      Multiset.map_cons, Multiset.map_singleton, Multiset.sum_cons, Multiset.sum_singleton,
      Multiset.prod_cons, Multiset.prod_singleton, loopValue_zero,
      show loopValue 1 = MvPolynomial.X 1 from loopValue_succ 0, mul_one, one_mul, pow_zero,
      pow_one, Nat.reduceSub, delta]
    simp only [show (T (-7) : ℤ[T;T⁻¹]) = T (-1) ^ 7 by simp [T_pow],
      show (T (-3) : ℤ[T;T⁻¹]) = T (-1) ^ 3 by simp [T_pow],
      show (T 3 : ℤ[T;T⁻¹]) = T 1 ^ 3 by simp [T_pow],
      show (T 2 : ℤ[T;T⁻¹]) = T 1 ^ 2 by simp [T_pow],
      show (T (-2) : ℤ[T;T⁻¹]) = T (-1) ^ 2 by simp [T_pow], map_mul, map_sub, map_neg, map_pow]
    generalize (MvPolynomial.C (T 1) : MvPolynomial ℕ+ ℤ[T;T⁻¹]) = A,
      (MvPolynomial.C (T (-1)) : MvPolynomial ℕ+ ℤ[T;T⁻¹]) = B at h ⊢
  · linear_combination
      MvPolynomial.X 1 * (A * (A ^ 2 * B ^ 2 + A * B - 2) + 2 * B ^ 3 * (A * B + 1)) * h
  · linear_combination (A * (A ^ 2 * B ^ 2 + A * B - 2) + 2 * B ^ 3 * (A * B + 1)) * h

/-- The bracket from the data of the states. -/
theorem bracket_eq_stateData (X : OrientedDiagram) :
    X.bracket = ((stateData X).map fun t => T t.1 * delta ^ (t.2.1 - 1)).sum := by
  rw [stateData, Multiset.map_map]
  rfl

/-- The normalised brackets of the examples: the trefoil has the value of the classical theory,
while the virtualised trefoil and the knot of Kishino have the value 1 of the unknot. -/
theorem normalizedBracket_examples :
    trefoil.normalizedBracket = T (-4) + T (-12) - T (-16) ∧
      virtualisedTrefoil.normalizedBracket = 1 ∧ kishino.normalizedBracket = 1 := by
  have h : (T 1 * T (-1) : ℤ[T;T⁻¹]) = 1 := by rw [← T_add]; simp
  have hd : stateData trefoil = {(-3, 3, {0, 0, 0}), (-1, 2, {0, 0}), (-1, 2, {0, 0}),
      (1, 1, {0}), (-1, 2, {0, 0}), (1, 1, {0}), (1, 1, {0}), (3, 2, {0, 0})} := by
    decide +kernel
  refine ⟨?_, ?_, ?_⟩
  · rw [OrientedDiagram.normalizedBracket, writheFactor_eq, bracket_eq_stateData, hd,
      show trefoil.writhe = 3 by decide +kernel, zpow_neg, ← inv_zpow, zpow_ofNat,
      Units.val_pow_eq_pow_val, inv_negT]
    simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton,
      Multiset.sum_cons, Multiset.sum_singleton, pow_zero, pow_one, mul_one, Nat.reduceSub, delta]
    simp only [show (T (-3) : ℤ[T;T⁻¹]) = T (-1) ^ 3 by simp [T_pow],
      show (T (-4) : ℤ[T;T⁻¹]) = T (-1) ^ 4 by simp [T_pow],
      show (T (-12) : ℤ[T;T⁻¹]) = T (-1) ^ 12 by simp [T_pow],
      show (T (-16) : ℤ[T;T⁻¹]) = T (-1) ^ 16 by simp [T_pow],
      show (T 3 : ℤ[T;T⁻¹]) = T 1 ^ 3 by simp [T_pow],
      show (T 2 : ℤ[T;T⁻¹]) = T 1 ^ 2 by simp [T_pow],
      show (T (-2) : ℤ[T;T⁻¹]) = T (-1) ^ 2 by simp [T_pow]]
    generalize (T 1 : ℤ[T;T⁻¹]) = A, (T (-1) : ℤ[T;T⁻¹]) = B at h ⊢
    linear_combination
      (A ^ 4 * B ^ 8 - A ^ 3 * B ^ 11 + A ^ 3 * B ^ 7 + A ^ 2 * B ^ 6 - 2 * A * B ^ 13 +
        3 * A * B ^ 9 + A * B ^ 5 - 2 * B ^ 12 + B ^ 4) * h
  · rw [OrientedDiagram.normalizedBracket, writheFactor_eq, bracket_eq_stateData,
      stateData_virtualisedTrefoil, show virtualisedTrefoil.writhe = 1 by decide +kernel,
      zpow_neg, zpow_one, inv_negT]
    simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton,
      Multiset.sum_cons, Multiset.sum_singleton, pow_zero, pow_one, mul_one, Nat.reduceSub, delta]
    simp only [show (T (-3) : ℤ[T;T⁻¹]) = T (-1) ^ 3 by simp [T_pow],
      show (T 3 : ℤ[T;T⁻¹]) = T 1 ^ 3 by simp [T_pow],
      show (T 2 : ℤ[T;T⁻¹]) = T 1 ^ 2 by simp [T_pow],
      show (T (-2) : ℤ[T;T⁻¹]) = T (-1) ^ 2 by simp [T_pow]]
    generalize (T 1 : ℤ[T;T⁻¹]) = A, (T (-1) : ℤ[T;T⁻¹]) = B at h ⊢
    linear_combination
      (-A ^ 3 * B ^ 3 + A ^ 2 * B ^ 2 - A * B ^ 5 + A * B + 2 * B ^ 4 + 1) * h
  · rw [OrientedDiagram.normalizedBracket, writheFactor_eq, bracket_eq_stateData,
      stateData_kishino, show kishino.writhe = 0 by decide +kernel, neg_zero, zpow_zero]
    simp only [Units.val_one, one_mul, Multiset.insert_eq_cons, Multiset.map_cons,
      Multiset.map_singleton, Multiset.sum_cons, Multiset.sum_singleton, pow_zero, pow_one,
      mul_one, Nat.reduceSub, delta, T_zero]
    simp only [show (T (-4) : ℤ[T;T⁻¹]) = T (-2) ^ 2 by simp [T_pow],
      show (T 4 : ℤ[T;T⁻¹]) = T 2 ^ 2 by simp [T_pow]]
    have h2 : (T 2 * T (-2) : ℤ[T;T⁻¹]) = 1 := by rw [← T_add]; simp
    generalize (T 2 : ℤ[T;T⁻¹]) = A, (T (-2) : ℤ[T;T⁻¹]) = B at h2 ⊢
    linear_combination (-2 : ℤ[T;T⁻¹]) * h2

/-- Without virtual crossings `d` times the normalised bracket is `(-A³)^(-w)` times the Kauffman
bracket of the library, in which a circle counts `d`. -/
theorem delta_mul_normalizedBracket_of_classical (X : OrientedDiagram)
    (h : ∀ c, X.isVirtual c = false) (hX : 0 < X.code.numCrossings ∨ 0 < X.code.loops) :
    delta * X.normalizedBracket =
      (((-(isUnit_T (R := ℤ) 3).unit) ^ (-X.writhe) : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) *
        LinkPoly.kauffmanBracket X.code := by
  rw [OrientedDiagram.normalizedBracket, mul_left_comm, delta_mul_bracket_of_classical X h hX,
    writheFactor_eq]

/-- A second and a third move keep the bracket. -/
theorem bracket_moves :
    bigon.bracket = (circles 2).bracket ∧
      triangleBefore.bracket = triangleAfter.bracket := by
  have hb : stateData bigon = {(-2, 1, {0}), (0, 2, {0, 0}), (0, 2, {0, 0}), (2, 1, {0})} ∧
      stateData (circles 2) = {(0, 2, 0)} := by decide +kernel
  refine ⟨?_, ?_⟩
  · rw [bracket_eq_stateData, bracket_eq_stateData, hb.1, hb.2]
    simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton,
      Multiset.sum_cons, Multiset.sum_singleton, pow_zero, pow_one, mul_one, Nat.reduceSub, delta,
      T_zero, one_mul]
    ring
  · rw [bracket_eq_stateData, bracket_eq_stateData,
      show stateData triangleBefore = stateData triangleAfter by decide +kernel]

/-- The unnormalised polynomial and the bracket are kept by isotopy, by the classical second and
third moves and by the virtual and mixed moves. -/
theorem arrowBracket_of_move {X Y : OrientedDiagram}
    (h : X.IsPlanarIsotopic Y ∨ X.IsClassicalMove2 Y ∨ X.IsClassicalMove3 Y ∨ X.IsVirtualMove Y)
    (hX : 0 < X.code.numComponentsB) :
    X.arrowBracket = Y.arrowBracket ∧ X.bracket = Y.bracket := by
  have hb : X.arrowBracket = Y.arrowBracket := by
    rcases h with h | h | h | h
    · exact Arrow.arrowBracket_eq_of_sameSum (Arrow.sameSum_of_isPlanarIsotopic h) hX
    · exact Arrow.arrowBracket_eq_of_sameSum (Arrow.sameSum_of_isClassicalMove2 h) hX
    · exact Arrow.arrowBracket_eq_of_sameSum (Arrow.sameSum_of_isClassicalMove3 h) hX
    · exact Arrow.arrowBracket_eq_of_sameSum (Arrow.sameSum_of_isVirtualMove h) hX
  have he : ∀ Z : OrientedDiagram,
      MvPolynomial.eval (fun _ : ℕ+ => (1 : ℤ[T;T⁻¹])) Z.arrowBracket = Z.bracket :=
    fun Z => by
    rw [OrientedDiagram.arrowBracket, LinkDiagram.bracket, map_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [map_mul, MvPolynomial.eval_C, OrientedDiagram.stateValue, map_prod,
      Finset.prod_eq_one fun d _ => ?_, mul_one]
    unfold loopValue
    split_ifs
    · exact MvPolynomial.eval_X _
    · exact map_one _
  exact ⟨hb, by rw [← he X, ← he Y, hb]⟩

/-- A classical diagram has `k`-degree 0, as the source's theorem says. -/
theorem kDegree_of_classical (X : OrientedDiagram) (h : ∀ c, X.isVirtual c = false) :
    kDegree X.arrowPolynomial = 0 := by
  have h0 : X.numVirtual = 0 := by simp [LinkDiagram.numVirtual, h]
  exact Nat.le_zero.1 (h0 ▸ X.kDegree_arrowPolynomial_le_numVirtual)

/-- One state of the virtual Hopf link has a loop with arrow number 1. -/
theorem exists_arrowNumber_one :
    ∃ s : virtualHopf.State, ∃ d : virtualHopf.code.Dart,
      d ∈ virtualHopf.loopBases s ∧ arrowNumber (virtualHopf.cuspSides s d) = 1 := by
  decide +kernel

/-- Where two circles result from a positive curl, its crossing has the `A`-smoothing. -/
theorem stateExponent_kinkPositive :
    ∀ s : kinkPositive.State, kinkPositive.numCircles s = 2 →
      kinkPositive.stateExponent s = 1 := by
  decide +kernel

/-- The trefoil of writhe 3 has the reduced bracket `A⁻⁷ - A⁻³ - A⁵`, as a circle has the bracket 1,
and the unreduced bracket `d (A⁻⁷ - A⁻³ - A⁵)`, as a circle has the bracket `d`. -/
theorem bracket_trefoil :
    trefoil.bracket = T (-7) - T (-3) - T 5 ∧
      trefoil.bracket false = delta * (T (-7) - T (-3) - T 5) := by
  have h : (T 1 * T (-1) : ℤ[T;T⁻¹]) = 1 := by rw [← T_add]; simp
  have hd : stateData trefoil = {(-3, 3, {0, 0, 0}), (-1, 2, {0, 0}), (-1, 2, {0, 0}),
      (1, 1, {0}), (-1, 2, {0, 0}), (1, 1, {0}), (1, 1, {0}), (3, 2, {0, 0})} := by
    decide +kernel
  have hv : trefoil.bracket = T (-7) - T (-3) - T 5 := by
    rw [bracket_eq_stateData, hd]
    simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton,
      Multiset.sum_cons, Multiset.sum_singleton, pow_zero, pow_one, mul_one, Nat.reduceSub, delta]
    simp only [show (T (-7) : ℤ[T;T⁻¹]) = T (-1) ^ 7 by simp [T_pow],
      show (T (-3) : ℤ[T;T⁻¹]) = T (-1) ^ 3 by simp [T_pow],
      show (T 5 : ℤ[T;T⁻¹]) = T 1 ^ 5 by simp [T_pow],
      show (T 3 : ℤ[T;T⁻¹]) = T 1 ^ 3 by simp [T_pow],
      show (T 2 : ℤ[T;T⁻¹]) = T 1 ^ 2 by simp [T_pow],
      show (T (-2) : ℤ[T;T⁻¹]) = T (-1) ^ 2 by simp [T_pow]]
    generalize (T 1 : ℤ[T;T⁻¹]) = A, (T (-1) : ℤ[T;T⁻¹]) = B at h ⊢
    linear_combination (-3 * A + A ^ 3 * B ^ 2 + 2 * B ^ 3 * (A * B + 1)) * h
  exact ⟨hv, hv ▸ (FurtherTheory.VirtualBracket.delta_mul_bracket (.inl (by decide))).symm⟩

/-! ### The rules of the bracket -/

open FurtherTheory in
/-- At each classical crossing of each virtual diagram the bracket, in either normalisation, is `A`
times that of the `A`-smoothing plus `A⁻¹` times that of the `B`-smoothing. -/
theorem bracket_smoothing (D : LinkDiagram) (c : D.ClassicalCrossing) (r : Bool) :
    D.bracket r = T 1 * (VirtualBracket.smoothed D c false).bracket r +
      T (-1) * (VirtualBracket.smoothed D c true).bracket r :=
  VirtualBracket.bracket_expand c r

open FurtherTheory in
/-- A further circle, disjoint from a diagram, multiplies its unreduced bracket by `d`, and if the
diagram has a curve the reduced one as well. -/
theorem bracket_disjointCircle (D : LinkDiagram) :
    (VirtualBracket.withCircle D).bracket false = delta * D.bracket false ∧
      (0 < D.code.numCrossings ∨ 0 < D.code.loops →
        (VirtualBracket.withCircle D).bracket = delta * D.bracket) :=
  ⟨VirtualBracket.bracket_false_withCircle D, VirtualBracket.bracket_withCircle⟩

open FurtherTheory in
/-- With virtual crossings only, `n + 1` curves have the bracket `d ^ n`, so a circle that crosses
itself virtually has the bracket of a circle. -/
theorem bracket_without_classical (D : LinkDiagram) [IsEmpty D.ClassicalCrossing] (n : ℕ)
    (hn : D.numCircles isEmptyElim = n + 1) : D.bracket = delta ^ n :=
  VirtualBracket.bracket_of_isEmpty n hn

open FurtherTheory in
/-- On every virtual diagram with a curve the unreduced bracket, in which a circle counts `d`, is `d`
times the reduced one, in which it counts 1. -/
theorem delta_mul_bracket (D : LinkDiagram) (hD : 0 < D.code.numCrossings ∨ 0 < D.code.loops) :
    delta * D.bracket = D.bracket false :=
  VirtualBracket.delta_mul_bracket hD

/-- Unreduced, `m` circles have the bracket `d ^ m`: one circle has `d`, the diagram with no curve
has 1. -/
theorem bracket_false_circles (m : ℕ) : (circles m).bracket false = delta ^ m := by
  have : IsEmpty (circles m).ClassicalCrossing := ⟨fun c => c.1.elim0⟩
  have : IsEmpty (circles m).code.Dart := ⟨fun d => d.1.elim0⟩
  have hc : ∀ s, (circles m).numCircles s = m := fun s => by
    rw [LinkDiagram.numCircles, numCycles]
    simp only [Fintype.card_eq_zero_iff.2 inferInstance, Nat.zero_div, Nat.zero_add]
    rfl
  have he : ∀ s, (circles m).stateExponent s = 0 := fun s => by
    simp [LinkDiagram.stateExponent, Finset.univ_eq_empty]
  simp [LinkDiagram.bracket, hc, he]

/-- One circle has the bracket 1, and so has the diagram with no curve. -/
theorem bracket_circle : (circles 1).bracket = 1 ∧ (circles 0).bracket = 1 := by
  refine ⟨(bracket_circles 0).1.trans (pow_zero _), ?_⟩
  have : IsEmpty (circles 0).ClassicalCrossing := ⟨fun c => c.1.elim0⟩
  rw [LinkDiagram.bracket, Fintype.sum_unique,
    show ∀ s : (circles 0).State, (circles 0).numCircles s = 0 by decide +kernel,
    show ∀ s : (circles 0).State, (circles 0).stateExponent s = 0 by decide +kernel]
  simp

/-- The virtual Hopf link has the bracket `A + A⁻¹`, which is not that of two circles. -/
theorem bracket_virtualHopf :
    virtualHopf.bracket = T 1 + T (-1) ∧ virtualHopf.bracket ≠ (circles 2).bracket := by
  have h : virtualHopf.bracket = T 1 + T (-1) := by
    rw [bracket_eq_stateData, stateData_virtualHopf]
    simp [add_comm]
  refine ⟨h, fun e => ?_⟩
  have h2 := congrArg (eval₂ (Int.castRingHom ℤ) 1) (h.symm.trans (e.trans (bracket_circles 1).1))
  simp [delta] at h2

/-- The two virtual torus links have one picture, and the bracket does not see the directions of
the curves: it is `A⁻⁷ - A⁻³ + A + A³` for both. -/
theorem bracket_virtualTorus :
    virtualTorus.bracket = T (-7) - T (-3) + T 1 + T 3 ∧
      virtualTorusReversed.bracket = virtualTorus.bracket := by
  have h : (T 1 * T (-1) : ℤ[T;T⁻¹]) = 1 := by rw [← T_add]; simp
  refine ⟨?_, rfl⟩
  rw [bracket_eq_stateData, stateData_virtualTorus]
  simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton, Multiset.sum_cons,
    Multiset.sum_singleton, mul_one, pow_zero, pow_one, Nat.reduceSub, delta]
  simp only [show (T (-7) : ℤ[T;T⁻¹]) = T (-1) ^ 7 by simp [T_pow],
    show (T (-3) : ℤ[T;T⁻¹]) = T (-1) ^ 3 by simp [T_pow],
    show (T 3 : ℤ[T;T⁻¹]) = T 1 ^ 3 by simp [T_pow],
    show (T 2 : ℤ[T;T⁻¹]) = T 1 ^ 2 by simp [T_pow],
    show (T (-2) : ℤ[T;T⁻¹]) = T (-1) ^ 2 by simp [T_pow]]
  generalize (T 1 : ℤ[T;T⁻¹]) = A, (T (-1) : ℤ[T;T⁻¹]) = B at h ⊢
  linear_combination (A * (A ^ 2 * B ^ 2 + A * B - 2) + 2 * B ^ 3 * (A * B + 1)) * h

/-- With the writhe factor both polynomials are unchanged by the first move as well: diagrams of
one virtual link have one arrow polynomial and one normalised bracket. -/
theorem normalized_of_equivalent {X Y : OrientedDiagram} (h : X.Equivalent Y)
    (hX : 0 < X.code.numComponentsB) :
    X.arrowPolynomial = Y.arrowPolynomial ∧ X.normalizedBracket = Y.normalizedBracket :=
  ⟨(Arrow.invariant_of_equivalent h).2 hX, normalizedBracket_eq_of_equivalent h hX⟩

end Virtual.ArrowPolynomialSanity
