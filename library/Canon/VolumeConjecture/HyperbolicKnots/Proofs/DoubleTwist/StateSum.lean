/-
The coloured vertex sum of a double twist diagram as a sum over the ends of its two bands.
-/
import Canon.Lemmas.ColoredJones.Tail.NugatorySum
import Canon.Lemmas.LinkPoly.ChebyshevFraming
import Canon.Lemmas.FurtherNotions.ColouredJones.ClosureSum
import Canon.VolumeConjecture.HyperbolicKnots.Proofs.DoubleTwist.BandSum
import Canon.VolumeConjecture.HyperbolicKnots.Proofs.DoubleTwist.Turning

/-!
# The vertex sum of two bands

A state of a diagram with two bands is given by the counts on its arcs, which form a path of pairs
along each band.  So the sum of the weights of the states is a sum of products of entries of powers
of two matrices, one for each band.

## Main definitions

* `KashaevVolumeConjecture.DoubleTwist.Chart.count`: the counts of a state.
* `KashaevVolumeConjecture.DoubleTwist.weightMatrix`: the weight of a crossing of a band.

## Main results

* `KashaevVolumeConjecture.DoubleTwist.Chart.sum_vertexWeight`: the open vertex sum of two bands.
-/

open Equiv Finset CombinatorialMapB Diagram ColoredJones.Tail

namespace KashaevVolumeConjecture.DoubleTwist

variable {n m N : ℕ}

/-- The counts at the crossings of two bands, from those on the arcs: the arc at the upper left end
of the horizontal band has the count `x`, the one at the lower left end has none, the arcs on the
right have the counts `X`, and `s`, `t` are the counts inside the two bands. -/
def count (x : Fin (N + 1)) (X : Pair N) (s : Fin n → Pair N) (t : Fin m → Pair N) :
    Fin (n + 1) ⊕ Fin (m + 1) → ZMod 4 → Fin (N + 1)
  | .inl i, k =>
    if k = 0 then ((Fin.cons (x, 0) s : Fin (n + 1) → Pair N) i).1
    else if k = 1 then ((Fin.cons (x, 0) s : Fin (n + 1) → Pair N) i).2
    else if k = 2 then ((Fin.snoc s X : Fin (n + 1) → Pair N) i).2.rev
    else ((Fin.snoc s X : Fin (n + 1) → Pair N) i).1.rev
  | .inr j, k =>
    if k = 0 then ((Fin.snoc t (0, X.2.rev) : Fin (m + 1) → Pair N) j).1.rev
    else if k = 1 then ((Fin.cons (x.rev, X.1) t : Fin (m + 1) → Pair N) j).1
    else if k = 2 then ((Fin.cons (x.rev, X.1) t : Fin (m + 1) → Pair N) j).2
    else ((Fin.snoc t (0, X.2.rev) : Fin (m + 1) → Pair N) j).2.rev

variable {D : PD} (C : Chart D n m)

/-- The counts at the darts of a diagram with two bands. -/
def Chart.count (x : Fin (N + 1)) (X : Pair N) (s : Fin n → Pair N) (t : Fin m → Pair N)
    (d : D.Dart) : Fin (N + 1) :=
  DoubleTwist.count x X s t (C.crossing.symm d.1) d.2

section Counts

variable (x : Fin (N + 1)) (X : Pair N) (s : Fin n → Pair N) (t : Fin m → Pair N)

/-- The count at a named crossing. -/
theorem Chart.count_crossing (y : Fin (n + 1) ⊕ Fin (m + 1)) (i : ZMod 4) :
    C.count x X s t (C.crossing y, i) = DoubleTwist.count x X s t y i := by
  rw [Chart.count, Equiv.symm_apply_apply]

/-- The counts at the two ends of an arc are complementary. -/
theorem Chart.count_edge (d : D.Dart) : C.count x X s t (D.edge d) = (C.count x X s t d).rev := by
  refine C.forall_dart (P := fun d => C.count x X s t (D.edge d) = (C.count x X s t d).rev)
    (fun d h => ?_) (fun i => ?_) (fun i => ?_) (fun j => ?_) (fun j => ?_) ?_ ?_ ?_ ?_ d
  · rw [D.edge_edge, h, Fin.rev_rev]
  · rw [C.upper, count_crossing, count_crossing]
    simp [DoubleTwist.count, Chart.dart_ne]
  · rw [C.lower, count_crossing, count_crossing]
    simp [DoubleTwist.count, Chart.dart_ne]
  · rw [C.left, count_crossing, count_crossing]
    simp [DoubleTwist.count, Chart.dart_ne]
  · rw [C.right, count_crossing, count_crossing]
    simp [DoubleTwist.count, Chart.dart_ne]
  · rw [C.northWest, count_crossing, count_crossing]
    simp [DoubleTwist.count, Chart.dart_ne]
  · rw [C.northEast, count_crossing, count_crossing]
    simp [DoubleTwist.count, Chart.dart_ne]
  · rw [C.southWest, count_crossing, count_crossing]
    simp [DoubleTwist.count, Chart.dart_ne]
  · rw [C.southEast, count_crossing, count_crossing]
    simp [DoubleTwist.count, Chart.dart_ne]

end Counts

/-- The counts of a state determine the data. -/
theorem Chart.count_injective {x x' : Fin (N + 1)} {X X' : Pair N} {s s' : Fin n → Pair N}
    {t t' : Fin m → Pair N} (h : C.count x X s t = C.count x' X' s' t') :
    x = x' ∧ X = X' ∧ s = s' ∧ t = t' := by
  have h1 (y : Fin (n + 1) ⊕ Fin (m + 1)) (i : ZMod 4) :
      DoubleTwist.count x X s t y i = DoubleTwist.count x' X' s' t' y i := by
    rw [← C.count_crossing, ← C.count_crossing, h]
  refine ⟨?_, Prod.ext ?_ ?_, funext fun i => Prod.ext ?_ ?_, funext fun j => Prod.ext ?_ ?_⟩
  · simpa [DoubleTwist.count] using h1 (.inl 0) 0
  · simpa [DoubleTwist.count, dart_ne] using h1 (.inr 0) 2
  · simpa [DoubleTwist.count, dart_ne] using h1 (.inr (Fin.last m)) 3
  · simpa [DoubleTwist.count, dart_ne] using h1 (.inl i.succ) 0
  · simpa [DoubleTwist.count, dart_ne] using h1 (.inl i.succ) 1
  · simpa [DoubleTwist.count, dart_ne] using h1 (.inr j.succ) 1
  · simpa [DoubleTwist.count, dart_ne] using h1 (.inr j.succ) 2

/-- Complementary counts without strands at the lower left end come from the data. -/
theorem Chart.exists_count {c : D.Dart → Fin (N + 1)} (hc : ∀ d, c (D.edge d) = (c d).rev)
    (h0 : c (C.crossing (.inl 0), 1) = 0) : ∃ x X s t, C.count x X s t = c := by
  have h1 (d : D.Dart) : c d = (c (D.edge d)).rev := by rw [hc, Fin.rev_rev]
  refine ⟨c (C.crossing (.inl 0), 0),
    (c (C.crossing (.inr 0), 2), c (C.crossing (.inr (Fin.last m)), 3)),
    fun i => (c (C.crossing (.inl i.succ), 0), c (C.crossing (.inl i.succ), 1)),
    fun j => (c (C.crossing (.inr j.succ), 1), c (C.crossing (.inr j.succ), 2)), funext ?_⟩
  refine C.forall_dart (fun d h => ?_) (fun i => ?_) (fun i => ?_) (fun j => ?_) (fun j => ?_)
    ?_ ?_ ?_ ?_
  · rw [C.count_edge, h, hc]
  · rw [h1 (C.crossing (.inl i.castSucc), 3), C.upper, count_crossing]
    simp [DoubleTwist.count, dart_ne]
  · rw [h1 (C.crossing (.inl i.castSucc), 2), C.lower, count_crossing]
    simp [DoubleTwist.count, dart_ne]
  · rw [h1 (C.crossing (.inr j.castSucc), 0), C.left, count_crossing]
    simp [DoubleTwist.count]
  · rw [h1 (C.crossing (.inr j.castSucc), 3), C.right, count_crossing]
    simp [DoubleTwist.count, dart_ne]
  · rw [count_crossing]
    simp [DoubleTwist.count]
  · rw [h1 (C.crossing (.inl (Fin.last n)), 3), C.northEast, count_crossing]
    simp [DoubleTwist.count, dart_ne]
  · rw [count_crossing, h0]
    simp [DoubleTwist.count, dart_ne]
  · rw [h1 (C.crossing (.inl (Fin.last n)), 2), C.southEast, count_crossing]
    simp [DoubleTwist.count, dart_ne]

variable {R : Type*} [CommRing R] (η A : Rˣ) (φ : PowerSeries ℤ →+* R)

/-- The weight of a crossing between two pairs of parallel strands, with the turns of its arcs. -/
noncomputable def weightMatrix (N : ℕ) (t : Bool) : Matrix (Pair N) (Pair N) R := fun X Y =>
  (if (X.1 + X.2 : ℤ) = Y.1 + Y.2 then
    if t then crossingWeight η A φ N X.1 X.2 (N - Y.2) (N - Y.1)
    else crossingWeight η A φ N X.2 (N - Y.2) (N - Y.1) X.1
  else 0) * ↑(η ^ ((X.1 : ℤ) - X.2 + Y.1 - Y.2))

/-- The complementary count. -/
theorem cast_rev (i : Fin (N + 1)) : ((i.rev : ℕ) : ℤ) = N - i := by
  rw [Fin.val_rev]
  omega

section LocalWeight

variable {c : D.Crossing} {p : Bool} {m : D.Dart → ℤ} {U V : Pair N}

/-- The weight of a crossing between the strands on its left and on its right. -/
theorem localWeight_right (hp : D.oddOver c = p) (h0 : m (c, 0) = U.1) (h1 : m (c, 1) = U.2)
    (h2 : m (c, 2) = N - V.2) (h3 : m (c, 3) = N - V.1) :
    D.localWeight η A φ N m c = weightMatrix η A φ N p U V *
      ↑(η ^ (-U.1 + U.2 - V.1 + V.2 : ℤ)) := by
  have key : (U.1 + U.2 + (N - V.2) + (N - V.1) = (2 * N : ℤ)) ↔ (U.1 + U.2 : ℤ) = V.1 + V.2 := by
    omega
  rw [weightMatrix, mul_assoc, ← Units.val_mul, ← zpow_add,
    show (U.1 : ℤ) - U.2 + V.1 - V.2 + (-U.1 + U.2 - V.1 + V.2) = 0 by ring, zpow_zero,
    Units.val_one, mul_one, PD.localWeight, PD.underStart, hp, PD.sum_crossing _ 0]
  have e1 : (0 : ZMod 4) + 1 = 1 := rfl
  have e2 : (0 : ZMod 4) + 2 = 2 := rfl
  have e3 : (0 : ZMod 4) + 3 = 3 := rfl
  have e4 : (1 : ZMod 4) + 1 = 2 := rfl
  have e5 : (1 : ZMod 4) + 2 = 3 := rfl
  have e6 : (1 : ZMod 4) + 3 = 0 := rfl
  cases p <;> simp only [Bool.false_eq_true, if_false, if_true, e1, e2, e3, e4, e5, e6, h0, h1, h2,
    h3, key]

/-- The weight of a crossing between the strands below and above. -/
theorem localWeight_top (hp : D.oddOver c = p) (h1 : m (c, 1) = U.1) (h2 : m (c, 2) = U.2)
    (h0 : m (c, 0) = N - V.1) (h3 : m (c, 3) = N - V.2) :
    D.localWeight η A φ N m c = weightMatrix η A φ N (!p) U V *
      ↑(η ^ (-U.1 + U.2 - V.1 + V.2 : ℤ)) := by
  have key : ((N - V.1 : ℤ) + U.1 + U.2 + (N - V.2) = (2 * N : ℤ)) ↔
      (U.1 + U.2 : ℤ) = V.1 + V.2 := by
    omega
  rw [weightMatrix, mul_assoc, ← Units.val_mul, ← zpow_add,
    show (U.1 : ℤ) - U.2 + V.1 - V.2 + (-U.1 + U.2 - V.1 + V.2) = 0 by ring, zpow_zero,
    Units.val_one, mul_one, PD.localWeight, PD.underStart, hp, PD.sum_crossing _ 0]
  have e1 : (0 : ZMod 4) + 1 = 1 := rfl
  have e2 : (0 : ZMod 4) + 2 = 2 := rfl
  have e3 : (0 : ZMod 4) + 3 = 3 := rfl
  have e4 : (1 : ZMod 4) + 1 = 2 := rfl
  have e5 : (1 : ZMod 4) + 2 = 3 := rfl
  have e6 : (1 : ZMod 4) + 3 = 0 := rfl
  cases p
  · simp only [Bool.false_eq_true, Bool.not_false, if_false, if_true, e1, e2, e3, e4, e5, e6, h0,
      h1, h2, h3, key]
  · simp only [Bool.false_eq_true, Bool.not_true, if_false, if_true, e1, e2, e3, h0, h1, h2, h3,
      key]
    rw [PD.crossingWeight_swap]

end LocalWeight

/-- The weight of a crossing of the horizontal band. -/
theorem Chart.localWeight_inl (x : Fin (N + 1)) (X : Pair N) (s : Fin n → Pair N)
    (t : Fin m → Pair N) (i : Fin (n + 1)) {p : Bool} (hp : D.oddOver (C.crossing (.inl i)) = p) :
    D.localWeight η A φ N (fun d => (C.count x X s t d : ℤ)) (C.crossing (.inl i)) *
        ↑(η ^ ∑ k, turnAt n m (.inl i) k * (DoubleTwist.count x X s t (.inl i) k : ℤ)) =
      weightMatrix η A φ N p ((Fin.cons (x, 0) s : Fin (n + 1) → Pair N) i)
        ((Fin.snoc s X : Fin (n + 1) → Pair N) i) *
          ↑(η ^ (if i = 0 then -4 * (x : ℤ) else 0)) := by
  have c0 : DoubleTwist.count x X s t (.inl i) 0 =
    ((Fin.cons (x, 0) s : Fin (n + 1) → Pair N) i).1 := by simp [DoubleTwist.count]
  have c1 : DoubleTwist.count x X s t (.inl i) 1 =
    ((Fin.cons (x, 0) s : Fin (n + 1) → Pair N) i).2 := by simp [DoubleTwist.count, dart_ne]
  have c2 : DoubleTwist.count x X s t (.inl i) 2 =
    ((Fin.snoc s X : Fin (n + 1) → Pair N) i).2.rev := by simp [DoubleTwist.count, dart_ne]
  have c3 : DoubleTwist.count x X s t (.inl i) 3 =
    ((Fin.snoc s X : Fin (n + 1) → Pair N) i).1.rev := by simp [DoubleTwist.count, dart_ne]
  rw [localWeight_right η A φ hp (by rw [count_crossing, c0]) (by rw [count_crossing, c1])
    (by rw [count_crossing, c2, cast_rev]) (by rw [count_crossing, c3, cast_rev]), mul_assoc,
    ← Units.val_mul, ← zpow_add, PD.sum_crossing _ 0]
  have e1 : (0 : ZMod 4) + 1 = 1 := rfl
  have e2 : (0 : ZMod 4) + 2 = 2 := rfl
  have e3 : (0 : ZMod 4) + 3 = 3 := rfl
  rw [e1, e2, e3, c0, c1, c2, c3, cast_rev, cast_rev]
  refine congrArg _ (congrArg (fun k : ℤ => ((η ^ k : Rˣ) : R)) ?_)
  by_cases hi : i = 0 <;> simp [turnAt, dart_ne, hi] <;> ring

/-- The weight of a crossing of the vertical band. -/
theorem Chart.localWeight_inr (x : Fin (N + 1)) (X : Pair N) (s : Fin n → Pair N)
    (t : Fin m → Pair N) (j : Fin (m + 1)) {p : Bool} (hp : D.oddOver (C.crossing (.inr j)) = p) :
    D.localWeight η A φ N (fun d => (C.count x X s t d : ℤ)) (C.crossing (.inr j)) *
        ↑(η ^ ∑ k, turnAt n m (.inr j) k * (DoubleTwist.count x X s t (.inr j) k : ℤ)) =
      weightMatrix η A φ N (!p) ((Fin.cons (x.rev, X.1) t : Fin (m + 1) → Pair N) j)
        ((Fin.snoc t (0, X.2.rev) : Fin (m + 1) → Pair N) j) *
          ↑(η ^ ((if j = 0 then 2 * (N - x + X.1 : ℤ) else 0) +
            if j = Fin.last m then -2 * (N + X.2 : ℤ) else 0)) := by
  have hU : j = 0 → (((Fin.cons (x.rev, X.1) t : Fin (m + 1) → Pair N) j).1 : ℤ) = N - x ∧
      (((Fin.cons (x.rev, X.1) t : Fin (m + 1) → Pair N) j).2 : ℤ) = X.1 := by
    rintro rfl
    exact ⟨cast_rev x, rfl⟩
  have hV : j = Fin.last m →
      (((Fin.snoc t (0, X.2.rev) : Fin (m + 1) → Pair N) j).1 : ℤ) = 0 ∧
      (((Fin.snoc t (0, X.2.rev) : Fin (m + 1) → Pair N) j).2 : ℤ) = N - X.2 := by
    rintro rfl
    rw [Fin.snoc_last]
    exact ⟨rfl, cast_rev X.2⟩
  have c0 : DoubleTwist.count x X s t (.inr j) 0 =
    ((Fin.snoc t (0, X.2.rev) : Fin (m + 1) → Pair N) j).1.rev := by simp [DoubleTwist.count]
  have c1 : DoubleTwist.count x X s t (.inr j) 1 =
    ((Fin.cons (x.rev, X.1) t : Fin (m + 1) → Pair N) j).1 := by simp [DoubleTwist.count, dart_ne]
  have c2 : DoubleTwist.count x X s t (.inr j) 2 =
    ((Fin.cons (x.rev, X.1) t : Fin (m + 1) → Pair N) j).2 := by simp [DoubleTwist.count, dart_ne]
  have c3 : DoubleTwist.count x X s t (.inr j) 3 =
    ((Fin.snoc t (0, X.2.rev) : Fin (m + 1) → Pair N) j).2.rev := by
      simp [DoubleTwist.count, dart_ne]
  rw [localWeight_top η A φ hp (by rw [count_crossing, c1]) (by rw [count_crossing, c2])
    (by rw [count_crossing, c0, cast_rev]) (by rw [count_crossing, c3, cast_rev]), mul_assoc,
    ← Units.val_mul, ← zpow_add, PD.sum_crossing _ 0]
  have e1 : (0 : ZMod 4) + 1 = 1 := rfl
  have e2 : (0 : ZMod 4) + 2 = 2 := rfl
  have e3 : (0 : ZMod 4) + 3 = 3 := rfl
  rw [e1, e2, e3, c0, c1, c2, c3, cast_rev, cast_rev]
  refine congrArg _ (congrArg (fun k : ℤ => ((η ^ k : Rˣ) : R)) ?_)
  simp only [turnAt, dart_ne, if_true, if_false]
  split_ifs <;> omega

/-- The entries of a power of a matrix are sums over paths. -/
theorem pow_succ_apply {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι R) (k : ℕ)
    (a b : ι) : (M ^ (k + 1)) a b = ∑ t : Fin k → ι, ∏ j,
      M ((Fin.cons a t : Fin (k + 1) → ι) j) ((Fin.snoc t b : Fin (k + 1) → ι) j) := by
  rw [← FurtherNotions.ColouredJones.prod_ofFn_apply fun _ => M, List.ofFn_const, List.prod_replicate]

/-- The weight of the counts of the data. -/
theorem Chart.prod_localWeight {p q : Bool} (hp : ∀ i, D.oddOver (C.crossing (.inl i)) = p)
    (hq : ∀ j, D.oddOver (C.crossing (.inr j)) = q) (x : Fin (N + 1)) (X : Pair N)
    (s : Fin n → Pair N) (t : Fin m → Pair N) :
    (∏ c, D.localWeight η A φ N (fun d => (C.count x X s t d : ℤ)) c) *
        ↑(η ^ ∑ d, C.turn d * (C.count x X s t d : ℤ)) =
      ↑(η ^ (-6 * x + 2 * X.1 - 2 * X.2 : ℤ)) *
        (∏ i, weightMatrix η A φ N p ((Fin.cons (x, 0) s : Fin (n + 1) → Pair N) i)
          ((Fin.snoc s X : Fin (n + 1) → Pair N) i)) *
        ∏ j, weightMatrix η A φ N (!q) ((Fin.cons (x.rev, X.1) t : Fin (m + 1) → Pair N) j)
          ((Fin.snoc t (0, X.2.rev) : Fin (m + 1) → Pair N) j) := by
  have h1 : ∑ d, C.turn d * (C.count x X s t d : ℤ) =
      (∑ i, ∑ k, turnAt n m (.inl i) k * (DoubleTwist.count x X s t (.inl i) k : ℤ)) +
        ∑ j, ∑ k, turnAt n m (.inr j) k * (DoubleTwist.count x X s t (.inr j) k : ℤ) := by
    rw [Fintype.sum_prod_type, ← C.crossing.sum_comp, Fintype.sum_sum_type]
    simp only [turn_crossing, count_crossing]
  rw [h1, zpow_add, ← LinkPoly.prod_zpow_eq_zpow_sum, ← LinkPoly.prod_zpow_eq_zpow_sum,
    ← C.crossing.prod_comp, Fintype.prod_sum_type, Units.val_mul, Units.coe_prod, Units.coe_prod,
    mul_mul_mul_comm, ← prod_mul_distrib, ← prod_mul_distrib]
  simp only [C.localWeight_inl η A φ x X s t _ (hp _), C.localWeight_inr η A φ x X s t _ (hq _)]
  rw [prod_mul_distrib, prod_mul_distrib, ← Units.coe_prod, ← Units.coe_prod,
    LinkPoly.prod_zpow_eq_zpow_sum, LinkPoly.prod_zpow_eq_zpow_sum, sum_add_distrib]
  simp only [sum_ite_eq', mem_univ, if_true]
  have h2 : -4 * (x : ℤ) + (2 * (N - x + X.1) + -2 * (N + X.2)) = -6 * x + 2 * X.1 - 2 * X.2 := by
    ring
  rw [mul_mul_mul_comm, ← Units.val_mul, ← zpow_add, h2, mul_comm, ← mul_assoc]

/-- **The open vertex sum of a diagram with two bands.** -/
theorem Chart.sum_vertexWeight {p q : Bool} (hp : ∀ i, D.oddOver (C.crossing (.inl i)) = p)
    (hq : ∀ j, D.oddOver (C.crossing (.inr j)) = q) :
    ∑ c ∈ (D.vertexStates N).filter (fun c => c (C.crossing (.inl 0), 1) = 0),
        D.vertexWeight η A φ C.turn N c =
      ∑ x : Fin (N + 1), ∑ X : Pair N, ↑(η ^ (-6 * x + 2 * X.1 - 2 * X.2 : ℤ)) *
        (weightMatrix η A φ N p ^ (n + 1)) (x, 0) X *
          (weightMatrix η A φ N (!q) ^ (m + 1)) (x.rev, X.1) (0, X.2.rev) := by
  have h1 : ∑ x : Fin (N + 1), ∑ X : Pair N, ↑(η ^ (-6 * x + 2 * X.1 - 2 * X.2 : ℤ)) *
        (weightMatrix η A φ N p ^ (n + 1)) (x, 0) X *
          (weightMatrix η A φ N (!q) ^ (m + 1)) (x.rev, X.1) (0, X.2.rev) =
      ∑ y : Fin (N + 1) × Pair N × (Fin n → Pair N) × (Fin m → Pair N),
        (∏ c, D.localWeight η A φ N (fun d => (C.count y.1 y.2.1 y.2.2.1 y.2.2.2 d : ℤ)) c) *
          ↑(η ^ ∑ d, C.turn d * (C.count y.1 y.2.1 y.2.2.1 y.2.2.2 d : ℤ)) := by
    refine Eq.trans ?_ (Fintype.sum_prod_type _).symm
    refine sum_congr rfl fun x _ => ?_
    refine Eq.trans ?_ (Fintype.sum_prod_type _).symm
    refine sum_congr rfl fun X _ => ?_
    refine Eq.trans ?_ (Fintype.sum_prod_type _).symm
    rw [pow_succ_apply, pow_succ_apply, mul_assoc, sum_mul_sum, mul_sum]
    refine sum_congr rfl fun s _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun t _ => ?_
    rw [← mul_assoc]
    exact (C.prod_localWeight η A φ hp hq x X s t).symm
  rw [h1]
  symm
  have h2 (y : Fin (N + 1) × Pair N × (Fin n → Pair N) × (Fin m → Pair N))
      (h : (∏ c, D.localWeight η A φ N (fun d => (C.count y.1 y.2.1 y.2.2.1 y.2.2.2 d : ℤ)) c) *
          (↑(η ^ ∑ d, C.turn d * (C.count y.1 y.2.1 y.2.2.1 y.2.2.2 d : ℤ)) : R) ≠ 0) :
      (fun d => (C.count y.1 y.2.1 y.2.2.1 y.2.2.2 d : ℕ)) ∈ D.vertexStates N := by
    have h3 (c : D.Crossing) := D.le_of_localWeight_ne_zero fun h0 =>
      h (mul_eq_zero_of_left (prod_eq_zero (mem_univ c) h0) _)
    refine D.mem_vertexStates.2 ⟨fun d => ?_, fun c => ?_, fun c => ?_⟩
    · rw [C.count_edge, Fin.val_rev]
      omega
    · exact_mod_cast (h3 c).2.1
    · rw [← Nat.cast_le (α := ℤ), D.cast_underSum]
      exact (h3 c).2.2
  refine sum_bij_ne_zero (fun y _ _ d => C.count y.1 y.2.1 y.2.2.1 y.2.2.2 d)
    (fun y _ h => mem_filter.2 ⟨h2 y h, ?_⟩) ?_ ?_
    fun y _ h => (D.vertexWeight_eq_prod_localWeight η A φ C.turn (h2 y h)).symm
  · change ((C.count _ _ _ _ _ : Fin (N + 1)) : ℕ) = 0
    rw [C.count_crossing]
    simp [DoubleTwist.count, dart_ne]
  · intro y _ _ y' _ _ h
    obtain ⟨h1, h2, h3, h4⟩ := C.count_injective (funext fun d => Fin.ext (congrFun h d))
    exact Prod.ext h1 (Prod.ext h2 (Prod.ext h3 h4))
  · intro c hc h
    obtain ⟨hc, h0⟩ := mem_filter.1 hc
    have h3 := (D.mem_vertexStates.1 hc).1
    obtain ⟨x, X, s, t, e⟩ := C.exists_count (N := N)
      (c := fun d => ⟨c d, by have := h3 d; omega⟩)
      (fun d => Fin.ext (by rw [Fin.val_rev]; have := h3 d; dsimp only; omega)) (Fin.ext h0)
    have e' : (fun d => (C.count x X s t d : ℕ)) = c :=
      funext fun d => congrArg Fin.val (congrFun e d)
    refine ⟨(x, X, s, t), mem_univ _, ?_, e'⟩
    subst e'
    rwa [D.vertexWeight_eq_prod_localWeight η A φ C.turn hc] at h

end KashaevVolumeConjecture.DoubleTwist
