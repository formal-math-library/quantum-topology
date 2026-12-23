import Canon.Topology.Knot.QuantumInvariant.ReshetikhinTuraev.Widening.StackEvaluation

/-!
# The operators of type A at the Turaev moves

The matrices `slNTangleData N s` are evaluated at the elementary tangles.  Their operators do not
change under the Turaev moves (T2) to (T6'), and a curl is a scalar that depends on its sign only.
-/

namespace ComplementaryLemmas.ReshetikhinTuraev

open TangleGenerator _root_.ReshetikhinTuraev

variable {k : Type*} [CommRing k] {N : ℕ} (s : kˣ)

variable (N) in
/-- The `N`-th power of `s`, the parameter `q` of the matrix of type A. -/
def param : k := ↑(s ^ (N : ℤ))

variable (N) in
/-- The inverse of the parameter `q`. -/
def paramInv : k := ↑(s ^ (-(N : ℤ)))

/-- The entries of a triangular matrix with `p` on the diagonal and `p - p'` below it. -/
def triangle (p p' : k) (a b : ℕ) : k := if a = b then p else if b < a then p - p' else 0

/-- The coefficient with which a positive crossing exchanges two different indices. -/
def swapCoeff (a b : Fin N) : k := if a = b then 0 else ↑s⁻¹

/-- The coefficient with which a positive crossing keeps two indices in their places. -/
def stayCoeff (a b : Fin N) : k := ↑s⁻¹ * triangle (param N s) (paramInv N s) a b

/-- The coefficient with which a negative crossing exchanges two different indices. -/
def swapCoeffInv (a b : Fin N) : k := if a = b then 0 else ↑s

/-- The coefficient with which a negative crossing keeps two indices in their places. -/
def stayCoeffInv (a b : Fin N) : k := ↑s * triangle (paramInv N s) (param N s) b a

variable (N) in
/-- The weight of the index `n` at a minimum that runs from left to right. -/
def minWeight (n : ℕ) : k := ↑(s ^ ((N : ℤ) * (1 - N) + 2 * N * n))

variable (N) in
/-- The weight of the index `n` at a maximum that runs from right to left. -/
def maxWeight (n : ℕ) : k := ↑(s ^ ((N : ℤ) * (N - 1) - 2 * N * n))

theorem param_mul_paramInv : param N s * paramInv N s = 1 := by
  rw [param, paramInv, ← Units.val_mul, zpow_neg, mul_inv_cancel, Units.val_one]

theorem paramInv_mul_param : paramInv N s * param N s = 1 := by
  rw [mul_comm, param_mul_paramInv]

theorem maxWeight_mul_minWeight (n : ℕ) : maxWeight N s n * minWeight N s n = 1 := by
  have h : (N : ℤ) * (N - 1) - 2 * N * n + (N * (1 - N) + 2 * N * n) = 0 := by ring
  rw [maxWeight, minWeight, ← Units.val_mul, ← zpow_add, h, zpow_zero, Units.val_one]

theorem minWeight_succ (n : ℕ) : minWeight N s (n + 1) = param N s ^ 2 * minWeight N s n := by
  rw [minWeight, minWeight, param, ← Units.val_pow_eq_pow_val, ← Units.val_mul, ← zpow_natCast,
    ← zpow_mul, ← zpow_add]
  congr 2
  push_cast
  ring

theorem maxWeight_succ (n : ℕ) : maxWeight N s (n + 1) = paramInv N s ^ 2 * maxWeight N s n := by
  rw [maxWeight, maxWeight, paramInv, ← Units.val_pow_eq_pow_val, ← Units.val_mul, ← zpow_natCast,
    ← zpow_mul, ← zpow_add]
  congr 2
  push_cast
  ring

theorem slNRMatrix_apply (a b c d : Fin N) : slNRMatrix N s (a, b) (c, d) =
    (if c = b then if d = a then swapCoeff s a b else 0 else 0) +
      if c = a then if d = b then stayCoeff s a b else 0 else 0 := by
  have h1 : ((s ^ ((N : ℤ) - 1) : kˣ) : k) = ↑s⁻¹ * param N s := by
    rw [param, ← Units.val_mul, mul_comm, zpow_sub_one]
  have h2 : ((s ^ (-(N : ℤ) - 1) : kˣ) : k) = ↑s⁻¹ * paramInv N s := by
    rw [paramInv, ← Units.val_mul, mul_comm, zpow_sub_one]
  unfold slNRMatrix
  simp only [Prod.mk.injEq, Prod.swap_prod_mk, h1, h2, swapCoeff, stayCoeff, triangle]
  grind

theorem slNRMatrixInv_apply (a b c d : Fin N) : slNRMatrixInv N s (a, b) (c, d) =
    (if c = b then if d = a then swapCoeffInv s a b else 0 else 0) +
      if c = a then if d = b then stayCoeffInv s a b else 0 else 0 := by
  have h1 : ((s ^ (1 - (N : ℤ)) : kˣ) : k) = ↑s * paramInv N s := by
    rw [paramInv, ← Units.val_mul, ← zpow_one_add, sub_eq_add_neg]
  have h2 : ((s ^ ((N : ℤ) + 1) : kˣ) : k) = ↑s * param N s := by
    rw [param, ← Units.val_mul, ← zpow_one_add, add_comm]
  unfold slNRMatrixInv
  simp only [Prod.mk.injEq, Prod.swap_prod_mk, h1, h2, swapCoeffInv, stayCoeffInv, triangle]
  grind

/-! ### The elementary tangles -/

theorem layerValue_pos_cons (r : Bool) (w : List (TangleGenerator × Bool)) (a b : Fin N)
    (t : List (Fin N)) (f : List (Fin N) → k) :
    layerValue (slNTangleData N s) ((pos, r) :: w) (a :: b :: t) f =
      swapCoeff s a b * (layerValue (slNTangleData N s) w t fun m => f (b :: a :: m)) +
        stayCoeff s a b * layerValue (slNTangleData N s) w t fun m => f (a :: b :: m) := by
  rw [layerValue_cons]
  show (wordSum 2 fun m => (slNTangleData N s).generatorEntry (pos, r) [a, b] m *
    layerValue (slNTangleData N s) w t fun m' => f (m ++ m')) = _
  simp only [wordSum_succ, wordSum_zero]
  show (∑ c, ∑ d, slNRMatrix N s (a, b) (c, d) *
    layerValue (slNTangleData N s) w t fun m => f (c :: d :: m)) = _
  simp [slNRMatrix_apply, add_mul, Finset.sum_add_distrib]

theorem layerValue_neg_cons (r : Bool) (w : List (TangleGenerator × Bool)) (a b : Fin N)
    (t : List (Fin N)) (f : List (Fin N) → k) :
    layerValue (slNTangleData N s) ((neg, r) :: w) (a :: b :: t) f =
      swapCoeffInv s a b * (layerValue (slNTangleData N s) w t fun m => f (b :: a :: m)) +
        stayCoeffInv s a b * layerValue (slNTangleData N s) w t fun m => f (a :: b :: m) := by
  rw [layerValue_cons]
  show (wordSum 2 fun m => (slNTangleData N s).generatorEntry (neg, r) [a, b] m *
    layerValue (slNTangleData N s) w t fun m' => f (m ++ m')) = _
  simp only [wordSum_succ, wordSum_zero]
  show (∑ c, ∑ d, slNRMatrixInv N s (a, b) (c, d) *
    layerValue (slNTangleData N s) w t fun m => f (c :: d :: m)) = _
  simp [slNRMatrixInv_apply, add_mul, Finset.sum_add_distrib]

theorem layerValue_max_true_cons (w : List (TangleGenerator × Bool)) (t : List (Fin N))
    (f : List (Fin N) → k) : layerValue (slNTangleData N s) ((max, true) :: w) t f =
      ∑ i, layerValue (slNTangleData N s) w t fun m => f (i :: i :: m) := by
  rw [layerValue_cons]
  show (wordSum 2 fun m => (slNTangleData N s).generatorEntry (max, true) [] m *
    layerValue (slNTangleData N s) w t fun m' => f (m ++ m')) = _
  simp only [wordSum_succ, wordSum_zero]
  show (∑ c, ∑ d, (if c = d then (1 : k) else 0) *
    layerValue (slNTangleData N s) w t fun m => f (c :: d :: m)) = _
  simp

theorem layerValue_max_false_cons (w : List (TangleGenerator × Bool)) (t : List (Fin N))
    (f : List (Fin N) → k) : layerValue (slNTangleData N s) ((max, false) :: w) t f =
      ∑ i : Fin N, maxWeight N s i *
        layerValue (slNTangleData N s) w t fun m => f (i :: i :: m) := by
  rw [layerValue_cons]
  show (wordSum 2 fun m => (slNTangleData N s).generatorEntry (max, false) [] m *
    layerValue (slNTangleData N s) w t fun m' => f (m ++ m')) = _
  simp only [wordSum_succ, wordSum_zero]
  show (∑ c : Fin N, ∑ d, (if c = d then maxWeight N s c else 0) *
    layerValue (slNTangleData N s) w t fun m => f (c :: d :: m)) = _
  simp

theorem layerValue_min_true_cons (w : List (TangleGenerator × Bool)) (a b : Fin N)
    (t : List (Fin N)) (f : List (Fin N) → k) :
    layerValue (slNTangleData N s) ((min, true) :: w) (a :: b :: t) f =
      if a = b then layerValue (slNTangleData N s) w t f else 0 := by
  rw [layerValue_cons]
  show (wordSum 0 fun m => (slNTangleData N s).generatorEntry (min, true) [a, b] m *
    layerValue (slNTangleData N s) w t fun m' => f (m ++ m')) = _
  rw [wordSum_zero]
  show (if a = b then (1 : k) else 0) * layerValue (slNTangleData N s) w t f = _
  simp

theorem layerValue_min_false_cons (w : List (TangleGenerator × Bool)) (a b : Fin N)
    (t : List (Fin N)) (f : List (Fin N) → k) :
    layerValue (slNTangleData N s) ((min, false) :: w) (a :: b :: t) f =
      if a = b then minWeight N s a * layerValue (slNTangleData N s) w t f else 0 := by
  rw [layerValue_cons]
  show (wordSum 0 fun m => (slNTangleData N s).generatorEntry (min, false) [a, b] m *
    layerValue (slNTangleData N s) w t fun m' => f (m ++ m')) = _
  rw [wordSum_zero]
  show (if a = b then minWeight N s a else 0) * layerValue (slNTangleData N s) w t f = _
  simp

/-! ### Two opposite crossings, and the crossings of three strands -/

theorem stackValue_t2 : stackValue (slNTangleData N s) [[(pos, false)], [(neg, false)]] =
    stackValue (slNTangleData N s) [[(id, false), (id, false)]] := by
  refine stackValue_cons_congr _ (n := 2) rfl rfl fun t ht f => ?_
  obtain ⟨a, b, rfl⟩ := List.length_eq_two.1 ht
  simp only [stackValue, layerValue_pos_cons, layerValue_neg_cons, layerValue_id_cons,
    layerValue_nil, if_true, swapCoeff, stayCoeff, swapCoeffInv, stayCoeffInv, triangle]
  have hs := s.inv_mul
  have hq := param_mul_paramInv (N := N) s
  generalize param N s = x at *
  generalize paramInv N s = x' at *
  generalize (↑s⁻¹ : k) = y at *
  generalize (↑s : k) = y' at *
  grind

theorem stackValue_t2' : stackValue (slNTangleData N s) [[(neg, false)], [(pos, false)]] =
    stackValue (slNTangleData N s) [[(id, false), (id, false)]] := by
  refine stackValue_cons_congr _ (n := 2) rfl rfl fun t ht f => ?_
  obtain ⟨a, b, rfl⟩ := List.length_eq_two.1 ht
  simp only [stackValue, layerValue_pos_cons, layerValue_neg_cons, layerValue_id_cons,
    layerValue_nil, if_true, swapCoeff, stayCoeff, swapCoeffInv, stayCoeffInv, triangle]
  have hs := s.inv_mul
  have hq := param_mul_paramInv (N := N) s
  generalize param N s = x at *
  generalize paramInv N s = x' at *
  generalize (↑s⁻¹ : k) = y at *
  generalize (↑s : k) = y' at *
  grind

/-- The coefficients of the Yang–Baxter equation at three indices in their places. -/
theorem yangBaxter_stay (a b c : Fin N) :
    swapCoeff s a b * swapCoeff s b a * stayCoeff s a c + stayCoeff s a b ^ 2 * stayCoeff s b c =
      swapCoeff s b c * swapCoeff s c b * stayCoeff s a c +
        stayCoeff s b c ^ 2 * stayCoeff s a b := by
  have hq := param_mul_paramInv (N := N) s
  simp only [swapCoeff, stayCoeff, triangle]
  grind

/-- The coefficients of the Yang–Baxter equation at the exchange of the first two indices. -/
theorem yangBaxter_swap_left (a b c : Fin N) :
    swapCoeff s a b * (stayCoeff s a c * stayCoeff s b a + stayCoeff s a b * stayCoeff s b c -
      stayCoeff s b c * stayCoeff s a c) = 0 := by
  have hq := param_mul_paramInv (N := N) s
  simp only [swapCoeff, stayCoeff, triangle]
  grind

/-- The coefficients of the Yang–Baxter equation at the exchange of the last two indices. -/
theorem yangBaxter_swap_right (a b c : Fin N) :
    swapCoeff s b c * (stayCoeff s a b * stayCoeff s a c - stayCoeff s a c * stayCoeff s c b -
      stayCoeff s b c * stayCoeff s a b) = 0 := by
  have hq := param_mul_paramInv (N := N) s
  simp only [swapCoeff, stayCoeff, triangle]
  grind

theorem stackValue_t3 : stackValue (slNTangleData N s)
    [[(pos, false), (id, false)], [(id, false), (pos, false)], [(pos, false), (id, false)]] =
    stackValue (slNTangleData N s)
      [[(id, false), (pos, false)], [(pos, false), (id, false)], [(id, false), (pos, false)]] := by
  refine stackValue_cons_congr _ (n := 3) rfl rfl fun t ht f => ?_
  obtain ⟨a, b, c, rfl⟩ := List.length_eq_three.1 ht
  simp only [stackValue, layerValue_pos_cons, layerValue_id_cons, layerValue_nil, if_true]
  linear_combination f [a, b, c] * yangBaxter_stay s a b c +
    f [b, a, c] * yangBaxter_swap_left s a b c + f [a, c, b] * yangBaxter_swap_right s a b c

/-! ### Maxima and minima -/

theorem stackValue_t4 (rev : Bool) : stackValue (slNTangleData N s)
    [[(max, rev), (id, rev)], [(id, rev), (min, rev)]] =
      stackValue (slNTangleData N s) [[(id, rev)]] := by
  refine stackValue_cons_congr _ (n := 1) (by cases rev <;> rfl) (by cases rev <;> rfl)
    fun t ht f => ?_
  obtain ⟨a, rfl⟩ := List.length_eq_one_iff.1 ht
  cases rev
  · simp [stackValue, layerValue_max_false_cons, layerValue_min_false_cons, layerValue_id_cons,
      layerValue_nil, ← mul_assoc, maxWeight_mul_minWeight]
  · simp [stackValue, layerValue_max_true_cons, layerValue_min_true_cons, layerValue_id_cons,
      layerValue_nil]

theorem stackValue_t4' (rev : Bool) : stackValue (slNTangleData N s)
    [[(id, rev), (max, !rev)], [(min, !rev), (id, rev)]] =
      stackValue (slNTangleData N s) [[(id, rev)]] := by
  refine stackValue_cons_congr _ (n := 1) (by cases rev <;> rfl) (by cases rev <;> rfl)
    fun t ht f => ?_
  obtain ⟨a, rfl⟩ := List.length_eq_one_iff.1 ht
  cases rev
  · simp [stackValue, layerValue_max_true_cons, layerValue_min_true_cons, layerValue_id_cons,
      layerValue_nil]
  · simp [stackValue, layerValue_max_false_cons, layerValue_min_false_cons, layerValue_id_cons,
      layerValue_nil, ← mul_assoc, maxWeight_mul_minWeight]

theorem stackValue_t6 : stackValue (slNTangleData N s)
    [[(max, true), (id, true), (id, true)],
      [(id, true), (max, true), (id, false), (id, true), (id, true)],
      [(id, true), (id, true), (pos, false), (id, true), (id, true)],
      [(id, true), (id, true), (id, false), (min, true), (id, true)],
      [(id, true), (id, true), (min, true)]] = stackValue (slNTangleData N s)
    [[(id, true), (id, true), (max, false)],
      [(id, true), (id, true), (id, false), (max, false), (id, true)],
      [(id, true), (id, true), (pos, false), (id, true), (id, true)],
      [(id, true), (min, false), (id, false), (id, true), (id, true)],
      [(min, false), (id, true), (id, true)]] := by
  refine stackValue_cons_congr _ (n := 2) rfl rfl fun t ht f => ?_
  obtain ⟨a, b, rfl⟩ := List.length_eq_two.1 ht
  simp only [stackValue, layerValue_max_true_cons, layerValue_id_cons, layerValue_pos_cons,
    layerValue_min_true_cons, layerValue_nil, if_true, mul_add, mul_ite, mul_zero,
    Finset.sum_add_distrib, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq,
    Finset.sum_ite_eq', Finset.mem_univ, layerValue_max_false_cons, layerValue_min_false_cons]
  linear_combination -(swapCoeff s a b * f [b, a] + stayCoeff s b a * f [a, b]) *
    (maxWeight_mul_minWeight (N := N) s a +
      maxWeight N s a * minWeight N s a * maxWeight_mul_minWeight (N := N) s b)

theorem stackValue_t6' : stackValue (slNTangleData N s)
    [[(max, true), (id, true), (id, true)],
      [(id, true), (max, true), (id, false), (id, true), (id, true)],
      [(id, true), (id, true), (neg, false), (id, true), (id, true)],
      [(id, true), (id, true), (id, false), (min, true), (id, true)],
      [(id, true), (id, true), (min, true)]] = stackValue (slNTangleData N s)
    [[(id, true), (id, true), (max, false)],
      [(id, true), (id, true), (id, false), (max, false), (id, true)],
      [(id, true), (id, true), (neg, false), (id, true), (id, true)],
      [(id, true), (min, false), (id, false), (id, true), (id, true)],
      [(min, false), (id, true), (id, true)]] := by
  refine stackValue_cons_congr _ (n := 2) rfl rfl fun t ht f => ?_
  obtain ⟨a, b, rfl⟩ := List.length_eq_two.1 ht
  simp only [stackValue, layerValue_max_true_cons, layerValue_id_cons, layerValue_neg_cons,
    layerValue_min_true_cons, layerValue_nil, if_true, mul_add, mul_ite, mul_zero,
    Finset.sum_add_distrib, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq,
    Finset.sum_ite_eq', Finset.mem_univ, layerValue_max_false_cons, layerValue_min_false_cons]
  linear_combination -(swapCoeffInv s a b * f [b, a] + stayCoeffInv s b a * f [a, b]) *
    (maxWeight_mul_minWeight (N := N) s a +
      maxWeight N s a * minWeight N s a * maxWeight_mul_minWeight (N := N) s b)

/-! ### Crossings of strands in opposite directions -/

/-- Two triangular matrices are inverse to one another up to the weights `M`. -/
theorem sum_triangle_mul_triangle {p p' : k} (hp : p * p' = 1) {M : ℕ → k}
    (hM : ∀ n, M (n + 1) = p ^ 2 * M n) (a b : Fin N) :
    ∑ x : Fin N, triangle p' p a x * M x * triangle p p' x b = if a = b then M a else 0 := by
  let T (n : ℕ) : k :=
    if n ≤ a then if b < n then (p' - p) * p' * M n else 0 else if a = b then M a else 0
  have h (n : ℕ) : triangle p' p a n * M n * triangle p p' n b = T (n + 1) - T n := by
    have h1 := hM n
    obtain ⟨a, ha⟩ := a
    obtain ⟨b, hb⟩ := b
    simp only [T, Fin.mk.injEq, triangle]
    grind
  rw [Fin.sum_univ_eq_sum_range fun n => triangle p' p a n * M n * triangle p p' n b]
  simp only [h]
  rw [Finset.sum_range_sub]
  simp [T]

theorem stackValue_t5 : stackValue (slNTangleData N s)
    [[(max, true), (id, false), (id, true)], [(id, true), (neg, false), (id, true)],
      [(id, true), (id, false), (min, true)], [(id, true), (id, false), (max, false)],
      [(id, true), (pos, false), (id, true)], [(min, false), (id, false), (id, true)]] =
    stackValue (slNTangleData N s) [[(id, false), (id, true)]] := by
  refine stackValue_cons_congr _ (n := 2) rfl rfl fun t ht f => ?_
  obtain ⟨a, b, rfl⟩ := List.length_eq_two.1 ht
  simp only [stackValue, layerValue_max_true_cons, layerValue_id_cons, layerValue_neg_cons,
    layerValue_min_true_cons, layerValue_nil, if_true, mul_add, mul_ite, mul_zero,
    Finset.sum_add_distrib, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq,
    Finset.sum_ite_eq', Finset.mem_univ, layerValue_max_false_cons, layerValue_min_false_cons,
    layerValue_pos_cons]
  have hb := maxWeight_mul_minWeight (N := N) s b
  have hs := s.inv_mul
  by_cases hab : a = b
  · subst hab
    have hd (x : Fin N) : swapCoeff s x x = 0 := if_pos rfl
    have hd' (x : Fin N) : swapCoeffInv s x x = 0 := if_pos rfl
    simp only [hd, hd', zero_mul, mul_zero, Finset.sum_const_zero, if_true, zero_add,
      Finset.mul_sum]
    rw [Finset.sum_comm]
    trans ∑ y : Fin N, maxWeight N s y * f [y, y] * if a = y then minWeight N s a else 0
    · refine Finset.sum_congr rfl fun y _ => ?_
      rw [← sum_triangle_mul_triangle (param_mul_paramInv s) (minWeight_succ s), Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [stayCoeffInv, stayCoeff]
      linear_combination triangle (paramInv N s) (param N s) a x * minWeight N s x *
        triangle (param N s) (paramInv N s) x y * maxWeight N s y * f [y, y] * hs
    · simp only [mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
      linear_combination f [a, a] * hb
  · rw [if_neg hab, if_neg (Ne.symm hab), swapCoeff, swapCoeffInv, if_neg hab,
      if_neg (Ne.symm hab)]
    linear_combination f [a, b] * (hb + maxWeight N s b * minWeight N s b * hs)

theorem stackValue_t5' : stackValue (slNTangleData N s)
    [[(id, true), (id, false), (max, false)], [(id, true), (pos, false), (id, true)],
      [(min, false), (id, false), (id, true)], [(max, true), (id, false), (id, true)],
      [(id, true), (neg, false), (id, true)], [(id, true), (id, false), (min, true)]] =
    stackValue (slNTangleData N s) [[(id, true), (id, false)]] := by
  refine stackValue_cons_congr _ (n := 2) rfl rfl fun t ht f => ?_
  obtain ⟨a, b, rfl⟩ := List.length_eq_two.1 ht
  simp only [stackValue, layerValue_max_true_cons, layerValue_id_cons, layerValue_neg_cons,
    layerValue_min_true_cons, layerValue_nil, if_true, mul_add, mul_ite, mul_zero,
    Finset.sum_add_distrib, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq,
    Finset.sum_ite_eq', Finset.mem_univ, layerValue_max_false_cons, layerValue_min_false_cons,
    layerValue_pos_cons]
  have ha := maxWeight_mul_minWeight (N := N) s a
  have hs := s.inv_mul
  by_cases hab : a = b
  · subst hab
    have hd (x : Fin N) : swapCoeff s x x = 0 := if_pos rfl
    have hd' (x : Fin N) : swapCoeffInv s x x = 0 := if_pos rfl
    simp only [hd, hd', zero_mul, mul_zero, Finset.sum_const_zero, if_true, zero_add,
      Finset.mul_sum]
    rw [Finset.sum_comm]
    trans ∑ y : Fin N, minWeight N s a * f [y, y] * if a = y then maxWeight N s a else 0
    · refine Finset.sum_congr rfl fun y _ => ?_
      rw [← sum_triangle_mul_triangle (paramInv_mul_param s) (maxWeight_succ s), Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [stayCoeffInv, stayCoeff]
      linear_combination triangle (param N s) (paramInv N s) a x * maxWeight N s x *
        triangle (paramInv N s) (param N s) x y * minWeight N s a * f [y, y] * hs
    · simp only [mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
      linear_combination f [a, a] * ha
  · rw [if_neg hab, if_neg (Ne.symm hab), swapCoeff, swapCoeffInv, if_neg hab,
      if_neg (Ne.symm hab)]
    linear_combination f [a, b] * (ha + maxWeight N s a * minWeight N s a * hs)

/-! ### Curls -/

theorem sum_maxWeight_mul_stayCoeff (a : Fin N) :
    ∑ x : Fin N, maxWeight N s x * stayCoeff s a x = ↑(s ^ ((N : ℤ) ^ 2 - 1)) := by
  let T (n : ℕ) : k := if n ≤ a then -(↑s⁻¹ * param N s * maxWeight N s n) else 0
  have h (n : ℕ) : maxWeight N s n * (↑s⁻¹ * triangle (param N s) (paramInv N s) a n) =
      T (n + 1) - T n := by
    have h1 := maxWeight_succ (N := N) s n
    have hq := param_mul_paramInv (N := N) s
    simp only [T, triangle]
    grind
  simp only [stayCoeff]
  rw [Fin.sum_univ_eq_sum_range fun n =>
    maxWeight N s n * (↑s⁻¹ * triangle (param N s) (paramInv N s) a n)]
  simp only [h]
  rw [Finset.sum_range_sub]
  simp only [T]
  rw [if_neg (by omega), if_pos (Nat.zero_le _), zero_sub, neg_neg, maxWeight, param,
    ← Units.val_mul, ← Units.val_mul, ← zpow_neg_one, ← zpow_add, ← zpow_add]
  congr 2
  push_cast
  ring

theorem sum_maxWeight_mul_stayCoeffInv (a : Fin N) :
    ∑ x : Fin N, maxWeight N s x * stayCoeffInv s a x = ↑(s ^ (1 - (N : ℤ) ^ 2)) := by
  let T (n : ℕ) : k := if n ≤ a then 0 else ↑s * param N s * maxWeight N s n
  have h (n : ℕ) : maxWeight N s n * (↑s * triangle (paramInv N s) (param N s) n a) =
      T (n + 1) - T n := by
    have h1 := maxWeight_succ (N := N) s n
    have hq := param_mul_paramInv (N := N) s
    simp only [T, triangle]
    grind
  simp only [stayCoeffInv]
  rw [Fin.sum_univ_eq_sum_range fun n =>
    maxWeight N s n * (↑s * triangle (paramInv N s) (param N s) n a)]
  simp only [h]
  rw [Finset.sum_range_sub]
  simp only [T]
  rw [if_neg (by omega), if_pos (Nat.zero_le _), sub_zero, maxWeight, param, ← Units.val_mul,
    ← Units.val_mul, ← zpow_one_add, ← zpow_add]
  congr 2
  ring

/-- A positive curl on the right of an upward strand is a power of `s`. -/
theorem stackValue_posCurl (a : Fin N) (f : List (Fin N) → k) : stackValue (slNTangleData N s)
    [[(id, false), (max, false)], [(pos, false), (id, true)], [(id, false), (min, true)]] [a] f =
      ↑(s ^ ((N : ℤ) ^ 2 - 1)) * f [a] := by
  simp [stackValue, layerValue_min_true_cons, layerValue_id_cons, layerValue_nil,
    layerValue_max_false_cons, layerValue_pos_cons, mul_add, Finset.sum_add_distrib,
    ← sum_maxWeight_mul_stayCoeff s a, Finset.sum_mul, mul_assoc, swapCoeff]

/-- A negative curl on the right of an upward strand is the inverse power of `s`. -/
theorem stackValue_negCurl (a : Fin N) (f : List (Fin N) → k) : stackValue (slNTangleData N s)
    [[(id, false), (max, false)], [(neg, false), (id, true)], [(id, false), (min, true)]] [a] f =
      ↑(s ^ (1 - (N : ℤ) ^ 2)) * f [a] := by
  simp [stackValue, layerValue_min_true_cons, layerValue_id_cons, layerValue_nil,
    layerValue_max_false_cons, layerValue_neg_cons, mul_add, Finset.sum_add_distrib,
    ← sum_maxWeight_mul_stayCoeffInv s a, Finset.sum_mul, mul_assoc, swapCoeffInv]

end ComplementaryLemmas.ReshetikhinTuraev
