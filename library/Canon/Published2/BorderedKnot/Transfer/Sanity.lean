import Canon.Published2.BorderedKnot.Transfer
import Mathlib.Algebra.Polynomial.Laurent

/-!
# Tests of the transfer matrices of the Kauffman state sum
-/

namespace Published2.BorderedKnotTransferTests

open _root_.Published2.BorderedKnot _root_.BorderedKnot

variable {R : Type*}

/-- Link. The matrix of a maximum counts the generators of its bimodule between two states, whatever
the directions of the strands are. -/
theorem maximumMatrix_eq_card [NatCast R] (m k c : ℕ) (S : Finset ℕ) (leftUp : Bool)
    (x : IdemState m k) (y : IdemState (m + 2) (k + 1)) :
    maximumMatrix R m k c x y = (Nat.card {g : (maximum m k S c leftUp).Gen //
      (maximum m k S c leftUp).right g = x ∧ (maximum m k S c leftUp).left g = y} : R) := rfl

/-- Link. The matrix of a minimum counts the generators of the model of its bimodule between two
states, whatever the directions of the strands are. -/
theorem minimumMatrix_eq_card [NatCast R] (m k c : ℕ) (S S₂ : Finset ℕ) (x : IdemState m k)
    (y : IdemState (m - 2) (k - 1)) :
    minimumMatrix R m k c x y = (Nat.card {g : (reducedMinimumOver m k S₂ c S).Gen //
      (reducedMinimumOver m k S₂ c S).right g = x ∧
        (reducedMinimumOver m k S₂ c S).left g = y} : R) := rfl

open Classical in
/-- Value. An entry of the matrix of a maximum is one if the state below it is allowed and continues
to the state above it, and zero otherwise. -/
theorem maximumMatrix_apply [AddMonoidWithOne R] (m k c : ℕ) (x : IdemState m k)
    (y : IdemState (m + 2) (k + 1)) : maximumMatrix R m k c x y =
      if ∃ h : IsAllowedBelowMax m c y.1, aboveMaximum y h = x then 1 else 0 := by
  rw [maximumMatrix, Matrix.of_apply]
  split_ifs with h
  · obtain ⟨h, e⟩ := h
    rw [Nat.card_eq_one_iff_exists.2 ⟨⟨⟨y, h⟩, e, rfl⟩, ?_⟩, Nat.cast_one]
    rintro ⟨⟨y', h'⟩, -, rfl⟩
    rfl
  · rw [Nat.card_eq_zero.2 (.inl ⟨?_⟩), Nat.cast_zero]
    rintro ⟨⟨y', h'⟩, e, rfl⟩
    exact h ⟨h', e⟩

open Classical in
/-- Value. An entry of the matrix of a minimum is one if the state above it is a partial Kauffman
state of the minimum that continues to the state below it, and zero otherwise. -/
theorem minimumMatrix_apply [AddMonoidWithOne R] (m k c : ℕ) (x : IdemState m k)
    (y : IdemState (m - 2) (k - 1)) : minimumMatrix R m k c x y =
      if ∃ h : IsPreferred m c x.1, belowMinimum x h = y then 1 else 0 := by
  rw [minimumMatrix, Matrix.of_apply]
  split_ifs with h
  · obtain ⟨h, e⟩ := h
    rw [Nat.card_eq_one_iff_exists.2 ⟨⟨⟨x, h⟩, rfl, e⟩, ?_⟩, Nat.cast_one]
    rintro ⟨⟨x', h'⟩, rfl, -⟩
    rfl
  · rw [Nat.card_eq_zero.2 (.inl ⟨?_⟩), Nat.cast_zero]
    rintro ⟨⟨x', h'⟩, rfl, e⟩
    exact h ⟨h', e⟩

/-- Link. The matrix of a crossing sums the weights of the generators of its bimodule between two
states. -/
theorem crossingMatrix_eq_sum [AddCommMonoid R] (w : Corner → R) (m k i : ℕ) (S : Finset ℕ)
    (x y : IdemState m k) :
    crossingMatrix w m k i x y = ∑ᶠ g : {g : (positiveCrossing m k S i).Gen //
      (positiveCrossing m k S i).right g = x ∧ (positiveCrossing m k S i).left g = y},
        w (CrossingState.corner g.1) := by
  classical
  rw [crossingMatrix, Matrix.of_apply, finsum_eq_sum_of_fintype]
  exact Finset.sum_subtype _ (fun g => by simp; rfl) fun g : CrossingState m k i => w g.corner

open Classical in
/-- The entries of the matrix of a crossing, as a sum over the four corners. -/
theorem crossingMatrix_apply [AddCommMonoid R] (w : Corner → R) (m k i : ℕ) (x y : IdemState m k) :
    crossingMatrix w m k i x y = ∑ q, if ((1 ≤ i ∧ i + 1 ≤ m) ∧ q.Fits i x.1) ∧
      q.lowerState i x.1 = y.1 then w q else 0 := by
  rw [crossingMatrix, Matrix.of_apply, ← Finset.sum_filter]
  refine Finset.sum_bij (fun g _ => g.corner) (fun g hg => ?_) (fun g hg g' hg' e => ?_)
    (fun q hq => ?_) fun _ _ => rfl
  · obtain ⟨rfl, rfl⟩ := (Finset.mem_filter.1 hg).2
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, g.2, rfl⟩
  · exact Subtype.ext (Prod.ext e
      ((Finset.mem_filter.1 hg).2.1.trans (Finset.mem_filter.1 hg').2.1.symm))
  · obtain ⟨-, h, h'⟩ := Finset.mem_filter.1 hq
    exact ⟨⟨(q, x), h⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl, Subtype.ext h'⟩, rfl⟩

/-- Property. A crossing joins a state to itself with the weight of its north corner if the interval
between its upper ends is occupied, and with that of its south corner otherwise. -/
theorem crossingMatrix_self [AddCommMonoid R] (w : Corner → R) {m k i : ℕ} (hi : 1 ≤ i)
    (hm : i + 1 ≤ m) (x : IdemState m k) :
    crossingMatrix w m k i x x = if i ∈ x.1 then w .north else w .south := by
  rw [crossingMatrix_apply]
  by_cases h : i ∈ x.1
  · rw [if_pos h]
    refine (Finset.sum_eq_single .north (fun q _ hq => if_neg fun e => ?_) (by simp)).trans
      (if_pos ⟨⟨⟨hi, hm⟩, h⟩, rfl⟩)
    cases q
    · exact hq rfl
    · exact e.1.2 h
    · exact e.1.2.1 h
    · exact e.1.2.1 h
  · rw [if_neg h]
    refine (Finset.sum_eq_single .south (fun q _ hq => if_neg fun e => ?_) (by simp)).trans
      (if_pos ⟨⟨⟨hi, hm⟩, h⟩, rfl⟩)
    have key : ∀ a, insert i (x.1.erase a) ≠ x.1 := fun a e => h (e ▸ Finset.mem_insert_self _ _)
    cases q
    · exact h e.1.2
    · exact hq rfl
    · exact key _ e.2
    · exact key _ e.2

/-- Value. The matrix of a crossing of two strands with one occupied interval: the west and the east
corner move it from the side to the middle. -/
theorem crossingMatrix_two [AddCommMonoid R] (w : Corner → R) (x y : IdemState 2 1) :
    crossingMatrix w 2 1 1 x y = if x = y then if 1 ∈ x.1 then w .north else w .south
      else if 1 ∈ y.1 then if 0 ∈ x.1 then w .west else w .east else 0 := by
  classical
  have h : ∀ x : IdemState 2 1,
      x = ⟨{0}, by decide⟩ ∨ x = ⟨{1}, by decide⟩ ∨ x = ⟨{2}, by decide⟩ := by decide
  rw [crossingMatrix_apply,
    show (Finset.univ : Finset Corner) = {.north, .south, .west, .east} from rfl,
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_singleton]
  rcases h x with rfl | rfl | rfl <;> rcases h y with rfl | rfl | rfl <;>
    simp (decide := true) [Corner.Fits]

/-- The matrix of a crossing on a function of sets. -/
theorem sum_crossingMatrix [CommSemiring R] (w : Corner → R) {m k i : ℕ} (hi : 1 ≤ i)
    (hm : i + 1 ≤ m) (F : Finset ℕ → R) (x : IdemState m k) :
    ∑ y, crossingMatrix w m k i x y * F y.1 = if i ∈ x.1 then w .north * F x.1 else
      w .south * F x.1 + ((if i - 1 ∈ x.1 then w .west * F (insert i (x.1.erase (i - 1))) else 0) +
        if i + 1 ∈ x.1 then w .east * F (insert i (x.1.erase (i + 1))) else 0) := by
  classical
  have key : ∑ y, crossingMatrix w m k i x y * F y.1 =
      ∑ q : Corner, if q.Fits i x.1 then w q * F (q.lowerState i x.1) else 0 := by
    simp only [crossingMatrix_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ => ?_
    split_ifs with h
    · rw [Finset.sum_eq_single ⟨_, Corner.lowerState_mem hm x h⟩]
      · rw [if_pos ⟨⟨⟨hi, hm⟩, h⟩, rfl⟩]
      · exact fun y _ hy => by rw [if_neg fun e => hy (Subtype.ext e.2.symm), zero_mul]
      · exact fun h => absurd (Finset.mem_univ _) h
    · exact Finset.sum_eq_zero fun y _ => by rw [if_neg fun e => h e.1.2, zero_mul]
  rw [key, show (Finset.univ : Finset Corner) = {.north, .south, .west, .east} from rfl,
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_singleton]
  by_cases h : i ∈ x.1
  · rw [if_pos h, if_pos (show Corner.north.Fits i x.1 from h), if_neg (fun e => e h),
      if_neg (fun e => e.1 h), if_neg (fun e => e.1 h)]
    simp [Corner.lowerState]
  · rw [if_neg h, if_neg (show ¬ Corner.north.Fits i x.1 from h),
      if_pos (show Corner.south.Fits i x.1 from h), zero_add]
    congr 2
    · exact if_congr ⟨fun e => e.2, fun e => ⟨h, e⟩⟩ rfl rfl
    · exact if_congr ⟨fun e => e.2, fun e => ⟨h, e⟩⟩ rfl rfl

/-- Value. The closure of `σ₁³` has three Kauffman states, and their weights add up to the product
of the matrices of its rows. -/
theorem trefoil_product [CommSemiring R] (w : Corner → R) :
    (maximumMatrix R 0 0 1 * (maximumMatrix R 2 1 2 * (crossingMatrix w 4 2 1 *
      (crossingMatrix w 4 2 1 * (crossingMatrix w 4 2 1 * minimumMatrix R 4 2 2)))))
        ⟨∅, by decide⟩ ⟨{1}, by decide⟩ =
      w .south * w .south * w .east + w .south * w .east * w .north +
        w .east * w .north * w .north := by
  classical
  have hmin : ∀ x : IdemState 4 2, minimumMatrix R 4 2 2 x ⟨{1}, by decide⟩ =
      if x.1 = {1, 3} then 1 else 0 := fun x => by
    have key : ∀ x ∈ (Finset.range 5).powersetCard 2, (((1 ≤ 2 ∧ 2 + 1 ≤ 4) ∧ 2 ∉ x ∧
        (2 - 1 ∈ x ∨ 2 + 1 ∈ x)) ∧ (x.erase (if 2 + 1 ∈ x then 2 + 1 else 2 - 1)).image
          (mergeInterval 2) = {1}) ↔ x = {1, 3} := by decide
    refine (minimumMatrix_apply ..).trans (if_congr (Iff.trans ⟨?_, ?_⟩ (key x.1 x.2)) rfl rfl)
    · exact fun ⟨h, e⟩ => ⟨h, congrArg Subtype.val e⟩
    · exact fun ⟨h, e⟩ => ⟨h, Subtype.ext e⟩
  have hmax : ∀ F : Finset ℕ → R, ∑ y, maximumMatrix R 2 1 2 ⟨{1}, by decide⟩ y * F y.1 =
      F {1, 2} + F {2, 3} := fun F => by
    have key : ∀ y ∈ (Finset.range 5).powersetCard 2, (((1 ≤ 2 ∧ 2 ≤ 2 + 1) ∧ 2 ∈ y ∧
        ¬ (2 - 1 ∈ y ∧ 2 + 1 ∈ y)) ∧ (y.erase 2).image (mergeInterval 2) = {1}) ↔
          y = {1, 2} ∨ y = {2, 3} := by decide
    have h : ∀ y : IdemState 4 2, maximumMatrix R 2 1 2 ⟨{1}, by decide⟩ y =
        if y.1 = {1, 2} ∨ y.1 = {2, 3} then 1 else 0 := fun y => by
      refine (maximumMatrix_apply ..).trans (if_congr (Iff.trans ⟨?_, ?_⟩ (key y.1 y.2)) rfl rfl)
      · exact fun ⟨h, e⟩ => ⟨h, congrArg Subtype.val e⟩
      · exact fun ⟨h, e⟩ => ⟨h, Subtype.ext e⟩
    refine (Fintype.sum_eq_add (⟨{1, 2}, by decide⟩ : IdemState 4 2) ⟨{2, 3}, by decide⟩ (by decide)
      fun y hy => ?_).trans (by simp [h])
    rw [h, if_neg, zero_mul]
    exact fun e => e.elim (fun e => hy.1 (Subtype.ext e)) fun e => hy.2 (Subtype.ext e)
  have htop : ∀ F : IdemState 2 1 → R, ∑ y, maximumMatrix R 0 0 1 ⟨∅, by decide⟩ y * F y =
      F ⟨{1}, by decide⟩ := fun F => by
    have key : ∀ y ∈ (Finset.range 3).powersetCard 1, (((1 ≤ 1 ∧ 1 ≤ 0 + 1) ∧ 1 ∈ y ∧
        ¬ (1 - 1 ∈ y ∧ 1 + 1 ∈ y)) ∧ (y.erase 1).image (mergeInterval 1) = ∅) ↔ y = {1} := by decide
    have h : ∀ y : IdemState 2 1, maximumMatrix R 0 0 1 ⟨∅, by decide⟩ y =
        if y.1 = {1} then 1 else 0 := fun y => by
      refine (maximumMatrix_apply ..).trans (if_congr (Iff.trans ⟨?_, ?_⟩ (key y.1 y.2)) rfl rfl)
      · exact fun ⟨h, e⟩ => ⟨h, congrArg Subtype.val e⟩
      · exact fun ⟨h, e⟩ => ⟨h, Subtype.ext e⟩
    refine (Fintype.sum_eq_single (⟨{1}, by decide⟩ : IdemState 2 1) fun y hy => ?_).trans
      (by rw [h, if_pos rfl, one_mul])
    rw [h, if_neg fun e => hy (Subtype.ext e), zero_mul]
  let step : (Finset ℕ → R) → Finset ℕ → R := fun F s => if 1 ∈ s then w .north * F s else
    w .south * F s + ((if 0 ∈ s then w .west * F (insert 1 (s.erase 0)) else 0) +
      if 2 ∈ s then w .east * F (insert 1 (s.erase 2)) else 0)
  have hstep : ∀ (M : Matrix (IdemState 4 2) (IdemState 2 1) R) (F : Finset ℕ → R)
      (b : IdemState 2 1), (∀ x, M x b = F x.1) →
        ∀ x, (crossingMatrix w 4 2 1 * M) x b = step F x.1 := fun M F b h x => by
    rw [Matrix.mul_apply]
    simp only [h]
    exact sum_crossingMatrix w le_rfl (by decide) F x
  have h3 := hstep _ _ _ (hstep _ _ _ (hstep (minimumMatrix R 4 2 2)
    (fun s => if s = {1, 3} then 1 else 0) _ hmin))
  rw [Matrix.mul_apply, htop, Matrix.mul_apply]
  simp only [h3, hmax]
  simp (decide := true) [step]
  ring

open LaurentPolynomial in
/-- Value. With the weight `(-1)^M T^(2A)` for a corner of Maslov and Alexander contributions `M`
and `A`, the sum over the Kauffman states of the trefoil is its Alexander polynomial `t - 1 + t⁻¹`
at `t = T²`. -/
theorem trefoil_alexander (w : Corner → ℤ[T;T⁻¹])
    (hw : ∀ q, w q = C ((-1) ^ (q.maslov {1, 2} 1).natAbs) * T (2 * q.alexander {1, 2} 1).num) :
    (maximumMatrix ℤ[T;T⁻¹] 0 0 1 * (maximumMatrix ℤ[T;T⁻¹] 2 1 2 * (crossingMatrix w 4 2 1 *
      (crossingMatrix w 4 2 1 * (crossingMatrix w 4 2 1 * minimumMatrix ℤ[T;T⁻¹] 4 2 2)))))
        ⟨∅, by decide⟩ ⟨{1}, by decide⟩ = T 2 - 1 + T (-2) := by
  have hn : w .north = -T (-1) := by
    rw [hw, show (Corner.north.maslov {1, 2} 1).natAbs = 1 by decide,
      show (2 * Corner.north.alexander {1, 2} 1).num = -1 by decide +kernel]
    simp
  have hs : w .south = T 1 := by
    rw [hw, show (Corner.south.maslov {1, 2} 1).natAbs = 0 by decide,
      show (2 * Corner.south.alexander {1, 2} 1).num = 1 by decide +kernel]
    simp
  have he : w .east = 1 := by
    rw [hw, show (Corner.east.maslov {1, 2} 1).natAbs = 0 by decide,
      show (2 * Corner.east.alexander {1, 2} 1).num = 0 by decide +kernel]
    simp
  rw [trefoil_product, hn, hs, he]
  simp only [mul_one, one_mul, mul_neg, neg_mul, neg_neg, ← T_add]
  norm_num
  ring

end Published2.BorderedKnotTransferTests
