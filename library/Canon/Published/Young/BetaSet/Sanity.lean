/-
Tests for the beta-numbers of a partition and its abacus.
-/
import Canon.Combinatorics.Young.Diagram
import Canon.Published.Young.BetaSet

/-!
# Tests for beta-numbers and the abacus

* The partition `(4, 2, 1)` on the abacus with three and with seven runners.
* There are `k` beta-numbers, the first of them the hook lengths of the first column; they determine
  the partition, and every set of `k` natural numbers occurs.
* A partition with `μ₁ - μₖ ≤ e - k` has its beads on `k` different runners.
-/

namespace Published.Young.BetaSetSanity

variable {e k : ℕ} {μ ν : YoungDiagram}

/-- The beta-numbers of a partition, in decreasing order. -/
def beta (k : ℕ) (μ : YoungDiagram) (i : Fin k) : ℕ :=
  μ.rowLen i + (k - 1 - i)

theorem strictAnti_beta : StrictAnti (beta k μ) := fun i j hij => by
  have := μ.rowLen_anti i j hij.le
  simp only [beta]
  omega

theorem coe_betaSet : (betaSet k μ : Set ℕ) = Set.range (beta k μ) := by
  ext b
  simp only [betaSet, Finset.coe_image, Finset.coe_range, Set.mem_image, Set.mem_Iio, Set.mem_range]
  exact ⟨fun ⟨i, hi, h⟩ => ⟨⟨i, hi⟩, h⟩, fun ⟨i, h⟩ => ⟨i, i.2, h⟩⟩

/-- There are `k` beta-numbers. -/
theorem card_betaSet : (betaSet k μ).card = k := by
  rw [← Set.ncard_coe_finset, coe_betaSet, ← Set.image_univ,
    Set.ncard_image_of_injective _ strictAnti_beta.injective, Set.ncard_univ, Nat.card_fin]

/-- The hook lengths of the first column are beta-numbers. -/
theorem betaSet_colLen :
    betaSet (μ.colLen 0) μ = (Finset.range (μ.colLen 0)).image fun i => μ.hookLength (i, 0) := by
  refine Finset.image_congr fun i hi => ?_
  simp only [Finset.coe_range, Set.mem_Iio] at hi
  have : 0 < μ.rowLen i := by
    rw [← YoungDiagram.mem_iff_lt_rowLen, YoungDiagram.mem_iff_lt_colLen]
    exact hi
  simp only [YoungDiagram.hookLength]
  omega

theorem rowLen_eq_zero (h : μ.colLen 0 ≤ k) : μ.rowLen k = 0 := by
  by_contra h'
  exact absurd (YoungDiagram.mem_iff_lt_colLen.1 (YoungDiagram.mem_iff_lt_rowLen.2
    (Nat.pos_of_ne_zero h'))) (by omega)

/-- One more beta-number moves all by one place and adds `0`. -/
theorem betaSet_succ (h : μ.colLen 0 ≤ k) :
    betaSet (k + 1) μ = insert 0 ((betaSet k μ).image Nat.succ) := by
  rw [betaSet, Finset.range_add_one, Finset.image_insert, rowLen_eq_zero h, betaSet,
    Finset.image_image]
  congr 1
  · simp
  · refine Finset.image_congr fun i hi => ?_
    simp only [Finset.coe_range, Set.mem_Iio] at hi
    simp only [Function.comp_apply]
    omega

theorem ext_rowLen (h : ∀ i, μ.rowLen i = ν.rowLen i) : μ = ν := by
  ext ⟨i, j⟩
  simp only [YoungDiagram.mem_cells, YoungDiagram.mem_iff_lt_rowLen, h]

/-- A partition with at most `k` parts is determined by its `k` beta-numbers. -/
theorem eq_of_betaSet_eq (hμ : μ.colLen 0 ≤ k) (hν : ν.colLen 0 ≤ k)
    (h : betaSet k μ = betaSet k ν) : μ = ν := by
  have hβ : beta k μ = beta k ν := (strictAnti_beta.range_inj strictAnti_beta).1 (by
    rw [← coe_betaSet, ← coe_betaSet, h])
  refine ext_rowLen fun i => ?_
  by_cases hi : i < k
  · have := congrFun hβ ⟨i, hi⟩
    simp only [beta] at this
    omega
  · have h1 := μ.rowLen_anti k i (by omega)
    have h2 := ν.rowLen_anti k i (by omega)
    rw [rowLen_eq_zero hμ] at h1
    rw [rowLen_eq_zero hν] at h2
    omega

theorem add_le_of_strictMono {x : Fin k → ℕ} (hx : StrictMono x) (i : Fin k) :
    ∀ (t : ℕ) (h : i + t < k), x i + t ≤ x ⟨i + t, h⟩
  | 0, _ => le_rfl
  | t + 1, h => (add_le_of_strictMono hx i t (Nat.lt_of_succ_lt h)).trans_lt
      (hx (Fin.mk_lt_mk.2 (Nat.lt_succ_self _)))

/-- Every set of `k` numbers is the set of the beta-numbers of a partition. -/
theorem exists_betaSet_eq (X : Finset ℕ) :
    ∃ μ : YoungDiagram, μ.colLen 0 ≤ X.card ∧ betaSet X.card μ = X := by
  let x := X.orderEmbOfFin rfl
  have hx (i j : Fin X.card) (h : i ≤ j) : x i + (j - i) ≤ x j := by
    have := add_le_of_strictMono x.strictMono i (j - i) (by omega)
    simpa [Nat.add_sub_cancel' (Fin.le_def.1 h)] using this
  let w (i : Fin X.card) : ℕ := x i.rev - i.rev
  have hw : Antitone w := fun i j h => by
    have := hx j.rev i.rev (Fin.rev_le_rev.2 h)
    have := Fin.le_def.1 (Fin.rev_le_rev.2 h)
    simp only [w]
    omega
  have hr (i : Fin X.card) :
      (YoungDiagram.ofRowLens (List.ofFn w) hw.sortedGE_ofFn).rowLen i = w i := by
    simpa using YoungDiagram.rowLen_ofRowLens (hw := hw.sortedGE_ofFn)
      (i.cast (List.length_ofFn (f := w)).symm)
  refine ⟨.ofRowLens (List.ofFn w) hw.sortedGE_ofFn, ?_, ?_⟩
  · by_contra h
    obtain ⟨h', -⟩ := YoungDiagram.mem_ofRowLens.1
      (YoungDiagram.mem_iff_lt_colLen.2 (not_le.1 h))
    simp at h'
  · refine Finset.coe_injective ?_
    rw [coe_betaSet, ← X.range_orderEmbOfFin rfl, ← Fin.rev_surjective.range_comp x]
    refine congrArg Set.range (funext fun i => ?_)
    have h0 : (i.rev : ℕ) ≤ x i.rev := by
      simpa using (Nat.le_add_left _ _).trans (hx ⟨0, i.pos⟩ i.rev (Fin.le_def.2 (Nat.zero_le _)))
    have := Fin.val_rev i
    simp only [beta, hr, w, Function.comp_apply]
    omega

/-- Adding a box to the row `i` moves the bead of that row by one place. -/
theorem betaSet_of_add_box {i : ℕ} (hi : i < k) (h : ν.rowLen i = μ.rowLen i + 1)
    (h' : ∀ j, j ≠ i → ν.rowLen j = μ.rowLen j) :
    betaSet k ν =
      insert (μ.rowLen i + (k - i)) ((betaSet k μ).erase (μ.rowLen i + (k - 1 - i))) := by
  ext b
  simp only [betaSet, Finset.mem_image, Finset.mem_range, Finset.mem_insert, Finset.mem_erase]
  constructor
  · rintro ⟨j, hj, rfl⟩
    rcases eq_or_ne j i with rfl | hji
    · left; omega
    · refine Or.inr ⟨fun e => hji ?_, j, hj, by rw [h' j hji]⟩
      rw [h' j hji] at e
      exact congrArg Fin.val (strictAnti_beta.injective (a₁ := ⟨j, hj⟩) (a₂ := ⟨i, hi⟩) e)
  · rintro (rfl | ⟨hb, j, hj, rfl⟩)
    · exact ⟨i, hi, by omega⟩
    · exact ⟨j, hj, by rw [h' j (by rintro rfl; exact hb rfl)]⟩

/-- The beta-numbers of `(4, 2, 1)` are `6`, `3` and `1`. -/
theorem betaSet_ofRowLens : betaSet 3 (.ofRowLens [4, 2, 1] (by decide)) = {6, 3, 1} := by
  have h (i : Fin 3) : (YoungDiagram.ofRowLens [4, 2, 1] (by decide)).rowLen i = [4, 2, 1][i] :=
    YoungDiagram.rowLen_ofRowLens (w := [4, 2, 1]) i
  rw [betaSet, show Finset.range 3 = {0, 1, 2} from rfl]
  simp only [Finset.image_insert, Finset.image_singleton]
  exact congrArg₂ insert (congrArg (· + 2) (h 0)) (congrArg₂ insert (congrArg (· + 1) (h 1))
    (congrArg singleton (h 2)))

/-! ### The abacus -/

/-- On the abacus with three runners, two beads of `(4, 2, 1)` share a runner. -/
theorem beadRunners_three : beadRunners 3 3 (.ofRowLens [4, 2, 1] (by decide)) = {0, 1} := by
  rw [beadRunners, betaSet_ofRowLens]
  decide

/-- On the abacus with seven runners, the beads of `(4, 2, 1)` are on three runners. -/
theorem beadRunners_seven : beadRunners 7 3 (.ofRowLens [4, 2, 1] (by decide)) = {6, 3, 1} := by
  rw [beadRunners, betaSet_ofRowLens]
  decide

/-- If the first part exceeds the `k`-th by at most `e - k`, the beads are on `k` different
runners. -/
theorem card_beadRunners (hk : 0 < k) (h : μ.rowLen 0 + k ≤ μ.rowLen (k - 1) + e) :
    (beadRunners e k μ).card = k := by
  refine (Finset.card_image_of_injOn fun b hb c hc hbc => ?_).trans card_betaSet
  have hlt {b : ℕ} (hb : b ∈ (betaSet k μ : Set ℕ)) :
      μ.rowLen (k - 1) ≤ b ∧ b < μ.rowLen 0 + k := by
    rw [coe_betaSet] at hb
    obtain ⟨i, rfl⟩ := hb
    have := μ.rowLen_anti i (k - 1) (by omega)
    have := μ.rowLen_anti 0 i (Nat.zero_le _)
    simp only [beta]
    omega
  have hb := hlt hb
  have hc := hlt hc
  exact ((ZMod.natCast_eq_natCast_iff b c e).1 hbc).eq_of_abs_lt (abs_lt.2 ⟨by omega, by omega⟩)

end Published.Young.BetaSetSanity
