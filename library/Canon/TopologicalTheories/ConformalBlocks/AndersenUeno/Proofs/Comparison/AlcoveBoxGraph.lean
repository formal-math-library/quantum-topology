/-
The graph of alcove diagrams with the twist scalars of its edges is a graph of boxes.
-/
import Canon.TopologicalTheories.ConformalBlocks.AndersenUeno.Proofs.Comparison.BoxTowers
import Canon.TopologicalTheories.ConformalBlocks.SkeinFunctor
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Comparison.AlcoveGraph
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Factorisation.DualWeight
import Canon.Lemmas.Young.Covers

/-!
# Alcove diagrams as a graph of boxes

The conformal weight of the label of a diagram with rows `r` is a multiple of
`∑ r a (r a - 2 a)` corrected by the number of cells, so along an edge the quotient of the twists
of the ends and of the box is `x ^ (2 m) s ^ (2 c)`, where `m` cells are there before and `c` is
the content of the new cell.  The contents of the cells which may be added to one diagram differ
by less than `N + K`, so these scalars tell the steps apart and the graph is one of boxes.

## Main results

* `FarTopology.ConformalBlocks.AlcoveBox.conformalWeight_alcLabel`: the conformal weight of a
  diagram.
* `FarTopology.ConformalBlocks.AlcoveBox.boxScalar_eq`: the scalar of an edge.
* `FarTopology.ConformalBlocks.AlcoveBox.isBoxGraph`: the graph.
-/

noncomputable section

open KazhdanWenzl YoungDiagram
open ModularFunctor (LabelSet)

namespace FarTopology.ConformalBlocks

namespace AlcoveBox

/-- A sum weighted by the positions is the sum of the tails. -/
theorem sum_succ_mul_sub_succ (r : ℕ → ℝ) (M : ℕ) :
    ∑ i ∈ Finset.range M, ((i : ℝ) + 1) * (r i - r (i + 1)) =
      ∑ a ∈ Finset.range M, (r a - r M) := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ]
    simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    ring

/-- The form of the smaller position is the sum of the products of the tails. -/
theorem sum_min_mul_sub_succ (r q : ℕ → ℝ) (M : ℕ) :
    ∑ i ∈ Finset.range M, ∑ j ∈ Finset.range M,
        ((min i j + 1 : ℕ) : ℝ) * (r i - r (i + 1)) * (q j - q (j + 1)) =
      ∑ a ∈ Finset.range M, (r a - r M) * (q a - q M) := by
  induction M with
  | zero => simp
  | succ M ih =>
    have h1 : ∀ i ∈ Finset.range M,
        ((min i M + 1 : ℕ) : ℝ) * (r i - r (i + 1)) * (q M - q (M + 1)) =
          (((i : ℝ) + 1) * (r i - r (i + 1))) * (q M - q (M + 1)) := fun i hi => by
      rw [min_eq_left (Finset.mem_range.1 hi).le]
      push_cast
      ring
    have h2 : ∀ j ∈ Finset.range M,
        ((min M j + 1 : ℕ) : ℝ) * (r M - r (M + 1)) * (q j - q (j + 1)) =
          (r M - r (M + 1)) * (((j : ℝ) + 1) * (q j - q (j + 1))) := fun j hj => by
      rw [min_eq_right (Finset.mem_range.1 hj).le]
      push_cast
      ring
    simp only [Finset.sum_range_succ, Finset.sum_add_distrib]
    rw [ih, Finset.sum_congr rfl h1, Finset.sum_congr rfl h2, ← Finset.sum_mul,
      ← Finset.mul_sum, sum_succ_mul_sub_succ, sum_succ_mul_sub_succ, min_self]
    simp only [mul_sub, sub_mul, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul, ← Finset.sum_mul, ← Finset.mul_sum]
    push_cast
    ring

variable {N K : ℕ} {hN : 2 ≤ N} {m : ℕ}

/-- The number of a diagram which moves the conformal weight: `∑ r a (r a - 2 a)`. -/
def rowForm (N : ℕ) (μ : YoungDiagram) : ℝ :=
  ∑ a ∈ Finset.range N, (μ.rowLen a : ℝ) * ((μ.rowLen a : ℝ) - 2 * a)

/-- **The conformal weight of the label of a diagram.** -/
theorem conformalWeight_alcLabel (μ : Alc N (N + K) m) :
    2 * ((K : ℝ) + N) * conformalWeight (alcLabel hN μ).weight =
      rowForm N μ.1.1 - (m : ℝ) * ((m : ℝ) - N * (N - 1)) / N := by
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
  have hne : ((K : ℝ) + (M + 1 : ℕ)) ≠ 0 := by positivity
  have hM : ((M : ℝ) + 1) ≠ 0 := by positivity
  set r : ℕ → ℝ := fun a => (μ.1.1.rowLen a : ℝ) with hr
  set q : ℕ → ℝ := fun a => r a - 2 * a with hq
  have hsum : ∑ a ∈ Finset.range M, r a + r M = m := by
    have h := congrArg (Nat.cast : ℕ → ℝ) ((sum_rowLen μ.1.2.2).trans μ.1.2.1)
    rw [Nat.cast_sum, Finset.sum_range_succ] at h
    exact h
  have hid : ∀ n : ℕ, 2 * ∑ a ∈ Finset.range n, (a : ℝ) = (n : ℝ) * ((n : ℝ) - 1) := fun n => by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, mul_add, ih]
      push_cast
      ring
  have hfin : ∀ F : ℕ → ℕ → ℝ, ∑ i : Fin M, ∑ j : Fin M, F i j =
      ∑ i ∈ Finset.range M, ∑ j ∈ Finset.range M, F i j := fun F => by
    simp only [← Fin.sum_univ_eq_sum_range]
  rw [conformalWeight, mul_div_cancel₀ _ (mul_ne_zero two_ne_zero hne)]
  refine ((Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_).trans
    (hfin fun i j => ((((min i j : ℕ) : ℝ) + 1) - ((i : ℝ) + 1) * ((j : ℝ) + 1) / ((M : ℝ) + 1)) *
      (r i - r (i + 1)) * (r j - r (j + 1) + 2))).trans ?_
  · show _ * (((μ.1.1.rowLen i : ℤ) - μ.1.1.rowLen ((i : ℕ) + 1) : ℤ) : ℝ) *
      ((((μ.1.1.rowLen j : ℤ) - μ.1.1.rowLen ((j : ℕ) + 1) : ℤ) : ℝ) + 2) = _
    simp only [hr]
    push_cast
    ring
  rw [show (((M + 1 : ℕ) : ℝ)) = (M : ℝ) + 1 by push_cast; ring]
  have hqq : ∀ j, r j - r (j + 1) + 2 = q j - q (j + 1) := fun j => by
    simp only [hq]
    push_cast
    ring
  have hmin : ∀ i j : ℕ, ((min i j : ℕ) : ℝ) + 1 = ((min i j + 1 : ℕ) : ℝ) := by
    intros
    push_cast
    ring
  simp only [hqq, hmin, sub_mul, Finset.sum_sub_distrib, sum_min_mul_sub_succ]
  have hprod : ∀ i j : ℕ, ((i : ℝ) + 1) * ((j : ℝ) + 1) / ((M : ℝ) + 1) * (r i - r (i + 1)) *
      (q j - q (j + 1)) = (((i : ℝ) + 1) * (r i - r (i + 1))) *
        (((j : ℝ) + 1) * (q j - q (j + 1))) / ((M : ℝ) + 1) := fun i j => by ring
  simp only [hprod, ← Finset.sum_div, ← Finset.mul_sum, ← Finset.sum_mul,
    sum_succ_mul_sub_succ]
  rw [rowForm, Finset.sum_range_succ]
  change _ = ∑ a ∈ Finset.range M, r a * q a + r M * q M - _
  simp only [mul_sub, sub_mul, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul, ← Finset.sum_mul, ← Finset.mul_sum, hq]
  field_simp
  ring_nf
  linear_combination (-(∑ a ∈ Finset.range M, r a + r M + (m : ℝ)) + ((M : ℝ) + 1) * M) * hsum
    + (∑ a ∈ Finset.range M, r a - M * r M + r M * ((M : ℝ) + 1)) * hid M

/-- The content of a cell added in row `k`. -/
def content (μ : YoungDiagram) (k : ℕ) : ℤ :=
  (μ.rowLen k : ℤ) - k

/-- A cell more in row `k` adds twice its content and one to the number of the diagram. -/
theorem rowForm_of_rowLen_eq {μ ν : YoungDiagram} {k : ℕ} (hk : k < N)
    (h : ∀ i, ν.rowLen i = μ.rowLen i + if i = k then 1 else 0) :
    rowForm N ν = rowForm N μ + 2 * (content μ k : ℝ) + 1 := by
  have hi : ∀ a ∈ Finset.range N, (ν.rowLen a : ℝ) * ((ν.rowLen a : ℝ) - 2 * a) =
      (μ.rowLen a : ℝ) * ((μ.rowLen a : ℝ) - 2 * a) +
        if a = k then 2 * (content μ k : ℝ) + 1 else 0 := fun a _ => by
    rw [h a, content]
    split_ifs with e
    · subst e
      push_cast
      ring
    · simp
  rw [rowForm, Finset.sum_congr rfl hi, Finset.sum_add_distrib, Finset.sum_ite_eq',
    if_pos (Finset.mem_range.2 hk), rowForm]
  ring

/-- The content of a cell which may be added, in the row that the labels move. -/
theorem exists_content (μ : Alc N (N + K) m) {ν : Alc N (N + K) (m + 1)}
    (h : Alc.edge N (N + K) m μ ν) : ∃ k, k < N ∧
      (∀ i, ν.1.1.rowLen i = μ.1.1.rowLen i + if i = k then 1 else 0) ∧
      2 * ((K : ℝ) + N) * (conformalWeight (alcLabel hN ν).weight -
        conformalWeight (alcLabel hN μ).weight) =
        2 * (content μ.1.1 k : ℝ) + N - (2 * m + 1) / N := by
  obtain ⟨k, hk, hrow⟩ := exists_rowLen_eq_of_edge h
  refine ⟨k, hk, hrow, ?_⟩
  have hNR : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  rw [mul_sub, conformalWeight_alcLabel, conformalWeight_alcLabel, rowForm_of_rowLen_eq hk hrow]
  push_cast
  field_simp
  ring

/-- The conformal weight of the box. -/
theorem conformalWeight_box (β : LevelLabel hN K)
    (hβ : β.weight.1 = boxShift N ⟨0, by omega⟩) :
    2 * ((K : ℝ) + N) * conformalWeight β.weight = N - 1 / N := by
  obtain ⟨ρ⟩ := nonempty_alc_zero (N := N) (K := K)
  obtain ⟨ν, hν, rfl⟩ := exists_edge_of_weight hN (μ := ρ) (c := β) (k := ⟨0, by omega⟩) (by
    rw [hβ, alcLabel_root]
    exact (zero_add _).symm)
  obtain ⟨k, hk, hrow, he⟩ := exists_content (hN := hN) ρ hν
  have hρ : ∀ i, ρ.1.1.rowLen i = 0 := fun i => by
    rw [eq_bot_of_card_eq_zero ρ.1.2.1]
    by_contra h0
    exact notMem_bot _ (mem_iff_lt_rowLen.2 (Nat.pos_of_ne_zero h0))
  obtain rfl : k = 0 := by
    by_contra h0
    have := ν.1.1.rowLen_anti 0 k (Nat.zero_le _)
    rw [hrow, hrow, hρ, hρ, if_pos rfl, if_neg (Ne.symm h0)] at this
    omega
  have hz : conformalWeight (alcLabel hN ρ).weight = 0 := by
    rw [alcLabel_root, conformalWeight]
    simp [show (LabelSet.one : LevelLabel hN K).weight.1 = 0 from rfl]
  simpa [hz, content, hρ] using he

/-- Different exponents in a window of width `2 (N + K)` give different powers of `s`. -/
theorem levelParameter_zpow_ne {N K : ℕ} (hl : 0 < N + K) {p q : ℤ} (h : p ≠ q)
    (hb : |p - q| < 2 * ((N : ℤ) + K)) :
    (levelParameter N K : ℂ) ^ p ≠ (levelParameter N K : ℂ) ^ q := fun e => by
  simp only [levelParameter, Units.val_mk0, ← Complex.exp_int_mul] at e
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 e
  have hl' : (N : ℂ) + K ≠ 0 := by exact_mod_cast hl.ne'
  field_simp at hn
  have hn' : (p : ℂ) = (q : ℂ) + 2 * ((N : ℂ) + K) * n := by linear_combination hn
  have h' : p = q + 2 * ((N : ℤ) + K) * n := by exact_mod_cast hn'
  rcases lt_trichotomy n 0 with hn0 | rfl | hn0
  · have := abs_lt.1 hb
    nlinarith
  · exact h (by simpa using h')
  · have := abs_lt.1 hb
    nlinarith

/-- The twist scalar of a label. -/
def theta (a : LevelLabel hN K) : ℂ :=
  Complex.exp (2 * (Real.pi : ℂ) * Complex.I * conformalWeight a.weight)

/-- The twist scalar is not zero. -/
theorem theta_ne_zero (a : LevelLabel hN K) : theta a ≠ 0 :=
  Complex.exp_ne_zero _

/-- A label and its dual have the same twist scalar. -/
theorem theta_dual (a : LevelLabel hN K) : theta (LabelSet.dual a) = theta a := by
  simp only [theta, conformalWeight_dual]

/-- **The scalar of an edge**: `x ^ (2 m) s ^ (2 c)` at the content `c` of the new cell. -/
theorem boxScalar_eq (β : LevelLabel hN K) (hβ : β.weight.1 = boxShift N ⟨0, by omega⟩)
    {μ : Alc N (N + K) m} {ν : Alc N (N + K) (m + 1)} (h : Alc.edge N (N + K) m μ ν) :
    ∃ k, k < N ∧ (∀ i, ν.1.1.rowLen i = μ.1.1.rowLen i + if i = k then 1 else 0) ∧
      boxScalar β (fun j (τ : Alc N (N + K) j) => LabelSet.dual (alcLabel hN τ)) theta m μ ν =
        (levelFraming N K : ℂ) ^ (2 * m : ℕ) *
          (levelParameter N K : ℂ) ^ (2 * content μ.1.1 k) := by
  obtain ⟨k, hk, hrow, he⟩ := exists_content (hN := hN) μ h
  refine ⟨k, hk, hrow, ?_⟩
  have hb := conformalWeight_box β hβ
  have hl : (K : ℝ) + N ≠ 0 := by
    have : (0 : ℝ) < N := Nat.cast_pos.2 (by omega)
    positivity
  have hd : conformalWeight (alcLabel hN ν).weight - conformalWeight (alcLabel hN μ).weight -
      conformalWeight β.weight = ((content μ.1.1 k : ℝ) - m / N) / ((K : ℝ) + N) := by
    rw [eq_div_iff hl]
    linear_combination he / 2 - hb / 2
  simp only [boxScalar, theta, conformalWeight_dual]
  rw [← Complex.exp_add, ← Complex.exp_sub, levelFraming, levelParameter, Units.val_mk0,
    Units.val_mk0, ← Complex.exp_nat_mul, ← Complex.exp_int_mul, ← Complex.exp_add]
  congr 1
  have hd' := congrArg (fun t : ℝ => (t : ℂ)) hd
  push_cast at hd' ⊢
  simp only [← div_div]
  linear_combination (2 * (Real.pi : ℂ) * Complex.I) * hd'

/-- Two different predecessors of a diagram meet in their one common predecessor. -/
theorem eq_inf_of_edge {μ μ' : Alc N (N + K) (m + 1)} (hne : μ ≠ μ') {ρ : Alc N (N + K) m}
    (h : Alc.edge N (N + K) m ρ μ) (h' : Alc.edge N (N + K) m ρ μ') :
    ρ.1.1 = μ.1.1 ⊓ μ'.1.1 := by
  refine eq_of_le_of_card_le (le_inf h h') ?_
  have hlt : μ.1.1 ⊓ μ'.1.1 < μ.1.1 := inf_le_left.lt_of_ne fun e =>
    hne (Alc.ext (eq_of_le_of_card_le (inf_eq_left.1 e) (by rw [μ.1.2.1, μ'.1.2.1])))
  have := card_lt_card_of_lt hlt
  rw [μ.1.2.1] at this
  rw [ρ.1.2.1]
  omega

/-- At most two diagrams lie between two. -/
theorem two_between {σ : Alc N (N + K) m} {ρ ρ' ρ'' : Alc N (N + K) (m + 1)}
    {ν : Alc N (N + K) (m + 2)} (h : Alc.edge N (N + K) m σ ρ)
    (h' : Alc.edge N (N + K) m σ ρ') (h'' : Alc.edge N (N + K) m σ ρ'')
    (g : Alc.edge N (N + K) (m + 1) ρ ν) (g' : Alc.edge N (N + K) (m + 1) ρ' ν)
    (g'' : Alc.edge N (N + K) (m + 1) ρ'' ν) : ρ = ρ' ∨ ρ = ρ'' ∨ ρ' = ρ'' := by
  classical
  have hcell : ∀ {τ : Alc N (N + K) (m + 1)}, Alc.edge N (N + K) m σ τ →
      Alc.edge N (N + K) (m + 1) τ ν →
        ∃ c ∈ ν.1.1.cells \ σ.1.1.cells, τ.1.1.cells = insert c σ.1.1.cells := fun {τ} e e' => by
    have hsub := cells_subset_iff.2 e
    obtain ⟨c, hc⟩ := Finset.card_eq_one.1 (show (τ.1.1.cells \ σ.1.1.cells).card = 1 by
      rw [Finset.card_sdiff_of_subset hsub, show τ.1.1.cells.card = _ from τ.1.2.1,
        show σ.1.1.cells.card = _ from σ.1.2.1]
      omega)
    refine ⟨c, Finset.sdiff_subset_sdiff (cells_subset_iff.2 e') le_rfl
      (hc ▸ Finset.mem_singleton_self c), ?_⟩
    rw [Finset.insert_eq, ← hc, Finset.sdiff_union_of_subset hsub]
  obtain ⟨a, ha, ea⟩ := hcell h g
  obtain ⟨b, hb, eb⟩ := hcell h' g'
  obtain ⟨c, hc, ec⟩ := hcell h'' g''
  have hcard : (ν.1.1.cells \ σ.1.1.cells).card = 2 := by
    rw [Finset.card_sdiff_of_subset
      ((cells_subset_iff.2 h).trans (cells_subset_iff.2 g)),
      show ν.1.1.cells.card = _ from ν.1.2.1, show σ.1.1.cells.card = _ from σ.1.2.1]
    omega
  have eq : ∀ {τ τ' : Alc N (N + K) (m + 1)} {u v : ℕ × ℕ}, τ.1.1.cells = insert u σ.1.1.cells →
      τ'.1.1.cells = insert v σ.1.1.cells → u = v → τ = τ' := fun e e' huv =>
    Alc.ext (YoungDiagram.ext (by rw [e, e', huv]))
  by_contra hall
  push Not at hall
  have hthree : ({a, b, c} : Finset (ℕ × ℕ)).card = 3 :=
    Finset.card_eq_three.2 ⟨a, b, c, fun e => hall.1 (eq ea eb e), fun e => hall.2.1 (eq ea ec e),
      fun e => hall.2.2 (eq eb ec e), rfl⟩
  have := Finset.card_le_card (s := {a, b, c}) (t := ν.1.1.cells \ σ.1.1.cells) (by
    simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff]
    exact ⟨ha, hb, hc⟩)
  omega

/-- Over a vertex three predecessors lie over a cube. -/
theorem cube {A B C : Alc N (N + K) (m + 1 + 1)}
    {ν : Alc N (N + K) (m + 1 + 1 + 1)} {a b d : Alc N (N + K) (m + 1)}
    (hA : Alc.edge N (N + K) _ A ν) (hB : Alc.edge N (N + K) _ B ν)
    (hC : Alc.edge N (N + K) _ C ν) (hAB : A ≠ B) (hAC : A ≠ C) (hBC : B ≠ C)
    (hbA : Alc.edge N (N + K) _ b A) (hdA : Alc.edge N (N + K) _ d A)
    (haB : Alc.edge N (N + K) _ a B) (hdB : Alc.edge N (N + K) _ d B)
    (haC : Alc.edge N (N + K) _ a C) (hbC : Alc.edge N (N + K) _ b C) :
    b ≠ d ∧ a ≠ d ∧ a ≠ b ∧ ∃ σ, Alc.edge N (N + K) m σ a ∧ Alc.edge N (N + K) m σ b ∧
      Alc.edge N (N + K) m σ d := by
  have hno : ∀ u : Alc N (N + K) (m + 1), Alc.edge N (N + K) _ u A →
      Alc.edge N (N + K) _ u B → Alc.edge N (N + K) _ u C → False := fun u u₁ u₂ u₃ => by
    rcases two_between u₁ u₂ u₃ hA hB hC with e | e | e
    · exact hAB e
    · exact hAC e
    · exact hBC e
  have hbd : b ≠ d := fun e => hno b hbA (e ▸ hdB) hbC
  refine ⟨hbd, fun e => hno d hdA hdB (e ▸ haC), fun e => hno b hbA (e ▸ haB) hbC, ?_⟩
  obtain ⟨σ, hσb, hσd⟩ := Alc.exists_edge_edge_of_ne hbA hdA hbd
  refine ⟨σ, ?_, hσb, hσd⟩
  show σ.1.1 ≤ a.1.1
  rw [eq_inf_of_edge hBC haB haC]
  exact le_inf (le_trans hσd hdB) (le_trans hσb hbC)

/-- The contents of two cells which may be added to one diagram differ by less than `N + K`. -/
theorem abs_content_sub_lt (σ : Alc N (N + K) m) {k k' : ℕ} (hk : k < N) (hk' : k' < N) :
    |content σ.1.1 k - content σ.1.1 k'| < (N : ℤ) + K := by
  have h := σ.2
  have h1 := σ.1.1.rowLen_anti 0 k (Nat.zero_le _)
  have h2 := σ.1.1.rowLen_anti 0 k' (Nat.zero_le _)
  have h3 := σ.1.1.rowLen_anti k (N - 1) (by omega)
  have h4 := σ.1.1.rowLen_anti k' (N - 1) (by omega)
  rw [abs_lt, content, content]
  omega

/-- Different rows of one diagram have different contents. -/
theorem content_injective (μ : YoungDiagram) : Function.Injective (content μ) := fun k k' e => by
  rcases le_total k k' with h | h <;>
    · have := μ.rowLen_anti _ _ h
      simp only [content] at e
      omega

/-- Round a square the contents differ by at least two, also modulo `N + K`. -/
theorem content_square {σ : Alc N (N + K) m} {ρ : Alc N (N + K) (m + 1)} {k k' : ℕ}
    (hk : k < N) (hk' : k' < N) (hne : k ≠ k')
    (hρ : ∀ i, ρ.1.1.rowLen i = σ.1.1.rowLen i + if i = k then 1 else 0) :
    content σ.1.1 k + 1 ≠ content σ.1.1 k' ∧
      |content σ.1.1 k + 1 - content σ.1.1 k'| < (N : ℤ) + K := by
  have h := σ.2
  have h' := ρ.2
  have h1 := σ.1.1.rowLen_anti 0 k (Nat.zero_le _)
  have h2 := σ.1.1.rowLen_anti 0 k' (Nat.zero_le _)
  have h3 := σ.1.1.rowLen_anti k (N - 1) (by omega)
  have h4 := σ.1.1.rowLen_anti k' (N - 1) (by omega)
  rw [hρ, hρ] at h'
  rw [abs_lt, content, content]
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · have h5 := σ.1.1.rowLen_anti k k' hlt.le
    refine ⟨by omega, by omega, ?_⟩
    rcases Nat.eq_zero_or_pos k with rfl | h0
    · simp [show N - 1 ≠ 0 by omega] at h'
      omega
    · omega
  · have h5 := ρ.1.1.rowLen_anti k' k hlt.le
    rw [hρ, hρ, if_pos rfl, if_neg hne.symm] at h5
    omega

/-- Round a square the steps are made in the exchanged rows. -/
theorem row_square {σ : Alc N (N + K) m} {ρ ρ' : Alc N (N + K) (m + 1)}
    {ν : Alc N (N + K) (m + 1 + 1)} {k k' k'' : ℕ}
    (hρ : ∀ i, ρ.1.1.rowLen i = σ.1.1.rowLen i + if i = k then 1 else 0)
    (hρ' : ∀ i, ρ'.1.1.rowLen i = σ.1.1.rowLen i + if i = k' then 1 else 0)
    (hν : ∀ i, ν.1.1.rowLen i = ρ.1.1.rowLen i + if i = k'' then 1 else 0)
    (h : Alc.edge N (N + K) (m + 1) ρ' ν) (hne : k ≠ k') : k'' = k' := by
  obtain ⟨j, -, hj⟩ := exists_rowLen_eq_of_edge h
  have h1 := hj k'
  rw [hν, hρ, hρ', if_neg hne.symm, if_pos rfl] at h1
  by_contra h2
  rw [if_neg (Ne.symm h2)] at h1
  omega

/-- **The graph of alcove diagrams is a graph of boxes.** -/
theorem isBoxGraph (hK : 1 ≤ K) (β : LevelLabel hN K)
    (hβ : β.weight.1 = boxShift N ⟨0, by omega⟩) :
    IsBoxGraph (Alc.edge N (N + K)) ((levelFraming N K : ℂ) * levelParameter N K)
      (-(levelFraming N K : ℂ) / levelParameter N K)
      (boxScalar β (fun j (τ : Alc N (N + K) j) => LabelSet.dual (alcLabel hN τ)) theta) := by
  have hl : 0 < N + K := by omega
  have hx : (levelFraming N K : ℂ) ≠ 0 := Units.ne_zero _
  have hs : (levelParameter N K : ℂ) ≠ 0 := Units.ne_zero _
  have hdiff : ∀ {j : ℕ} {σ : Alc N (N + K) j} {ρ ρ' : Alc N (N + K) (j + 1)} {k k' : ℕ},
      (∀ i, ρ.1.1.rowLen i = σ.1.1.rowLen i + if i = k then 1 else 0) →
      (∀ i, ρ'.1.1.rowLen i = σ.1.1.rowLen i + if i = k' then 1 else 0) → ρ ≠ ρ' → k ≠ k' :=
    fun hρ hρ' hne e => hne (Alc.ext (eq_of_forall_rowLen fun i => by rw [hρ, hρ', e]))
  refine ⟨⟨fun μ μ' => ?_⟩, fun m μ μ' ν h h' hne => ?_, fun m u u' ν ν' h₁ h₂ h₃ h₄ hne => ?_,
    fun m σ ρ ρ' ρ'' ν => two_between,
    fun m A B C ν a b d => cube, ?_, ?_, fun m μ ν h => ?_,
    fun m μ ν ν' h h' hne => ?_, fun m σ ρ ρ' ν h h' g g' hne => ?_,
    fun m σ ρ ρ' ν h h' g g' hne => ?_⟩
  · obtain ⟨ρ⟩ := nonempty_alc_zero (N := N) (K := K)
    have := subsingleton_alc_zero (N := N) (K := K)
    obtain ⟨ρ₁, e₁⟩ := Alc.exists_edge N (N + K) (by omega) 0 μ
    obtain ⟨ρ₂, e₂⟩ := Alc.exists_edge N (N + K) (by omega) 0 μ'
    obtain ⟨k₁, -, h₁⟩ := exists_rowLen_eq_of_edge e₁
    obtain ⟨k₂, -, h₂⟩ := exists_rowLen_eq_of_edge e₂
    rw [Subsingleton.elim ρ₁ ρ] at h₁
    rw [Subsingleton.elim ρ₂ ρ] at h₂
    have hρ : ∀ i, ρ.1.1.rowLen i = 0 := fun i => by
      rw [eq_bot_of_card_eq_zero ρ.1.2.1]
      by_contra h0
      exact notMem_bot _ (mem_iff_lt_rowLen.2 (Nat.pos_of_ne_zero h0))
    have hzero : ∀ {τ : Alc N (N + K) 1} {k : ℕ},
        (∀ i, τ.1.1.rowLen i = ρ.1.1.rowLen i + if i = k then 1 else 0) → k = 0 := by
      intro τ k hτ
      by_contra h0
      have := τ.1.1.rowLen_anti 0 k (Nat.zero_le _)
      rw [hτ, hτ, hρ, hρ, if_pos rfl, if_neg (Ne.symm h0)] at this
      omega
    exact Alc.ext (eq_of_forall_rowLen fun i => by rw [h₁, h₂, hzero h₁, hzero h₂])
  · obtain ⟨ρ, hρ, hρ'⟩ := Alc.exists_edge_edge_of_ne h h' hne
    exact ⟨ρ, ⟨hρ, hρ'⟩, fun τ hτ =>
      Alc.ext ((eq_inf_of_edge hne hτ.1 hτ.2).trans (eq_inf_of_edge hne hρ hρ').symm)⟩
  · exact Alc.ext ((eq_inf_of_edge hne h₁ h₂).trans (eq_inf_of_edge hne h₃ h₄).symm)
  · exact mul_ne_zero (mul_ne_zero hx hs) (div_ne_zero (neg_ne_zero.2 hx) hs)
  · intro e
    refine levelParameter_zpow_ne hl (p := 2) (q := 0) (by omega) (by rw [abs_lt]; omega) ?_
    rw [zpow_zero, zpow_two, ← pow_two]
    field_simp at e
    exact sub_eq_zero.1 ((mul_eq_zero.1 (by linear_combination e :
      (levelFraming N K : ℂ) * ((levelParameter N K : ℂ) ^ 2 - 1) = 0)).resolve_left hx)
  · obtain ⟨k, -, -, e⟩ := boxScalar_eq β hβ h
    rw [e]
    exact mul_ne_zero (pow_ne_zero _ hx) (zpow_ne_zero _ hs)
  · obtain ⟨k, hk, hν, e⟩ := boxScalar_eq β hβ h
    obtain ⟨k', hk', hν', e'⟩ := boxScalar_eq β hβ h'
    rw [e, e']
    refine fun eq => levelParameter_zpow_ne hl ?_ ?_ (mul_left_cancel₀ (pow_ne_zero _ hx) eq)
    · have := (content_injective μ.1.1).ne (hdiff hν hν' hne)
      omega
    · have := abs_lt.1 (abs_content_sub_lt μ hk hk')
      rw [abs_lt]
      omega
  · obtain ⟨k, -, hρ, -⟩ := boxScalar_eq β hβ h
    obtain ⟨k', -, hρ', e'⟩ := boxScalar_eq β hβ h'
    obtain ⟨k'', -, hν, e⟩ := boxScalar_eq β hβ g
    have hkk := hdiff hρ hρ' hne
    rw [row_square hρ hρ' hν g' hkk] at e
    have hc : content ρ.1.1 k' = content σ.1.1 k' := by
      rw [content, content, hρ, if_neg hkk.symm, add_zero]
    rw [e, e', hc]
    field_simp
    ring
  · obtain ⟨k, hk, hρ, e⟩ := boxScalar_eq β hβ h
    obtain ⟨k', hk', hρ', e'⟩ := boxScalar_eq β hβ h'
    obtain ⟨hne', hlt⟩ := content_square hk hk' (hdiff hρ hρ' hne) hρ
    rw [e, e']
    intro eq
    refine levelParameter_zpow_ne hl (p := 2 * content σ.1.1 k + 2) (q := 2 * content σ.1.1 k')
      (by omega) ?_ ?_
    · rw [abs_lt] at hlt ⊢
      omega
    · rw [zpow_add₀ hs, zpow_two]
      field_simp at eq
      refine sub_eq_zero.1 ((mul_eq_zero.1 (?_ : (levelFraming N K : ℂ) *
        (levelFraming N K : ℂ) ^ (2 * m) * _ = 0)).resolve_left
          (mul_ne_zero hx (pow_ne_zero _ hx)))
      linear_combination eq

end AlcoveBox

end FarTopology.ConformalBlocks

end
