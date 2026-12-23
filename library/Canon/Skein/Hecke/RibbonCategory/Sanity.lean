import Canon.Skein.Hecke.RibbonCategory
import Canon.Lemmas.ComplementaryLemmas.LevelDecomposition.Generators
import Canon.Lemmas.ComplementaryLemmas.LevelDecomposition.Tableaux
import Canon.Lemmas.ComplementaryLemmas.LevelDecomposition.TwoStrands
import Canon.RepresentationTheory.Modular.Block
import Mathlib.Data.Matrix.Basis

open Finset YoungDiagram Homfly Homfly.LabelledFramedPoints HeckeAlgebra

namespace RibbonCategorySanity

open ComplementaryLemmas.LevelDecomposition

theorem rowLen_eq_of_mem_iff (μ : YoungDiagram) (i r : ℕ) (h : ∀ j, (i, j) ∈ μ ↔ j < r) :
    μ.rowLen i = r :=
  eq_of_forall_lt_iff fun j => by rw [← mem_iff_lt_rowLen]; exact h j

theorem colLen_eq_of_mem_iff (μ : YoungDiagram) (j r : ℕ) (h : ∀ i, (i, j) ∈ μ ↔ i < r) :
    μ.colLen j = r :=
  eq_of_forall_lt_iff fun i => by rw [← mem_iff_lt_colLen]; exact h i

theorem mem_box (i j : ℕ) : (i, j) ∈ box ↔ i = 0 ∧ j = 0 := by
  rw [← mem_cells]; simp [box]

theorem box_rowLen : box.rowLen 0 = 1 :=
  rowLen_eq_of_mem_iff _ _ _ fun j => by rw [mem_box]; omega

theorem box_colLen : box.colLen 0 = 1 :=
  colLen_eq_of_mem_iff _ _ _ fun i => by rw [mem_box]; omega

theorem bot_rowLen (i : ℕ) : (⊥ : YoungDiagram).rowLen i = 0 :=
  rowLen_eq_of_mem_iff _ _ _ fun j => by simp [notMem_bot]

theorem bot_colLen (j : ℕ) : (⊥ : YoungDiagram).colLen j = 0 :=
  colLen_eq_of_mem_iff _ _ _ fun i => by simp [notMem_bot]

/-- The one-row diagram `(2)`. -/
def row2 : YoungDiagram := ⟨{(0, 0), (0, 1)}, by
  rintro ⟨a1, a2⟩ ⟨b1, b2⟩ ⟨h1, h2⟩ ha
  dsimp only at h1 h2
  simp only [coe_insert, coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff,
    Prod.mk.injEq] at ha ⊢
  omega⟩

/-- The one-column diagram `(1, 1)`. -/
def col2 : YoungDiagram := ⟨{(0, 0), (1, 0)}, by
  rintro ⟨a1, a2⟩ ⟨b1, b2⟩ ⟨h1, h2⟩ ha
  dsimp only at h1 h2
  simp only [coe_insert, coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff,
    Prod.mk.injEq] at ha ⊢
  omega⟩

theorem mem_row2 (i j : ℕ) : (i, j) ∈ row2 ↔ i = 0 ∧ j < 2 := by
  rw [← mem_cells]; simp [row2]; omega

theorem mem_col2 (i j : ℕ) : (i, j) ∈ col2 ↔ i < 2 ∧ j = 0 := by
  rw [← mem_cells]; simp [col2]; omega

theorem row2_card : row2.cells.card = 2 := by decide

/-- A one-box diagram is `□`. -/
theorem cells_eq_of_card_eq_one (ν : YoungDiagram) (h : ν.cells.card = 1) :
    ν.cells = {(0, 0)} := by
  obtain ⟨c, hc⟩ := card_eq_one.1 h
  have hc' : c ∈ ν := by rw [← mem_cells, hc]; exact mem_singleton_self c
  have h0 : (0, 0) ∈ ν.cells := ν.up_left_mem (Nat.zero_le c.1) (Nat.zero_le c.2) hc'
  rw [hc] at h0 ⊢; rw [mem_singleton.1 h0]

/-- The object `n` exists exactly when `□ ∈ Γ_{N,K}`, i.e. `N ≥ 2` and `K ≥ 1`. -/
theorem box_mem_admissible (N K : ℕ) : box ∈ admissible N K ↔ 1 ≤ K ∧ 2 ≤ N := by
  simp only [admissible, Set.mem_ofPred_eq, box_rowLen, box_colLen]; omega

/-- The object `n` has exactly `n` distinct points. -/
theorem boxes_card {N K : ℕ} (n : ℕ) (h : box ∈ admissible N K) :
    (boxes n h).points.card = n := by
  have key : ∀ j : Fin n, (0 : ℝ) < 2 * n ∧ (j : ℝ) + 1 ≤ n := fun j =>
    ⟨by have : (0 : ℝ) < n := by exact_mod_cast lt_of_le_of_lt (Nat.zero_le _) j.2
        linarith, by exact_mod_cast j.2⟩
  show ((univ.image _).filter _).card = n
  rw [filter_true_of_mem, card_image_of_injective, card_univ, Fintype.card_fin]
  · intro a b hab
    obtain ⟨hn, -⟩ := key a
    have := (div_left_inj' hn.ne').1 (Complex.ofReal_inj.1 hab)
    exact Fin.ext (by exact_mod_cast (by linarith : (a : ℝ) = b))
  · intro q hq
    obtain ⟨j, -, rfl⟩ := mem_image.1 hq
    obtain ⟨hn, hj⟩ := key j
    have : (0 : ℝ) ≤ j := Nat.cast_nonneg _
    rw [Complex.norm_real, Real.norm_eq_abs, abs_lt, lt_div_iff₀ hn, div_lt_iff₀ hn]
    constructor <;> linarith

/-- The object `1` is the object `⸣□⸣` at the origin. -/
theorem boxes_one_points {N K : ℕ} (h : box ∈ admissible N K) :
    (boxes 1 h).points = (single box h).points := by
  show ((univ.image _).filter _) = {0}
  simp [Finset.univ_unique, Finset.filter_singleton]

/-- `∅† = ∅`. -/
theorem rotatedComplement_bot (N : ℕ) : (rotatedComplement N ⊥).cells = ∅ := by
  simp [rotatedComplement, bot_rowLen]

/-- `□†` is the single column of `N − 1` boxes. -/
theorem rotatedComplement_box (N : ℕ) :
    (rotatedComplement N box).cells = (range (N - 1)).image fun i => (i, 0) := by
  ext ⟨i, j⟩
  simp only [rotatedComplement, mem_filter, mem_product, mem_range, box_rowLen, mem_box,
    mem_image, Prod.mk.injEq]
  constructor
  · rintro ⟨⟨hi, hj⟩, hne⟩; exact ⟨i, by omega, rfl, by omega⟩
  · rintro ⟨a, ha, rfl, rfl⟩; omega

/-- `□ ∈ Γ_3^{2,1}` (`3 − 1` is even). -/
theorem box_mem_levelIndexSet : box ∈ levelIndexSet 2 1 3 :=
  ⟨(box_mem_admissible 2 1).2 ⟨le_rfl, le_rfl⟩, by simp [box], by simp [box]⟩

/-- `□ ∉ Γ_2^{2,1}` (`2 − 1` is odd). -/
theorem box_not_mem_levelIndexSet : box ∉ levelIndexSet 2 1 2 := by
  rintro ⟨-, -, h⟩; simp [box] at h

/-- In a field, `1` is a minimal central idempotent. -/
theorem one_isMinimalCentralIdempotent {k : Type*} [Field k] :
    IsMinimalCentralIdempotent (1 : k) :=
  ⟨IsIdempotentElem.one, by simp, one_ne_zero,
    fun f hf _ _ => IsIdempotentElem.iff_eq_zero_or_one.1 hf⟩

/-- In the product of a field with itself, `1` is not minimal: `(1, 0)` is a central idempotent
strictly below it. -/
theorem one_not_isMinimalCentralIdempotent {k : Type*} [Field k] :
    ¬ IsMinimalCentralIdempotent (1 : k × k) := by
  rintro ⟨-, -, -, h⟩
  rcases h (1, 0) (by ext <;> simp) (by simp) (mul_one _) with h0 | h1
  · simpa using congrArg Prod.fst h0
  · simpa using congrArg Prod.snd h1

/-- For `N = 1` (`Γ_n^{1,K} = {∅}`) the constant family `1` of `ℂ × ℂ` is no decomposition. -/
theorem not_isLevelDecomposition (K n : ℕ)
    (ρ : SlNParam (andersenUenoParameter 1 K) 1 n →ₐ[ℂ] ℂ × ℂ) :
    ¬ IsLevelDecomposition 1 K ρ (fun _ => (1 : ℂ × ℂ)) := by
  rintro ⟨-, h, -⟩
  exact one_not_isMinimalCentralIdempotent
    (h ⟨⊥, ⟨by simp [bot_rowLen], by simp [bot_colLen]⟩, by simp, by simp⟩)

/-- `IsMinimalCentralIdempotent` is the library's block idempotent `IsBlockIdempotent`
(`Canon.RepresentationTheory.Modular.Block`, rt-def-block-ring), clause for clause. -/
theorem isMinimalCentralIdempotent_iff_isBlockIdempotent {A : Type*} [Ring A] (e : A) :
    IsMinimalCentralIdempotent e ↔ IsBlockIdempotent e := by
  simp only [IsMinimalCentralIdempotent, Set.mem_center_iff]
  exact ⟨fun ⟨h1, h2, h3, h4⟩ => ⟨h1, h2, h3, h4⟩, fun ⟨h1, h2, h3, h4⟩ => ⟨h1, h2, h3, h4⟩⟩

/-- Without strands `Γ_0^{2,1} = {∅}`, and the family `1` in `ℂ` is a level decomposition. -/
theorem isLevelDecomposition_one (ρ : SlNParam (andersenUenoParameter 2 1) 2 0 →ₐ[ℂ] ℂ) :
    IsLevelDecomposition 2 1 ρ (fun _ => (1 : ℂ)) := by
  have hbot : (⊥ : YoungDiagram) ∈ levelIndexSet 2 1 0 :=
    ⟨⟨by rw [bot_rowLen]; omega, by rw [bot_colLen]; omega⟩, by rw [cells_bot, card_empty],
      by rw [cells_bot, card_empty]; exact dvd_zero 2⟩
  have hU : ∀ μ : levelIndexSet 2 1 0, μ = ⟨⊥, hbot⟩ := by
    rintro ⟨μ, -, hμ, -⟩
    exact Subtype.ext (YoungDiagram.ext (by rw [card_eq_zero.1 (Nat.le_zero.1 hμ), cells_bot]))
  have : Unique (levelIndexSet 2 1 0) := { default := ⟨⊥, hbot⟩, uniq := hU }
  refine ⟨⟨fun _ => IsIdempotentElem.one, fun i j hij => absurd (Subsingleton.elim i j) hij⟩,
    fun _ => one_isMinimalCentralIdempotent, finsum_unique _,
    fun μ => ⟨Algebra.ofId ℂ _, fun i => i.elim0, map_one _⟩⟩

theorem bot_mem_branchingSet : (⊥ : YoungDiagram) ∈ branchingSet 2 2 box := by
  refine ⟨⟨by simp [bot_rowLen], by simp [bot_colLen]⟩,
    .inl ⟨bot_lt_iff_ne_bot.2 ?_, by simp [box]⟩⟩
  intro h; have h0 := (mem_box 0 0).2 ⟨rfl, rfl⟩; rw [h] at h0; exact notMem_bot _ h0

theorem row2_mem_branchingSet : row2 ∈ branchingSet 2 2 box := by
  have hr : row2.rowLen 0 = 2 := rowLen_eq_of_mem_iff _ _ _ fun j => by rw [mem_row2]; omega
  have hc : row2.colLen 0 = 1 := colLen_eq_of_mem_iff _ _ _ fun i => by rw [mem_row2]; omega
  refine ⟨⟨by rw [hr], by rw [hc]; omega⟩, .inr ⟨SetLike.lt_iff_le_and_exists.2
    ⟨fun c hc => ?_, (0, 1), (mem_row2 0 1).2 ⟨rfl, by omega⟩,
      fun h => by simpa using (mem_box 0 1).1 h⟩, ?_⟩⟩
  · obtain ⟨i, j⟩ := c
    rw [mem_box] at hc; rw [mem_row2]; omega
  · rw [show (range (2 - 1)).image (fun r => (r, box.rowLen r)) = {(0, 1)} by
      rw [show 2 - 1 = 1 from rfl, range_one, image_singleton, box_rowLen]]
    decide

/-- Non-instance: `(1, 1)` has two rows, so it is not in `Γ_{2,2}`. -/
theorem col2_not_mem_branchingSet : col2 ∉ branchingSet 2 2 box := by
  have hc : col2.colLen 0 = 2 := colLen_eq_of_mem_iff _ _ _ fun i => by rw [mem_col2]; omega
  rintro ⟨⟨-, h⟩, -⟩; rw [hc] at h; omega

/-- The diagram `(2, 1)`. -/
def shape21 : YoungDiagram := ⟨{(0, 0), (0, 1), (1, 0)}, by
  rintro ⟨a1, a2⟩ ⟨b1, b2⟩ ⟨h1, h2⟩ ha
  dsimp only at h1 h2
  simp only [coe_insert, coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff,
    Prod.mk.injEq] at ha ⊢
  omega⟩

theorem mem_shape21 (i j : ℕ) : (i, j) ∈ shape21 ↔ (i = 0 ∧ j < 2) ∨ (i = 1 ∧ j = 0) := by
  rw [← mem_cells]; simp [shape21]; omega

theorem box_rowLen_one : box.rowLen 1 = 0 :=
  rowLen_eq_of_mem_iff _ _ _ fun j => by rw [mem_box]; omega

/-- The strip `1²` added to `□`: the cells `(0, 1)` and `(1, 0)`. -/
theorem image_range_two_box_rowLen :
    (range (3 - 1)).image (fun r => (r, box.rowLen r)) = {(0, 1), (1, 0)} := by
  rw [show 3 - 1 = 2 from rfl, range_add_one, range_one, image_insert, image_singleton,
    box_rowLen, box_rowLen_one, pair_comm]

/-- `(2, 1) ∈ Γ^{3,2,−1,□}`: `(2, 1)/□` is the vertical strip `1²` (one box added to each of the
first two rows). A single-column reading of `1^{N−1}` would exclude it. -/
theorem shape21_mem_branchingSet : shape21 ∈ branchingSet 3 2 box := by
  have hr : shape21.rowLen 0 = 2 := rowLen_eq_of_mem_iff _ _ _ fun j => by rw [mem_shape21]; omega
  have hc : shape21.colLen 0 = 2 := colLen_eq_of_mem_iff _ _ _ fun i => by rw [mem_shape21]; omega
  refine ⟨⟨by rw [hr], by rw [hc]; omega⟩, .inr ⟨SetLike.lt_iff_le_and_exists.2
    ⟨fun c hc => ?_, (0, 1), (mem_shape21 0 1).2 (.inl ⟨rfl, by omega⟩),
      fun h => by simpa using (mem_box 0 1).1 h⟩, ?_⟩⟩
  · obtain ⟨i, j⟩ := c
    rw [mem_box] at hc; rw [mem_shape21]; omega
  · rw [image_range_two_box_rowLen]; decide

/-- `Γ_4^{3,2,−1,□} = {∅, (2, 1)}`: remove the box, or add one box to each of the first two
rows (the two elements of qt-lem-cardinality-of-the-branching-set-n-n-k-1 at this instance). -/
theorem branchingSet_three_two_box : branchingSet 3 2 box = {⊥, shape21} := by
  ext ν
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨-, ⟨hlt, -⟩ | ⟨hlt, hν⟩⟩
    · left
      apply YoungDiagram.ext
      rw [cells_bot, ← subset_empty]
      intro c hc
      have hcb : c ∈ box.cells := cells_subset_iff.2 hlt.le hc
      obtain ⟨d, hd, hdν⟩ := SetLike.exists_of_lt hlt
      have hc0 : c = (0, 0) := by simpa [box] using hcb
      have hd0 : d = (0, 0) := by simpa [box] using (mem_cells _).2 hd
      subst hc0 hd0; exact absurd ((mem_cells _).1 hc) hdν
    · right
      apply YoungDiagram.ext
      rw [← sdiff_union_of_subset (cells_subset_iff.2 hlt.le), hν, image_range_two_box_rowLen]
      decide
  · rintro (rfl | rfl)
    · refine ⟨⟨by simp [bot_rowLen], by simp [bot_colLen]⟩,
        .inl ⟨bot_lt_iff_ne_bot.2 ?_, by simp [box]⟩⟩
      intro h; have h0 := (mem_box 0 0).2 ⟨rfl, rfl⟩; rw [h] at h0; exact notMem_bot _ h0
    · exact shape21_mem_branchingSet

/-- `(λ)_{|λ|} = λ`: no columns are attached. -/
theorem attachedDiagram_self (N : ℕ) (μ : YoungDiagram) (h : μ.colLen 0 ≤ N) :
    attachedDiagram N μ.cells.card μ h = μ := by
  ext c; simp [attachedDiagram, attachColumns]

/-- `(λ)_n` has `n` boxes when `λ ∈ Γ_n`. -/
theorem attachedDiagram_card (N n : ℕ) (μ : YoungDiagram) (h : μ.colLen 0 ≤ N)
    (hle : μ.cells.card ≤ n) (hdvd : N ∣ n - μ.cells.card) :
    (attachedDiagram N n μ h).cells.card = n := by
  show (range N ×ˢ range _ ∪ μ.cells.image _).card = n
  rw [card_union_of_disjoint, card_product, card_range, card_range, card_image_of_injective,
    Nat.mul_div_cancel' hdvd]
  · omega
  · intro a b hab; simp only [Prod.mk.injEq] at hab; exact Prod.ext hab.1 (by omega)
  · refine disjoint_left.2 fun c hc hc' => ?_
    simp only [mem_product, mem_range, mem_image] at hc hc'
    obtain ⟨d, -, rfl⟩ := hc'; omega

/-- The diagram with columns attached lies in the range in which Wenzl's modules are defined. -/
theorem attachedDiagram_mem_wenzlAdmissible {N K n : ℕ} {μ : YoungDiagram}
    (hμ : μ ∈ admissible N K) :
    attachedDiagram N n μ hμ.2.le ∈ wenzlAdmissible N K := by
  set l := (n - μ.cells.card) / N with hl
  have hmem : ∀ i j, (i, j) ∈ attachedDiagram N n μ hμ.2.le ↔
      i < N ∧ j < l ∨ ∃ a b, (a, b) ∈ μ ∧ a = i ∧ b + l = j := fun i j => by
    rw [← mem_cells]
    simp [attachedDiagram, attachColumns, ← hl]
  constructor
  · refine not_lt.1 fun h => ?_
    rcases (hmem N 0).1 (mem_iff_lt_colLen.2 h) with h | ⟨a, b, hab, ha, -⟩
    · exact absurd h.1 (lt_irrefl _)
    · exact hμ.2.le.not_gt (mem_iff_lt_colLen.1 (μ.up_left_mem ha.ge (Nat.zero_le b) hab))
  · refine not_lt.1 fun h => ?_
    have hN : N - 1 < N := by
      have := hμ.2
      omega
    have hl' : l ≤ (attachedDiagram N n μ hμ.2.le).rowLen (N - 1) :=
      le_of_forall_lt fun j hj => mem_iff_lt_rowLen.1 ((hmem _ _).2 (.inl ⟨hN, hj⟩))
    rcases (hmem 0 _).1 (mem_iff_lt_rowLen.2 h) with h | ⟨a, b, hab, ha, hb⟩
    · omega
    · have h1 := mem_iff_lt_rowLen.1 (μ.up_left_mem (Nat.zero_le a) le_rfl hab)
      have h2 := hμ.1
      omega

/-- The Young idempotent of a diagram with at most one box is `1` (`y_∅ = 1`, `y_□ = 1`). -/
theorem youngIdempotent_of_card_le_one {k : Type*} [Field k] (x : kˣ) (N : ℕ)
    (μ : YoungDiagram) (hμ : μ.cells.card ≤ 1) : youngIdempotent x N μ = 1 := by
  have : Subsingleton (Fin μ.cells.card) := Fin.subsingleton_iff_le_one.2 hμ
  have hw : ∀ w : List (Fin (μ.cells.card - 1)), w = [] := by
    rintro (_ | ⟨a, _⟩)
    · rfl
    · exact absurd a.2 (by omega)
  have hb : ∀ π, permBraid x N μ.cells.card π = 1 := fun π => by
    simp only [permBraid, hw, List.map_nil, List.prod_nil]
  have hl : ∀ π : Equiv.Perm (Fin μ.cells.card), permLength π = 0 := fun π =>
    Nat.sInf_eq_zero.2 (.inl ⟨[], rfl, Subsingleton.elim _ _⟩)
  have hrow : ∀ c ∈ μ.cells, μ.rowLen c.1 = c.2 + 1 := fun c hc => by
    have := mem_iff_lt_rowLen.1 hc
    refine le_antisymm (not_lt.1 fun h => ?_) this
    have h1 : (c.1, c.2 + 1) ∈ μ.cells := mem_iff_lt_rowLen.2 h
    have := Finset.card_le_one.1 hμ _ hc _ h1
    simp only [Prod.ext_iff] at this; omega
  have hcol : ∀ c ∈ μ.cells, μ.colLen c.2 = c.1 + 1 := fun c hc => by
    have := mem_iff_lt_colLen.1 hc
    refine le_antisymm (not_lt.1 fun h => ?_) this
    have h1 : (c.1 + 1, c.2) ∈ μ.cells := mem_iff_lt_colLen.2 h
    have := Finset.card_le_one.1 hμ _ hc _ h1
    simp only [Prod.ext_iff] at this; omega
  have hrow2 : ∀ i, (μ.rowLen i).choose 2 = 0 := fun i => Nat.choose_eq_zero_of_lt (by
    by_contra h
    have h0 : (i, 0) ∈ μ.cells := mem_iff_lt_rowLen.2 (by omega)
    have := hrow _ h0; simp only at this; omega)
  have hcol2 : ∀ j, (μ.colLen j).choose 2 = 0 := fun j => Nat.choose_eq_zero_of_lt (by
    by_contra h
    have h0 : (0, j) ∈ μ.cells := mem_iff_lt_colLen.2 (by omega)
    have := hcol _ h0; simp only at this; omega)
  have hhook : hookNumber x N μ = 1 := prod_eq_one fun c hc => by
    rw [hrow c hc, hcol c hc, show c.2 + 1 - c.2 + (c.1 + 1) - c.1 - 1 = 1 by omega]
    simp only [quantumInt, range_one, Nat.cast_one, sub_self, zero_sub, mul_neg, zpow_neg,
      Units.val_inv_eq_inv_val, Units.val_zpow_eq_zpow_val, sum_singleton, CharP.cast_eq_zero,
      mul_zero, zpow_ofNat, pow_zero, inv_one]
  unfold youngIdempotent youngQuasiIdempotent youngRowSymmetrizer youngColumnAntisymmetrizer
  rw [filter_true_of_mem fun π _ a => by rw [Subsingleton.elim (π a) a],
    filter_true_of_mem fun π _ c => by rw [Subsingleton.elim (π c) c]]
  simp only [hb, hl, hhook, hrow2, hcol2, sum_const, card_univ, Fintype.card_perm,
    Fintype.card_fin, Nat.factorial_eq_one.2 hμ]
  simp only [inv_one, card_range, nsmul_zero, mul_zero, CharP.cast_eq_zero, neg_zero, zpow_ofNat,
    pow_zero, Units.val_one, one_smul, Units.val_zpow_eq_zpow_val, mul_one, Ring.inverse_one]

section Category

variable {k : Type*} [Field k] {x : kˣ} {N K : ℕ} (C : CompletedHeckeCategory x N K)

/-- `π_α = 1` when every label has at most one box (the product of the images of `y_∅ = 1`,
`y_□ = 1`). -/
theorem youngIdem_eq_id_of_trivial (α : LabelledFramedPoints N K)
    (hα : ∀ p, (α.label p).cells.card ≤ 1) :
    C.youngIdem α = HeckeCategory.id x N α.expand := by
  rw [C.youngIdem_eq]
  induction α.points.attach.toList with
  | nil => rfl
  | cons p l ih =>
    rw [List.foldr_cons, ih, youngIdempotent_of_card_le_one x N _ (hα p), C.clusterRep_one,
      C.id_comp]

/-- `π_⸣λ⸣ = y_λ`: on the one-point object `⸣λ⸣`, `π` is the image of the Young idempotent
under the cluster representation of its point. -/
theorem youngIdem_single (μ : YoungDiagram) (hμ : μ ∈ admissible N K)
    (p : (single μ hμ).points) :
    C.youngIdem (single μ hμ) = C.clusterRep (single μ hμ) p (youngIdempotent x N μ) := by
  have h0 : ∀ a : (single μ hμ).points, (a : ℂ) = 0 := fun a =>
    mem_singleton.1 (a.2 : (a : ℂ) ∈ ({0} : Finset ℂ))
  have hl : (single μ hμ).points.attach.toList = [p] := by
    obtain ⟨a, ha⟩ := List.length_eq_one_iff.1 (by
      rw [length_toList, card_attach]; rfl : (single μ hμ).points.attach.toList.length = 1)
    rw [ha, Subtype.ext ((h0 a).trans (h0 p).symm)]
  rw [C.youngIdem_eq, hl, List.foldr_cons, List.foldr_nil, C.comp_id]
  rfl

/-- `π_⸣λ⸣` is idempotent when `y_λ` is. -/
theorem youngIdem_single_idem (μ : YoungDiagram) (hμ : μ ∈ admissible N K)
    (hy : youngIdempotent x N μ * youngIdempotent x N μ = youngIdempotent x N μ) :
    C.comp _ _ _ (C.youngIdem (single μ hμ)) (C.youngIdem (single μ hμ)) =
      C.youngIdem (single μ hμ) := by
  have p : (single μ hμ).points := ⟨0, mem_singleton_self 0⟩
  rw [youngIdem_single C μ hμ p]
  exact (C.clusterRep_mul _ _ _ _).trans (congrArg _ hy)

/-- The object `⸣(2)⸣` in another frame: the origin with direction `v`, sign `ε` and label `(2)`
(`framedRow2 1 1 = ⸢(2)⸣`; `framedRow2 v (-1)` is a point of a dual object). -/
noncomputable def framedRow2 (v : Circle) (ε : ℤˣ) (hμ : row2 ∈ admissible N K) :
    LabelledFramedPoints N K :=
  ⟨⟨{0}, by simp, fun _ => v, fun _ => ε⟩, fun _ => row2, fun _ => hμ⟩

/-- `H_n → H(n, n)` sends `e_i` to `(q + 1)⁻¹ (q · 1 − x^{N+1} [R])`, `R` the one-crossing graph
at the points `i`, `i + 1` of `n` (the hypothesis is satisfiable: for `n = 2` the box of
half-width `1/3` at the origin holds the crossing, see `exists_isOneCrossing_boxes_two`). -/
theorem heckeRep_idempotent (n : ℕ) (h : box ∈ admissible N K) (i : Fin (n - 1))
    (R : SpecialRibbonGraph N (boxes n h).expand (boxes n h).expand)
    (hR : R.IsOneCrossing 1 1 (((2 * i + 1 - n : ℝ) / (2 * n) : ℝ) : ℂ)
      (((2 * i + 3 - n : ℝ) / (2 * n) : ℝ) : ℂ)) :
    C.heckeRep n h (idempotent x N n i) = ((x : k) ^ (2 * N) + 1)⁻¹ •
      ((x : k) ^ (2 * N) • HeckeCategory.id x N _ - (x : k) ^ (N + 1) • skeinClass x R) := by
  rw [idempotent, map_smul, map_sub, map_smul, map_smul, C.heckeRep_one,
    C.heckeRep_generator n h i R hR]

/-- Hom-spaces are fixed by `π` on both sides, `π_α f = f = f π_β` on `H^{Γ_{N,K}}(α, β)`, when
`π_α` and `π_β` are idempotent. -/
theorem youngIdem_comp_of_mem_hom (α β : LabelledFramedPoints N K)
    (hα : C.comp _ _ _ (C.youngIdem α) (C.youngIdem α) = C.youngIdem α)
    (hβ : C.comp _ _ _ (C.youngIdem β) (C.youngIdem β) = C.youngIdem β) (f)
    (hf : f ∈ C.hom α β) :
    C.comp _ _ _ (C.youngIdem α) f = f ∧ C.comp _ _ _ f (C.youngIdem β) = f := by
  obtain ⟨y, rfl⟩ := LinearMap.mem_range.1 hf
  simp only [LinearMap.comp_apply, LinearMap.flip_apply]
  constructor
  · rw [← C.comp_assoc _ _ _ _ (C.youngIdem α) (C.comp _ _ _ (C.youngIdem α) y) (C.youngIdem β),
      ← C.comp_assoc _ _ _ _ (C.youngIdem α) (C.youngIdem α) y, hα]
  · rw [C.comp_assoc _ _ _ _ (C.comp _ _ _ (C.youngIdem α) y) (C.youngIdem β) (C.youngIdem β),
      hβ]

/-- For labels with at most one box, `H^{Γ_{N,K}}(α, β)` is all of `H(E(α), E(β))`. -/
theorem hom_eq_top_of_trivial (α β : LabelledFramedPoints N K)
    (hα : ∀ p, (α.label p).cells.card ≤ 1) (hβ : ∀ p, (β.label p).cells.card ≤ 1) :
    C.hom α β = ⊤ :=
  eq_top_iff.2 fun f _ => LinearMap.mem_range.2 ⟨f, by
    simp only [LinearMap.comp_apply, LinearMap.flip_apply, youngIdem_eq_id_of_trivial C α hα,
      youngIdem_eq_id_of_trivial C β hβ, C.id_comp, C.comp_id]⟩

/-- For one-box labels the expansion is the identity on points. -/
theorem expand_points_of_trivial (α : LabelledFramedPoints N K)
    (hα : ∀ p, (α.label p).cells.card = 1) : α.expand.points = α.points := by
  have hslot : ∀ ε z, α.slot ε z = z.1 := by
    rintro ε ⟨p, j⟩
    have hj : (j : ℕ) < 1 := lt_of_lt_of_eq j.2 (hα p)
    have h0 : ((j : ℕ) : ℝ) = 0 := by exact_mod_cast (by omega : (j : ℕ) = 0)
    simp [slot, hα p, h0]
  ext q
  simp only [expand, mem_filter, mem_image, mem_univ, true_and, hslot]
  constructor
  · rintro ⟨⟨⟨p, j⟩, rfl⟩, -⟩; exact p.2
  · intro hq
    exact ⟨⟨⟨⟨q, hq⟩, ⟨0, by rw [hα]; omega⟩⟩, rfl⟩, α.norm_lt_one q hq⟩

/-- `E(α)` has `Σ_p |λ_p|` points: at the scale `expansionScale` (a formula, no choice) the
expanded points are distinct and in the disc. -/
theorem expand_card (α : LabelledFramedPoints N K) :
    α.expand.points.card = ∑ p, (α.label p).cells.card := by
  obtain ⟨D, hD⟩ : ∃ D : Set ℝ, D = (fun p => 1 - ‖p‖) '' (α.points : Set ℂ) ∪
    (fun q : ℂ × ℂ => ‖q.1 - q.2‖) '' (α.points.offDiag : Set (ℂ × ℂ)) := ⟨_, rfl⟩
  obtain ⟨S, hS⟩ : ∃ S : ℕ, S = ∑ p, (α.label p).cells.card := ⟨_, rfl⟩
  have hε : α.expansionScale = sInf D / (4 * ((S : ℝ) + 1)) := by rw [hD, hS]; rfl
  have hfin : D.Finite := hD ▸
    (α.points.finite_toSet.image _).union (α.points.offDiag.finite_toSet.image _)
  have h1 : ∀ p ∈ α.points, sInf D ≤ 1 - ‖p‖ := fun p hp =>
    csInf_le hfin.bddBelow (hD ▸ .inl ⟨p, hp, rfl⟩)
  have h2 : ∀ p ∈ α.points, ∀ q ∈ α.points, p ≠ q → sInf D ≤ ‖p - q‖ :=
    fun p hp q hq hpq => csInf_le hfin.bddBelow
      (hD ▸ .inr ⟨(p, q), mem_offDiag.2 ⟨hp, hq, hpq⟩, rfl⟩)
  have hpos : ∀ p ∈ α.points, 0 < sInf D := fun p hp => by
    have hm := Set.Nonempty.csInf_mem ⟨1 - ‖p‖, by rw [hD]; exact .inl ⟨p, hp, rfl⟩⟩ hfin
    rw [hD] at hm ⊢
    rcases hm with ⟨q, hq, hq'⟩ | ⟨q, hq, hq'⟩
    · rw [← hq']; linarith [α.norm_lt_one q hq]
    · rw [← hq']; obtain ⟨-, -, hne⟩ := mem_offDiag.1 hq
      exact norm_pos_iff.2 (sub_ne_zero.2 hne)
  have hS1 : (0 : ℝ) < 4 * ((S : ℝ) + 1) := by positivity
  have hεpos : ∀ p ∈ α.points, 0 < α.expansionScale := fun p hp => by
    rw [hε]; exact div_pos (hpos p hp) hS1
  have hoff : ∀ z, ‖α.slot α.expansionScale z - z.1‖ < sInf D / 8 := by
    rintro ⟨p, j⟩
    have hm : ((α.label p).cells.card : ℝ) ≤ S := by
      rw [hS]; exact_mod_cast single_le_sum (f := fun p => (α.label p).cells.card)
        (fun _ _ => Nat.zero_le _) (mem_univ p)
    have hj : (j : ℝ) + 1 ≤ (α.label p).cells.card := by exact_mod_cast j.2
    have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg _
    have hδ := hpos p p.2
    have he := hεpos p p.2
    rw [slot, add_sub_cancel_left, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
      Real.norm_eq_abs, abs_mul, abs_of_pos he, hε]
    have hc : |(2 * (j : ℝ) + 1 - (α.label p).cells.card) / 2| ≤ S / 2 := by
      rw [abs_div, abs_two, div_le_div_iff_of_pos_right two_pos, abs_le]
      constructor <;> linarith
    calc sInf D / (4 * ((S : ℝ) + 1)) * |(2 * (j : ℝ) + 1 - (α.label p).cells.card) / 2|
        ≤ sInf D / (4 * ((S : ℝ) + 1)) * (S / 2) := by gcongr
      _ < sInf D / 8 := by
        rw [div_mul_div_comm, div_lt_div_iff₀ (by positivity) (by norm_num)]
        nlinarith
  have hinj : Function.Injective (α.slot α.expansionScale) := by
    rintro ⟨p, j⟩ ⟨p', j'⟩ hzz
    by_cases hpp : p = p'
    · subst hpp
      have he := (hεpos p p.2).ne'
      have hv : (α.direction p : ℂ) ≠ 0 := by
        intro h0; have := Circle.norm_coe (α.direction p); rw [h0, norm_zero] at this
        exact zero_ne_one this
      simp only [slot, add_right_inj, mul_left_inj' hv, Complex.ofReal_inj,
        mul_right_inj' he] at hzz
      have : j = j' := Fin.ext (by exact_mod_cast (by linarith : (j : ℝ) = j'))
      rw [this]
    · have hne : (p : ℂ) ≠ p' := fun h => hpp (Subtype.ext h)
      have := h2 p p.2 p' p'.2 hne
      have ha := hoff ⟨p, j⟩
      have hb := hoff ⟨p', j'⟩
      rw [hzz] at ha
      have : ‖(p : ℂ) - p'‖ < sInf D := by
        calc ‖(p : ℂ) - p'‖ = ‖(α.slot α.expansionScale ⟨p', j'⟩ - p') -
            (α.slot α.expansionScale ⟨p', j'⟩ - p)‖ := by congr 1; ring
          _ ≤ _ := norm_sub_le _ _
          _ < sInf D := by linarith [hpos p p.2]
      linarith
  have hnorm : ∀ z, ‖α.slot α.expansionScale z‖ < 1 := fun z => by
    have := norm_le_insert' (α.slot α.expansionScale z) z.1
    have := h1 z.1 z.1.2
    linarith [hoff z, hpos z.1 z.1.2, norm_sub_rev (α.slot α.expansionScale z) z.1]
  show ((univ.image (α.slot α.expansionScale)).filter _).card = _
  rw [filter_true_of_mem, card_image_of_injective _ hinj, card_univ, Fintype.card_sigma]
  · simp only [Fintype.card_fin]
  · intro q hq
    obtain ⟨z, -, rfl⟩ := mem_image.1 hq
    exact hnorm z

theorem single_slot (μ : YoungDiagram) (hμ : μ ∈ admissible N K) (ε : ℝ) (z) :
    (single μ hμ).slot ε z = ((ε * ((2 * (z.2 : ℝ) + 1 - μ.cells.card) / 2) : ℝ) : ℂ) := by
  obtain ⟨⟨p, hp⟩, j⟩ := z
  obtain rfl : p = 0 := mem_singleton.1 hp
  simp only [slot, single, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_sub,
    Complex.ofReal_add, Complex.ofReal_ofNat, Complex.ofReal_natCast, Complex.ofReal_one,
    Circle.coe_one, mul_one, zero_add]

/-- The scale of `⸣λ⸣` is `1/(4 (|λ| + 1))` (`δ = 1`, the distance from `0` to the circle). -/
theorem single_expansionScale (μ : YoungDiagram) (hμ : μ ∈ admissible N K) :
    (single μ hμ).expansionScale = 1 / (4 * ((μ.cells.card : ℝ) + 1)) := by
  have hu : ∀ a : (single μ hμ).points, a = ⟨0, mem_singleton_self 0⟩ := fun a =>
    Subtype.ext (mem_singleton.1 a.2)
  have hsum : (∑ p, ((single μ hμ).label p).cells.card) = μ.cells.card := by
    rw [Fintype.sum_eq_single ⟨0, mem_singleton_self 0⟩ fun a ha => absurd (hu a) ha]; rfl
  have hD : (fun p => 1 - ‖p‖) '' ((single μ hμ).points : Set ℂ) ∪
      (fun q : ℂ × ℂ => ‖q.1 - q.2‖) '' ((single μ hμ).points.offDiag : Set (ℂ × ℂ)) = {1} := by
    have h0 : (single μ hμ).points = {0} := rfl
    rw [h0, offDiag_singleton, coe_singleton, coe_empty, Set.image_singleton, Set.image_empty,
      Set.union_empty, norm_zero, sub_zero]
  rw [expansionScale, hD, csInf_singleton, hsum]

/-- `E(⸢λ⸣)` has `|λ|` points. -/
theorem single_expand_card (μ : YoungDiagram) (hμ : μ ∈ admissible N K) :
    (single μ hμ).expand.points.card = μ.cells.card := by
  rw [expand_card]
  show ∑ _p, #μ.cells = _
  rw [sum_const, smul_eq_mul, card_univ,
    (Fintype.card_eq_one_iff (α := (single μ hμ).points)).2
      ⟨⟨0, mem_singleton_self 0⟩, fun a => Subtype.ext (mem_singleton.1 a.2)⟩, one_mul]

/-- Zero trace: every morphism is negligible. -/
theorem negligible_eq_top_of_trace_zero (T : ∀ ℓ, MarkovTrace x N ℓ)
    (α β : LabelledFramedPoints N K) (hT : (T α.expand).toFun = 0) :
    C.negligible T α β = ⊤ :=
  eq_top_iff.2 fun f _ => LinearMap.mem_ker.2 (LinearMap.ext fun g => by
    simp [CompletedHeckeCategory.pairing, hT])

/-- The identity of an object with one-box labels is not negligible when its trace is nonzero. -/
theorem id_not_mem_negligible (T : ∀ ℓ, MarkovTrace x N ℓ) (α : LabelledFramedPoints N K)
    (hα : ∀ p, (α.label p).cells.card ≤ 1)
    (hT : (T α.expand).toFun (HeckeCategory.id x N α.expand) ≠ 0) :
    ∃ f : C.hom α α, f.1 = HeckeCategory.id x N α.expand ∧ f ∉ C.negligible T α α := by
  have hmem : HeckeCategory.id x N α.expand ∈ C.hom α α := by
    rw [hom_eq_top_of_trivial C α α hα hα]; trivial
  refine ⟨⟨_, hmem⟩, rfl, fun hf => hT ?_⟩
  have := LinearMap.congr_fun (LinearMap.mem_ker.1 hf) ⟨_, hmem⟩
  simpa [CompletedHeckeCategory.pairing, C.id_comp] using this

/-- The class of `f` in `H_K^{SU(N)}(α, β)` vanishes exactly when `f` is negligible. -/
theorem purifiedHom_mk_eq_zero_iff (T : ∀ ℓ, MarkovTrace x N ℓ)
    (α β : LabelledFramedPoints N K) (f : C.hom α β) :
    (Submodule.Quotient.mk f : C.purifiedHom T α β) = 0 ↔ f ∈ C.negligible T α β :=
  Submodule.Quotient.mk_eq_zero _

/-- Zero trace: `H_K^{SU(N)}(α, β)` is zero. -/
theorem subsingleton_purifiedHom_of_trace_zero (T : ∀ ℓ, MarkovTrace x N ℓ)
    (α β : LabelledFramedPoints N K) (hT : (T α.expand).toFun = 0) :
    Subsingleton (C.purifiedHom T α β) :=
  Submodule.Quotient.subsingleton_iff.2 (negligible_eq_top_of_trace_zero C T α β hT)

/-- The class of the identity of an object with one-box labels is nonzero in
`H_K^{SU(N)}(α, α)` when its trace is nonzero. -/
theorem purifiedHom_mk_id_ne_zero (T : ∀ ℓ, MarkovTrace x N ℓ) (α : LabelledFramedPoints N K)
    (hα : ∀ p, (α.label p).cells.card ≤ 1)
    (hT : (T α.expand).toFun (HeckeCategory.id x N α.expand) ≠ 0) :
    ∃ f : C.hom α α, f.1 = HeckeCategory.id x N α.expand ∧
      (Submodule.Quotient.mk f : C.purifiedHom T α α) ≠ 0 := by
  obtain ⟨f, hf, hn⟩ := id_not_mem_negligible C T α hα hT
  exact ⟨f, hf, fun h => hn ((Submodule.Quotient.mk_eq_zero _).1 h)⟩

/-- The empty object of `H^{Γ_{N,K}}`: no points. -/
noncomputable def emptyObj : LabelledFramedPoints N K :=
  ⟨FramedPoints.empty, fun p => absurd p.2 (Finset.notMem_empty _),
    fun p => absurd p.2 (Finset.notMem_empty _)⟩

end Category

/-- Through `Ψ_{0,∅}`, `H_K^{SU(N)}(0, ∅)` is one-dimensional. -/
theorem finrank_purifiedHom_bot {N K : ℕ}
    {C : CompletedHeckeCategory (andersenUenoParameter N K) N K}
    {T : ∀ ℓ, MarkovTrace (andersenUenoParameter N K) N ℓ}
    {hbot : (⊥ : YoungDiagram) ∈ admissible N K}
    {h : box ∈ admissible N K}
    {hn : (⊥ : YoungDiagram).cells.card ≤ (⊥ : YoungDiagram).cells.card ∧
      N ∣ (⊥ : YoungDiagram).cells.card - (⊥ : YoungDiagram).cells.card}
    (Ψ : WenzlIsomorphism N K C T ⊥ hbot h (⊥ : YoungDiagram).cells.card hn) :
    Module.finrank ℂ
      (C.purifiedHom T (boxes (⊥ : YoungDiagram).cells.card h) (single ⊥ hbot)) = 1 := by
  have hW : (⊥ : YoungDiagram) ∈ wenzlAdmissible N K :=
    ⟨by simp [bot_colLen], by simp [bot_rowLen]⟩
  have hu : Unique (WenzlTableau N K ⊥ 0) := by
    unfold YoungDiagram.WenzlTableau
    exact { default := ⟨fun _ => ⊥, rfl, rfl, fun j => j.elim0, fun _ => hW⟩
            uniq := fun t => Subtype.ext (funext fun j => by
              obtain rfl : j = 0 := Fin.fin_one_eq_zero j
              exact t.2.1) }
  rw [Ψ.toLinearEquiv.finrank_eq, attachedDiagram_self]
  exact (Module.finrank_finsupp_self (R := ℂ) (ι := WenzlTableau N K ⊥ 0)).trans
    Fintype.card_unique

/-- Wenzl's `π_{(2)}(e_1) = 0`: on `V_{(2)}` (one tableau, `d = 1`) `e_1` acts by
`[d − 1]/([2][d]) = 0`. -/
theorem wenzlGenerator_row2 {N K : ℕ} (ν : YoungDiagram) (hν : ν = row2) (n : ℕ)
    (hn : n = 2) (i : Fin (n - 1)) : wenzlGenerator N K ν n i = 0 := by
  subst hν hn
  have hi : (i : ℕ) = 0 := by have := i.2; omega
  refine Finsupp.lhom_ext fun t c => ?_
  obtain ⟨h0, h2, hs, -⟩ := t.2
  have ht1 : (t.1 1).cells = {(0, 0)} := by
    apply cells_eq_of_card_eq_one
    have := (hs 0).2
    simp only [Nat.reduceAdd, Fin.isValue, Fin.reduceLast, Fin.succ_zero_eq_one,
      Fin.castSucc_zero] at this
    rw [h0] at this
    simpa only [Nat.reduceAdd, Fin.isValue, Fin.reduceLast, cells_bot, card_empty, zero_add]
      using this
  have hd : ∀ p1 p2, t.content ⟨i + 1, p1⟩ - t.content ⟨i, p2⟩ = 1 := by
    intro p1 p2
    rw [show (⟨i + 1, p1⟩ : Fin 2) = 1 from Fin.ext (by
        simp only [Nat.add_one_sub_one, Fin.val_eq_zero, zero_add, Fin.isValue,
          Fin.coe_ofNat_eq_mod, Nat.mod_succ]),
      show (⟨i, p2⟩ : Fin 2) = 0 from Fin.ext hi]
    show ∑ c ∈ (t.1 (Fin.last 2)).cells \ (t.1 1).cells, ((c.2 : ℤ) - c.1) -
      ∑ c ∈ (t.1 1).cells \ (t.1 0).cells, ((c.2 : ℤ) - c.1) = 1
    rw [h2, ht1, h0, cells_bot]
    decide
  simp only [wenzlGenerator, Finsupp.linearCombination_single, LinearMap.zero_apply, hd]
  simp only [sub_self, mul_zero, zpow_ofNat, pow_zero, Units.val_one, neg_zero, zero_div,
    zero_mul, one_div, ne_eq, inv_eq_zero, OfNat.ofNat_ne_zero, not_false_eq_true,
    Complex.zero_cpow, zero_smul, dite_eq_ite, ite_self, add_zero, smul_zero]

/-- Through `Ψ_{2,(2)}`, `e_1` acts by `0` on `H_K^{SU(N)}(2, (2))`: `[e_1 f] = 0` for every
`f ∈ H^{Γ_{N,K}}(2, (2))` (`map_idempotent` with Wenzl's `π_{(2)}(e_1) = 0`). -/
theorem purifiedHom_idempotent_row2 {N K : ℕ}
    {C : CompletedHeckeCategory (andersenUenoParameter N K) N K}
    {T : ∀ ℓ, MarkovTrace (andersenUenoParameter N K) N ℓ}
    {hμ : row2 ∈ admissible N K} {h : box ∈ admissible N K}
    {hn : row2.cells.card ≤ row2.cells.card ∧ N ∣ row2.cells.card - row2.cells.card}
    (Ψ : WenzlIsomorphism N K C T row2 hμ h row2.cells.card hn) (i : Fin (row2.cells.card - 1))
    (f g : C.hom (boxes row2.cells.card h) (single row2 hμ))
    (hg : g.1 = C.comp _ _ _
      (C.heckeRep _ h (idempotent (andersenUenoParameter N K) N _ i)) f.1) :
    (Submodule.Quotient.mk g : C.purifiedHom T _ _) = 0 := by
  apply Ψ.toLinearEquiv.injective
  rw [Ψ.map_idempotent i f g hg, map_zero,
    wenzlGenerator_row2 _ (attachedDiagram_self N row2 _) _ row2_card]
  rfl

/-- The header of `WenzlIsomorphism` carries no unit of its own: with every argument written out,
what follows `N K` is a completed Hecke category at the source's parameter
`andersenUenoParameter N K`, Markov traces at that parameter, then `μ`, `hμ`, `h`, a size `n` and
the conditions `|μ| ≤ n`, `N ∣ n - |μ|` on it. -/
theorem wenzlIsomorphism_header (N K : ℕ) :
    ∃ F : CompletedHeckeCategory (andersenUenoParameter N K) N K →
        (∀ ℓ, MarkovTrace (andersenUenoParameter N K) N ℓ) → (μ : YoungDiagram) →
          μ ∈ admissible N K → box ∈ admissible N K → (n : ℕ) →
            μ.cells.card ≤ n ∧ N ∣ n - μ.cells.card → Type,
      F = @WenzlIsomorphism N K :=
  ⟨_, rfl⟩

/-- At `N = 2` the empty diagram has an isomorphism of size `n = 2` as well, onto Wenzl's module
of the column of height two. -/
theorem wenzlIsomorphism_size_two {K : ℕ}
    {C : CompletedHeckeCategory (andersenUenoParameter 2 K) 2 K}
    {T : ∀ ℓ, MarkovTrace (andersenUenoParameter 2 K) 2 ℓ}
    {hbot : (⊥ : YoungDiagram) ∈ admissible 2 K} {h : box ∈ admissible 2 K}
    {hn : (⊥ : YoungDiagram).cells.card ≤ 2 ∧ 2 ∣ 2 - (⊥ : YoungDiagram).cells.card}
    (Ψ : WenzlIsomorphism 2 K C T ⊥ hbot h 2 hn) :
    Nonempty (C.purifiedHom T (boxes 2 h) (single ⊥ hbot) ≃ₗ[ℂ] wenzlSpace 2 K col2 2) := by
  have e : attachedDiagram 2 2 ⊥ hbot.2.le = col2 := by
    ext c
    obtain ⟨i, j⟩ := c
    simp [attachedDiagram, attachColumns, col2]
    omega
  exact ⟨e ▸ Ψ.toLinearEquiv⟩

theorem row2_rowLen : row2.rowLen 0 = 2 :=
  rowLen_eq_of_mem_iff _ _ _ fun j => by rw [mem_row2]; omega

theorem row2_colLen : row2.colLen 0 = 1 :=
  colLen_eq_of_mem_iff _ _ _ fun i => by rw [mem_row2]; omega

/-- `(2) ∈ Γ_{2,2}`: one row of length `2 ≤ K`, one column (`1 < N`). -/
theorem row2_mem_admissible : row2 ∈ admissible 2 2 :=
  ⟨by rw [row2_rowLen], by rw [row2_colLen]; omega⟩

/-- `□ ∈ Γ_{2,2}`. -/
theorem box_mem_admissible_two : box ∈ admissible 2 2 :=
  (box_mem_admissible 2 2).2 ⟨one_le_two, le_rfl⟩

/-- The object `⸣(2)⸣` of `H^{Γ_{2,2}}`: `(D², (0, 1, +1), (2))`, the source's object `⸣λ⸣` at
`λ = (2)` (§3.5). -/
noncomputable def singleRow2 : LabelledFramedPoints 2 2 := single row2 row2_mem_admissible

/-- `⸣(2)⸣` has one point, labelled `(2)`. -/
theorem singleRow2_label (p : singleRow2.points) : singleRow2.label p = row2 := rfl

/-- `E(⸢(2)⸣)` has two points. -/
theorem singleRow2_expand_card : singleRow2.expand.points.card = 2 :=
  (single_expand_card row2 row2_mem_admissible).trans row2_card

/-- The object `2` of `H^{Γ_{2,2}}`: the points `∓1/4` on the real axis, framed along it with
sign `+`, both labelled `□` — the source's inclusion of the objects of `H` (§3.5). -/
noncomputable def boxesTwo : LabelledFramedPoints 2 2 := boxes 2 box_mem_admissible_two

/-- The object `2` has two points. -/
theorem boxesTwo_card : boxesTwo.points.card = 2 := boxes_card 2 _

/-- On the object `2` the expansion is the identity on points. -/
theorem boxesTwo_expand_points : boxesTwo.expand.points = boxesTwo.points :=
  expand_points_of_trivial _ fun _ => by show box.cells.card = 1; simp [box]

open Classical in
/-- A two-point object of `H^{Γ_{2,2}}` with distinct labels: `½` labelled `(2)` and `−½`
labelled `□`, both framed along the positive real axis with sign `+`. -/
noncomputable def mixedTwo : LabelledFramedPoints 2 2 where
  points := {((1 / 2 : ℝ) : ℂ), -((1 / 2 : ℝ) : ℂ)}
  norm_lt_one p hp := by
    have h : ‖((1 / 2 : ℝ) : ℂ)‖ < 1 := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by norm_num)]; norm_num
    rcases Finset.mem_insert.1 hp with rfl | hp
    · exact h
    · rw [Finset.mem_singleton.1 hp, norm_neg]; exact h
  direction _ := 1
  sign _ := 1
  label p := if (p : ℂ) = ((1 / 2 : ℝ) : ℂ) then row2 else box
  label_mem p := by
    show (if (p : ℂ) = ((1 / 2 : ℝ) : ℂ) then row2 else box) ∈ admissible 2 2
    split_ifs
    · exact row2_mem_admissible
    · exact box_mem_admissible_two

/-- `mixedTwo` has two points. -/
theorem mixedTwo_card : mixedTwo.points.card = 2 := by
  simp only [mixedTwo]
  rw [Finset.card_pair]
  intro h
  have h' := congrArg Complex.re h
  simp only [Complex.ofReal_re, Complex.neg_re] at h'
  norm_num at h'

/-- The label at `½` is `(2)`. -/
theorem mixedTwo_label_half :
    mixedTwo.label ⟨((1 / 2 : ℝ) : ℂ), Finset.mem_insert_self _ _⟩ = row2 := if_pos rfl

/-- The label at `−½` is `□`: the labels of `mixedTwo` differ. -/
theorem mixedTwo_label_neg_half :
    mixedTwo.label ⟨-((1 / 2 : ℝ) : ℂ), Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩ =
      box :=
  if_neg fun h => by
    have h' := congrArg Complex.re h
    simp only [Complex.ofReal_re, Complex.neg_re] at h'
    norm_num at h'

/-- `Γ_2^{2,2} = {∅, (2)}`. -/
theorem mem_levelIndexSet_two_two_two (μ : YoungDiagram) :
    μ ∈ levelIndexSet 2 2 2 ↔ μ = ⊥ ∨ μ = row2 := by
  constructor
  · rintro ⟨⟨hr, hc⟩, hle, hdvd⟩
    have hsub : μ.cells ⊆ row2.cells := fun c hc' => by
      obtain ⟨i, j⟩ := c
      rw [mem_cells] at hc' ⊢
      have hi := mem_iff_lt_colLen.1 (μ.up_left_mem le_rfl (Nat.zero_le j) hc')
      have hj := mem_iff_lt_rowLen.1 (μ.up_left_mem (Nat.zero_le i) le_rfl hc')
      rw [mem_row2]; omega
    rcases (by omega : μ.cells.card = 0 ∨ μ.cells.card = 2) with h | h
    · exact .inl (YoungDiagram.ext (by rw [card_eq_zero.1 h, cells_bot]))
    · exact .inr (YoungDiagram.ext (eq_of_subset_of_card_le hsub (by rw [h, row2_card])))
  · rintro (rfl | rfl)
    · exact ⟨⟨by rw [bot_rowLen]; omega, by rw [bot_colLen]; omega⟩,
        by rw [cells_bot, card_empty]; omega, by rw [cells_bot, card_empty]⟩
    · exact ⟨row2_mem_admissible, by rw [row2_card], by rw [row2_card]; exact dvd_zero 2⟩

/-- The idempotent `(1, 0)` of the product of a field with itself is minimal central. -/
theorem fst_isMinimalCentralIdempotent {k : Type*} [Field k] :
    IsMinimalCentralIdempotent ((1, 0) : k × k) := by
  refine ⟨Prod.ext (mul_one _) (mul_zero _), Set.center_eq_univ (k × k) ▸ Set.mem_univ _,
    fun h => one_ne_zero (congrArg Prod.fst h), fun f hf _ hfe => ?_⟩
  have h2 : f.2 = 0 := by rw [← hfe]; exact mul_zero _
  rcases IsIdempotentElem.iff_eq_zero_or_one.1 (congrArg Prod.fst hf) with h1 | h1
  · exact .inl (Prod.ext h1 h2)
  · exact .inr (Prod.ext h1 h2)

/-- The idempotent `(0, 1)` of the product of a field with itself is minimal central. -/
theorem snd_isMinimalCentralIdempotent {k : Type*} [Field k] :
    IsMinimalCentralIdempotent ((0, 1) : k × k) := by
  refine ⟨Prod.ext (mul_zero _) (mul_one _), Set.center_eq_univ (k × k) ▸ Set.mem_univ _,
    fun h => one_ne_zero (congrArg Prod.snd h), fun f hf _ hfe => ?_⟩
  have h1 : f.1 = 0 := by rw [← hfe]; exact mul_zero _
  rcases IsIdempotentElem.iff_eq_zero_or_one.1 (congrArg Prod.snd hf) with h2 | h2
  · exact .inl (Prod.ext h1 h2)
  · exact .inr (Prod.ext h1 h2)

/-- The diagram of two boxes that belongs to `∅` is the column. -/
theorem attachedDiagram_bot_cells (h) :
    (attachedDiagram 2 2 ⊥ h).cells = {(0, 0), (1, 0)} := by
  simp only [attachedDiagram, attachColumns, cells_bot, card_empty, image_empty, union_empty]
  decide

/-- The diagram of two boxes that belongs to the row of two boxes is the row itself. -/
theorem attachedDiagram_row2_cells (h) :
    (attachedDiagram 2 2 row2 h).cells = {(0, 0), (0, 1)} := by
  simp only [attachedDiagram, attachColumns, row2_card]
  decide

/-- At level `2` the idempotent of the Hecke algebra of two strands goes to `(1, 0)`. -/
theorem twoCharacters_two (i : Fin (2 - 1)) :
    twoCharacters (andersenUenoParameter 2 2) 2 2 (idempotent _ 2 2 i) = (1, 0) :=
  twoCharacters_idempotent _ 2 2 (pow_add_one_ne_zero (by norm_num)) i

/-- At level `2` Wenzl's operator is `1` on the module of `∅`. -/
theorem wenzlGenerator_bot (h) (i : Fin (2 - 1)) :
    wenzlGenerator 2 2 (attachedDiagram 2 2 ⊥ h) 2 i = 1 :=
  wenzlGenerator_column (by rw [andersenUenoParameter_two_two]; norm_num)
    (attachedDiagram_bot_cells h) i

/-- Two strands of `SU(2)` at level `2`: `Γ_2^{2,2} = {∅, (2)}`, the endomorphisms are `ℂ × ℂ`, and
`z_∅ = (1, 0)`, `z_{(2)} = (0, 1)` is the level decomposition. -/
theorem isLevelDecomposition_two :
    IsLevelDecomposition 2 2 (twoCharacters (andersenUenoParameter 2 2) 2 2)
      (fun μ => if (μ : YoungDiagram).cells.card = 0 then ((1, 0) : ℂ × ℂ) else (0, 1)) := by
  let b : levelIndexSet 2 2 2 := ⟨⊥, (mem_levelIndexSet_two_two_two _).2 (.inl rfl)⟩
  let r : levelIndexSet 2 2 2 := ⟨row2, (mem_levelIndexSet_two_two_two _).2 (.inr rfl)⟩
  have h : ∀ μ, μ = b ∨ μ = r := fun μ =>
    ((mem_levelIndexSet_two_two_two μ).1 μ.2).imp Subtype.ext Subtype.ext
  generalize hz : (fun μ : levelIndexSet 2 2 2 =>
    if (μ : YoungDiagram).cells.card = 0 then ((1, 0) : ℂ × ℂ) else (0, 1)) = z
  have hb : z b = (1, 0) := by rw [← hz]; exact if_pos (by rw [cells_bot, card_empty])
  have hr : z r = (0, 1) := by rw [← hz]; exact if_neg (by rw [row2_card]; exact two_ne_zero)
  have hbr : b ≠ r := fun e => one_ne_zero (congrArg Prod.fst (hb.symm.trans (e ▸ hr)))
  refine ⟨orthogonalIdempotents_of_pair h ?_ ?_ ?_ ?_, fun μ => ?_, ?_, fun μ => ?_⟩
  · rw [hb]; exact fst_isMinimalCentralIdempotent.1
  · rw [hr]; exact snd_isMinimalCentralIdempotent.1
  · rw [hb, hr, Prod.mk_mul_mk, mul_zero, zero_mul]; rfl
  · rw [hb, hr, Prod.mk_mul_mk, mul_zero, zero_mul]; rfl
  · rcases h μ with rfl | rfl
    · rw [hb]; exact fst_isMinimalCentralIdempotent
    · rw [hr]; exact snd_isMinimalCentralIdempotent
  · rw [finsum_of_pair h hbr, hb, hr, Prod.mk_add_mk, add_zero, zero_add]; rfl
  · rcases h μ with rfl | rfl
    · refine ⟨(Algebra.ofId ℂ _).comp (AlgHom.fst ℂ ℂ ℂ), fun i => ?_, ?_⟩
      · rw [twoCharacters_two, wenzlGenerator_bot]
        exact map_one (Algebra.ofId ℂ _)
      · rw [hb]
        exact map_one (Algebra.ofId ℂ _)
    · refine ⟨(Algebra.ofId ℂ _).comp (AlgHom.snd ℂ ℂ ℂ), fun i => ?_, ?_⟩
      · rw [twoCharacters_two, wenzlGenerator_row _ _ (attachedDiagram_row2_cells _)]
        exact map_zero (Algebra.ofId ℂ _)
      · rw [hr]
        exact map_one (Algebra.ofId ℂ _)

/-- The same family with the two labels exchanged is no level decomposition: both `(1, 0)` and
`(0, 1)` would be the identity on the module of `∅`. -/
theorem not_isLevelDecomposition_two_swap :
    ¬ IsLevelDecomposition 2 2 (twoCharacters (andersenUenoParameter 2 2) 2 2)
      (fun μ => if (μ : YoungDiagram).cells.card = 0 then ((0, 1) : ℂ × ℂ) else (1, 0)) := by
  rintro ⟨-, -, -, h⟩
  have hb := (mem_levelIndexSet_two_two_two _).2 (.inl rfl)
  obtain ⟨Φ, h1, h2⟩ := h ⟨⊥, hb⟩
  have h1 := h1 ⟨0, by norm_num⟩
  rw [twoCharacters_two, wenzlGenerator_bot] at h1
  beta_reduce at h2
  rw [if_pos (by rw [cells_bot, card_empty])] at h2
  have := nontrivial_wenzlSpace two_pos (attachedDiagram_mem_wenzlAdmissible (n := 2) hb.1)
    (attachedDiagram_card 2 2 ⊥ _ hb.2.1 hb.2.2)
  exact map_ne_one_of_map_eq_one Φ h1 h2

end RibbonCategorySanity

/-!
# Tests for minimal central idempotents and the index sets `Γ_n^{N,K}`

`IsMinimalCentralIdempotent`: the two printed forms of minimality (every product with a central
idempotent is `0` or the element; not a sum of two non-zero central idempotents with product
`0`); distinct minimal central idempotents have product `0`; in the `2 × 2` rational matrices
the unit is one and the matrix unit `E₁₁` is not. `YoungDiagram.levelIndexSet`: membership spelled
out, and `Γ_2^{2,1} = {∅}`.
-/

namespace MinimalCentralIdempotentSanity

open YoungDiagram

section General

variable {A : Type*} [Ring A]

/-- The product of two commuting idempotents is idempotent. -/
theorem isIdempotentElem_mul_of_mem_center {e z : A} (he : IsIdempotentElem e)
    (hz : IsIdempotentElem z) (hc : e ∈ Set.center A) : IsIdempotentElem (e * z) := by
  have h : z * e = e * z := ((Set.mem_center_iff.1 hc).comm z).symm
  change e * z * (e * z) = e * z
  rw [mul_assoc, ← mul_assoc z, h, mul_assoc, hz.eq, ← mul_assoc, he.eq]

/-- The printed condition: a central idempotent `z ≠ 0` is minimal exactly when, for every central
idempotent `e`, the product `e z` is `0` or `z`. -/
theorem iff_forall_mul_eq (z : A) : IsMinimalCentralIdempotent z ↔
    IsIdempotentElem z ∧ z ∈ Set.center A ∧ z ≠ 0 ∧
      ∀ e, IsIdempotentElem e → e ∈ Set.center A → e * z = 0 ∨ e * z = z := by
  constructor
  · rintro ⟨hz, hc, h0, hmin⟩
    refine ⟨hz, hc, h0, fun e he hec => ?_⟩
    exact hmin (e * z) (isIdempotentElem_mul_of_mem_center he hz hec) (Set.mul_mem_center hec hc)
      (by rw [mul_assoc, hz.eq])
  · rintro ⟨hz, hc, h0, hmin⟩
    refine ⟨hz, hc, h0, fun f hf hfc hfz => ?_⟩
    rcases hmin f hf hfc with h | h
    · exact .inl (hfz ▸ h)
    · exact .inr (hfz ▸ h)

/-- The printed equivalent: a central idempotent `z ≠ 0` is minimal exactly when it is not the sum
of two non-zero central idempotents with product `0`. -/
theorem iff_forall_add (z : A) : IsMinimalCentralIdempotent z ↔
    IsIdempotentElem z ∧ z ∈ Set.center A ∧ z ≠ 0 ∧
      ∀ e f, IsIdempotentElem e → e ∈ Set.center A → IsIdempotentElem f → f ∈ Set.center A →
        e * f = 0 → z = e + f → e = 0 ∨ f = 0 := by
  constructor
  · rintro ⟨hz, hc, h0, hmin⟩
    refine ⟨hz, hc, h0, fun e f he hec _ _ hef hzef => ?_⟩
    have hez : e * z = e := by rw [hzef, mul_add, he.eq, hef, add_zero]
    rcases hmin e he hec hez with h | h
    · exact .inl h
    · refine .inr ?_
      rw [h] at hzef
      exact left_eq_add.1 hzef
  · rintro ⟨hz, hc, h0, hmin⟩
    refine ⟨hz, hc, h0, fun g hg hgc hgz => ?_⟩
    have hzg : z * g = g := by rw [← ((Set.mem_center_iff.1 hgc).comm z).eq, hgz]
    have hidem : IsIdempotentElem (z - g) := by
      change (z - g) * (z - g) = z - g
      rw [mul_sub, sub_mul, sub_mul, hz.eq, hgz, hzg, hg.eq, sub_self, sub_zero]
    have hsub : z - g ∈ Set.center A :=
      (Subring.center A).sub_mem hc hgc
    rcases hmin g (z - g) hg hgc hidem hsub
      (by rw [mul_sub, hgz, hg.eq, sub_self]) (by rw [add_sub_cancel]) with h | h
    · exact .inl h
    · exact .inr (sub_eq_zero.1 h).symm

/-- Two distinct minimal central idempotents have product `0`. -/
theorem mul_eq_zero_of_ne {e e' : A} (he : IsMinimalCentralIdempotent e)
    (he' : IsMinimalCentralIdempotent e') (hne : e ≠ e') : e * e' = 0 := by
  have hidem : IsIdempotentElem (e * e') := isIdempotentElem_mul_of_mem_center he.1 he'.1 he.2.1
  have hcen : e * e' ∈ Set.center A := Set.mul_mem_center he.2.1 he'.2.1
  have hcomm : e' * e = e * e' := ((Set.mem_center_iff.1 he.2.1).comm e').symm
  rcases he'.2.2.2 (e * e') hidem hcen (by rw [mul_assoc, he'.1.eq]) with h | h
  · exact h
  · rcases he.2.2.2 (e * e') hidem hcen (by rw [mul_assoc, hcomm, ← mul_assoc, he.1.eq]) with h' | h'
    · exact h'
    · exact absurd (h'.symm.trans h) hne

/-- Zero is not a minimal central idempotent. -/
theorem not_zero : ¬IsMinimalCentralIdempotent (0 : A) := fun h => h.2.2.1 rfl

end General

section Matrices

/-- In the algebra of `2 × 2` rational matrices, which is not commutative, the unit is a minimal
central idempotent: the central idempotents are `0` and `1`. -/
theorem one_matrix : IsMinimalCentralIdempotent (1 : Matrix (Fin 2) (Fin 2) ℚ) := by
  refine ⟨IsIdempotentElem.one, Set.one_mem_center, one_ne_zero, fun f hf hfc _ => ?_⟩
  rw [Matrix.center_eq_range] at hfc
  obtain ⟨c, rfl⟩ := hfc
  have hc : c * c = c := by
    have := congrFun (congrFun hf.eq 0) 0
    simpa [Matrix.scalar_apply] using this
  rcases IsIdempotentElem.iff_eq_zero_or_one.1 hc with h | h
  · exact .inl (by rw [h, map_zero])
  · exact .inr (by rw [h, map_one])

/-- The matrix unit `E₁₁` is a non-zero idempotent of the `2 × 2` rational matrices. -/
theorem isIdempotentElem_matrixUnit :
    IsIdempotentElem (!![1, 0; 0, 0] : Matrix (Fin 2) (Fin 2) ℚ) ∧
      (!![1, 0; 0, 0] : Matrix (Fin 2) (Fin 2) ℚ) ≠ 0 := by
  refine ⟨by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply], fun h => ?_⟩
  have := congrFun (congrFun h 0) 0
  simp at this

/-- The matrix unit `E₁₁` is not central, so it is not a minimal central idempotent, although it
is a non-zero idempotent. -/
theorem not_matrixUnit :
    ¬IsMinimalCentralIdempotent (!![1, 0; 0, 0] : Matrix (Fin 2) (Fin 2) ℚ) := by
  rintro ⟨-, hc, -, -⟩
  have h := (Set.mem_center_iff.1 hc).comm (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) ℚ)
  have := congrFun (congrFun h.eq 0) 1
  simp [Matrix.mul_apply] at this

end Matrices

section LevelIndexSet

/-- Membership spelled out: an admissible diagram `μ` with `n = |μ| + N k` for some `k`. -/
theorem mem_levelIndexSet_iff (N K n : ℕ) (μ : YoungDiagram) :
    μ ∈ levelIndexSet N K n ↔ μ ∈ admissible N K ∧ ∃ k, n = μ.cells.card + N * k := by
  constructor
  · rintro ⟨ha, hle, k, hk⟩
    exact ⟨ha, k, by omega⟩
  · rintro ⟨ha, k, hk⟩
    exact ⟨ha, by omega, k, by omega⟩

/-- `Γ_2^{2,1} = {∅}`: the admissible diagrams for `N = 2`, `K = 1` are `∅` and the box, and the
box has the wrong parity. -/
theorem levelIndexSet_two_one_two : levelIndexSet 2 1 2 = {⊥} := by
  ext μ
  rw [Set.mem_singleton_iff]
  constructor
  · rintro ⟨⟨hr, hc⟩, hle, hdvd⟩
    have hsub : μ.cells ⊆ box.cells := fun c hc' => by
      obtain ⟨i, j⟩ := c
      rw [mem_cells] at hc'
      have hi := mem_iff_lt_colLen.1 (μ.up_left_mem le_rfl (Nat.zero_le j) hc')
      have hj := mem_iff_lt_rowLen.1 (μ.up_left_mem (Nat.zero_le i) le_rfl hc')
      have hi0 : i = 0 := by omega
      have hj0 : j = 0 := by omega
      subst hi0 hj0
      exact Finset.mem_singleton_self _
    have hcard : μ.cells.card ≤ 1 := (Finset.card_le_card hsub).trans (by simp [box])
    have h0 : μ.cells.card = 0 := by
      rcases Nat.lt_or_ge μ.cells.card 1 with h | h
      · omega
      · have h1 : μ.cells.card = 1 := le_antisymm hcard h
        rw [h1] at hdvd
        omega
    exact YoungDiagram.ext (by rw [Finset.card_eq_zero.1 h0, cells_bot])
  · rintro rfl
    exact ⟨⟨by rw [RibbonCategorySanity.bot_rowLen]; omega,
      by rw [RibbonCategorySanity.bot_colLen]; omega⟩, by rw [cells_bot, Finset.card_empty]; omega,
      by rw [cells_bot, Finset.card_empty]⟩

end LevelIndexSet

end MinimalCentralIdempotentSanity

/-!
# The level decomposition is unique

When the Hecke algebra maps onto the algebra, the members of a level decomposition and their labels
are determined.
-/

namespace LevelDecompositionSanity

open YoungDiagram HeckeAlgebra ComplementaryLemmas.LevelDecomposition

variable {N K n : ℕ} {A : Type*} [Ring A] [Algebra ℂ A]
  {ρ : SlNParam (andersenUenoParameter N K) N n →ₐ[ℂ] A} {z z' : levelIndexSet N K n → A}

/-- There is at most one level decomposition. -/
theorem eq_of_isLevelDecomposition (hN : N + K ≠ 2) (hK : 0 < K) (hρ : Function.Surjective ρ)
    (h : IsLevelDecomposition N K ρ z) (h' : IsLevelDecomposition N K ρ z') : z = z' := by
  funext μ
  obtain ⟨Φ, h1, h2⟩ := h.2.2.2 μ
  obtain ⟨Φ', h1', h2'⟩ := h'.2.2.2 μ
  have hΦ : Φ.comp ρ = Φ'.comp ρ :=
    algHom_ext_idempotent hN fun i => (h1 i).trans (h1' i).symm
  obtain rfl : Φ = Φ' := (AlgHom.cancel_right hρ).1 hΦ
  by_contra hne
  have h0 := congrArg Φ
    (MinimalCentralIdempotentSanity.mul_eq_zero_of_ne (h.2.1 μ) (h'.2.1 μ) hne)
  rw [map_mul, h2, h2', mul_one, map_zero] at h0
  have := nontrivial_wenzlSpace hK
    (RibbonCategorySanity.attachedDiagram_mem_wenzlAdmissible (n := n) μ.2.1)
    (RibbonCategorySanity.attachedDiagram_card N n μ _ μ.2.2.1 μ.2.2.2)
  exact one_ne_zero h0

end LevelDecompositionSanity
