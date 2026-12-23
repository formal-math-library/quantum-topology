/-
Standard spheres placed at a word with two neighbours bracketed together.
-/
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Sphere.Slide
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Sphere.WordSphere

/-!
# Words with a bracketed pair

The row of a word with the entries `k`, `k + 1` bracketed as one has them at distance `2⁻ᵏ / 4`
about the place of the entry `k` of a word, and one window of its placement contains both.

## Main definitions

* `BordismPresentation.ModularFunctor.pairRow`, `pairPlacement`.
* `BordismPresentation.ModularFunctor.toPairRow`, `ofPairRow`: the rebracketings.

## Main results

* `BordismPresentation.ModularFunctor.isPlacedRow_wordRow`, `isPlacedRow_pairRow`.
* `BordismPresentation.ModularFunctor.pairPlacement_profile`.
-/

open Set RibbonGraphB CategoryTheory MonoidalCategory

noncomputable section

universe v u

namespace BordismPresentation.ModularFunctor

/-- The place of the entry `i` when `k` and `k + 1` are bracketed together. -/
def pairPos (k i : ℕ) : ℝ :=
  if i < k then wordPos i
  else if i = k then 1 / 2 - 7 / 8 * (1 / 2) ^ k
  else if i = k + 1 then 1 / 2 - 5 / 8 * (1 / 2) ^ k
  else wordPos (i - 1)

/-- The slope there. -/
def pairSlope (k i : ℕ) : ℝ :=
  if i ≤ k then (1 / 2) ^ i / 8 else (1 / 2) ^ (i - 1) / 8

theorem pairPos_of_lt {k i : ℕ} (h : i < k) : pairPos k i = wordPos i :=
  if_pos h

theorem pairPos_left (k : ℕ) : pairPos k k = wordPos k - (1 / 2) ^ k / 8 := by
  rw [pairPos, if_neg (lt_irrefl k), if_pos rfl, wordPos]
  ring

theorem pairPos_right (k : ℕ) : pairPos k (k + 1) = wordPos k + (1 / 2) ^ k / 8 := by
  rw [pairPos, if_neg (by omega), if_neg (by omega), if_pos rfl, wordPos]
  ring

theorem pairPos_of_gt {k i : ℕ} (h : k + 1 < i) : pairPos k i = wordPos (i - 1) := by
  rw [pairPos, if_neg (by omega), if_neg (by omega), if_neg (by omega)]

theorem pairPos_succ (k i : ℕ) : pairPos (k + 1) (i + 1) = 1 / 4 + pairPos k i / 2 := by
  rcases lt_trichotomy i k with h | rfl | h
  · rw [pairPos_of_lt h, pairPos_of_lt (by omega), wordPos_succ]
  · rw [pairPos_left, pairPos_left, wordPos_succ, pow_succ]
    ring
  · rcases Nat.eq_or_lt_of_le h with rfl | h
    · rw [pairPos_right, pairPos_right, wordPos_succ, pow_succ]
      ring
    · obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
      rw [pairPos_of_gt h, pairPos_of_gt (by omega)]
      exact wordPos_succ j

/-- The placement of a word with the entries `k`, `k + 1` bracketed together. -/
def pairPlacement (k n : ℕ) : Placement n where
  pos := pairPos k
  slope := pairSlope k
  cut i := if i + 1 = k then 2 * i + 3 / 5 else if i = k + 1 then 2 * i + 1 else 2 * i + 4 / 5
  pos_mem i _ := by
    have hw : ∀ j, wordPos j ∈ Ioo (-(1 / 2) : ℝ) (1 / 2) := fun j =>
      (wordPlacement (j + 1)).pos_mem j (Nat.lt_succ_self j)
    have h0 : (0 : ℝ) < (1 / 2) ^ k := by positivity
    have h1 : ((1 / 2 : ℝ)) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    unfold pairPos
    split_ifs
    · exact hw i
    · constructor <;> linarith
    · constructor <;> linarith
    · exact hw _
  slope_mem i _ := by
    have hw : ∀ j, (1 / 2 : ℝ) ^ j / 8 ∈ Ioc (0 : ℝ) (1 / 2) := fun j =>
      (wordPlacement (j + 1)).slope_mem j (Nat.lt_succ_self j)
    unfold pairSlope
    split_ifs <;> exact hw _
  gap i _ := by
    have hp : ∀ j : ℕ, (0 : ℝ) < (1 / 2) ^ j := fun j => by positivity
    rcases Nat.lt_trichotomy (i + 1) k with h | rfl | h
    · simp only [pairSlope, if_pos (show i ≤ k by omega), if_pos (show i + 1 ≤ k by omega),
        pairPos_of_lt (show i < k by omega), pairPos_of_lt h, wordPos, pow_succ]
      have := hp i
      constructor <;> linarith
    · simp only [pairSlope, if_pos (show i ≤ i + 1 by omega), if_pos (le_refl (i + 1)),
        pairPos_left, pairPos_of_lt (Nat.lt_succ_self i), wordPos, pow_succ]
      have := hp i
      constructor <;> linarith
    · rcases Nat.lt_trichotomy i (k + 1) with h' | rfl | h'
      · obtain rfl : i = k := by omega
        simp only [pairSlope, if_pos (le_refl i), if_neg (show ¬ i + 1 ≤ i by omega), pairPos_left,
          pairPos_right, Nat.add_sub_cancel]
        have := hp i
        constructor <;> linarith
      · simp only [pairSlope, if_neg (show ¬ k + 1 ≤ k by omega),
          if_neg (show ¬ k + 1 + 1 ≤ k by omega), pairPos_right,
          pairPos_of_gt (show k + 1 < k + 1 + 1 by omega), Nat.add_sub_cancel, wordPos, pow_succ]
        have := hp k
        constructor <;> linarith
      · obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
        simp only [pairSlope, if_neg (show ¬ j + 1 ≤ k by omega),
          if_neg (show ¬ j + 1 + 1 ≤ k by omega), pairPos_of_gt h',
          pairPos_of_gt (show k + 1 < j + 1 + 1 by omega), Nat.add_sub_cancel, wordPos, pow_succ]
        have := hp j
        constructor <;> linarith
  cut_mem i _ := by split_ifs <;> constructor <;> norm_num

/-- **One window holds both neighbours.** -/
theorem pairPlacement_profile {k n : ℕ} (hk : k + 1 < n) {x : ℝ} (hx : |x - (2 * k + 1)| ≤ 2) :
    (pairPlacement k n).profile x = wordPos k + (1 / 2) ^ k / 8 * (x - (2 * k + 1)) := by
  obtain ⟨h1, h2⟩ := abs_le.1 hx
  set π := pairPlacement k n with hπ
  have hs : π.slope (k + 1) = π.slope k := by simp [hπ, pairPlacement, pairSlope]
  have hp : π.pos (k + 1) = π.pos k + 2 * π.slope k := by
    simp only [hπ, pairPlacement, pairPos_left, pairPos_right, pairSlope, if_pos (le_refl k)]
    ring
  have hl : π.windowLeft k ≤ x := by
    cases k with
    | zero =>
      simp only [Placement.windowLeft]
      norm_num at h1
      linarith
    | succ i =>
      simp only [Placement.windowLeft, hπ, pairPlacement, if_true]
      push_cast at h1
      linarith
  have hr : x ≤ π.windowRight (k + 1) := by
    rw [Placement.windowRight]
    split_ifs with h
    · simp only [hπ, pairPlacement, if_neg (show ¬ k + 1 + 1 = k by omega), if_true]
      push_cast
      linarith
    · push_cast
      linarith
  rw [π.profile_eq_line_pair hk hs hp hl hr, Placement.line_eq]
  simp only [hπ, pairPlacement, pairPos_left, pairSlope, if_pos (le_refl k)]
  ring

variable {C : Type u}

/-- The row of the word `A V W B` with `V` and `W` bracketed together. -/
def pairRow : List C → C → C → List C → FreeMonoidalCategory (C × Bool)
  | [], V, W, B => ((FreeMonoidalCategory.of (V, true)).tensor
      (FreeMonoidalCategory.of (W, true))).tensor (wordRow B)
  | U :: A, V, W, B => (FreeMonoidalCategory.of (U, true)).tensor (pairRow A V W B)

/-- From the row of the word to the row with the pair. -/
def toPairRow : ∀ (A : List C) (V W : C) (B : List C),
    wordRow (A ++ V :: W :: B) ⟶ pairRow A V W B
  | [], V, W, B => (α_ (FreeMonoidalCategory.of (V, true)) (FreeMonoidalCategory.of (W, true))
      (wordRow B)).inv
  | U :: A, V, W, B => (𝟙 (FreeMonoidalCategory.of (U, true)) ⊗ₘ toPairRow A V W B : _)

/-- From the row with the pair to the row of the word. -/
def ofPairRow : ∀ (A : List C) (V W : C) (B : List C),
    pairRow A V W B ⟶ wordRow (A ++ V :: W :: B)
  | [], V, W, B => (α_ (FreeMonoidalCategory.of (V, true)) (FreeMonoidalCategory.of (W, true))
      (wordRow B)).hom
  | U :: A, V, W, B => (𝟙 (FreeMonoidalCategory.of (U, true)) ⊗ₘ ofPairRow A V W B : _)

/-- The place, framing and entry of a point of a row of positive entries. -/
def rowDatum (y : ℝ) (V : C) : (ℝ × ℝ) × (ℝ × ℝ) × C × Bool :=
  ((1 / 2, y + 1 / 2), (1, 0), V, true)

/-- The data of the entries of a row. -/
def rowData (Y : FreeMonoidalCategory (C × Bool)) : List ((ℝ × ℝ) × (ℝ × ℝ) × C × Bool) :=
  ((RibbonDiagramB.places Y).zip (RibbonDiagramB.ends Y)).map
    fun z => (z.1.app (1 / 2, 1 / 2), z.1.lin (1, 0), z.2)

/-- The right half of a face on the data. -/
def halfDatum (p : (ℝ × ℝ) × (ℝ × ℝ) × C × Bool) : (ℝ × ℝ) × (ℝ × ℝ) × C × Bool :=
  (Block.rHalf.app p.1, Block.rHalf.lin p.2.1, p.2.2)

theorem halfDatum_rowDatum (y : ℝ) (V : C) :
    halfDatum (rowDatum y V) = rowDatum (1 / 4 + y / 2) V := by
  simp only [halfDatum, rowDatum, Block.rHalf, Block.app_rect, Block.lin_rect, Prod.mk.injEq,
    and_true]
  norm_num
  ring

theorem rowData_of_tensor (V : C) (Y : FreeMonoidalCategory (C × Bool)) :
    rowData ((FreeMonoidalCategory.of (V, true)).tensor Y) =
      rowDatum (wordPos 0) V :: (rowData Y).map halfDatum := by
  simp only [rowData, RibbonDiagramB.places, RibbonDiagramB.ends, List.map_cons, List.map_nil,
    List.cons_append, List.nil_append, List.zip_cons_cons, List.zip_map_left, List.map_map]
  refine List.cons_eq_cons.2 ⟨?_, List.map_congr_left fun z _ => ?_⟩
  · simp only [rowDatum, Block.comp_one, Block.lHalf, Block.app_rect, Block.lin_rect, wordPos,
      Prod.mk.injEq, and_true]
    norm_num
  · simp [halfDatum, Block.app_comp, Block.lin_comp]

theorem map_halfDatum_mapIdx (g : ℕ → C → (ℝ × ℝ) × (ℝ × ℝ) × C × Bool) (L : List C) :
    (L.mapIdx g).map halfDatum = L.mapIdx fun i V => halfDatum (g i V) :=
  List.ext_getElem (by simp) fun i h1 h2 => by simp

theorem rowData_wordRow : ∀ L : List C,
    rowData (wordRow L) = L.mapIdx fun i V => rowDatum (wordPos i) V
  | [] => rfl
  | U :: L => by
    change rowData ((FreeMonoidalCategory.of (U, true)).tensor (wordRow L)) = _
    rw [rowData_of_tensor, rowData_wordRow L, map_halfDatum_mapIdx, List.mapIdx_cons]
    simp [halfDatum_rowDatum, wordPos_succ]

theorem rowData_pairRow : ∀ (A : List C) (V W : C) (B : List C), rowData (pairRow A V W B) =
    (A ++ V :: W :: B).mapIdx fun i U => rowDatum (pairPos A.length i) U
  | [], V, W, B => by
    have key : rowData (pairRow [] V W B) = rowDatum (pairPos 0 0) V :: rowDatum (pairPos 0 1) W ::
        (rowData (wordRow B)).map halfDatum := by
      simp only [pairRow, rowData, RibbonDiagramB.places, RibbonDiagramB.ends, List.map_cons,
        List.map_nil, List.cons_append, List.nil_append, List.zip_cons_cons, List.zip_map_left,
        List.map_map]
      refine List.cons_eq_cons.2 ⟨?_, List.cons_eq_cons.2 ⟨?_, List.map_congr_left fun z _ => ?_⟩⟩
      · simp only [rowDatum, Block.comp_one, Block.app_comp, Block.lin_comp, Block.lHalf,
          Block.app_rect, Block.lin_rect, pairPos_left, wordPos, Prod.mk.injEq, and_true]
        norm_num
      · simp only [rowDatum, Block.comp_one, Block.app_comp, Block.lin_comp, Block.lHalf,
          Block.rHalf, Block.app_rect, Block.lin_rect, pairPos_right, wordPos, Prod.mk.injEq,
          and_true]
        norm_num
      · simp [halfDatum, Block.app_comp, Block.lin_comp]
    rw [key, rowData_wordRow, map_halfDatum_mapIdx, List.nil_append, List.mapIdx_cons,
      List.mapIdx_cons]
    refine List.cons_eq_cons.2 ⟨rfl, List.cons_eq_cons.2 ⟨rfl, ?_⟩⟩
    congr 1
    funext i U
    show halfDatum (rowDatum (wordPos i) U) = rowDatum (pairPos 0 (i + 1 + 1)) U
    rw [halfDatum_rowDatum, pairPos_of_gt (by omega)]
    exact congrArg (rowDatum · U) (wordPos_succ i).symm
  | U :: A, V, W, B => by
    rw [pairRow, rowData_of_tensor, rowData_pairRow A V W B, map_halfDatum_mapIdx, List.cons_append,
      List.mapIdx_cons]
    refine List.cons_eq_cons.2 ⟨?_, ?_⟩
    · rw [List.length_cons, pairPos_of_lt (Nat.succ_pos _)]
    · simp [halfDatum_rowDatum, pairPos_succ]

variable {n : ℕ} {f : Fin n → C}

/-- The row of a word is at the places of words. -/
theorem isPlacedRow_wordRow {L : List C} (h : L = List.ofFn f) :
    IsPlacedRow (wordPlacement n) f (wordRow L) := by
  subst h
  show rowData (wordRow (List.ofFn f)) = _
  rw [rowData_wordRow]
  refine List.ext_getElem (by simp) fun i h1 h2 => ?_
  simp [wordPlacement, rowDatum]

/-- The row with a pair is at the places of pairs. -/
theorem isPlacedRow_pairRow {A : List C} {V W : C} {B : List C}
    (h : A ++ V :: W :: B = List.ofFn f) :
    IsPlacedRow (pairPlacement A.length n) f (pairRow A V W B) := by
  show rowData (pairRow A V W B) = _
  rw [rowData_pairRow, h]
  refine List.ext_getElem (by simp) fun i h1 h2 => ?_
  simp [pairPlacement, rowDatum]

end BordismPresentation.ModularFunctor

end
