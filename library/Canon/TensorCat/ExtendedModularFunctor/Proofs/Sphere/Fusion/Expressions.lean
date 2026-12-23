/-
The rows and expressions of two balls to be fused and of their fusion.
-/
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Sphere.PairSphere

/-!
# The expressions in a fusion

The left ball has the row of a word `A` in the left half of the interval and its last entry `q`
alone in the right half.  The right ball has the row of a word `p B`, drawn as a cup over `p`
with a coupon on its second end.  The fused ball has the row of `A` and the row of `B` side by
side, and its expression is the left coupon followed by the pairing and the right coupon on the
strand of `q`.

## Main definitions

* `BordismPresentation.ModularFunctor.leftPlacement`, `fusedPlacement`.
* `BordismPresentation.ModularFunctor.leftRow`, `fusedRow`.
* `BordismPresentation.ModularFunctor.leftExpr`, `rightExpr`, `fusedExpr`.

## Main results

* `BordismPresentation.ModularFunctor.isPlacedRow_leftRow`, `isPlacedRow_fusedRow`.
-/

open Set RibbonGraphB CategoryTheory MonoidalCategory

noncomputable section

universe v u

namespace BordismPresentation.ModularFunctor

/-- The place of the entry `i` of a word in the left half of the interval. -/
def frontPos (i : ℕ) : ℝ :=
  -1 / 4 + wordPos i / 2

theorem frontPos_mem (i : ℕ) : frontPos i ∈ Ioo (-(1 / 2) : ℝ) 0 := by
  obtain ⟨h1, h2⟩ := (wordPlacement (i + 1)).pos_mem i (Nat.lt_succ_self i)
  exact ⟨by unfold frontPos; linarith [show -(1 / 2) < wordPos i from h1],
    by unfold frontPos; linarith [show wordPos i < 1 / 2 from h2]⟩

/-- The place of the entry `i` of the row of `n` entries on the left and the others on the
right. -/
def fusedPos (n i : ℕ) : ℝ :=
  if i < n then frontPos i else 1 / 4 + wordPos (i - n) / 2

/-- The slope there. -/
def fusedSlope (n i : ℕ) : ℝ :=
  if i < n then (1 / 2) ^ i / 16 else (1 / 2) ^ (i - n) / 16

theorem fusedSlope_mem (n i : ℕ) : fusedSlope n i ∈ Ioc (0 : ℝ) (1 / 2) := by
  have h : ∀ j : ℕ, ((1 / 2 : ℝ)) ^ j / 16 ∈ Ioc (0 : ℝ) (1 / 2) := fun j => by
    have : ((1 / 2 : ℝ)) ^ j ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    exact ⟨by positivity, by linarith⟩
  unfold fusedSlope
  split_ifs <;> exact h _

/-- The placement of the row of the left ball. -/
def leftPlacement (n : ℕ) : Placement (n + 1) where
  pos i := if i < n then frontPos i else 1 / 4
  slope i := if i < n then fusedSlope n i else 1 / 8
  cut i := 2 * i + 4 / 5
  pos_mem i _ := by
    split_ifs
    · exact ⟨(frontPos_mem i).1, lt_trans (frontPos_mem i).2 (by norm_num)⟩
    · constructor <;> norm_num
  slope_mem i _ := by
    split_ifs
    · exact fusedSlope_mem n i
    · constructor <;> norm_num
  gap i hi := by
    have h0 : (0 : ℝ) < (1 / 2) ^ i := by positivity
    have h1 : ((1 / 2 : ℝ)) ^ i ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have hin : i < n := by omega
    by_cases h : i + 1 < n
    · simp only [if_pos hin, if_pos h, fusedSlope, frontPos, wordPos, pow_succ]
      constructor <;> linarith
    · simp only [if_pos hin, if_neg h, fusedSlope, frontPos, wordPos]
      constructor <;> linarith
  cut_mem i _ := by constructor <;> norm_num

/-- The placement of the row of the fused ball. -/
def fusedPlacement (n m : ℕ) : Placement (n + m) where
  pos := fusedPos n
  slope := fusedSlope n
  cut i := 2 * i + 4 / 5
  pos_mem i _ := by
    obtain ⟨h1, h2⟩ := (wordPlacement (i - n + 1)).pos_mem (i - n) (Nat.lt_succ_self _)
    unfold fusedPos
    split_ifs
    · exact ⟨(frontPos_mem i).1, lt_trans (frontPos_mem i).2 (by norm_num)⟩
    · exact ⟨by linarith [show -(1 / 2) < wordPos (i - n) from h1],
        by linarith [show wordPos (i - n) < 1 / 2 from h2]⟩
  slope_mem i _ := fusedSlope_mem n i
  gap i _ := by
    have h0 : (0 : ℝ) < (1 / 2) ^ i := by positivity
    have h1 : ((1 / 2 : ℝ)) ^ i ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    unfold fusedPos fusedSlope
    rcases lt_trichotomy (i + 1) n with h | h | h
    · simp only [if_pos (show i < n by omega), if_pos h, frontPos, wordPos, pow_succ]
      constructor <;> linarith
    · subst h
      simp only [if_pos (show i < i + 1 by omega), if_neg (lt_irrefl _), Nat.sub_self, frontPos,
        wordPos, pow_zero]
      constructor <;> linarith
    · have h0 : (0 : ℝ) < (1 / 2) ^ (i - n) := by positivity
      simp only [if_neg (show ¬ i < n by omega), if_neg (show ¬ i + 1 < n by omega),
        show i + 1 - n = i - n + 1 by omega, wordPos, pow_succ]
      constructor <;> linarith
  cut_mem i _ := by constructor <;> norm_num

variable {C : Type u}

/-- The left half of a face on the data. -/
def frontDatum (p : (ℝ × ℝ) × (ℝ × ℝ) × C × Bool) : (ℝ × ℝ) × (ℝ × ℝ) × C × Bool :=
  (Block.lHalf.app p.1, Block.lHalf.lin p.2.1, p.2.2)

theorem frontDatum_rowDatum (y : ℝ) (V : C) :
    frontDatum (rowDatum y V) = rowDatum (-1 / 4 + y / 2) V := by
  simp only [frontDatum, rowDatum, Block.lHalf, Block.app_rect, Block.lin_rect, Prod.mk.injEq,
    and_true]
  norm_num
  ring

theorem rowData_tensor (X Y : FreeMonoidalCategory (C × Bool)) :
    rowData (X.tensor Y) = (rowData X).map frontDatum ++ (rowData Y).map halfDatum := by
  simp only [rowData, RibbonDiagramB.places, RibbonDiagramB.ends]
  rw [List.zip_append (by simp [RibbonDiagramB.length_places]), List.map_append, List.zip_map_left,
    List.zip_map_left]
  simp only [List.map_map]
  congr 1 <;> refine List.map_congr_left fun z _ => ?_ <;>
    simp [frontDatum, halfDatum, Block.app_comp, Block.lin_comp]

theorem rowData_of (V : C) : rowData (FreeMonoidalCategory.of (V, true)) = [rowDatum 0 V] := by
  simp [rowData, RibbonDiagramB.places, RibbonDiagramB.ends, rowDatum]

/-- The row of the left ball. -/
def leftRow (A : List C) (q : C) : FreeMonoidalCategory (C × Bool) :=
  (wordRow A).tensor (FreeMonoidalCategory.of (q, true))

/-- The row of the fused ball. -/
def fusedRow (A B : List C) : FreeMonoidalCategory (C × Bool) :=
  (wordRow A).tensor (wordRow B)

theorem isPlacedRow_leftRow {n : ℕ} {A : List C} {q : C} {f : Fin (n + 1) → C}
    (hA : A.length = n) (h : A ++ [q] = List.ofFn f) :
    IsPlacedRow (leftPlacement n) f (leftRow A q) := by
  subst hA
  show rowData (leftRow A q) = _
  rw [leftRow, rowData_tensor, rowData_wordRow, rowData_of]
  refine List.ext_getElem (by simp) fun i h1 h2 => ?_
  have hi : i < A.length + 1 := by simpa using h2
  have e : (A ++ [q])[i]'(by simpa using hi) = f ⟨i, hi⟩ := by simp only [h, List.getElem_ofFn]
  simp only [List.getElem_ofFn, ← e]
  by_cases hn : i < A.length
  · simp [hn, frontDatum_rowDatum, leftPlacement, frontPos]
    simp [rowDatum]
  · obtain rfl : i = A.length := by omega
    simp [halfDatum_rowDatum, leftPlacement]
    simp [rowDatum]

theorem isPlacedRow_fusedRow {n m : ℕ} {A B : List C} {f : Fin (n + m) → C}
    (hA : A.length = n) (h : A ++ B = List.ofFn f) :
    IsPlacedRow (fusedPlacement n m) f (fusedRow A B) := by
  subst hA
  have hlen : A.length + B.length = A.length + m := by simpa using congrArg List.length h
  show rowData (fusedRow A B) = _
  rw [fusedRow, rowData_tensor, rowData_wordRow, rowData_wordRow]
  refine List.ext_getElem (by simp [hlen]) fun i h1 h2 => ?_
  have hi : i < A.length + m := by simpa using h2
  have e : (A ++ B)[i]'(by simp; omega) = f ⟨i, hi⟩ := by simp only [h, List.getElem_ofFn]
  simp only [List.getElem_ofFn, ← e]
  by_cases hn : i < A.length
  · simp [hn, frontDatum_rowDatum, fusedPlacement, fusedPos, frontPos]
    simp [rowDatum]
  · simp [List.getElem_append, hn, halfDatum_rowDatum, fusedPlacement, fusedPos]
    simp [rowDatum]

variable [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] {A B : List C} {p q : C}

/-- The expression of the left ball: its coupon and straight strands. -/
def leftExpr (u : 𝟙_ C ⟶ RibbonDiagramB.obj (leftRow A q)) :
    RibbonDiagramB C FreeMonoidalCategory.unit (leftRow A q) :=
  (RibbonDiagramB.coupon _ _ u).comp (RibbonDiagramB.id _)

/-- The expression of the right ball: a cup over `p` with the coupon on its second end. -/
def rightExpr (g : pᘁ ⟶ RibbonDiagramB.obj (wordRow B)) :
    RibbonDiagramB C FreeMonoidalCategory.unit (wordRow (p :: B)) :=
  (RibbonDiagramB.cup p).comp ((RibbonDiagramB.id _).tensor ((RibbonDiagramB.id _).comp
    (RibbonDiagramB.coupon (FreeMonoidalCategory.of (p, false)) (wordRow B) g)))

/-- The expression of the fused ball. -/
def fusedExpr (u : 𝟙_ C ⟶ RibbonDiagramB.obj (leftRow A q)) (c : q ⟶ pᘁ)
    (g : pᘁ ⟶ RibbonDiagramB.obj (wordRow B)) :
    RibbonDiagramB C FreeMonoidalCategory.unit (fusedRow A B) :=
  (RibbonDiagramB.coupon FreeMonoidalCategory.unit (leftRow A q) u).comp
    ((RibbonDiagramB.id (wordRow A)).tensor
      ((RibbonDiagramB.coupon (FreeMonoidalCategory.of (q, true))
          (FreeMonoidalCategory.of (p, false)) c).comp
        (RibbonDiagramB.coupon (FreeMonoidalCategory.of (p, false)) (wordRow B) g)))

end BordismPresentation.ModularFunctor

end
