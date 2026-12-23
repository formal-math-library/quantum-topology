/-
Tests for the closed cells of an arrangement, their vertices, unions of closed cells and chains of
cells.
-/
import Canon.Published2.Arrangement.Cells
import Canon.Published2.Arrangement.SignVector.Sanity

/-!
# Tests for the cells of an arrangement

Closed cells are the closures of cells and convex, their vertices are their extreme points and span
them if they are bounded, the subcomplexes are the unions of closed cells, and the chains of cells
are those of sign vectors.  The examples are the cells of a line cut at two points and the unit
cube.
-/

namespace Published2.Arrangement.Sanity

open Set

variable {ι E : Type*} [AddCommGroup E] [Module ℝ E] {f : ι → E →ᵃ[ℝ] ℝ}

/-! ### Closed cells -/

/-- The closed cells of the line cut at `0` and `1`. -/
theorem closedCell_line :
    closedCell line (-1) = Iic 0 ∧ closedCell line 0 = {0} ∧ closedCell line (1 / 2) = Icc 0 1 ∧
      closedCell line 1 = {1} ∧ closedCell line 2 = Ici 1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> ext x <;>
    simp only [mem_closedCell_iff, Fin.forall_fin_two, line, Matrix.cons_val_zero,
      Matrix.cons_val_one, AffineMap.id_apply, AffineMap.coe_sub, Pi.sub_apply,
      AffineMap.const_apply, mem_Iic, mem_Icc, mem_Ici, mem_singleton_iff] <;> grind

/-- A closed cell consists of the cells whose sign vectors are faces of its own. -/
theorem closedCell_eq_iUnion (x : E) :
    closedCell f x = ⋃ σ ∈ {σ | IsFace σ (signVector f x)}, {y | signVector f y = σ} := by
  ext y
  simp [closedCell]

/-- Closed cells are convex. -/
theorem closedCell_convex (x : E) : Convex ℝ (closedCell f x) := convex_closedCell f x

/-- The closed cell of a point is the closure of the cell of the point. -/
theorem closure_cell [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
    (hf : ∀ i, Continuous (f i)) (x : E) :
    closure {y | signVector f y = signVector f x} = closedCell f x :=
  (closedCell_eq_closure hf x).symm

/-- If there are no functions, then the whole space is a single closed cell. -/
theorem closedCell_of_isEmpty [IsEmpty ι] (x : E) : closedCell f x = univ :=
  eq_univ_of_forall fun _ i => isEmptyElim i

/-! ### Vertices -/

/-- The cells of the line that consist of a single point are the two cuts. -/
theorem cell_eq_singleton_line (v : ℝ) :
    {y | signVector line y = signVector line v} = {v} ↔ v = 0 ∨ v = 1 := by
  have key : ∀ y, signVector line y = signVector line v ↔
      ((0 < y ↔ 0 < v) ∧ (y < 0 ↔ v < 0)) ∧
        ((0 < y - 1 ↔ 0 < v - 1) ∧ (y - 1 < 0 ↔ v - 1 < 0)) := by
    intro y
    rw [signVector_eq_iff, Fin.forall_fin_two]
    rfl
  simp only [eq_singleton_iff_unique_mem, mem_ofPred_eq, key]
  constructor
  · rintro ⟨-, h⟩
    by_contra! hv
    rcases lt_or_gt_of_ne hv.1 with h₀ | h₀
    · have := h (v - 1) (by clear h key; grind)
      linarith
    · rcases lt_or_gt_of_ne hv.2 with h₁ | h₁
      · have := h (v / 2) (by clear h key; grind)
        linarith
      · have := h (v + 1) (by clear h key; grind)
        linarith
  · clear key
    grind

/-- The vertices of the closed cells of the line cut at `0` and `1`: a segment has its two ends, a
half-line has one. -/
theorem vertices_line :
    vertices line (-1) = {0} ∧ vertices line 0 = {0} ∧ vertices line (1 / 2) = {0, 1} ∧
      vertices line 1 = {1} ∧ vertices line 2 = {1} := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> ext v <;>
    simp only [vertices, closedCell_line, cell_eq_singleton_line, mem_ofPred_eq, mem_Iic, mem_Icc,
      mem_Ici, mem_singleton_iff, mem_insert_iff] <;> grind

/-- The vertices are the extreme points of the closed cell. -/
theorem vertices_extremePoints [Finite ι] (x : E) :
    vertices f x = (closedCell f x).extremePoints ℝ :=
  vertices_eq_extremePoints f x

/-- If there are no functions, then there are no vertices, except in a space with one point. -/
theorem vertices_of_isEmpty [IsEmpty ι] [Nontrivial E] (x : E) : vertices f x = ∅ := by
  refine eq_empty_of_forall_notMem fun v hv => ?_
  obtain ⟨y, hy⟩ := exists_ne v
  exact hy (hv.2.subset (funext fun i => isEmptyElim i))

/-- A bounded closed cell is the convex hull of its vertices, of which there are finitely many. -/
theorem closedCell_eq_convexHull {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Finite ι]
    {f : ι → E →ᵃ[ℝ] ℝ} {x : E} (hb : Bornology.IsBounded (closedCell f x)) :
    (vertices f x).Finite ∧ closedCell f x = convexHull ℝ (vertices f x) :=
  ⟨finite_vertices f x, (convexHull_vertices hb).symm⟩

/-- The coordinates `x i` and the functions `x i - 1`, which cut out the unit cube. -/
noncomputable def cube (n : ℕ) : Fin n ⊕ Fin n → (Fin n → ℝ) →ᵃ[ℝ] ℝ :=
  Sum.elim (fun i => (LinearMap.proj i).toAffineMap)
    fun i => (LinearMap.proj i).toAffineMap - AffineMap.const ℝ _ 1

/-- The unit cube is the closed cell of its midpoint. -/
theorem closedCell_cube (n : ℕ) : closedCell (cube n) (fun _ => 1 / 2) = Icc 0 1 := by
  ext x
  simp only [mem_closedCell_iff, Sum.forall, cube, Sum.elim_inl, Sum.elim_inr, mem_Icc, Pi.le_def,
    AffineMap.coe_sub, Pi.sub_apply, AffineMap.const_apply, LinearMap.coe_toAffineMap,
    LinearMap.proj_apply, Pi.zero_apply, Pi.one_apply]
  grind

/-- The vertices of the unit cube are the points with coordinates `0` and `1`. -/
theorem vertices_cube (n : ℕ) :
    vertices (cube n) (fun _ => 1 / 2) = {x | ∀ i, x i = 0 ∨ x i = 1} := by
  ext v
  have key : ∀ y, signVector (cube n) y = signVector (cube n) v ↔
      (∀ i, (0 < y i ↔ 0 < v i) ∧ (y i < 0 ↔ v i < 0)) ∧
        ∀ i, (0 < y i - 1 ↔ 0 < v i - 1) ∧ (y i - 1 < 0 ↔ v i - 1 < 0) := by
    intro y
    rw [signVector_eq_iff, Sum.forall]
    rfl
  simp only [vertices, closedCell_cube, eq_singleton_iff_unique_mem, mem_ofPred_eq, key, mem_Icc,
    Pi.le_def, Pi.zero_apply, Pi.one_apply]
  constructor
  · rintro ⟨⟨h₀, h₁⟩, -, h⟩ i
    by_contra! hi
    have := congrFun (h (Function.update v i (v i / 2)) ⟨fun j => ?_, fun j => ?_⟩) i
    · rw [Function.update_self] at this
      grind
    · rcases eq_or_ne j i with rfl | hj
      · rw [Function.update_self]
        grind
      · rw [Function.update_of_ne hj]
        grind
    · rcases eq_or_ne j i with rfl | hj
      · rw [Function.update_self]
        grind
      · rw [Function.update_of_ne hj]
        grind
  · intro h
    refine ⟨⟨fun i => ?_, fun i => ?_⟩, by grind, fun y hy => funext fun i => ?_⟩
    · grind
    · grind
    · have := hy.1 i
      have := hy.2 i
      grind

/-! ### Subcomplexes -/

/-- The subcomplexes are the unions of closed cells. -/
theorem isSubcomplex_iff_iUnion {U : Set E} :
    IsSubcomplex f U ↔ ∃ S : Set E, U = ⋃ x ∈ S, closedCell f x := by
  constructor
  · exact fun h => ⟨U, Subset.antisymm
      (fun x hx => mem_biUnion hx (self_mem_closedCell f x)) (iUnion₂_subset h)⟩
  · rintro ⟨S, rfl⟩ x hx
    obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.1 hx
    exact (closedCell_subset hxy).trans (subset_biUnion_of_mem hy)

/-- The segment between two neighbouring cuts is a subcomplex of the line, and so is the pair of its
ends. -/
theorem isSubcomplex_line : IsSubcomplex line (Icc 0 1) ∧ IsSubcomplex line {0, 1} := by
  refine ⟨?_, ?_⟩
  · rw [← closedCell_line.2.2.1]
    exact fun x hx => closedCell_subset hx
  · rintro x (rfl | rfl)
    · simp [closedCell_line]
    · simp [closedCell_line]

/-- The open segment is no subcomplex, and half of the segment is none. -/
theorem not_isSubcomplex_line :
    ¬ IsSubcomplex line (Ioo 0 1) ∧ ¬ IsSubcomplex line (Icc 0 (1 / 2)) := by
  constructor <;> intro h <;> have := h (1 / 2) (by norm_num) <;>
    rw [closedCell_line.2.2.1] at this <;> have := this (right_mem_Icc.2 zero_le_one) <;>
    norm_num at this

/-- A closed half-space of one of the functions is a subcomplex. -/
theorem isSubcomplex_halfSpace (i : ι) : IsSubcomplex f {x | 0 ≤ f i x} := by
  intro x hx y h
  by_cases hy : signVector f y i = 0
  · exact (sign_eq_zero_iff.1 hy).ge
  · exact sign_nonneg_iff.1 ((sign_nonneg_iff.2 hx).trans_eq (h i hy).symm)

/-- The whole space, unions and intersections of subcomplexes are subcomplexes. -/
theorem isSubcomplex_union_inter {U V : Set E} (hU : IsSubcomplex f U) (hV : IsSubcomplex f V) :
    IsSubcomplex f univ ∧ IsSubcomplex f (U ∪ V) ∧ IsSubcomplex f (U ∩ V) :=
  ⟨fun _ _ => subset_univ _,
    fun x hx => hx.elim (fun h => (hU x h).trans subset_union_left)
      fun h => (hV x h).trans subset_union_right,
    fun x hx => subset_inter (hU x hx.1) (hV x hx.2)⟩

/-! ### Chains of cells -/

/-- The chains of cells are the images of the chains of sign vectors under the choice of points, if
every point is chosen in its cell. -/
theorem isCellChain_iff [DecidableEq E] {U : Set E} {c : (ι → SignType) → E}
    (hc : ∀ x ∈ U, signVector f (c (signVector f x)) = signVector f x) (s : Finset E) :
    IsCellChain f U c s ↔
      ∃ K : Finset (ι → SignType), (∀ σ ∈ K, ∃ x ∈ U, signVector f x = σ) ∧
        IsChain IsFace (K : Set (ι → SignType)) ∧ s = K.image c :=
  isCellChain_iff_exists_image hc s

/-- A point in each cell of the segment from `0` to `1`: its ends and a point `a` between them. -/
noncomputable def segmentPoint (a : ℝ) (σ : Fin 2 → SignType) : ℝ :=
  if σ 0 = 0 then 0 else if σ 1 = 0 then 1 else a

/-- The sign vector of an inner point of the segment. -/
theorem signVector_segment {x : ℝ} (h₀ : 0 < x) (h₁ : x < 1) : signVector line x = ![1, -1] := by
  funext i
  fin_cases i <;> simp [signVector, line, h₀, h₁]

/-- The chosen points lie in their cells. -/
theorem signVector_segmentPoint {a : ℝ} (h₀ : 0 < a) (h₁ : a < 1) :
    ∀ x ∈ Icc (0 : ℝ) 1,
      signVector line (segmentPoint a (signVector line x)) = signVector line x := by
  rintro x ⟨hx₀, hx₁⟩
  rcases hx₀.eq_or_lt with rfl | hx₀
  · simp [segmentPoint, signVector_line]
  · rcases hx₁.eq_or_lt with rfl | hx₁
    · simp [segmentPoint, signVector_line]
    · simp [segmentPoint, signVector_segment, *]

/-- The chains of cells in the segment: each of its three cells, and its interior with either end.
The two ends form no chain, nor do they with the interior. -/
theorem isCellChain_segment {a : ℝ} (h₀ : 0 < a) (h₁ : a < 1) (s : Finset ℝ) :
    IsCellChain line (Icc 0 1) (segmentPoint a) s ↔
      s = ∅ ∨ s = {0} ∨ s = {a} ∨ s = {1} ∨ s = {0, a} ∨ s = {a, 1} := by
  have hU : ∀ p, (∃ x ∈ Icc (0 : ℝ) 1, segmentPoint a (signVector line x) = p) ↔
      p = 0 ∨ p = a ∨ p = 1 := by
    intro p
    constructor
    · rintro ⟨x, -, rfl⟩
      simp only [segmentPoint]
      split_ifs <;> simp
    · rintro (rfl | rfl | rfl)
      · exact ⟨0, by simp, by simp [segmentPoint, signVector_line]⟩
      · exact ⟨p, ⟨h₀.le, h₁.le⟩, by simp [segmentPoint, signVector_segment, *]⟩
      · exact ⟨1, by simp, by simp [segmentPoint, signVector_line]⟩
  have ha := signVector_segment h₀ h₁
  have r₀ : IsFace (signVector line 0) (signVector line a) := by simp [ha, signVector_line, IsFace]
  have r₁ : IsFace (signVector line 1) (signVector line a) := by simp [ha, signVector_line, IsFace]
  have r : ¬ (IsFace (signVector line 0) (signVector line 1) ∨
      IsFace (signVector line 1) (signVector line 0)) := by simp [signVector_line, IsFace]
  simp only [IsCellChain, hU]
  constructor
  · rintro ⟨h, hchain⟩
    have h' : ¬ ((0 : ℝ) ∈ s ∧ (1 : ℝ) ∈ s) := fun h' => r (hchain h'.1 h'.2 zero_ne_one)
    simp only [Finset.ext_iff, Finset.mem_insert, Finset.mem_singleton]
    by_cases m₀ : (0 : ℝ) ∈ s <;> by_cases m : a ∈ s <;> by_cases m₁ : (1 : ℝ) ∈ s <;> grind
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl)
    · simp
    · simp
    · simp
    · simp
    · simpa [IsChain, pairwise_pair] using fun _ => ⟨Or.inl r₀, Or.inr r₀⟩
    · simpa [IsChain, pairwise_pair] using fun _ => ⟨Or.inr r₁, Or.inl r₁⟩

end Published2.Arrangement.Sanity
