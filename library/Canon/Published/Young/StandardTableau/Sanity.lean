import Canon.Combinatorics.Young.ContentSum
import Canon.Combinatorics.Young.Diagram
import Canon.Published.Young.StandardTableau
import Canon.Published2.YoungDiagram.Hook
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Int.Interval

/-!
# Tests for standard tableaux of a finite set of cells

* Contents of cells, their sum over a Young diagram, and their sign under transposition. Two cells
  have the same content when they lie on one diagonal, and the contents of a hook `(a|b)` are the
  integers from `-b` to `a`, each once.
* A standard tableau of a Young diagram and one of a skew diagram, each with the list of the
  contents of its cells; fillings that are row-standard or column-standard only.
* The numbers of standard, row-standard and column-standard fillings of small shapes.
* For every shape, the standard tableaux are the bijections of the cells with `{1, …, m}` that
  ascend along the rows and down the columns; for a Young diagram they are the standard Young
  tableaux, that is the semistandard ones with the entries `1, …, m`.
* Reflection in the diagonal exchanges row-standard and column-standard fillings.
-/

namespace Published.Young.StandardTableauSanity

/-- Contents grow to the right, fall downwards, and vanish on the diagonal. -/
theorem content_values :
    content (0, 0) = 0 ∧ content (0, 3) = 3 ∧ content (2, 0) = -2 ∧ content (1, 4) = 3 ∧
      content (5, 5) = 0 := by
  decide

/-- A cell and its mirror image in the diagonal have opposite contents. -/
theorem content_swap (c : ℕ × ℕ) : content c.swap = -content c :=
  (neg_sub _ _).symm

/-- Two cells have the same content when they lie on one diagonal. -/
theorem content_eq_iff (c d : ℕ × ℕ) :
    content c = content d ↔ ∃ k, d = (c.1 + k, c.2 + k) ∨ c = (d.1 + k, d.2 + k) := by
  simp only [content, Prod.ext_iff]
  constructor
  · intro h
    rcases le_total c.1 d.1 with h1 | h1
    · exact ⟨d.1 - c.1, Or.inl (by lia)⟩
    · exact ⟨c.1 - d.1, Or.inr (by lia)⟩
  · rintro ⟨k, h | h⟩ <;> lia

/-- The contents of the cells of the hook `(a|b)` are the integers from `-b` to `a`, each once. -/
theorem content_hook (a b : ℕ) : Set.InjOn content (Published2.YoungDiagram.hook a b).cells ∧
    (Published2.YoungDiagram.hook a b).cells.image content = Finset.Icc (-b : ℤ) a := by
  have hc : ∀ c : ℕ × ℕ, c ∈ (Published2.YoungDiagram.hook a b).cells ↔
      (c.1 ≤ b ∧ c.2 ≤ a) ∧ (c.1 = 0 ∨ c.2 = 0) := by
    intro c
    simp [Published2.YoungDiagram.hook, Nat.lt_succ_iff]
  constructor
  · intro c hcc d hdd h
    rw [Finset.mem_coe, hc] at hcc hdd
    simp only [content] at h
    ext <;> lia
  · ext k
    simp only [Finset.mem_image, hc, Finset.mem_Icc, content]
    constructor
    · rintro ⟨c, h, rfl⟩
      lia
    · intro h
      rcases le_total 0 k with hk | hk
      · exact ⟨(0, k.toNat), by simp; lia, by simp; lia⟩
      · exact ⟨((-k).toNat, 0), by simp; lia, by simp; lia⟩

/-- The content sum of a Young diagram is the sum of the contents of its cells. -/
theorem contentSum_eq (μ : YoungDiagram) : μ.contentSum = ∑ c ∈ μ.cells, content c :=
  rfl

/-- The tableau with the rows `0 1 3` and `2` is standard, and the contents of its cells are
`0, 1, -1, 2` in the order of their numbers. -/
theorem exists_straight :
    ∃ t : StandardTableau {(0, 0), (0, 1), (0, 2), (1, 0)} 4,
      (∀ k, (t.1.symm k : ℕ × ℕ) = ![(0, 0), (0, 1), (1, 0), (0, 2)] k) ∧
        ∀ k, content (t.1.symm k) = ![0, 1, -1, 2] k := by
  decide

/-- A standard tableau of the skew diagram `(3, 2) / (1)`, with the rows `1 3` and `0 2`; the
contents of its cells are `-1, 1, 0, 2` in the order of their numbers. -/
theorem exists_skew :
    ∃ t : StandardTableau {(0, 1), (0, 2), (1, 0), (1, 1)} 4,
      (∀ k, (t.1.symm k : ℕ × ℕ) = ![(1, 0), (0, 1), (1, 1), (0, 2)] k) ∧
        ∀ k, content (t.1.symm k) = ![-1, 1, 0, 2] k := by
  decide

/-- The filling with the rows `1 0` and `2` is column-standard and not row-standard. -/
theorem exists_isColumnStandard_not_isRowStandard :
    ∃ t : ({(0, 0), (0, 1), (1, 0)} : Finset (ℕ × ℕ)) ≃ Fin 3,
      (∀ k, (t.symm k : ℕ × ℕ) = ![(0, 1), (0, 0), (1, 0)] k) ∧
        IsColumnStandard t ∧ ¬ IsRowStandard t ∧ ¬ IsStandard t := by
  decide

/-- The filling with the rows `1 2` and `0` is row-standard and not column-standard. -/
theorem exists_isRowStandard_not_isColumnStandard :
    ∃ t : ({(0, 0), (0, 1), (1, 0)} : Finset (ℕ × ℕ)) ≃ Fin 3,
      (∀ k, (t.symm k : ℕ × ℕ) = ![(1, 0), (0, 0), (0, 1)] k) ∧
        IsRowStandard t ∧ ¬ IsColumnStandard t ∧ ¬ IsStandard t := by
  decide

/-- The Young diagrams `(2, 2)`, `(3, 1)` and `(3, 2)` have `2`, `3` and `5` standard tableaux, and
the skew diagram `(2, 1) / (1)`, two cells in different rows and columns, has `2`. -/
theorem card_standardTableau :
    Fintype.card (StandardTableau {(0, 0), (0, 1), (1, 0), (1, 1)} 4) = 2 ∧
      Fintype.card (StandardTableau {(0, 0), (0, 1), (0, 2), (1, 0)} 4) = 3 ∧
      Fintype.card (StandardTableau {(0, 0), (0, 1), (0, 2), (1, 0), (1, 1)} 5) = 5 ∧
      Fintype.card (StandardTableau {(0, 1), (1, 0)} 2) = 2 := by
  decide +kernel

/-- The diagram `(3, 1)` has `4! / 3! = 4` row-standard and `4! / 2! = 12` column-standard
fillings. -/
theorem card_isRowStandard_isColumnStandard :
    Fintype.card {t : ({(0, 0), (0, 1), (0, 2), (1, 0)} : Finset (ℕ × ℕ)) ≃ Fin 4 //
        IsRowStandard t} = 4 ∧
      Fintype.card {t : ({(0, 0), (0, 1), (0, 2), (1, 0)} : Finset (ℕ × ℕ)) ≃ Fin 4 //
        IsColumnStandard t} = 12 := by
  decide +kernel

variable {D : Finset (ℕ × ℕ)} {m : ℕ}

/-- A shape with standard tableaux with `m` cells has `m` cells. -/
theorem card_eq (t : StandardTableau D m) : D.card = m := by
  simpa using Fintype.card_congr t.1

/-- The standard tableaux are the bijections of the cells with `{1, …, m}` whose values ascend
along the rows and down the columns. -/
theorem exists_standardTableau_iff (T : D → ℕ) :
    (∃ t : StandardTableau D m, ∀ c, T c = t.1 c + 1) ↔
      Set.BijOn T Set.univ (Set.Icc 1 m) ∧
        (∀ c d : D, c.1.1 = d.1.1 → c.1.2 < d.1.2 → T c < T d) ∧
        ∀ c d : D, c.1.2 = d.1.2 → c.1.1 < d.1.1 → T c < T d := by
  constructor
  · rintro ⟨t, ht⟩
    refine ⟨⟨fun c _ => ?_, fun c _ d _ h => ?_, fun k hk => ?_⟩, fun c d h1 h2 => ?_,
      fun c d h1 h2 => ?_⟩
    · rw [ht]
      exact ⟨Nat.le_add_left _ _, (t.1 c).2⟩
    · rw [ht, ht] at h
      exact t.1.injective (Fin.ext (Nat.succ_injective h))
    · obtain ⟨h1, h2⟩ := hk
      refine ⟨t.1.symm ⟨k - 1, by omega⟩, trivial, ?_⟩
      rw [ht, Equiv.apply_symm_apply]
      exact Nat.sub_add_cancel h1
    · rw [ht, ht]
      exact Nat.succ_lt_succ (t.2.1 c d h1 h2)
    · rw [ht, ht]
      exact Nat.succ_lt_succ (t.2.2 c d h1 h2)
  · rintro ⟨hT, h1, h2⟩
    have h (c : D) : 1 ≤ T c ∧ T c ≤ m := hT.mapsTo (Set.mem_univ c)
    refine ⟨⟨Equiv.ofBijective (fun c => ⟨T c - 1, by have := h c; omega⟩) ⟨fun c d hcd => ?_,
      fun k => ?_⟩, fun c d hc hd => ?_, fun c d hc hd => ?_⟩, fun c => ?_⟩
    · refine hT.injOn (Set.mem_univ c) (Set.mem_univ d) ?_
      have := Fin.mk.inj hcd
      have := h c
      have := h d
      omega
    · obtain ⟨c, -, hc⟩ := hT.surjOn (⟨Nat.le_add_left _ _, k.2⟩ : (k : ℕ) + 1 ∈ Set.Icc 1 m)
      exact ⟨c, Fin.ext (by simp [hc])⟩
    · exact Nat.sub_lt_sub_right (h c).1 (h1 c d hc hd)
    · exact Nat.sub_lt_sub_right (h c).1 (h2 c d hc hd)
    · exact (Nat.sub_add_cancel (h c).1).symm

/-- For a Young diagram, the standard tableaux are the standard Young tableaux, the entry of a cell
being its number plus one. -/
theorem exists_equiv_standardYoungTableau (μ : YoungDiagram) :
    ∃ e : StandardTableau μ.cells μ.cells.card ≃ StandardYoungTableau μ,
      ∀ (t : StandardTableau μ.cells μ.cells.card) (c : μ.cells),
        (e t).entry c.1.1 c.1.2 = t.1 c + 1 := by
  have hT (t : StandardTableau μ.cells μ.cells.card) :
      ∃ T : StandardYoungTableau μ, ∀ c : μ.cells, T.entry c.1.1 c.1.2 = t.1 c + 1 := by
    refine ⟨⟨⟨fun i j => if h : (i, j) ∈ μ.cells then t.1 ⟨(i, j), h⟩ + 1 else 0,
      fun {i j k} hjk hk => ?_, fun {i j k} hij hj => ?_, fun h => dif_neg h⟩,
      ⟨fun c hc => ?_, fun c hc d hd h => ?_, fun k hk => ?_⟩⟩, fun c => dif_pos c.2⟩
    · have hj : (i, j) ∈ μ.cells := μ.up_left_mem le_rfl hjk.le hk
      rw [dif_pos hj, dif_pos (show (i, k) ∈ μ.cells from hk)]
      exact Nat.succ_le_succ (t.2.1 ⟨(i, j), hj⟩ ⟨(i, k), hk⟩ rfl hjk).le
    · have hi : (i, k) ∈ μ.cells := μ.up_left_mem hij.le le_rfl hj
      rw [dif_pos hi, dif_pos (show (j, k) ∈ μ.cells from hj)]
      exact Nat.succ_lt_succ (t.2.2 ⟨(i, k), hi⟩ ⟨(j, k), hj⟩ rfl hij)
    · have hc' : (c.1, c.2) ∈ μ.cells := hc
      simp only [dif_pos hc', Set.mem_Icc]
      exact ⟨Nat.le_add_left _ _, (t.1 _).2⟩
    · have hc' : (c.1, c.2) ∈ μ.cells := hc
      have hd' : (d.1, d.2) ∈ μ.cells := hd
      simp only [dif_pos hc', dif_pos hd'] at h
      exact congrArg Subtype.val (t.1.injective (Fin.ext (Nat.succ_injective h)))
    · obtain ⟨h1, h2⟩ := hk
      refine ⟨t.1.symm ⟨k - 1, by omega⟩, (t.1.symm _).2, ?_⟩
      simp only [Prod.mk.eta, Subtype.coe_eta, Finset.coe_mem, dif_pos, Equiv.apply_symm_apply]
      exact Nat.sub_add_cancel h1
  choose f hf using hT
  refine ⟨Equiv.ofBijective f ⟨fun t u h => ?_, fun T => ?_⟩, hf⟩
  · refine Subtype.ext (Equiv.ext fun c => Fin.ext (Nat.succ_injective ?_))
    rw [Nat.succ_eq_add_one, Nat.succ_eq_add_one, ← hf, ← hf, h]
  · have hT : Set.BijOn (fun c : μ.cells => T.entry c.1.1 c.1.2) Set.univ
        (Set.Icc 1 μ.cells.card) :=
      ⟨fun c _ => T.bijOn'.mapsTo c.2, fun c _ d _ h => Subtype.ext (T.bijOn'.injOn c.2 d.2 h),
        fun k hk => by
          obtain ⟨c, hc, h⟩ := T.bijOn'.surjOn hk
          exact ⟨⟨c, hc⟩, trivial, h⟩⟩
    have hr (c d : μ.cells) (h1 : c.1.1 = d.1.1) (h2 : c.1.2 < d.1.2) :
        T.entry c.1.1 c.1.2 < T.entry d.1.1 d.1.2 := by
      refine lt_of_le_of_ne ?_ fun h => h2.ne (congrArg Prod.snd (T.bijOn'.injOn c.2 d.2 h))
      rw [h1]
      exact T.row_weak' h2 d.2
    have hc (c d : μ.cells) (h1 : c.1.2 = d.1.2) (h2 : c.1.1 < d.1.1) :
        T.entry c.1.1 c.1.2 < T.entry d.1.1 d.1.2 := by
      rw [h1]
      exact T.col_strict' h2 d.2
    obtain ⟨t, ht⟩ := (exists_standardTableau_iff _).2 ⟨hT, hr, hc⟩
    refine ⟨t, ?_⟩
    have hfT : (f t).entry = T.entry := by
      funext i j
      by_cases h : (i, j) ∈ μ
      · exact (hf t ⟨(i, j), h⟩).trans (ht ⟨(i, j), h⟩).symm
      · exact ((f t).zeros' h).trans (T.zeros' h).symm
    cases hx : f t
    cases T
    congr 1
    rw [hx] at hfT
    exact SemistandardYoungTableau.ext fun i j => congrFun (congrFun hfT i) j

/-- If the cells of `u` are the mirror images in the diagonal of those of `t`, with the same
numbers, then `u` is row-standard exactly when `t` is column-standard. -/
theorem isRowStandard_iff_of_swap {E : Finset (ℕ × ℕ)} (t : D ≃ Fin m) (u : E ≃ Fin m)
    (h : ∀ k, (u.symm k : ℕ × ℕ) = (t.symm k : ℕ × ℕ).swap) :
    IsRowStandard u ↔ IsColumnStandard t := by
  refine ⟨fun hu c d h1 h2 => ?_, fun ht c d h1 h2 => ?_⟩
  · have hc := h (t c)
    have hd := h (t d)
    rw [Equiv.symm_apply_apply] at hc hd
    simpa using hu (u.symm (t c)) (u.symm (t d)) (by rw [hc, hd]; exact h1)
      (by rw [hc, hd]; exact h2)
  · have hc := h (u c)
    have hd := h (u d)
    rw [Equiv.symm_apply_apply] at hc hd
    rw [hc, hd] at h1 h2
    simpa using ht (t.symm (u c)) (t.symm (u d)) h1 h2

end Published.Young.StandardTableauSanity
