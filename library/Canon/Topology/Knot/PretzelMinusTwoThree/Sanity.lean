import Canon.Topology.Knot.PretzelMinusTwoThree

/-- The signed Gauss code `w_n` of Figure 2, the very term of the body of
`KnotType.IsPretzelMinusTwoThree`.
See more: Lê–Tran, On the AJ conjecture for knots, §4 and §4.1 (unnumbered), Figure 2 (pdf pp. 16–17).
Catalogue: qt-def-minus-two-three-odd-pretzel-knot. -/
def pretzelCode (n : ℤ) : List (ℕ × Bool) :=
  let N := (2 * n + 1).natAbs
  let a : ℕ → Bool := fun i => decide (n < 0) == (i % 2 == 1)
  [(0, true), (1, false)] ++
    ((List.range' 1 N).reverse.map fun i => (4 + i, a i)) ++
    [(2, true), (3, false), (4, true), (1, true), (0, false), (2, false), (3, true), (4, false)] ++
    ((List.range' 1 N).reverse.map fun i => (4 + i, !a i))

/-- The set `neg_n` of negative crossings of Figure 2, the very term of the body of
`KnotType.IsPretzelMinusTwoThree`.
See more: Lê–Tran, On the AJ conjecture for knots, §4 and §4.1 (unnumbered), Figure 2 (pdf pp. 16–17).
Catalogue: qt-def-minus-two-three-odd-pretzel-knot. -/
def pretzelNeg (n : ℤ) : Set ℕ :=
  let N := (2 * n + 1).natAbs
  if n < 0 then Set.Icc 5 (4 + N) else ∅

/-- P: the definition with `pretzelCode n` and `pretzelNeg n` in place of `w` and `neg`.
Catalogue: qt-def-minus-two-three-odd-pretzel-knot. -/
theorem KnotType.isPretzelMinusTwoThree_iff (n : ℤ) (K : KnotType) :
    K.IsPretzelMinusTwoThree n ↔ ∃ D : KnotDiagram, D.IsDiagramOf K ∧
      D.HasGaussCode (pretzelCode n) (pretzelNeg n) ∧
      ∃ t : Fin (pretzelCode n).length → ℝ, StrictMono t ∧
        (∀ k, t k ∈ Set.Ico 0 (2 * Real.pi)) ∧
        (∀ z, D.IsDoublePoint z ↔ ∃ k, Circle.exp (t k) = z) ∧
        ∀ k, ((pretzelCode n).get k).2 = true → ((pretzelCode n).get k).1 ∉ pretzelNeg n →
          D.HasCrossingSign (Circle.exp (t k)) 1 :=
  Iff.rfl

/-- Two enumerations of the double points of a diagram, strictly increasing with values in
`[0, 2π)`, are equal: the `t` of the inline sign clause is the `t` of `HasGaussCode`.
Catalogue: qt-def-minus-two-three-odd-pretzel-knot. -/
theorem KnotDiagram.doublePointEnum_unique (D : KnotDiagram) {m : ℕ} {t t' : Fin m → ℝ}
    (ht : StrictMono t) (ht' : StrictMono t') (hm : ∀ k, t k ∈ Set.Ico 0 (2 * Real.pi))
    (hm' : ∀ k, t' k ∈ Set.Ico 0 (2 * Real.pi))
    (hd : ∀ z, D.IsDoublePoint z ↔ ∃ k, Circle.exp (t k) = z)
    (hd' : ∀ z, D.IsDoublePoint z ↔ ∃ k, Circle.exp (t' k) = z) : t = t' := by
  have hI : Set.InjOn Circle.exp (Set.Ico 0 (2 * Real.pi)) := Circle.exp_injOn_Ico (by simp)
  have key : ∀ s : Fin m → ℝ, (∀ k, s k ∈ Set.Ico 0 (2 * Real.pi)) →
      (∀ z, D.IsDoublePoint z ↔ ∃ k, Circle.exp (s k) = z) →
      Set.range s = {x | x ∈ Set.Ico 0 (2 * Real.pi) ∧ D.IsDoublePoint (Circle.exp x)} := by
    intro s hs hsd
    ext x
    constructor
    · rintro ⟨k, rfl⟩
      exact ⟨hs k, (hsd _).2 ⟨k, rfl⟩⟩
    · rintro ⟨hx, hdx⟩
      obtain ⟨k, hk⟩ := (hsd _).1 hdx
      exact ⟨k, hI (hs k) hx hk⟩
  exact (ht.range_inj ht').1 ((key t hm hd).trans (key t' hm' hd').symm)

/-- A diagram satisfying the body has a negative crossing wherever the code has an over-passage
labelled in `pretzelNeg n`.
Catalogue: qt-def-minus-two-three-odd-pretzel-knot. -/
theorem KnotType.IsPretzelMinusTwoThree.exists_hasCrossingSign_neg_one_of_mem {n : ℤ}
    {K : KnotType} (h : K.IsPretzelMinusTwoThree n) {j : ℕ} (hj : (j, true) ∈ pretzelCode n)
    (hjn : j ∈ pretzelNeg n) :
    ∃ D : KnotDiagram, D.IsDiagramOf K ∧ ∃ z, D.HasCrossingSign z (-1) := by
  obtain ⟨D, hD, ⟨t, -, -, -, -, -, hneg⟩, -⟩ := (KnotType.isPretzelMinusTwoThree_iff n K).1 h
  obtain ⟨k, hk⟩ := List.mem_iff_get.1 hj
  exact ⟨D, hD, _, hneg k (by rw [hk]) (by rw [hk]; exact hjn)⟩

/-- L1: the code has `5 + |2n + 1|` crossings, each passed twice.
Catalogue: qt-def-minus-two-three-odd-pretzel-knot. -/
theorem pretzelCode_length (n : ℤ) :
    (pretzelCode n).length = 2 * (5 + (2 * n + 1).natAbs) := by
  simp [pretzelCode]
  omega

/-- L2, first half: no crossing is negative for `0 ≤ n`.
Catalogue: qt-def-minus-two-three-odd-pretzel-knot. -/
theorem pretzelNeg_of_nonneg {n : ℤ} (hn : 0 ≤ n) : pretzelNeg n = ∅ := by
  simp [pretzelNeg, not_lt.2 hn]

/-- L2, second half: for `n < 0` the negative crossings are exactly the right column.
Catalogue: qt-def-minus-two-three-odd-pretzel-knot. -/
theorem pretzelNeg_of_neg {n : ℤ} (hn : n < 0) :
    pretzelNeg n = Set.Icc 5 (4 + (2 * n + 1).natAbs) := by
  simp [pretzelNeg, hn]

/-- The code at `n = 0`, all six crossings positive.
Catalogue: qt-def-minus-two-three-odd-pretzel-knot. -/
theorem pretzelCode_zero :
    pretzelCode 0 = [(0, true), (1, false), (5, false), (2, true), (3, false), (4, true),
      (1, true), (0, false), (2, false), (3, true), (4, false), (5, true)] := by
  decide

/-- The code at `n = -1`. It differs from the code at `n = 0` only in the flags of label `5`,
the single right-column crossing, which is of the reversed type.
Catalogue: qt-def-minus-two-three-odd-pretzel-knot. -/
theorem pretzelCode_neg_one :
    pretzelCode (-1) = [(0, true), (1, false), (5, true), (2, true), (3, false), (4, true),
      (1, true), (0, false), (2, false), (3, true), (4, false), (5, false)] := by
  decide

/-- T2: no negative crossing at `n = 0`.
Catalogue: qt-def-minus-two-three-odd-pretzel-knot. -/
theorem pretzelNeg_zero : pretzelNeg 0 = ∅ :=
  pretzelNeg_of_nonneg le_rfl

/-- At `n = -1` the only negative crossing is the right-column crossing `5`.
Catalogue: qt-def-minus-two-three-odd-pretzel-knot. -/
theorem pretzelNeg_neg_one : pretzelNeg (-1) = {5} := by
  have h : (2 * (-1 : ℤ) + 1).natAbs = 1 := by decide
  rw [pretzelNeg_of_neg (by norm_num), h]
  exact Set.Icc_self 5

/-- The code at `n = 3`, the (−2, 3, 7)-pretzel knot: `0 1' 11' 10 9' 8 7' 6 5' 2 3' 4 1 0' 2' 3 4'
11 10' 9 8' 7 6' 5` (prime: under). The right column alternates along each passage.
Catalogue: qt-def-minus-two-three-odd-pretzel-knot. -/
theorem pretzelCode_three :
    pretzelCode 3 = [(0, true), (1, false), (11, false), (10, true), (9, false), (8, true),
      (7, false), (6, true), (5, false), (2, true), (3, false), (4, true), (1, true), (0, false),
      (2, false), (3, true), (4, false), (11, true), (10, false), (9, true), (8, false), (7, true),
      (6, false), (5, true)] := by
  decide

/-- Half the length of the code minus twice the number of negative crossings is `6` at
`n = 0`, `12` at `n = 3` and `4` at `n = -1`. By the inline sign clause this is the writhe of every
diagram satisfying the body; this statement reads only the code's data.
Catalogue: qt-def-minus-two-three-odd-pretzel-knot. -/
theorem pretzelCode_writheData :
    ((pretzelCode 0).length / 2 : ℤ) - 2 * (pretzelNeg 0).ncard = 6 ∧
      ((pretzelCode 3).length / 2 : ℤ) - 2 * (pretzelNeg 3).ncard = 12 ∧
      ((pretzelCode (-1)).length / 2 : ℤ) - 2 * (pretzelNeg (-1)).ncard = 4 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [pretzelNeg_zero, Set.ncard_empty]
    decide
  · rw [pretzelNeg_of_nonneg (by norm_num), Set.ncard_empty]
    decide
  · rw [pretzelNeg_neg_one, Set.ncard_singleton]
    decide

/-- At `n = -1, 0, 3` each label from `0` to `4 + |2n + 1|` occurs in the code exactly once
over and exactly once under, and no other label occurs.
Catalogue: qt-def-minus-two-three-odd-pretzel-knot. -/
theorem pretzelCode_labels_twice :
    ∀ n ∈ ([-1, 0, 3] : List ℤ),
      (∀ i < 5 + (2 * n + 1).natAbs,
        (pretzelCode n).count (i, true) = 1 ∧ (pretzelCode n).count (i, false) = 1) ∧
      ∀ p ∈ pretzelCode n, p.1 < 5 + (2 * n + 1).natAbs := by
  decide

/-- For `n ≥ 0`, a knot satisfying the body has a diagram all of whose crossings are positive:
the member drawn in Figure 2, not its mirror image.
Catalogue: qt-def-minus-two-three-odd-pretzel-knot. -/
theorem KnotType.IsPretzelMinusTwoThree.hasCrossingSign_one_of_nonneg {n : ℤ} {K : KnotType}
    (hn : 0 ≤ n) (h : K.IsPretzelMinusTwoThree n) :
    ∃ D : KnotDiagram, D.IsDiagramOf K ∧ ∀ z ∈ D.over, D.HasCrossingSign z 1 := by
  obtain ⟨D, hD, ⟨t, ht, hmem, hdp, -, hover, -⟩, t', ht', hmem', hdp', hsign⟩ :=
    (KnotType.isPretzelMinusTwoThree_iff n K).1 h
  refine ⟨D, hD, fun z hz => ?_⟩
  obtain ⟨k, rfl⟩ := (hdp' z).1 (D.over_subset' z hz)
  obtain rfl := D.doublePointEnum_unique ht ht' hmem hmem' hdp hdp'
  exact hsign k ((hover k).1 hz) (by simp [pretzelNeg_of_nonneg hn])

/-- At `n = -1` (the knot 5_2 up to mirror image), a knot satisfying the body has a diagram with
a negative crossing: the right-column crossing `5`.
Catalogue: qt-def-minus-two-three-odd-pretzel-knot. -/
theorem KnotType.IsPretzelMinusTwoThree.exists_hasCrossingSign_neg_one_neg_one {K : KnotType}
    (h : K.IsPretzelMinusTwoThree (-1)) :
    ∃ D : KnotDiagram, D.IsDiagramOf K ∧ ∃ z, D.HasCrossingSign z (-1) :=
  h.exists_hasCrossingSign_neg_one_of_mem (j := 5) (by rw [pretzelCode_neg_one]; decide)
    (by rw [pretzelNeg_neg_one]; rfl)

/-- At `n = -4` (seven crossings in the right column), a knot satisfying the body has a diagram
with a negative crossing: the right-column crossing `11`, at the bottom.
Catalogue: qt-def-minus-two-three-odd-pretzel-knot. -/
theorem KnotType.IsPretzelMinusTwoThree.exists_hasCrossingSign_neg_one_neg_four {K : KnotType}
    (h : K.IsPretzelMinusTwoThree (-4)) :
    ∃ D : KnotDiagram, D.IsDiagramOf K ∧ ∃ z, D.HasCrossingSign z (-1) :=
  h.exists_hasCrossingSign_neg_one_of_mem (j := 11) (by decide)
    (by rw [pretzelNeg_of_neg (by norm_num), Set.mem_Icc]; decide)

