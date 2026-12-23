import Canon.Topology.Knot.Braid.PlatClosure
import Canon.Skein.Link.Basic

namespace GeometricBraid.PlatClosureSanity

/-- The 4-strand test braid: the library's letter `generator 1 true` three times. The word is a
power of one letter, so it is its own reverse, and the order in which words are read does not
bear on it.
See more: Aharonov–Jones–Landau, A polynomial quantum algorithm for approximating the Jones
polynomial, Definition 2.7 (p. 8).
Catalogue: qt-con-plat-closure-of-a-braid. -/
noncomputable def trefoil : GeometricBraid (2 * 2) :=
  GeometricBraid.ofWord (n := 4)
    [(⟨1, by decide⟩, true), (⟨1, by decide⟩, true), (⟨1, by decide⟩, true)]

/-- The same word as `trefoil` with each letter `generator 1 false`.
See more: Aharonov–Jones–Landau, A polynomial quantum algorithm for approximating the Jones
polynomial, Definition 2.7 (p. 8).
Catalogue: qt-con-plat-closure-of-a-braid. -/
noncomputable def mirror : GeometricBraid (2 * 2) :=
  GeometricBraid.ofWord (n := 4)
    [(⟨1, by decide⟩, false), (⟨1, by decide⟩, false), (⟨1, by decide⟩, false)]

/-- Membership in the plat closure: on a strand, on a tent, or on a cup.
See more: Aharonov–Jones–Landau, A polynomial quantum algorithm for approximating the Jones
polynomial, Definition 2.7 (p. 8).
Catalogue: qt-con-plat-closure-of-a-braid. -/
theorem mem_platClosure {n : ℕ} (β : GeometricBraid (2 * n)) (p : (ℝ × ℝ) × ℝ) :
    p ∈ GeometricBraid.platClosure β ↔
      ((∃ (j : Fin (2 * n)) (t : unitInterval), p = (β.strand j t, (t : ℝ))) ∨
        ∃ (i : ℕ) (s : ℝ), i < n ∧ s ∈ Set.Icc (0 : ℝ) 1 ∧
          p = ((2 * (i : ℝ) + s, 0), 1 + (1 / 2 - |s - 1 / 2|))) ∨
        ∃ (i : ℕ) (s : ℝ), i < n ∧ s ∈ Set.Icc (0 : ℝ) 1 ∧
          p = ((2 * (i : ℝ) + s, 0), -(1 / 2 - |s - 1 / 2|)) :=
  Iff.rfl

/-- On `[0, 1]`, `|s − 1/2| ≤ 1/2`: tents stand at heights `≥ 1`, cups at heights `≤ 0`.
See more: Aharonov–Jones–Landau, A polynomial quantum algorithm for approximating the Jones
polynomial, Definition 2.7 (p. 8).
Catalogue: qt-con-plat-closure-of-a-braid. -/
theorem abs_sub_half_le {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) : |s - 1 / 2| ≤ 1 / 2 :=
  abs_le.2 ⟨by linarith [hs.1], by linarith [hs.2]⟩

/-- An arc meets its bar only at its two ends `s = 0` and `s = 1`.
See more: Aharonov–Jones–Landau, A polynomial quantum algorithm for approximating the Jones
polynomial, Definition 2.7 (p. 8).
Catalogue: qt-con-plat-closure-of-a-braid. -/
theorem eq_zero_or_eq_one_of_abs {s : ℝ} (h : |s - 1 / 2| = 1 / 2) : s = 0 ∨ s = 1 := by
  rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1 / 2)).1 h with h | h
  · right; linarith
  · left; linarith

/-- The value `|0 − 1/2| = 1/2` at the left end of an arc.
See more: Aharonov–Jones–Landau, A polynomial quantum algorithm for approximating the Jones
polynomial, Definition 2.7 (p. 8).
Catalogue: qt-con-plat-closure-of-a-braid. -/
theorem abs_zero_sub_half : |(0 : ℝ) - 1 / 2| = 1 / 2 := by
  rw [abs_of_neg (by norm_num)]; norm_num

/-- The value `|1 − 1/2| = 1/2` at the right end of an arc.
See more: Aharonov–Jones–Landau, A polynomial quantum algorithm for approximating the Jones
polynomial, Definition 2.7 (p. 8).
Catalogue: qt-con-plat-closure-of-a-braid. -/
theorem abs_one_sub_half : |(1 : ℝ) - 1 / 2| = 1 / 2 := by
  rw [abs_of_pos (by norm_num)]; norm_num

/-- A point strictly inside the span `(2i, 2i + 1)` of a pair lies in the closed span of no
other pair.
See more: Aharonov–Jones–Landau, A polynomial quantum algorithm for approximating the Jones
polynomial, Definition 2.7 (p. 8).
Catalogue: qt-con-plat-closure-of-a-braid. -/
theorem pair_unique {i i' : ℕ} {x : ℝ} (h1 : 2 * (i : ℝ) < x) (h2 : x < 2 * (i : ℝ) + 1)
    (h3 : 2 * (i' : ℝ) ≤ x) (h4 : x ≤ 2 * (i' : ℝ) + 1) : i' = i := by
  have a : ((i' : ℕ) : ℝ) < ((i + 1 : ℕ) : ℝ) := by push_cast; linarith
  have b : ((i : ℕ) : ℝ) < ((i' + 1 : ℕ) : ℝ) := by push_cast; linarith
  have a' : i' < i + 1 := by exact_mod_cast a
  have b' : i < i' + 1 := by exact_mod_cast b
  omega

/-- The real position of a peg given by a `Fin` index with a known value.
See more: Aharonov–Jones–Landau, A polynomial quantum algorithm for approximating the Jones
polynomial, Definition 2.7 (p. 8).
Catalogue: qt-con-plat-closure-of-a-braid. -/
theorem fin_cast_eq {m : ℕ} (j : Fin m) (k : ℕ) (hk : (j : ℕ) = k) :
    ((j : ℕ) : ℝ) = (k : ℝ) := by
  rw [hk]

/-- Every bottom peg `((j, 0), 0)`, `j < 2n`, lies on the plat closure (the start of strand `j`).
See more: Aharonov–Jones–Landau, A polynomial quantum algorithm for approximating the Jones
polynomial, Definition 2.7 (p. 8).
Catalogue: qt-con-plat-closure-of-a-braid. -/
theorem bottom_peg_mem {n : ℕ} (β : GeometricBraid (2 * n)) (j : ℕ) (hj : j < 2 * n) :
    (((j : ℝ), (0 : ℝ)), (0 : ℝ)) ∈ GeometricBraid.platClosure β :=
  (mem_platClosure β _).2
    (Or.inl (Or.inl ⟨⟨j, hj⟩, 0, Prod.ext (β.strand ⟨j, hj⟩).source.symm rfl⟩))

/-- Every top peg `((j, 0), 1)`, `j < 2n`, lies on the plat closure (the end of the strand that
arrives there).
See more: Aharonov–Jones–Landau, A polynomial quantum algorithm for approximating the Jones
polynomial, Definition 2.7 (p. 8).
Catalogue: qt-con-plat-closure-of-a-braid. -/
theorem top_peg_mem {n : ℕ} (β : GeometricBraid (2 * n)) (j : ℕ) (hj : j < 2 * n) :
    (((j : ℝ), (0 : ℝ)), (1 : ℝ)) ∈ GeometricBraid.platClosure β :=
  (mem_platClosure β _).2 (Or.inl (Or.inl ⟨β.perm.symm ⟨j, hj⟩, 1,
    Prod.ext ((β.strand (β.perm.symm ⟨j, hj⟩)).target.trans
      (congrArg GeometricBraid.basePoint (β.perm.apply_symm_apply ⟨j, hj⟩))).symm rfl⟩))

/-- The first letter of a word fills the heights `0` to `1/2`: there strand `j` of the word is
strand `j` of the first letter at parameter `2t`.
See more: Aharonov–Jones–Landau, A polynomial quantum algorithm for approximating the Jones
polynomial, Definition 2.7 (p. 8).
Catalogue: qt-con-plat-closure-of-a-braid. -/
theorem strand_ofWord_cons_of_le {m : ℕ} (l : Fin (m - 1) × Bool)
    (w : List (Fin (m - 1) × Bool)) (j : Fin m) (t : unitInterval) (h : (t : ℝ) ≤ 1 / 2) :
    (GeometricBraid.ofWord (l :: w)).strand j t =
      ((j : ℝ) + 2 * (t : ℝ) * GeometricBraid.generatorShift (l.1 : ℕ) (j : ℕ),
        (if l.2 then -1 else 1) * (2 * (t : ℝ) * (1 - 2 * (t : ℝ))) *
          GeometricBraid.generatorShift (l.1 : ℕ) (j : ℕ)) := by
  show (((GeometricBraid.generator l.1 l.2).strand j).trans
    ((GeometricBraid.ofWord w).strand ((GeometricBraid.generator l.1 l.2).perm j))) t = _
  rw [Path.trans_apply, dif_pos h]
  all_goals rfl

/-- The strands of the three-letter words in `generator 1 b` at height `1/8`.
See more: Aharonov–Jones–Landau, A polynomial quantum algorithm for approximating the Jones
polynomial, Definition 2.7 (p. 8).
Catalogue: qt-con-plat-closure-of-a-braid. -/
theorem strand_word_eighth (b : Bool) (j : Fin 4) :
    (GeometricBraid.ofWord (n := 4)
        [(⟨1, by decide⟩, b), (⟨1, by decide⟩, b), (⟨1, by decide⟩, b)]).strand j
        ⟨1 / 8, by norm_num, by norm_num⟩ =
      ((j : ℝ) + 1 / 4 * GeometricBraid.generatorShift 1 (j : ℕ),
        (if b then -1 else 1) * (3 / 16) * GeometricBraid.generatorShift 1 (j : ℕ)) := by
  rw [strand_ofWord_cons_of_le _ _ j _ (by norm_num)]
  norm_num

/-- The points swept by strand `j` of a braid, each at its height.
See more: Aharonov–Jones–Landau, A polynomial quantum algorithm for approximating the Jones
polynomial, Definition 2.7 (p. 8).
Catalogue: qt-con-plat-closure-of-a-braid. -/
def strandArc {m : ℕ} (β : GeometricBraid m) (j : Fin m) : Set ((ℝ × ℝ) × ℝ) :=
  Set.range fun t : unitInterval => (β.strand j t, (t : ℝ))

/-- The tent over the pair `(2i, 2i + 1)`, as in the definition.
See more: Aharonov–Jones–Landau, A polynomial quantum algorithm for approximating the Jones
polynomial, Definition 2.7 (p. 8).
Catalogue: qt-con-plat-closure-of-a-braid. -/
def topTent (i : ℕ) : Set ((ℝ × ℝ) × ℝ) :=
  (fun s : ℝ => ((2 * (i : ℝ) + s, (0 : ℝ)), 1 + (1 / 2 - |s - 1 / 2|))) '' Set.Icc 0 1

/-- The cup under the pair `(2i, 2i + 1)`, as in the definition.
See more: Aharonov–Jones–Landau, A polynomial quantum algorithm for approximating the Jones
polynomial, Definition 2.7 (p. 8).
Catalogue: qt-con-plat-closure-of-a-braid. -/
def bottomCup (i : ℕ) : Set ((ℝ × ℝ) × ℝ) :=
  (fun s : ℝ => ((2 * (i : ℝ) + s, (0 : ℝ)), -(1 / 2 - |s - 1 / 2|))) '' Set.Icc 0 1

/-- A strand is connected.
See more: Aharonov–Jones–Landau, A polynomial quantum algorithm for approximating the Jones
polynomial, Definition 2.7 (p. 8).
Catalogue: qt-con-plat-closure-of-a-braid. -/
theorem isConnected_strandArc {m : ℕ} (β : GeometricBraid m) (j : Fin m) :
    IsConnected (strandArc β j) :=
  isConnected_range ((β.strand j).continuous.prodMk continuous_subtype_val)

/-- A tent is connected.
See more: Aharonov–Jones–Landau, A polynomial quantum algorithm for approximating the Jones
polynomial, Definition 2.7 (p. 8).
Catalogue: qt-con-plat-closure-of-a-braid. -/
theorem isConnected_topTent (i : ℕ) : IsConnected (topTent i) :=
  (isConnected_Icc (by norm_num)).image _ (Continuous.continuousOn (by fun_prop))

/-- A cup is connected.
See more: Aharonov–Jones–Landau, A polynomial quantum algorithm for approximating the Jones
polynomial, Definition 2.7 (p. 8).
Catalogue: qt-con-plat-closure-of-a-braid. -/
theorem isConnected_bottomCup (i : ℕ) : IsConnected (bottomCup i) :=
  (isConnected_Icc (by norm_num)).image _ (Continuous.continuousOn (by fun_prop))

/-- Every strand lies in the plat closure.
See more: Aharonov–Jones–Landau, A polynomial quantum algorithm for approximating the Jones
polynomial, Definition 2.7 (p. 8).
Catalogue: qt-con-plat-closure-of-a-braid. -/
theorem strandArc_subset {n : ℕ} (β : GeometricBraid (2 * n)) (j : Fin (2 * n)) :
    strandArc β j ⊆ GeometricBraid.platClosure β := by
  rintro _ ⟨t, rfl⟩
  exact (mem_platClosure β _).2 (Or.inl (Or.inl ⟨j, t, rfl⟩))

/-- The tent of every pair `i < n` lies in the plat closure.
See more: Aharonov–Jones–Landau, A polynomial quantum algorithm for approximating the Jones
polynomial, Definition 2.7 (p. 8).
Catalogue: qt-con-plat-closure-of-a-braid. -/
theorem topTent_subset {n : ℕ} (β : GeometricBraid (2 * n)) {i : ℕ} (hi : i < n) :
    topTent i ⊆ GeometricBraid.platClosure β := by
  rintro _ ⟨s, hs, rfl⟩
  exact (mem_platClosure β _).2 (Or.inl (Or.inr ⟨i, s, hi, hs, rfl⟩))

/-- The cup of every pair `i < n` lies in the plat closure.
See more: Aharonov–Jones–Landau, A polynomial quantum algorithm for approximating the Jones
polynomial, Definition 2.7 (p. 8).
Catalogue: qt-con-plat-closure-of-a-braid. -/
theorem bottomCup_subset {n : ℕ} (β : GeometricBraid (2 * n)) {i : ℕ} (hi : i < n) :
    bottomCup i ⊆ GeometricBraid.platClosure β := by
  rintro _ ⟨s, hs, rfl⟩
  exact (mem_platClosure β _).2 (Or.inr ⟨i, s, hi, hs, rfl⟩)

/-- Strand `j` starts at the bottom peg `j`.
See more: Aharonov–Jones–Landau, A polynomial quantum algorithm for approximating the Jones
polynomial, Definition 2.7 (p. 8).
Catalogue: qt-con-plat-closure-of-a-braid. -/
theorem bottom_mem_strandArc {m : ℕ} (β : GeometricBraid m) (j : Fin m) {x : ℝ}
    (hx : ((j : ℕ) : ℝ) = x) : ((x, (0 : ℝ)), (0 : ℝ)) ∈ strandArc β j := by
  subst hx
  exact ⟨0, Prod.ext (β.strand j).source rfl⟩

/-- Strand `j` ends at the top peg `β.perm j`.
See more: Aharonov–Jones–Landau, A polynomial quantum algorithm for approximating the Jones
polynomial, Definition 2.7 (p. 8).
Catalogue: qt-con-plat-closure-of-a-braid. -/
theorem top_mem_strandArc {m : ℕ} (β : GeometricBraid m) (j : Fin m) {x : ℝ}
    (hx : ((β.perm j : ℕ) : ℝ) = x) : ((x, (0 : ℝ)), (1 : ℝ)) ∈ strandArc β j := by
  subst hx
  exact ⟨1, Prod.ext (β.strand j).target rfl⟩

/-- The tent over the pair `i` ends at the top peg `2i`.
See more: Aharonov–Jones–Landau, A polynomial quantum algorithm for approximating the Jones
polynomial, Definition 2.7 (p. 8).
Catalogue: qt-con-plat-closure-of-a-braid. -/
theorem left_mem_topTent (i : ℕ) {x : ℝ} (hx : 2 * (i : ℝ) = x) :
    ((x, (0 : ℝ)), (1 : ℝ)) ∈ topTent i := by
  subst hx
  refine ⟨0, ⟨le_rfl, zero_le_one⟩, ?_⟩
  simp only [abs_zero_sub_half]
  norm_num

/-- The tent over the pair `i` ends at the top peg `2i + 1`.
See more: Aharonov–Jones–Landau, A polynomial quantum algorithm for approximating the Jones
polynomial, Definition 2.7 (p. 8).
Catalogue: qt-con-plat-closure-of-a-braid. -/
theorem right_mem_topTent (i : ℕ) {x : ℝ} (hx : 2 * (i : ℝ) + 1 = x) :
    ((x, (0 : ℝ)), (1 : ℝ)) ∈ topTent i := by
  subst hx
  refine ⟨1, ⟨zero_le_one, le_rfl⟩, ?_⟩
  simp only [abs_one_sub_half]
  norm_num

/-- The cup under the pair `i` ends at the bottom peg `2i`.
See more: Aharonov–Jones–Landau, A polynomial quantum algorithm for approximating the Jones
polynomial, Definition 2.7 (p. 8).
Catalogue: qt-con-plat-closure-of-a-braid. -/
theorem left_mem_bottomCup (i : ℕ) {x : ℝ} (hx : 2 * (i : ℝ) = x) :
    ((x, (0 : ℝ)), (0 : ℝ)) ∈ bottomCup i := by
  subst hx
  refine ⟨0, ⟨le_rfl, zero_le_one⟩, ?_⟩
  simp only [abs_zero_sub_half]
  norm_num

/-- The cup under the pair `i` ends at the bottom peg `2i + 1`.
See more: Aharonov–Jones–Landau, A polynomial quantum algorithm for approximating the Jones
polynomial, Definition 2.7 (p. 8).
Catalogue: qt-con-plat-closure-of-a-braid. -/
theorem right_mem_bottomCup (i : ℕ) {x : ℝ} (hx : 2 * (i : ℝ) + 1 = x) :
    ((x, (0 : ℝ)), (0 : ℝ)) ∈ bottomCup i := by
  subst hx
  refine ⟨1, ⟨zero_le_one, le_rfl⟩, ?_⟩
  simp only [abs_one_sub_half]
  norm_num

/-- Two connected sets with a common point have a connected union.
See more: Aharonov–Jones–Landau, A polynomial quantum algorithm for approximating the Jones
polynomial, Definition 2.7 (p. 8).
Catalogue: qt-con-plat-closure-of-a-braid. -/
theorem chain_union {X : Type*} [TopologicalSpace X] {s t : Set X} {x : X}
    (hs : IsConnected s) (ht : IsConnected t) (hxs : x ∈ s) (hxt : x ∈ t) :
    IsConnected (s ∪ t) :=
  IsConnected.union ⟨x, Set.mem_inter hxs hxt⟩ hs ht

/-- The plat closure of a braid on four strands whose permutation is the transposition of the
positions `1` and `2` is connected. The chain runs bottom 0, top 0, top 1, bottom 2, bottom 3,
top 3, top 2, bottom 1, back to bottom 0, through strands 0, 2, 3, 1, both tents and both cups.
See more: Aharonov–Jones–Landau, A polynomial quantum algorithm for approximating the Jones
polynomial, Definition 2.7 (p. 8).
Catalogue: qt-con-plat-closure-of-a-braid. -/
theorem isConnected_platClosure_swap (β : GeometricBraid 4) (hp : β.perm = Equiv.swap 1 2) :
    IsConnected (GeometricBraid.platClosure (n := 2) β) := by
  have q0 : (β.perm 0 : ℕ) = 0 := by rw [hp]; decide
  have q1 : (β.perm 1 : ℕ) = 2 := by rw [hp]; decide
  have q2 : (β.perm 2 : ℕ) = 1 := by rw [hp]; decide
  have q3 : (β.perm 3 : ℕ) = 3 := by rw [hp]; decide
  have c1 := chain_union (isConnected_strandArc β 0) (isConnected_topTent 0)
    (top_mem_strandArc β 0 (x := 0) ((fin_cast_eq _ 0 q0).trans (by norm_num)))
    (left_mem_topTent 0 (x := 0) (by norm_num))
  have c2 := chain_union c1 (isConnected_strandArc β 2)
    (Set.mem_union_right _ (right_mem_topTent 0 (x := 1) (by norm_num)))
    (top_mem_strandArc β 2 (x := 1) ((fin_cast_eq _ 1 q2).trans (by norm_num)))
  have c3 := chain_union c2 (isConnected_bottomCup 1)
    (Set.mem_union_right _
      (bottom_mem_strandArc β 2 (x := 2) ((fin_cast_eq _ 2 rfl).trans (by norm_num))))
    (left_mem_bottomCup 1 (x := 2) (by norm_num))
  have c4 := chain_union c3 (isConnected_strandArc β 3)
    (Set.mem_union_right _ (right_mem_bottomCup 1 (x := 3) (by norm_num)))
    (bottom_mem_strandArc β 3 (x := 3) ((fin_cast_eq _ 3 rfl).trans (by norm_num)))
  have c5 := chain_union c4 (isConnected_topTent 1)
    (Set.mem_union_right _
      (top_mem_strandArc β 3 (x := 3) ((fin_cast_eq _ 3 q3).trans (by norm_num))))
    (right_mem_topTent 1 (x := 3) (by norm_num))
  have c6 := chain_union c5 (isConnected_strandArc β 1)
    (Set.mem_union_right _ (left_mem_topTent 1 (x := 2) (by norm_num)))
    (top_mem_strandArc β 1 (x := 2) ((fin_cast_eq _ 2 q1).trans (by norm_num)))
  have c7 := chain_union c6 (isConnected_bottomCup 0)
    (Set.mem_union_right _
      (bottom_mem_strandArc β 1 (x := 1) ((fin_cast_eq _ 1 rfl).trans (by norm_num))))
    (right_mem_bottomCup 0 (x := 1) (by norm_num))
  convert c7 using 1
  refine Set.Subset.antisymm ?_ ?_
  · intro p hp
    rw [mem_platClosure] at hp
    rcases hp with ((⟨⟨k, hk⟩, t, rfl⟩ | ⟨i, s, hi, hs, rfl⟩) | ⟨i, s, hi, hs, rfl⟩)
    · have hA : (β.strand ⟨k, hk⟩ t, (t : ℝ)) ∈ strandArc β ⟨k, hk⟩ := ⟨t, rfl⟩
      have hk' : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
      rcases hk' with rfl | rfl | rfl | rfl
      · exact Set.mem_union_left _ (Set.mem_union_left _ (Set.mem_union_left _
          (Set.mem_union_left _ (Set.mem_union_left _ (Set.mem_union_left _
            (Set.mem_union_left _ hA))))))
      · exact Set.mem_union_left _ (Set.mem_union_right _ hA)
      · exact Set.mem_union_left _ (Set.mem_union_left _ (Set.mem_union_left _
          (Set.mem_union_left _ (Set.mem_union_left _ (Set.mem_union_right _ hA)))))
      · exact Set.mem_union_left _ (Set.mem_union_left _ (Set.mem_union_left _
          (Set.mem_union_right _ hA)))
    · have hT : ((2 * (i : ℝ) + s, (0 : ℝ)), 1 + (1 / 2 - |s - 1 / 2|)) ∈ topTent i :=
        ⟨s, hs, rfl⟩
      have hi' : i = 0 ∨ i = 1 := by omega
      rcases hi' with rfl | rfl
      · exact Set.mem_union_left _ (Set.mem_union_left _ (Set.mem_union_left _
          (Set.mem_union_left _ (Set.mem_union_left _ (Set.mem_union_left _
            (Set.mem_union_right _ hT))))))
      · exact Set.mem_union_left _ (Set.mem_union_left _ (Set.mem_union_right _ hT))
    · have hC : ((2 * (i : ℝ) + s, (0 : ℝ)), -(1 / 2 - |s - 1 / 2|)) ∈ bottomCup i :=
        ⟨s, hs, rfl⟩
      have hi' : i = 0 ∨ i = 1 := by omega
      rcases hi' with rfl | rfl
      · exact Set.mem_union_right _ hC
      · exact Set.mem_union_left _ (Set.mem_union_left _ (Set.mem_union_left _
          (Set.mem_union_left _ (Set.mem_union_right _ hC))))
  · refine Set.union_subset (Set.union_subset (Set.union_subset (Set.union_subset
      (Set.union_subset (Set.union_subset (Set.union_subset ?_ ?_) ?_) ?_) ?_) ?_) ?_) ?_
    · exact strandArc_subset (n := 2) β _
    · exact topTent_subset (n := 2) β (by norm_num)
    · exact strandArc_subset (n := 2) β _
    · exact bottomCup_subset (n := 2) β (by norm_num)
    · exact strandArc_subset (n := 2) β _
    · exact topTent_subset (n := 2) β (by norm_num)
    · exact strandArc_subset (n := 2) β _
    · exact bottomCup_subset (n := 2) β (by norm_num)

/-- The permutation of `trefoil` is the transposition of the positions `1` and `2`.
See more: Aharonov–Jones–Landau, A polynomial quantum algorithm for approximating the Jones
polynomial, Definition 2.7 (p. 8).
Catalogue: qt-con-plat-closure-of-a-braid. -/
theorem trefoil_perm : trefoil.perm = Equiv.swap (1 : Fin 4) 2 :=
  Equiv.ext (by decide)

/-- The permutation of the letter `generator 1 true` on four strands is the transposition of
the positions `1` and `2`.
See more: Aharonov–Jones–Landau, A polynomial quantum algorithm for approximating the Jones
polynomial, Definition 2.7 (p. 8).
Catalogue: qt-con-plat-closure-of-a-braid. -/
theorem generator_perm :
    (GeometricBraid.generator (n := 4) ⟨1, by decide⟩ true).perm = Equiv.swap 1 2 :=
  rfl

/-- No point of the plat closure of the trivial braid on four strands has `x = 3/2`: its
points lie in `x ≤ 1` or in `x ≥ 2`.
See more: Aharonov–Jones–Landau, A polynomial quantum algorithm for approximating the Jones
polynomial, Definition 2.7 (p. 8).
Catalogue: qt-con-plat-closure-of-a-braid. -/
theorem ne_three_halves {p : (ℝ × ℝ) × ℝ}
    (hp : p ∈ GeometricBraid.platClosure (n := 2) (GeometricBraid.refl 4)) :
    p.1.1 ≠ 3 / 2 := by
  rw [mem_platClosure] at hp
  rcases hp with ((⟨j, t, rfl⟩ | ⟨i, s, hi, hs, rfl⟩) | ⟨i, s, hi, hs, rfl⟩)
  · intro h
    have h' : ((j : ℕ) : ℝ) = 3 / 2 := h
    have h2 : ((2 * (j : ℕ) : ℕ) : ℝ) = ((3 : ℕ) : ℝ) := by push_cast; linarith
    have := Nat.cast_injective h2
    omega
  · intro h
    have h' : 2 * (i : ℝ) + s = 3 / 2 := h
    have hi' : i = 0 ∨ i = 1 := by omega
    rcases hi' with rfl | rfl <;> push_cast at h' <;> linarith [hs.1, hs.2]
  · intro h
    have h' : 2 * (i : ℝ) + s = 3 / 2 := h
    have hi' : i = 0 ∨ i = 1 := by omega
    rcases hi' with rfl | rfl <;> push_cast at h' <;> linarith [hs.1, hs.2]

/-- The plat closure of the trivial braid on four strands is not preconnected: the open
half-spaces `x < 3/2` and `x > 3/2` separate it.
See more: Aharonov–Jones–Landau, A polynomial quantum algorithm for approximating the Jones
polynomial, Definition 2.7 (p. 8).
Catalogue: qt-con-plat-closure-of-a-braid. -/
theorem not_isPreconnected_refl_four :
    ¬ IsPreconnected (GeometricBraid.platClosure (n := 2) (GeometricBraid.refl 4)) := by
  intro h
  have hu : IsOpen {p : (ℝ × ℝ) × ℝ | p.1.1 < 3 / 2} :=
    isOpen_lt (by fun_prop) continuous_const
  have hv : IsOpen {p : (ℝ × ℝ) × ℝ | 3 / 2 < p.1.1} :=
    isOpen_lt continuous_const (by fun_prop)
  have h0 := bottom_peg_mem (n := 2) (GeometricBraid.refl 4) 0 (by norm_num)
  have h3 := bottom_peg_mem (n := 2) (GeometricBraid.refl 4) 3 (by norm_num)
  obtain ⟨p, -, hpu, hpv⟩ := h _ _ hu hv (fun p hp => lt_or_gt_of_ne (ne_three_halves hp))
    ⟨_, Set.mem_inter h0 (show ((0 : ℕ) : ℝ) < 3 / 2 by norm_num)⟩
    ⟨_, Set.mem_inter h3 (show (3 / 2 : ℝ) < ((3 : ℕ) : ℝ) by norm_num)⟩
  exact lt_asymm (show p.1.1 < 3 / 2 from hpu) (show 3 / 2 < p.1.1 from hpv)

/-- The plat closure of the 4-strand test braid `trefoil` is connected. Its one
circuit runs through all four strands, both tents and both cups. Without the arcs the four
strands are pairwise disjoint; under nested pairs strands 0 and 3 would close up apart from
strands 1 and 2.
See more: Aharonov–Jones–Landau, A polynomial quantum algorithm for approximating the Jones
polynomial, Definition 2.7 (p. 8).
Catalogue: qt-con-plat-closure-of-a-braid. -/
theorem isConnected_platClosure_trefoil :
    IsConnected (GeometricBraid.platClosure trefoil) :=
  isConnected_platClosure_swap trefoil trefoil_perm

/-- At height `1/8`, strand 1 of `trefoil` passes through `(5/4, −3/16)`, and no
point of the plat closure of `mirror` lies there (its strand 1 is at `(5/4, 3/16)`).
See more: Aharonov–Jones–Landau, A polynomial quantum algorithm for approximating the Jones
polynomial, Definition 2.7 (p. 8).
Catalogue: qt-con-plat-closure-of-a-braid. -/
theorem mem_platClosure_trefoil_not_mem_mirror :
    (((5 / 4 : ℝ), (-3 / 16 : ℝ)), (1 / 8 : ℝ)) ∈ GeometricBraid.platClosure trefoil ∧
      (((5 / 4 : ℝ), (-3 / 16 : ℝ)), (1 / 8 : ℝ)) ∉ GeometricBraid.platClosure mirror := by
  refine ⟨(mem_platClosure _ _).2 (Or.inl (Or.inl
    ⟨⟨1, by decide⟩, ⟨1 / 8, by norm_num, by norm_num⟩, Prod.ext ?_ rfl⟩)), ?_⟩
  · refine ((strand_word_eighth true ⟨1, by decide⟩).trans ?_).symm
    norm_num [GeometricBraid.generatorShift]
  · rw [mem_platClosure]
    rintro ((⟨j, t, h⟩ | ⟨i, s, hi, hs, h⟩) | ⟨i, s, hi, hs, h⟩)
    · obtain ⟨h1, ht⟩ := Prod.mk.inj h
      have ht' : t = ⟨1 / 8, by norm_num, by norm_num⟩ := Subtype.ext ht.symm
      subst ht'
      obtain ⟨hx, hy⟩ := Prod.mk.inj (h1.trans (strand_word_eighth false j))
      obtain ⟨k, hk⟩ := j
      have hk' : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
      rcases hk' with rfl | rfl | rfl | rfl <;> revert hx hy <;>
        norm_num [GeometricBraid.generatorShift]
    · obtain ⟨-, ht⟩ := Prod.mk.inj h
      linarith [abs_sub_half_le hs]
    · obtain ⟨-, ht⟩ := Prod.mk.inj h
      linarith [abs_sub_half_le hs]

/-- The plat closure of the trivial braid on four strands is not a link with one
component, since it is not connected while a circle is.
See more: Aharonov–Jones–Landau, A polynomial quantum algorithm for approximating the Jones
polynomial, Definition 2.7 (p. 8).
Catalogue: qt-con-plat-closure-of-a-braid. -/
theorem not_isLinkWithComponents_one_platClosure_refl_four :
    ¬ IsLinkWithComponents 1 (GeometricBraid.platClosure (n := 2) (GeometricBraid.refl 4)) := by
  rintro ⟨γ, hγ, hrange⟩
  apply not_isPreconnected_refl_four
  rw [← hrange]
  have e : Set.range γ = Set.range fun z : Circle => γ (0, z) := by
    ext p
    constructor
    · rintro ⟨⟨k, z⟩, rfl⟩
      exact ⟨z, by rw [Subsingleton.elim k 0]⟩
    · rintro ⟨z, rfl⟩
      exact ⟨(0, z), rfl⟩
  rw [e]
  exact isPreconnected_range (hγ.continuous.comp (continuous_const.prodMk continuous_id))

/-- With no strands the plat closure is empty.
See more: Aharonov–Jones–Landau, A polynomial quantum algorithm for approximating the Jones
polynomial, Definition 2.7 (p. 8).
Catalogue: qt-con-plat-closure-of-a-braid. -/
theorem platClosure_eq_empty_of_zero (β : GeometricBraid (2 * 0)) :
    GeometricBraid.platClosure β = ∅ := by
  ext p
  simp only [mem_platClosure, Set.mem_empty_iff_false, iff_false]
  rintro ((⟨j, t, -⟩ | ⟨i, s, hi, -⟩) | ⟨i, s, hi, -⟩)
  · have := j.2
    omega
  · omega
  · omega

/-- Above the top bar and below the bottom bar every point of the plat closure lies in
the plane `y = 0` on the tent, respectively the cup, of exactly one pair.
See more: Aharonov–Jones–Landau, A polynomial quantum algorithm for approximating the Jones
polynomial, Definition 2.7 (p. 8).
Catalogue: qt-con-plat-closure-of-a-braid. -/
theorem platClosure_outside_bars {n : ℕ} (β : GeometricBraid (2 * n)) (p : (ℝ × ℝ) × ℝ) :
    p ∈ GeometricBraid.platClosure β →
      (1 < p.2 → p.1.2 = 0 ∧ ∃! i : ℕ, i < n ∧ 2 * (i : ℝ) ≤ p.1.1 ∧
        p.1.1 ≤ 2 * (i : ℝ) + 1 ∧ p.2 = 1 + (1 / 2 - |p.1.1 - 2 * (i : ℝ) - 1 / 2|)) ∧
      (p.2 < 0 → p.1.2 = 0 ∧ ∃! i : ℕ, i < n ∧ 2 * (i : ℝ) ≤ p.1.1 ∧
        p.1.1 ≤ 2 * (i : ℝ) + 1 ∧ p.2 = -(1 / 2 - |p.1.1 - 2 * (i : ℝ) - 1 / 2|)) := by
  intro hp
  obtain ⟨⟨x, y⟩, z⟩ := p
  dsimp only
  rw [mem_platClosure] at hp
  rcases hp with ((⟨j, t, h⟩ | ⟨i, s, hi, hs, h⟩) | ⟨i, s, hi, hs, h⟩)
  · obtain ⟨-, rfl⟩ := Prod.mk.inj h
    exact ⟨fun h => absurd (unitInterval.le_one t) (not_le.2 h),
      fun h => absurd (unitInterval.nonneg t) (not_le.2 h)⟩
  · obtain ⟨h1, rfl⟩ := Prod.mk.inj h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h1
    have hb := abs_sub_half_le hs
    refine ⟨fun h => ?_, fun h => absurd h (not_lt.2 (by linarith))⟩
    have hlt : |s - 1 / 2| < 1 / 2 := by linarith
    obtain ⟨hl, hr⟩ := abs_lt.1 hlt
    refine ⟨rfl, i, ⟨hi, by linarith, by linarith, ?_⟩, ?_⟩
    · rw [show 2 * (i : ℝ) + s - 2 * (i : ℝ) - 1 / 2 = s - 1 / 2 by ring]
    · rintro i' ⟨-, h3, h4, -⟩
      exact pair_unique (by linarith) (by linarith) h3 h4
  · obtain ⟨h1, rfl⟩ := Prod.mk.inj h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h1
    have hb := abs_sub_half_le hs
    refine ⟨fun h => absurd h (not_lt.2 (by linarith)), fun h => ?_⟩
    have hlt : |s - 1 / 2| < 1 / 2 := by linarith
    obtain ⟨hl, hr⟩ := abs_lt.1 hlt
    refine ⟨rfl, i, ⟨hi, by linarith, by linarith, ?_⟩, ?_⟩
    · rw [show 2 * (i : ℝ) + s - 2 * (i : ℝ) - 1 / 2 = s - 1 / 2 by ring]
    · rintro i' ⟨-, h3, h4, -⟩
      exact pair_unique (by linarith) (by linarith) h3 h4

/-- At height `1` the plat closure consists exactly of the top pegs, and at height `0`
exactly of the bottom pegs.
See more: Aharonov–Jones–Landau, A polynomial quantum algorithm for approximating the Jones
polynomial, Definition 2.7 (p. 8).
Catalogue: qt-con-plat-closure-of-a-braid. -/
theorem platClosure_at_bars {n : ℕ} (β : GeometricBraid (2 * n)) (q : ℝ × ℝ) :
    ((q, (1 : ℝ)) ∈ GeometricBraid.platClosure β ↔
        ∃ j : ℕ, j < 2 * n ∧ q = ((j : ℝ), 0)) ∧
      ((q, (0 : ℝ)) ∈ GeometricBraid.platClosure β ↔
        ∃ j : ℕ, j < 2 * n ∧ q = ((j : ℝ), 0)) := by
  refine ⟨⟨fun hp => ?_, ?_⟩, ⟨fun hp => ?_, ?_⟩⟩
  · rw [mem_platClosure] at hp
    rcases hp with ((⟨j, t, h⟩ | ⟨i, s, hi, hs, h⟩) | ⟨i, s, hi, hs, h⟩)
    · obtain ⟨rfl, ht⟩ := Prod.mk.inj h
      have ht1 : t = 1 := Subtype.ext ht.symm
      subst ht1
      exact ⟨β.perm j, (β.perm j).2, (β.strand j).target⟩
    · obtain ⟨rfl, ht⟩ := Prod.mk.inj h
      have hb : |s - 1 / 2| = 1 / 2 := by linarith [abs_sub_half_le hs]
      rcases eq_zero_or_eq_one_of_abs hb with rfl | rfl
      · exact ⟨2 * i, by omega, by simp⟩
      · exact ⟨2 * i + 1, by omega, by simp⟩
    · obtain ⟨-, ht⟩ := Prod.mk.inj h
      exfalso
      linarith [abs_sub_half_le hs]
  · rintro ⟨j, hj, rfl⟩
    exact top_peg_mem β j hj
  · rw [mem_platClosure] at hp
    rcases hp with ((⟨j, t, h⟩ | ⟨i, s, hi, hs, h⟩) | ⟨i, s, hi, hs, h⟩)
    · obtain ⟨rfl, ht⟩ := Prod.mk.inj h
      have ht0 : t = 0 := Subtype.ext ht.symm
      subst ht0
      exact ⟨j, j.2, (β.strand j).source⟩
    · obtain ⟨-, ht⟩ := Prod.mk.inj h
      exfalso
      linarith [abs_sub_half_le hs]
    · obtain ⟨rfl, ht⟩ := Prod.mk.inj h
      have hb : |s - 1 / 2| = 1 / 2 := by linarith [abs_sub_half_le hs]
      rcases eq_zero_or_eq_one_of_abs hb with rfl | rfl
      · exact ⟨2 * i, by omega, by simp⟩
      · exact ⟨2 * i + 1, by omega, by simp⟩
  · rintro ⟨j, hj, rfl⟩
    exact bottom_peg_mem β j hj

/-- For every pair `i < n` the apex `((2i + 1/2, 0), 3/2)` of its tent and the low
point `((2i + 1/2, 0), −1/2)` of its cup lie on the plat closure.
See more: Aharonov–Jones–Landau, A polynomial quantum algorithm for approximating the Jones
polynomial, Definition 2.7 (p. 8).
Catalogue: qt-con-plat-closure-of-a-braid. -/
theorem apex_and_low_point_mem_platClosure {n : ℕ} (β : GeometricBraid (2 * n)) (i : ℕ) :
    i < n →
      ((2 * (i : ℝ) + 1 / 2, (0 : ℝ)), (3 / 2 : ℝ)) ∈ GeometricBraid.platClosure β ∧
      ((2 * (i : ℝ) + 1 / 2, (0 : ℝ)), (-1 / 2 : ℝ)) ∈ GeometricBraid.platClosure β := by
  intro hi
  have hs : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  refine ⟨(mem_platClosure β _).2 (Or.inl (Or.inr ⟨i, 1 / 2, hi, hs, ?_⟩)),
    (mem_platClosure β _).2 (Or.inr ⟨i, 1 / 2, hi, hs, ?_⟩)⟩ <;> norm_num

/-- On four strands there is no tent over the pegs `1` and `2`: the point
`((3/2, 0), 3/2)` is not on the plat closure of any braid.
See more: Aharonov–Jones–Landau, A polynomial quantum algorithm for approximating the Jones
polynomial, Definition 2.7 (p. 8).
Catalogue: qt-con-plat-closure-of-a-braid. -/
theorem between_pairs_apex_not_mem_platClosure (β : GeometricBraid (2 * 2)) :
    (((3 / 2 : ℝ), (0 : ℝ)), (3 / 2 : ℝ)) ∉ GeometricBraid.platClosure β := by
  rw [mem_platClosure]
  rintro ((⟨j, t, h⟩ | ⟨i, s, hi, hs, h⟩) | ⟨i, s, hi, hs, h⟩)
  · obtain ⟨-, ht⟩ := Prod.mk.inj h
    linarith [unitInterval.le_one t]
  · obtain ⟨h1, hh⟩ := Prod.mk.inj h
    obtain ⟨hx, -⟩ := Prod.mk.inj h1
    have habs : |s - 1 / 2| = 0 := by linarith [abs_nonneg (s - 1 / 2)]
    have hs' : s = 1 / 2 := by rw [abs_eq_zero] at habs; linarith
    subst hs'
    have h2 : ((2 * i : ℕ) : ℝ) = ((1 : ℕ) : ℝ) := by push_cast; linarith
    have := Nat.cast_injective h2
    omega
  · obtain ⟨-, hh⟩ := Prod.mk.inj h
    linarith [abs_sub_half_le hs]

/-- The arcs are not turned into the braid: the point `((1/2, 0), 1/2)`, between the
bars, is not on the plat closure of the trivial braid on two strands.
See more: Aharonov–Jones–Landau, A polynomial quantum algorithm for approximating the Jones
polynomial, Definition 2.7 (p. 8).
Catalogue: qt-con-plat-closure-of-a-braid. -/
theorem half_not_mem_platClosure_refl_two :
    (((1 / 2 : ℝ), (0 : ℝ)), (1 / 2 : ℝ)) ∉
      GeometricBraid.platClosure (n := 1) (GeometricBraid.refl 2) := by
  rw [mem_platClosure]
  rintro ((⟨j, t, h⟩ | ⟨i, s, hi, hs, h⟩) | ⟨i, s, hi, hs, h⟩)
  · obtain ⟨h1, -⟩ := Prod.mk.inj h
    have hx : (1 / 2 : ℝ) = ((j : ℕ) : ℝ) := congrArg Prod.fst h1
    have h2 : ((2 * (j : ℕ) : ℕ) : ℝ) = ((1 : ℕ) : ℝ) := by push_cast; linarith
    have := Nat.cast_injective h2
    omega
  · obtain ⟨-, hh⟩ := Prod.mk.inj h
    linarith [abs_sub_half_le hs]
  · obtain ⟨-, hh⟩ := Prod.mk.inj h
    linarith [abs_sub_half_le hs]

/-- The plat closure of the trivial braid on two strands, one circle, is connected.
See more: Aharonov–Jones–Landau, A polynomial quantum algorithm for approximating the Jones
polynomial, Definition 2.7 (p. 8).
Catalogue: qt-con-plat-closure-of-a-braid. -/
theorem isConnected_platClosure_refl_two :
    IsConnected (GeometricBraid.platClosure (n := 1) (GeometricBraid.refl 2)) := by
  have c1 := chain_union (isConnected_strandArc (GeometricBraid.refl 2) 0)
    (isConnected_topTent 0)
    (top_mem_strandArc _ 0 (x := 0) ((fin_cast_eq _ 0 rfl).trans (by norm_num)))
    (left_mem_topTent 0 (x := 0) (by norm_num))
  have c2 := chain_union c1 (isConnected_strandArc (GeometricBraid.refl 2) 1)
    (Set.mem_union_right _ (right_mem_topTent 0 (x := 1) (by norm_num)))
    (top_mem_strandArc _ 1 (x := 1) ((fin_cast_eq _ 1 rfl).trans (by norm_num)))
  have c3 := chain_union c2 (isConnected_bottomCup 0)
    (Set.mem_union_right _
      (bottom_mem_strandArc _ 1 (x := 1) ((fin_cast_eq _ 1 rfl).trans (by norm_num))))
    (right_mem_bottomCup 0 (x := 1) (by norm_num))
  convert c3 using 1
  refine Set.Subset.antisymm ?_ ?_
  · intro p hp
    rw [mem_platClosure] at hp
    rcases hp with ((⟨⟨k, hk⟩, t, rfl⟩ | ⟨i, s, hi, hs, rfl⟩) | ⟨i, s, hi, hs, rfl⟩)
    · have hA : ((GeometricBraid.refl 2).strand ⟨k, hk⟩ t, (t : ℝ)) ∈
          strandArc (GeometricBraid.refl 2) ⟨k, hk⟩ := ⟨t, rfl⟩
      have hk' : k = 0 ∨ k = 1 := by omega
      rcases hk' with rfl | rfl
      · exact Set.mem_union_left _ (Set.mem_union_left _ (Set.mem_union_left _ hA))
      · exact Set.mem_union_left _ (Set.mem_union_right _ hA)
    · have hT : ((2 * (i : ℝ) + s, (0 : ℝ)), 1 + (1 / 2 - |s - 1 / 2|)) ∈ topTent i :=
        ⟨s, hs, rfl⟩
      obtain rfl : i = 0 := by omega
      exact Set.mem_union_left _ (Set.mem_union_left _ (Set.mem_union_right _ hT))
    · have hC : ((2 * (i : ℝ) + s, (0 : ℝ)), -(1 / 2 - |s - 1 / 2|)) ∈ bottomCup i :=
        ⟨s, hs, rfl⟩
      obtain rfl : i = 0 := by omega
      exact Set.mem_union_right _ hC
  · refine Set.union_subset (Set.union_subset (Set.union_subset ?_ ?_) ?_) ?_
    · exact strandArc_subset (n := 1) _ _
    · exact topTent_subset (n := 1) _ (by norm_num)
    · exact strandArc_subset (n := 1) _ _
    · exact bottomCup_subset (n := 1) _ (by norm_num)

/-- The plat closure of the trivial braid on four strands, two circles, is not
connected.
See more: Aharonov–Jones–Landau, A polynomial quantum algorithm for approximating the Jones
polynomial, Definition 2.7 (p. 8).
Catalogue: qt-con-plat-closure-of-a-braid. -/
theorem not_isConnected_platClosure_refl_four :
    ¬ IsConnected (GeometricBraid.platClosure (n := 2) (GeometricBraid.refl 4)) :=
  fun h => not_isPreconnected_refl_four h.isPreconnected

/-- The plat closure of the single letter `generator 1 true` on four strands is
connected (under nested pairs it would fall into two pieces).
See more: Aharonov–Jones–Landau, A polynomial quantum algorithm for approximating the Jones
polynomial, Definition 2.7 (p. 8).
Catalogue: qt-con-plat-closure-of-a-braid. -/
theorem isConnected_platClosure_generator :
    IsConnected (GeometricBraid.platClosure (n := 2)
      (GeometricBraid.generator (n := 4) ⟨1, by decide⟩ true)) :=
  isConnected_platClosure_swap _ generator_perm

/-- Strictly between the bars the plat closure is exactly the strands.
See more: Aharonov–Jones–Landau, A polynomial quantum algorithm for approximating the Jones
polynomial, Definition 2.7 (p. 8).
Catalogue: qt-con-plat-closure-of-a-braid. -/
theorem mem_platClosure_between_bars_iff {n : ℕ} (β : GeometricBraid (2 * n)) (q : ℝ × ℝ)
    (t : unitInterval) : 0 < (t : ℝ) → (t : ℝ) < 1 →
      ((q, (t : ℝ)) ∈ GeometricBraid.platClosure β ↔
        ∃ j : Fin (2 * n), q = β.strand j t) := by
  intro h0 h1
  rw [mem_platClosure]
  constructor
  · rintro ((⟨j, t', h⟩ | ⟨i, s, -, hs, h⟩) | ⟨i, s, -, hs, h⟩)
    · obtain ⟨hq, ht⟩ := Prod.mk.inj h
      have e : t' = t := Subtype.ext ht.symm
      subst e
      exact ⟨j, hq⟩
    · obtain ⟨-, ht⟩ := Prod.mk.inj h
      linarith [abs_sub_half_le hs]
    · obtain ⟨-, ht⟩ := Prod.mk.inj h
      linarith [abs_sub_half_le hs]
  · rintro ⟨j, rfl⟩
    exact Or.inl (Or.inl ⟨j, t, rfl⟩)

/-- Every point of the tent and of the cup of every pair `i < n` lies on the plat
closure.
See more: Aharonov–Jones–Landau, A polynomial quantum algorithm for approximating the Jones
polynomial, Definition 2.7 (p. 8).
Catalogue: qt-con-plat-closure-of-a-braid. -/
theorem tent_and_cup_mem_platClosure {n : ℕ} (β : GeometricBraid (2 * n)) (i : ℕ) (x : ℝ) :
    i < n → 2 * (i : ℝ) ≤ x → x ≤ 2 * (i : ℝ) + 1 →
      ((x, (0 : ℝ)), 1 + (1 / 2 - |x - 2 * (i : ℝ) - 1 / 2|)) ∈
          GeometricBraid.platClosure β ∧
        ((x, (0 : ℝ)), -(1 / 2 - |x - 2 * (i : ℝ) - 1 / 2|)) ∈
          GeometricBraid.platClosure β := by
  intro hi h1 h2
  have hs : x - 2 * (i : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hx : 2 * (i : ℝ) + (x - 2 * (i : ℝ)) = x := by ring
  refine ⟨(mem_platClosure β _).2 (Or.inl (Or.inr ⟨i, x - 2 * i, hi, hs, ?_⟩)),
    (mem_platClosure β _).2 (Or.inr ⟨i, x - 2 * i, hi, hs, ?_⟩)⟩ <;> rw [hx]

end GeometricBraid.PlatClosureSanity
