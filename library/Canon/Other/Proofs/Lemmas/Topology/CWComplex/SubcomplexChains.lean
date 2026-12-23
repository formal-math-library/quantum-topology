import Canon.Other.Proofs.Lemmas.Topology.CWComplex.Subtype
import Mathlib.Algebra.BigOperators.Finprod

/-!
# Cellular chains with integral coefficients in a subcomplex

Combinations of the cells of a finite CW complex, taken modulo boundaries in their skeleton and
chains of the skeleton below, determine their coefficients. The incidence numbers of the cells are
defined by this, and the chains of a subcomplex only involve its cells.
-/

noncomputable section

open Metric Set Topology

namespace Canon

variable {X : Type} [TopologicalSpace X] [T2Space X] [CWComplex (univ : Set X)]
  [RelCWComplex.Finite (univ : Set X)] {n : ℕ}

/-- The singular chain of an integral combination of cells. -/
def cellSum (v : Cell X n → ℤ) : singularChains X n :=
  ∑ᶠ a, v a • SingularSimplex.toChain ((cellMap n a).comp (simplexToCube n))

/-- Two chains are congruent when they differ by a boundary in the skeleton of their degree and a
chain of the skeleton below. -/
def CellCongr (z z' : singularChains X n) : Prop :=
  ∃ w ∈ chainsWithin (RelCWComplex.skeletonLT (univ : Set X) (n + 1 : ℕ) : Set X) (n + 1),
    z - z' - singularBoundary X n w ∈
      chainsWithin (RelCWComplex.skeletonLT (univ : Set X) (n : ℕ) : Set X) n

omit [T2Space X] in
/-- The combination of cells is additive in the coefficients. -/
theorem cellSum_add (v v' : Cell X n → ℤ) : cellSum (v + v') = cellSum v + cellSum v' := by
  have := finite_cell (X := X) n
  simp only [cellSum, Pi.add_apply, add_zsmul]
  exact finsum_add_distrib (Set.toFinite _) (Set.toFinite _)

omit [T2Space X] [RelCWComplex.Finite (univ : Set X)] in
/-- The combination of cells with zero coefficients is zero. -/
@[simp]
theorem cellSum_zero : cellSum (0 : Cell X n → ℤ) = 0 := by
  simp [cellSum]

omit [T2Space X] in
/-- The combination of cells is compatible with sums of coefficient vectors. -/
theorem cellSum_sum {ι : Type*} (s : Finset ι) (v : ι → Cell X n → ℤ) :
    cellSum (∑ i ∈ s, v i) = ∑ i ∈ s, cellSum (v i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, cellSum_add, ih]

omit [T2Space X] in
/-- The combination of cells is compatible with multiples. -/
theorem cellSum_smul (m : ℤ) (v : Cell X n → ℤ) : cellSum (m • v) = m • cellSum v := by
  have := finite_cell (X := X) n
  have := Fintype.ofFinite (Cell X n)
  simp only [cellSum, finsum_eq_sum_of_fintype, Pi.smul_apply, smul_eq_mul, mul_zsmul]
  exact (map_sum (zsmulAddGroupHom (α := singularChains X n) m) _ _).symm

omit [T2Space X] [RelCWComplex.Finite (univ : Set X)] in
/-- A combination of cells is one of a single cell when all other coefficients vanish. -/
theorem cellSum_eq_single {v : Cell X n → ℤ} (a : Cell X n) (h : ∀ b, b ≠ a → v b = 0) :
    cellSum v = v a • SingularSimplex.toChain ((cellMap n a).comp (simplexToCube n)) :=
  finsum_eq_single _ a fun b hb ↦ by rw [h b hb, zero_zsmul]

omit [RelCWComplex.Finite (univ : Set X)] in
/-- A combination of cells of a subcomplex is a chain of that subcomplex and of the skeleton. -/
theorem cellSum_mem {E : RelCWComplex.Subcomplex (univ : Set X)} {v : Cell X n → ℤ}
    (hv : ∀ a, a ∉ E.I n → v a = 0) :
    cellSum v ∈ chainsWithin (RelCWComplex.skeletonLT (E : Set X) (n + 1 : ℕ) : Set X) n := by
  refine finsum_induction (p := (· ∈ chainsWithin _ n)) (zero_mem _)
    (fun _ _ ↦ add_mem) fun a ↦ ?_
  by_cases ha : a ∈ E.I n
  · refine zsmul_mem (toChain_mem_chainsOf ?_) _
    rintro _ ⟨t, rfl⟩
    rw [coe_skeletonLT_subcomplex]
    exact ⟨RelCWComplex.Subcomplex.closedCell_subset_of_mem E ha ⟨_, (simplexToCube n t).2, rfl⟩,
      range_cellMap_subset a ⟨_, rfl⟩⟩
  · rw [hv a ha, zero_zsmul]
    exact zero_mem _

namespace CellCongr

omit [RelCWComplex.Finite (univ : Set X)] in
/-- Congruence of chains is reflexive. -/
theorem refl (z : singularChains X n) : CellCongr z z :=
  ⟨0, zero_mem _, by simp⟩

omit [RelCWComplex.Finite (univ : Set X)] in
/-- Equal chains are congruent. -/
theorem of_eq {z z' : singularChains X n} (h : z = z') : CellCongr z z' :=
  h ▸ refl z

omit [RelCWComplex.Finite (univ : Set X)] in
/-- Congruence of chains is symmetric. -/
theorem symm {z z' : singularChains X n} (h : CellCongr z z') : CellCongr z' z := by
  obtain ⟨w, hw, h⟩ := h
  refine ⟨-w, neg_mem hw, ?_⟩
  convert neg_mem h using 1
  rw [map_neg]
  abel

omit [RelCWComplex.Finite (univ : Set X)] in
/-- Congruence of chains is transitive. -/
theorem trans {z z' z'' : singularChains X n} (h : CellCongr z z') (h' : CellCongr z' z'') :
    CellCongr z z'' := by
  obtain ⟨w, hw, h⟩ := h
  obtain ⟨w', hw', h'⟩ := h'
  refine ⟨w + w', add_mem hw hw', ?_⟩
  convert add_mem h h' using 1
  rw [map_add]
  abel

omit [RelCWComplex.Finite (univ : Set X)] in
/-- Congruence of chains respects sums. -/
theorem add {z z' u u' : singularChains X n} (h : CellCongr z z') (h' : CellCongr u u') :
    CellCongr (z + u) (z' + u') := by
  obtain ⟨w, hw, h⟩ := h
  obtain ⟨w', hw', h'⟩ := h'
  refine ⟨w + w', add_mem hw hw', ?_⟩
  convert add_mem h h' using 1
  rw [map_add]
  abel

omit [RelCWComplex.Finite (univ : Set X)] in
/-- Congruence of chains respects multiples. -/
theorem zsmul (m : ℤ) {z z' : singularChains X n} (h : CellCongr z z') :
    CellCongr (m • z) (m • z') := by
  obtain ⟨w, hw, h⟩ := h
  refine ⟨m • w, zsmul_mem hw m, ?_⟩
  convert zsmul_mem h m using 1
  rw [map_zsmul, zsmul_sub, zsmul_sub]

omit [RelCWComplex.Finite (univ : Set X)] in
/-- Congruence of chains respects finite sums. -/
theorem sum {ι : Type*} (s : Finset ι) {z z' : ι → singularChains X n}
    (h : ∀ i ∈ s, CellCongr (z i) (z' i)) : CellCongr (∑ i ∈ s, z i) (∑ i ∈ s, z' i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [refl]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self i s)).add (ih fun j hj ↦ h j (Finset.mem_insert_of_mem hj))

omit [RelCWComplex.Finite (univ : Set X)] in
/-- Congruent chains have congruent boundaries. -/
theorem boundary {z z' : singularChains X (n + 1)} (h : CellCongr z z') :
    CellCongr (singularBoundary X n z) (singularBoundary X n z') := by
  obtain ⟨w, hw, h⟩ := h
  refine ⟨z - z' - singularBoundary X (n + 1) w, h, ?_⟩
  rw [map_sub (singularBoundary X n), map_sub (singularBoundary X n), singularBoundary_boundary,
    sub_zero, sub_self]
  exact zero_mem _

omit [RelCWComplex.Finite (univ : Set X)] in
/-- A chain of the skeleton below its degree is congruent to zero. -/
theorem of_mem {z : singularChains X n}
    (h : z ∈ chainsWithin (RelCWComplex.skeletonLT (univ : Set X) (n : ℕ) : Set X) n) :
    CellCongr z 0 :=
  ⟨0, zero_mem _, by simpa using h⟩

/-- Congruent combinations of cells have equal coefficients. -/
theorem eq {v v' : Cell X n → ℤ} (h : CellCongr (cellSum v) (cellSum v')) : v = v' := by
  have := finite_cell (X := X) n
  have := Fintype.ofFinite (Cell X n)
  obtain ⟨w, hw, h⟩ := h
  refine sub_eq_zero.1 (eq_zero_of_sum_cells_mem (v - v') hw ?_)
  convert h using 2
  simp only [cellSum, finsum_eq_sum_of_fintype, Pi.sub_apply, sub_zsmul]
  exact (Finset.sum_congr rfl fun _ _ ↦ (sub_eq_add_neg _ _).symm).trans
    (Finset.sum_sub_distrib _ _)

end CellCongr

/-- In a subcomplex, a chain in the skeleton of its degree with boundary in the skeleton below is
congruent to a combination of the cells of the subcomplex. -/
theorem exists_cellCongr_subcomplex (E : RelCWComplex.Subcomplex (univ : Set X))
    {z : singularChains X n}
    (hz : z ∈ chainsWithin (RelCWComplex.skeletonLT (E : Set X) (n + 1 : ℕ) : Set X) n)
    (hd : (singularChainComplex X).d n (n - 1) z ∈
      chainsWithin (RelCWComplex.skeletonLT (E : Set X) (n : ℕ) : Set X) (n - 1)) :
    ∃ v : Cell X n → ℤ, (∀ a, a ∉ E.I n → v a = 0) ∧
      ∃ w ∈ chainsWithin (RelCWComplex.skeletonLT (E : Set X) (n + 1 : ℕ) : Set X) (n + 1),
        z - cellSum v - singularBoundary X n w ∈
          chainsWithin (RelCWComplex.skeletonLT (E : Set X) (n : ℕ) : Set X) n := by
  classical
  have := finite_cell (X := X) n
  have : Fintype (RelCWComplex.cell (E : Set X) n) :=
    Fintype.ofFinite {a : Cell X n // a ∈ E.I n}
  obtain ⟨m, w, hw, h⟩ := exists_sub_sum_cellSimplexWithin_mem (C := (E : Set X)) hz hd
  refine ⟨fun a ↦ if ha : a ∈ E.I n then m ⟨a, ha⟩ else 0, fun a ha ↦ dif_neg ha, w, hw, ?_⟩
  convert h using 3
  have := Fintype.ofFinite (Cell X n)
  rw [cellSum, finsum_eq_sum_of_fintype,
    ← Finset.sum_subset (Finset.subset_univ (Finset.univ.filter (· ∈ E.I n))) fun a _ ha ↦ by
      rw [dif_neg (by simpa using ha), zero_zsmul]]
  refine (Finset.sum_bij' (fun (a : RelCWComplex.cell (E : Set X) n) _ ↦ a.1)
    (fun a ha ↦ ⟨a, (Finset.mem_filter.1 ha).2⟩) (fun a _ ↦ by simp [a.2])
    (fun a _ ↦ Finset.mem_univ _) (fun a _ ↦ rfl) (fun a _ ↦ rfl) fun a _ ↦ ?_).symm
  rw [dif_pos a.2]
  rfl

omit [RelCWComplex.Finite (univ : Set X)] in
/-- The skeleta of a subcomplex lie in those of the complex. -/
theorem chainsWithin_skeletonLT_le (E : RelCWComplex.Subcomplex (univ : Set X)) (k : ℕ) :
    chainsWithin (RelCWComplex.skeletonLT (E : Set X) (k : ℕ) : Set X) n ≤
      chainsWithin (RelCWComplex.skeletonLT (univ : Set X) (k : ℕ) : Set X) n :=
  chainsWithin_mono (by rw [coe_skeletonLT_subcomplex]; exact inter_subset_right)

omit [RelCWComplex.Finite (univ : Set X)] in
/-- A chain in a subcomplex and in a skeleton is a chain of the skeleton of the subcomplex. -/
theorem mem_chainsWithin_skeletonLT (E : RelCWComplex.Subcomplex (univ : Set X)) {k : ℕ}
    {z : singularChains X n} (hE : z ∈ chainsWithin (E : Set X) n)
    (hk : z ∈ chainsWithin (RelCWComplex.skeletonLT (univ : Set X) (k : ℕ) : Set X) n) :
    z ∈ chainsWithin (RelCWComplex.skeletonLT (E : Set X) (k : ℕ) : Set X) n := by
  rw [coe_skeletonLT_subcomplex]
  exact mem_chainsWithin_inter hE hk

/-- A boundary of a chain below the skeleton of its degree, lying in a subcomplex, is the
boundary of such a chain in the subcomplex. -/
theorem exists_boundary_eq_in_subcomplex (B : RelCWComplex.Subcomplex (univ : Set X))
    {r : singularChains X (n + 1)}
    (hr : r ∈ chainsWithin (RelCWComplex.skeletonLT (univ : Set X) (n + 1 : ℕ) : Set X) (n + 1))
    (hB : singularBoundary X n r ∈ chainsWithin (B : Set X) n) :
    ∃ β ∈ chainsWithin (RelCWComplex.skeletonLT (B : Set X) (n + 1 : ℕ) : Set X) (n + 1),
      singularBoundary X n β = singularBoundary X n r := by
  have hz := mem_chainsWithin_skeletonLT B hB (singularBoundary_mem_chainsWithin hr)
  obtain ⟨v, -, w, hw, h⟩ := exists_cellCongr_subcomplex B hz (by
    cases n with
    | zero => simp
    | succ n =>
      show singularBoundary X n _ ∈ _
      rw [singularBoundary_boundary]
      exact zero_mem _)
  obtain rfl : v = 0 := CellCongr.eq (v' := 0) <| by
    refine ⟨r - w, sub_mem hr (chainsWithin_skeletonLT_le B _ hw), ?_⟩
    convert neg_mem (chainsWithin_skeletonLT_le B _ h) using 1
    rw [map_sub, cellSum_zero]
    abel
  rw [cellSum_zero, sub_zero] at h
  cases n with
  | zero =>
    rw [Nat.cast_zero, CWComplex.skeletonLT_zero_eq_empty, chainsWithin_empty,
      AddSubgroup.mem_bot, sub_eq_zero] at h
    exact ⟨w, hw, h.symm⟩
  | succ n =>
    obtain ⟨u, hu, hu'⟩ := exists_boundary_eq_of_mem_skeletonLT_within le_rfl h
      (by rw [map_sub, singularBoundary_boundary, singularBoundary_boundary, sub_zero])
    refine ⟨w + u, add_mem hw (chainsWithin_mono
      (RelCWComplex.skeletonLT_mono (Nat.cast_le.2 (n + 1).le_succ)) hu), ?_⟩
    rw [map_add, hu', add_sub_cancel]

omit [RelCWComplex.Finite (univ : Set X)] in
/-- The boundary of the simplex of a cell lies in the skeleton below. -/
theorem singularBoundary_cell_mem (b : Cell X (n + 1)) :
    singularBoundary X n (SingularSimplex.toChain ((cellMap (n + 1) b).comp
      (simplexToCube (n + 1))))
      ∈ chainsWithin (RelCWComplex.skeletonLT (univ : Set X) (n + 1 : ℕ) : Set X) n := by
  rw [← ContinuousMap.comp_id ((cellMap (n + 1) b).comp _), ← pushChain_toChain,
    ← pushChain_singularBoundary]
  refine pushChain_mem_chainsWithin _ ?_ (singularBoundary_id_mem_simplexFrontier n)
  rintro t ⟨i, hi⟩
  exact cellMap_mem_skeletonLT_of_norm_eq b (norm_simplexToCube_of_eq_zero t hi)

/-- The boundary of a cell is congruent to a combination of the cells of lower dimension of a
subcomplex that contains it. -/
theorem exists_cellCongr_boundary (E : RelCWComplex.Subcomplex (univ : Set X)) {b : Cell X (n + 1)}
    (hb : b ∈ E.I (n + 1)) :
    ∃ v : Cell X n → ℤ, (∀ a, a ∉ E.I n → v a = 0) ∧ CellCongr
      (singularBoundary X n
        (SingularSimplex.toChain ((cellMap (n + 1) b).comp (simplexToCube (n + 1)))))
          (cellSum v) := by
  have hmem : SingularSimplex.toChain ((cellMap (n + 1) b).comp (simplexToCube (n + 1))) ∈
      chainsWithin (E : Set X) (n + 1) := toChain_mem_chainsOf <| by
    rintro _ ⟨t, rfl⟩
    exact RelCWComplex.Subcomplex.closedCell_subset_of_mem E hb ⟨_, (simplexToCube _ t).2, rfl⟩
  obtain ⟨v, hv, w, hw, h⟩ := exists_cellCongr_subcomplex E
    (mem_chainsWithin_skeletonLT E (singularBoundary_mem_chainsWithin hmem)
      (singularBoundary_cell_mem b)) (by
    cases n with
    | zero => simp
    | succ n =>
      show singularBoundary X n _ ∈ _
      rw [singularBoundary_boundary]
      exact zero_mem _)
  exact ⟨v, hv, w, chainsWithin_skeletonLT_le E _ hw, chainsWithin_skeletonLT_le E _ h⟩

/-- The coefficients of the boundary of a cell among the cells of one dimension less. -/
def cellIncidence (b : Cell X (n + 1)) : Cell X n → ℤ :=
  (exists_cellCongr_boundary (RelCWComplex.skeletonLT (univ : Set X) (n + 2 : ℕ)) (b := b)
    (by rw [RelCWComplex.skeletonLT_I]; exact (Nat.cast_lt (α := ℕ∞)).2 (n + 1).lt_succ_self)).choose

/-- The boundary of a cell is congruent to its incidence combination. -/
theorem cellCongr_cellIncidence (b : Cell X (n + 1)) :
    CellCongr (singularBoundary X n
      (SingularSimplex.toChain ((cellMap (n + 1) b).comp (simplexToCube (n + 1)))))
      (cellSum (cellIncidence b)) :=
  (exists_cellCongr_boundary (RelCWComplex.skeletonLT (univ : Set X) (n + 2 : ℕ)) (b := b)
    (by rw [RelCWComplex.skeletonLT_I]; exact (Nat.cast_lt (α := ℕ∞)).2 (n + 1).lt_succ_self)).choose_spec.2

/-- A cell of a subcomplex is incident to cells of the subcomplex alone. -/
theorem cellIncidence_eq_zero (E : RelCWComplex.Subcomplex (univ : Set X)) {b : Cell X (n + 1)}
    (hb : b ∈ E.I (n + 1)) {a : Cell X n} (ha : a ∉ E.I n) : cellIncidence b a = 0 := by
  obtain ⟨v, hv, h⟩ := exists_cellCongr_boundary E hb
  rw [((cellCongr_cellIncidence b).symm.trans h).eq]
  exact hv a ha

/-- The boundary of a combination of cells is congruent to the combination of their incidences. -/
theorem cellCongr_boundary_cellSum [Fintype (Cell X (n + 1))] (u : Cell X (n + 1) → ℤ) :
    CellCongr (singularBoundary X n (cellSum u)) (cellSum (∑ b, u b • cellIncidence b)) := by
  rw [cellSum_sum, cellSum, finsum_eq_sum_of_fintype, map_sum]
  refine CellCongr.sum _ fun b _ ↦ ?_
  rw [map_zsmul, cellSum_smul]
  exact (cellCongr_cellIncidence b).zsmul _

end Canon
