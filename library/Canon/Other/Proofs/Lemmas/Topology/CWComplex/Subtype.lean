import Canon.Other.Proofs.Lemmas.Topology.CWComplex.CellularChains
import Mathlib.Topology.CWComplex.Classical.Subcomplex

/-!
# A CW complex as a space in its own right

A CW structure on a subset of a space gives one on the subtype, with the same cells. Through it
the lemmas on cellular chains apply inside a finite subcomplex: a chain there is pushed down the
skeleta, and cycles of high degree bound, without leaving the subcomplex.
-/

noncomputable section

open Metric Set Topology

namespace Canon

variable {X : Type} [TopologicalSpace X]

open scoped Classical in
/-- The CW structure on the subtype of a CW complex in a space, with the same cells. -/
@[instance_reducible]
def cwComplexSubtype (C : Set X) [CWComplex C] [T2Space X] : CWComplex (univ : Set C) where
  cell n := RelCWComplex.cell C n
  map n i :=
    { toFun := fun v ↦ if h : RelCWComplex.map (C := C) n i v ∈ C then ⟨_, h⟩ else
        ⟨RelCWComplex.map (C := C) n i 0, RelCWComplex.closedCell_subset_complex n i
          (RelCWComplex.map_zero_mem_closedCell n i)⟩
      invFun := fun y ↦ (RelCWComplex.map (C := C) n i).symm y
      source := ball 0 1
      target := Subtype.val ⁻¹' RelCWComplex.openCell (C := C) n i
      map_source' := fun v hv ↦ by
        have h := RelCWComplex.closedCell_subset_complex n i
          (RelCWComplex.openCell_subset_closedCell n i ⟨v, hv, rfl⟩)
        rw [dif_pos h]
        exact ⟨v, hv, rfl⟩
      map_target' := fun y ⟨v, hv, hvy⟩ ↦ by
        rw [← hvy, (RelCWComplex.map n i).left_inv (by rwa [RelCWComplex.source_eq])]
        exact hv
      left_inv' := fun v hv ↦ by
        have h := RelCWComplex.closedCell_subset_complex n i
          (RelCWComplex.openCell_subset_closedCell n i ⟨v, hv, rfl⟩)
        rw [dif_pos h]
        exact (RelCWComplex.map n i).left_inv (by rwa [RelCWComplex.source_eq])
      right_inv' := fun y ⟨v, hv, hvy⟩ ↦ by
        have e : RelCWComplex.map (C := C) n i ((RelCWComplex.map (C := C) n i).symm y) = y := by
          rw [← hvy, (RelCWComplex.map n i).left_inv (by rwa [RelCWComplex.source_eq])]
        rw [dif_pos (e.symm ▸ y.2)]
        exact Subtype.ext e }
  source_eq _ _ := rfl
  continuousOn n i := by
    refine IsInducing.subtypeVal.continuousOn_iff.2
      ((RelCWComplex.continuousOn (C := C) n i).congr fun v hv ↦ ?_)
    show Subtype.val (dite _ _ _) = _
    rw [dif_pos (RelCWComplex.closedCell_subset_complex n i ⟨v, hv, rfl⟩)]
  continuousOn_symm n i :=
    (RelCWComplex.continuousOn_symm (C := C) n i).comp continuous_subtype_val.continuousOn
      fun y ⟨v, hv, hvy⟩ ↦ by
        rw [← hvy]
        exact (RelCWComplex.map n i).map_source (by rwa [RelCWComplex.source_eq])
  pairwiseDisjoint' := by
    intro a _ b _ hab
    refine disjoint_left.2 fun y hya hyb ↦
      (disjoint_left.1 (RelCWComplex.disjoint_openCell_of_ne (C := C) hab)) (a := (y : X)) ?_ ?_
    · obtain ⟨v, hv, rfl⟩ := hya
      refine ⟨v, hv, ?_⟩
      show _ = Subtype.val (dite _ _ _)
      rw [dif_pos (RelCWComplex.closedCell_subset_complex _ _
        (RelCWComplex.openCell_subset_closedCell _ _ ⟨v, hv, rfl⟩))]
    · obtain ⟨v, hv, rfl⟩ := hyb
      refine ⟨v, hv, ?_⟩
      show _ = Subtype.val (dite _ _ _)
      rw [dif_pos (RelCWComplex.closedCell_subset_complex _ _
        (RelCWComplex.openCell_subset_closedCell _ _ ⟨v, hv, rfl⟩))]
  mapsTo' n i := by
    obtain ⟨I, hI⟩ := CWComplex.cellFrontier_subset_finite_closedCell (C := C) n i
    refine ⟨I, fun v hv ↦ ?_⟩
    obtain ⟨m, hm, j, hj, w, hw, hwv⟩ : ∃ m, m < n ∧ ∃ j ∈ I m,
        RelCWComplex.map (C := C) n i v ∈ RelCWComplex.closedCell m j := by
      simpa using hI ⟨v, hv, rfl⟩
    simp only [mem_iUnion]
    refine ⟨m, hm, j, hj, w, hw, Subtype.ext ?_⟩
    show Subtype.val (dite _ _ _) = Subtype.val (dite _ _ _)
    rw [dif_pos (RelCWComplex.closedCell_subset_complex m j ⟨w, hw, rfl⟩),
      dif_pos (RelCWComplex.closedCell_subset_complex n i ⟨v, sphere_subset_closedBall hv, rfl⟩)]
    exact hwv
  closed' A _ h := by
    have hA : IsClosed (Subtype.val '' A) := by
      rw [CWComplex.closed C _ (by rintro _ ⟨y, -, rfl⟩; exact y.2)]
      intro n j
      have e : Subtype.val '' A ∩ RelCWComplex.closedCell (C := C) n j =
          Subtype.val '' (A ∩ Subtype.val ⁻¹' RelCWComplex.closedCell (C := C) n j) :=
        (image_inter_preimage _ _ _).symm
      rw [e]
      refine (IsCompact.image ?_ continuous_subtype_val).isClosed
      have hc := (isCompact_closedBall (0 : Fin n → ℝ) 1).image_of_continuousOn
        (RelCWComplex.continuousOn (C := C) n j)
      have hK : IsCompact (Subtype.val ⁻¹' RelCWComplex.closedCell (C := C) n j : Set C) :=
        Subtype.isCompact_iff.2 (by
          rwa [Subtype.image_preimage_coe, inter_eq_right.2
            (RelCWComplex.closedCell_subset_complex n j)])
      refine hK.of_isClosed_subset ?_ inter_subset_right
      convert h n j using 2
      ext y
      constructor
      · rintro ⟨w, hw, hwy⟩
        refine ⟨w, hw, Subtype.ext ?_⟩
        show Subtype.val (dite _ _ _) = _
        rw [dif_pos (RelCWComplex.closedCell_subset_complex n j ⟨w, hw, rfl⟩)]
        exact hwy
      · rintro ⟨w, hw, rfl⟩
        refine ⟨w, hw, ?_⟩
        show _ = Subtype.val (dite _ _ _)
        rw [dif_pos (RelCWComplex.closedCell_subset_complex n j ⟨w, hw, rfl⟩)]
    exact (preimage_image_eq A Subtype.val_injective) ▸ hA.preimage continuous_subtype_val
  union' := by
    refine eq_univ_of_forall fun y ↦ ?_
    have hy : (y : X) ∈ ⋃ (n : ℕ) (j : RelCWComplex.cell C n), RelCWComplex.closedCell n j := by
      rw [CWComplex.union]
      exact y.2
    simp only [mem_iUnion] at hy ⊢
    obtain ⟨n, j, w, hw, hwy⟩ := hy
    refine ⟨n, j, w, hw, Subtype.ext ?_⟩
    show Subtype.val (dite _ _ _) = _
    rw [dif_pos (RelCWComplex.closedCell_subset_complex n j ⟨w, hw, rfl⟩)]
    exact hwy

section Chains

variable [T2Space X] (C : Set X) [CWComplex C]

/-- A finite CW complex in a space is finite as a space of its own. -/
theorem finite_cwComplexSubtype [RelCWComplex.Finite C] :
    letI := cwComplexSubtype C
    RelCWComplex.Finite (univ : Set C) :=
  letI := cwComplexSubtype C
  RelCWComplex.finite_of_finite_cells
    (RelCWComplex.finite_cells_of_finite (C := C) : _root_.Finite (Σ n, RelCWComplex.cell C n))

/-- The singular simplex of a cell of a CW complex in a space, as a simplex of the space. -/
def cellSimplexWithin {n : ℕ} (a : RelCWComplex.cell C n) : SingularSimplex X n :=
  ⟨fun t ↦ RelCWComplex.map (C := C) n a (simplexToCube n t),
    (RelCWComplex.continuousOn (C := C) n a).comp_continuous
      (continuous_subtype_val.comp (simplexToCube n).continuous) fun t ↦ (simplexToCube n t).2⟩

/-- The skeleta of the space of a CW complex are the traces of its skeleta. -/
theorem skeletonLT_cwComplexSubtype (k : ℕ∞) :
    letI := cwComplexSubtype C
    (RelCWComplex.skeletonLT (univ : Set C) k : Set C) =
      Subtype.val ⁻¹' (RelCWComplex.skeletonLT C k : Set X) := by
  classical
  let := cwComplexSubtype C
  ext y
  simp only [mem_preimage, SetLike.mem_coe, CWComplex.mem_skeletonLT_iff]
  refine exists_congr fun m ↦ exists_congr fun _ ↦ exists_congr fun j ↦ ?_
  constructor
  · rintro ⟨v, hv, rfl⟩
    refine ⟨v, hv, ?_⟩
    show _ = Subtype.val (dite _ _ _)
    rw [dif_pos (RelCWComplex.closedCell_subset_complex _ _
      (RelCWComplex.openCell_subset_closedCell _ _ ⟨v, hv, rfl⟩))]
  · rintro ⟨v, hv, hvy⟩
    refine ⟨v, hv, Subtype.ext ?_⟩
    show Subtype.val (dite _ _ _) = _
    rw [dif_pos (RelCWComplex.closedCell_subset_complex _ _
      (RelCWComplex.openCell_subset_closedCell _ _ ⟨v, hv, rfl⟩))]
    exact hvy

variable {C} {n k : ℕ}

/-- Restriction takes the chains of a skeleton to those of the same skeleton of the subtype. -/
theorem chainRestriction_mem_skeletonLT {c : singularChains X n}
    (hc : c ∈ chainsWithin (RelCWComplex.skeletonLT C (k : ℕ) : Set X) n) :
    letI := cwComplexSubtype C
    chainRestriction C n c ∈
      chainsWithin (RelCWComplex.skeletonLT (univ : Set C) (k : ℕ) : Set C) n := by
  let := cwComplexSubtype C
  rw [skeletonLT_cwComplexSubtype]
  exact chainRestriction_mem_preimage hc

/-- The inclusion takes the chains of a skeleton of the subtype to those of the same skeleton. -/
theorem pushChain_mem_skeletonLT
    {c : singularChains C n}
    (hc : letI := cwComplexSubtype C
      c ∈ chainsWithin (RelCWComplex.skeletonLT (univ : Set C) (k : ℕ) : Set C) n) :
    pushChain (subtypeInclusion C) n c ∈
      chainsWithin (RelCWComplex.skeletonLT C (k : ℕ) : Set X) n := by
  let := cwComplexSubtype C
  rw [skeletonLT_cwComplexSubtype] at hc
  exact pushChain_mem_chainsWithin _ (fun _ hy ↦ hy) hc

omit [T2Space X] [CWComplex C] in
/-- Restricting to a subset commutes with the boundary on chains lying in it. -/
theorem singularBoundary_chainRestriction {c : singularChains X (n + 1)}
    (hc : c ∈ chainsWithin C (n + 1)) :
    singularBoundary C n (chainRestriction C (n + 1) c) =
      chainRestriction C n (singularBoundary X n c) := by
  conv_rhs => rw [← pushChain_chainRestriction hc, ← pushChain_singularBoundary,
    chainRestriction_pushChain]

/-- Restriction commutes with the differential, in degree zero too. -/
theorem d_chainRestriction {c : singularChains X n} (hc : c ∈ chainsWithin C n) :
    (singularChainComplex C).d n (n - 1) (chainRestriction C n c) =
      chainRestriction C (n - 1) ((singularChainComplex X).d n (n - 1) c) := by
  cases n with
  | zero =>
    rw [(singularChainComplex C).shape _ _ (by simp), (singularChainComplex X).shape _ _ (by simp)]
    simp
  | succ n => exact singularBoundary_chainRestriction hc

variable [RelCWComplex.Finite C]

/-- Inside a finite CW complex in a space, a chain of degree `n` in the skeleton of dimension `n`
with boundary in the skeleton below is a combination of the cells of that complex up to a boundary
and a chain in its skeleton below. -/
theorem exists_sub_sum_cellSimplexWithin_mem [Fintype (RelCWComplex.cell C n)]
    {z : singularChains X n}
    (hz : z ∈ chainsWithin (RelCWComplex.skeletonLT C (n + 1 : ℕ) : Set X) n)
    (hd : (singularChainComplex X).d n (n - 1) z ∈
      chainsWithin (RelCWComplex.skeletonLT C (n : ℕ) : Set X) (n - 1)) :
    ∃ m : RelCWComplex.cell C n → ℤ,
      ∃ w ∈ chainsWithin (RelCWComplex.skeletonLT C (n + 1 : ℕ) : Set X) (n + 1),
        z - ∑ a, m a • (cellSimplexWithin C a).toChain - singularBoundary X n w ∈
          chainsWithin (RelCWComplex.skeletonLT C (n : ℕ) : Set X) n := by
  classical
  let := cwComplexSubtype C
  have := finite_cwComplexSubtype C
  have hzC := chainsWithin_mono (RelCWComplex.skeletonLT C _).subset_complex hz
  let : Fintype (Cell C n) := ‹Fintype (RelCWComplex.cell C n)›
  obtain ⟨m, w, hw, h⟩ := exists_sub_sum_cells_mem (X := C)
    (chainRestriction_mem_skeletonLT hz)
    (by rw [d_chainRestriction hzC]; exact chainRestriction_mem_skeletonLT hd)
  refine ⟨m, pushChain (subtypeInclusion C) (n + 1) w, pushChain_mem_skeletonLT hw, ?_⟩
  have := pushChain_mem_skeletonLT h
  rw [map_sub, map_sub, pushChain_chainRestriction hzC, map_sum, pushChain_singularBoundary]
    at this
  convert this using 3
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [map_zsmul, pushChain_toChain]
  congr 2
  refine ContinuousMap.ext fun t ↦ ?_
  show _ = Subtype.val (dite _ _ _)
  rw [dif_pos (RelCWComplex.closedCell_subset_complex n a
    ⟨_, (simplexToCube n t).2, rfl⟩)]
  rfl

/-- Inside a finite CW complex in a space, below the degree of its skeleton a chain with boundary
in the skeleton below is a chain in that skeleton up to a boundary. -/
theorem exists_sub_boundary_mem_skeletonLT_within (hnk : n < k) {z : singularChains X n}
    (hz : z ∈ chainsWithin (RelCWComplex.skeletonLT C (k + 1 : ℕ) : Set X) n)
    (hd : (singularChainComplex X).d n (n - 1) z ∈
      chainsWithin (RelCWComplex.skeletonLT C (k : ℕ) : Set X) (n - 1)) :
    ∃ w ∈ chainsWithin (RelCWComplex.skeletonLT C (k + 1 : ℕ) : Set X) (n + 1),
      z - singularBoundary X n w ∈
        chainsWithin (RelCWComplex.skeletonLT C (k : ℕ) : Set X) n := by
  let := cwComplexSubtype C
  have := finite_cwComplexSubtype C
  have hzC := chainsWithin_mono (RelCWComplex.skeletonLT C _).subset_complex hz
  obtain ⟨w, hw, h⟩ := exists_sub_boundary_mem_skeletonLT (X := C) hnk
    (chainRestriction_mem_skeletonLT hz)
    (by rw [d_chainRestriction hzC]; exact chainRestriction_mem_skeletonLT hd)
  refine ⟨pushChain (subtypeInclusion C) (n + 1) w, pushChain_mem_skeletonLT hw, ?_⟩
  have := pushChain_mem_skeletonLT h
  rwa [map_sub, pushChain_chainRestriction hzC, pushChain_singularBoundary] at this

/-- Inside a finite CW complex in a space, a chain with boundary in the skeleton of dimension
less than `k` is, for `k` above its degree, a chain there up to a boundary in the complex. -/
theorem exists_sub_boundary_mem_skeletonLT_of_lt (hnk : n < k) {z : singularChains X n}
    (hz : z ∈ chainsWithin C n)
    (hd : (singularChainComplex X).d n (n - 1) z ∈
      chainsWithin (RelCWComplex.skeletonLT C (k : ℕ) : Set X) (n - 1)) :
    ∃ w ∈ chainsWithin C (n + 1), z - singularBoundary X n w ∈
      chainsWithin (RelCWComplex.skeletonLT C (k : ℕ) : Set X) n := by
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1
    (RelCWComplex.FiniteDimensional.eventually_isEmpty_cell (C := C) (D := (∅ : Set X)))
  have hC : C ⊆ (RelCWComplex.skeletonLT C (max N k : ℕ) : Set X) := fun y hy ↦ by
    rw [← CWComplex.union (C := C)] at hy
    simp only [mem_iUnion] at hy
    obtain ⟨m, j, hy⟩ := hy
    have hm : m < max N k := lt_of_lt_of_le
      (not_le.1 fun h ↦ (hN m h).false j) (le_max_left N k)
    exact RelCWComplex.skeletonLT_mono (by exact_mod_cast hm)
      (RelCWComplex.closedCell_subset_skeletonLT m j hy)
  have key : ∀ j, k ≤ j → ∀ {z : singularChains X n},
      z ∈ chainsWithin (RelCWComplex.skeletonLT C (j : ℕ) : Set X) n →
      (singularChainComplex X).d n (n - 1) z ∈
        chainsWithin (RelCWComplex.skeletonLT C (k : ℕ) : Set X) (n - 1) →
      ∃ w ∈ chainsWithin C (n + 1), z - singularBoundary X n w ∈
        chainsWithin (RelCWComplex.skeletonLT C (k : ℕ) : Set X) n := by
    intro j hj
    induction j, hj using Nat.le_induction with
    | base => exact fun hz _ ↦ ⟨0, zero_mem _, by rwa [map_zero, sub_zero]⟩
    | succ j hj ih =>
      intro z hz hd
      obtain ⟨w, hw, h⟩ := exists_sub_boundary_mem_skeletonLT_within (hnk.trans_le hj) hz
        (chainsWithin_mono (RelCWComplex.skeletonLT_mono (Nat.cast_le.2 hj)) hd)
      obtain ⟨w', hw', h'⟩ := ih h (by
        cases n with
        | zero => simp
        | succ n =>
          show singularBoundary X n _ ∈ _
          rw [map_sub, singularBoundary_boundary, sub_zero]
          exact hd)
      exact ⟨w + w', add_mem (chainsWithin_mono
        (RelCWComplex.skeletonLT C _).subset_complex hw) hw', by rwa [map_add, ← sub_sub]⟩
  exact key _ (le_max_right N k) (chainsWithin_mono hC hz) hd

/-- Inside a finite CW complex in a space, a cycle in the cells of dimension less than `k` bounds
there as soon as its degree is at least `k`. -/
theorem exists_boundary_eq_of_mem_skeletonLT_within (hkn : k ≤ n + 1)
    {z : singularChains X (n + 1)}
    (hz : z ∈ chainsWithin (RelCWComplex.skeletonLT C (k : ℕ) : Set X) (n + 1))
    (hd : singularBoundary X n z = 0) :
    ∃ u ∈ chainsWithin (RelCWComplex.skeletonLT C (k : ℕ) : Set X) (n + 2),
      singularBoundary X (n + 1) u = z := by
  let := cwComplexSubtype C
  have := finite_cwComplexSubtype C
  have hzC := chainsWithin_mono (RelCWComplex.skeletonLT C _).subset_complex hz
  obtain ⟨u, hu, h⟩ := exists_boundary_eq_of_mem_skeletonLT (X := C) hkn
    (chainRestriction_mem_skeletonLT hz)
    (by rw [singularBoundary_chainRestriction hzC, hd, map_zero])
  refine ⟨pushChain (subtypeInclusion C) (n + 2) u, pushChain_mem_skeletonLT hu, ?_⟩
  rw [← pushChain_singularBoundary, h, pushChain_chainRestriction hzC]

end Chains

section Subcomplex

variable [T2Space X] [CWComplex (univ : Set X)]

/-- The skeleta of a subcomplex are its traces on the skeleta. -/
theorem coe_skeletonLT_subcomplex (E : RelCWComplex.Subcomplex (univ : Set X)) (k : ℕ∞) :
    (RelCWComplex.skeletonLT (E : Set X) k : Set X) =
      (E : Set X) ∩ (RelCWComplex.skeletonLT (univ : Set X) k : Set X) := by
  ext y
  simp only [mem_inter_iff, SetLike.mem_coe, CWComplex.mem_skeletonLT_iff]
  refine ⟨fun ⟨m, hm, j, hy⟩ ↦
    ⟨(RelCWComplex.Subcomplex.openCell_subset_of_mem E j.2) hy, m, hm, j.1, hy⟩,
    fun ⟨hyE, m, hm, j, hy⟩ ↦ ⟨m, hm, ⟨j, ?_⟩, hy⟩⟩
  by_contra h
  exact disjoint_left.1
    (RelCWComplex.Subcomplex.disjoint_openCell_subcomplex_of_not_mem E h) hy hyE

end Subcomplex

end Canon
