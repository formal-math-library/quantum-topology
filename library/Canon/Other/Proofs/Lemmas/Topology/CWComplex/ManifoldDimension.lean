import Canon.Other.Proofs.Lemmas.Manifold.TopologicalManifold
import Canon.Other.Proofs.Lemmas.Topology.CWComplex.SemilocallySimplyConnected
import Canon.Other.Proofs.Lemmas.Topology.CWComplex.SkeletonHomology
import Canon.Other.Proofs.Lemmas.Topology.LocalDimension

/-!
# Finite CW structures on topological manifolds

In a finite CW structure on a topological `n`-manifold with boundary there are no cells of
dimension above `n`, the cells of dimension less than `n` have dense complement, and the open
cells of dimension `n` consist of interior points.
-/

noncomputable section

open Metric Set Topology

namespace Canon

variable {X : Type} [TopologicalSpace X] [T2Space X] [CWComplex (univ : Set X)]
  [RelCWComplex.Finite (univ : Set X)] {n m : ℕ}

/-- In an open set contained in the skeleton of dimension `m`, every point outside the skeleton
below has a chart of dimension `m`. -/
theorem exists_chart_subset_of_isOpen {V : Set X} (hV : IsOpen V)
    (hsub : V ⊆ (RelCWComplex.skeletonLT (univ : Set X) (m + 1 : ℕ) : Set X))
    {y : X} (hyV : y ∈ V) (hy : y ∉ (RelCWComplex.skeletonLT (univ : Set X) (m : ℕ) : Set X)) :
    ∃ e : OpenPartialHomeomorph X (EuclideanSpace ℝ (Fin m)),
      y ∈ e.source ∧ e.source ⊆ V := by
  set S : Set X := (RelCWComplex.skeletonLT (univ : Set X) (m + 1 : ℕ) : Set X)
  have hyS := hsub hyV
  obtain ⟨a, v, hv, hva⟩ : ∃ (a : Cell X m) (v : closedBall (0 : Fin m → ℝ) 1),
      ‖(v : Fin m → ℝ)‖ < 1 ∧ cellMap m a v = y := by
    obtain ⟨d, hd⟩ := cellsMap_surjective (X := X) (k := m) ⟨y, hyS⟩
    rcases d with ⟨a, v⟩ | w
    · refine ⟨a, v, lt_of_le_of_ne (mem_closedBall_zero_iff.1 v.2) fun h ↦ hy ?_,
        congrArg Subtype.val hd⟩
      rw [← show cellMap m a v = y from congrArg Subtype.val hd]
      exact cellMap_mem_skeletonLT_of_norm_eq a h
    · have h : (w : X) = y := congrArg Subtype.val hd
      exact absurd (h ▸ w.2) hy
  let g : ball (0 : Fin m → ℝ) 1 → S := fun w ↦
    cellsMap X m (.inl ⟨a, inclusion ball_subset_closedBall w⟩)
  have hg : IsOpenEmbedding g := isOpenEmbedding_cellsMap_ball a
  let O : Set (ball (0 : Fin m → ℝ) 1) := g ⁻¹' (Subtype.val ⁻¹' V)
  have hO : IsOpen O := (hV.preimage continuous_subtype_val).preimage hg.continuous
  let ι : O → X := fun w ↦ (g w.1 : X)
  have hι : IsOpenEmbedding ι := by
    refine ⟨IsEmbedding.subtypeVal.comp (hg.isEmbedding.comp IsEmbedding.subtypeVal), ?_⟩
    obtain ⟨W, hW, hWS⟩ := isOpen_induced_iff.1 (hg.isOpenMap _ hO)
    convert hV.inter hW using 1
    ext z
    constructor
    · rintro ⟨w, rfl⟩
      exact ⟨w.2, show g w.1 ∈ Subtype.val ⁻¹' W from hWS ▸ mem_image_of_mem g w.2⟩
    · rintro ⟨hzV, hzW⟩
      obtain ⟨w, hw, hwz⟩ : (⟨z, hsub hzV⟩ : S) ∈ g '' O := hWS ▸ (show z ∈ W from hzW)
      exact ⟨⟨w, hw⟩, congrArg Subtype.val hwz⟩
  have hyO : (⟨v.1, mem_ball_zero_iff.2 hv⟩ : ball (0 : Fin m → ℝ) 1) ∈ O :=
    show cellMap m a v ∈ V from hva.symm ▸ hyV
  have : Nonempty O := ⟨⟨_, hyO⟩⟩
  let j : O → EuclideanSpace ℝ (Fin m) := fun w ↦ (EuclideanSpace.equiv (Fin m) ℝ).symm w.1.1
  have hj : IsOpenEmbedding j :=
    (EuclideanSpace.equiv (Fin m) ℝ).symm.toHomeomorph.isOpenEmbedding.comp
      (isOpen_ball.isOpenEmbedding_subtypeVal.comp hO.isOpenEmbedding_subtypeVal)
  refine ⟨(hι.toOpenPartialHomeomorph ι).symm.trans (hj.toOpenPartialHomeomorph j), ⟨?_, ?_⟩, ?_⟩
  · exact ⟨⟨_, hyO⟩, mem_univ _, hva⟩
  · simp
  · rintro z ⟨⟨w, -, rfl⟩, -⟩
    exact w.2

omit [T2Space X] [CWComplex (univ : Set X)] [RelCWComplex.Finite (univ : Set X)] in
/-- A non-empty open subset of an `n`-manifold with boundary contains a chart of dimension `n`. -/
theorem exists_chart_subset_of_isTopologicalManifoldWithBoundary [NeZero n]
    (hM : IsTopologicalManifoldWithBoundary n X) {U : Set X} (hU : IsOpen U) (hne : U.Nonempty) :
    ∃ e : OpenPartialHomeomorph X (EuclideanSpace ℝ (Fin n)),
      e.source.Nonempty ∧ e.source ⊆ U := by
  obtain ⟨x, hx⟩ := hne
  obtain ⟨e, hex⟩ := hM.exists_chart x
  obtain ⟨V, hV, hVW⟩ := isOpen_induced_iff.1 (e.isOpen_image_of_subset_source
    (e.open_source.inter hU) inter_subset_left)
  have hxV : (e x).val ∈ V := show e x ∈ Subtype.val ⁻¹' V from
    hVW ▸ mem_image_of_mem e ⟨hex, hx⟩
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hV _ hxV
  let z : EuclideanSpace ℝ (Fin n) :=
    (e x).val + EuclideanSpace.single (0 : Fin n) (ε / 2)
  have hz0 : 0 < z 0 := by
    have := (e x).2
    simp only [z, PiLp.add_apply, PiLp.single_apply, if_pos]
    linarith
  obtain ⟨p, ⟨hps, hpU⟩, hpz⟩ : (⟨z, hz0.le⟩ : EuclideanHalfSpace n) ∈ e '' (e.source ∩ U) :=
    hVW ▸ hball (by simp [z, abs_of_pos hε, half_lt_self hε])
  obtain ⟨c, hc⟩ := mem_manifoldInterior_of_pos (y := (⟨z, hz0.le⟩ : EuclideanHalfSpace n)) hz0
  refine ⟨((e.restr U).trans c), ⟨p, ?_⟩, ?_⟩
  · simp [hU.interior_eq, hps, hpU, hpz, hc]
  · intro q hq
    simp [hU.interior_eq] at hq
    exact hq.1.2

/-- An open set of an `n`-manifold in the skeleton of dimension `m` but not in the one below
forces `m = n`. -/
theorem eq_of_isOpen_subset_skeletonLT [NeZero n] (hM : IsTopologicalManifoldWithBoundary n X)
    {V : Set X} (hV : IsOpen V)
    (hsub : V ⊆ (RelCWComplex.skeletonLT (univ : Set X) (m + 1 : ℕ) : Set X))
    (hnot : ¬ V ⊆ (RelCWComplex.skeletonLT (univ : Set X) (m : ℕ) : Set X)) : m = n := by
  obtain ⟨y, hyV, hy⟩ := not_subset.1 hnot
  obtain ⟨e, he, heV⟩ := exists_chart_subset_of_isOpen hV hsub hyV hy
  obtain ⟨c, ⟨p, hp⟩, hcs⟩ :=
    exists_chart_subset_of_isTopologicalManifoldWithBoundary hM e.open_source ⟨y, he⟩
  have := finrank_eq_of_mem_source (c.symm.trans e) (p := c p)
    (by simp [hp, hcs hp])
  simpa using this.symm

/-- A finite CW structure on an `n`-manifold has no cells of dimension above `n`. -/
theorem isEmpty_cell_of_lt [NeZero n] (hM : IsTopologicalManifoldWithBoundary n X)
    (hm : n < m) : IsEmpty (Cell X m) := by
  classical
  refine ⟨fun a ↦ ?_⟩
  let V : Set X := (RelCWComplex.skeletonLT (univ : Set X) (m : ℕ) : Set X)ᶜ
  have hV : IsOpen V := (RelCWComplex.skeletonLT (univ : Set X) (m : ℕ)).closed.isOpen_compl
  have haV : cellCenter m a ∈ V :=
    cellMap_notMem_skeletonLT a (v := ⟨0, mem_closedBall_self zero_le_one⟩) (by simp)
  obtain ⟨N, hN⟩ := exists_skeletonLT_eq_univ X
  have hex : ∃ k, V ⊆ (RelCWComplex.skeletonLT (univ : Set X) (k : ℕ) : Set X) :=
    ⟨N, fun y _ ↦ hN.symm ▸ mem_univ y⟩
  have hmf : m < Nat.find hex := by
    by_contra h
    exact haV (RelCWComplex.skeletonLT_mono (Nat.cast_le.2 (not_lt.1 h))
      (Nat.find_spec hex haV))
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_zero_of_lt hmf)
  have := eq_of_isOpen_subset_skeletonLT hM hV (m := k) (by
    have := Nat.find_spec hex
    rwa [hk] at this)
    (Nat.find_min hex (by omega))
  omega

/-- In a finite CW structure on an `n`-manifold the cells of dimension less than `n` have dense
complement. -/
theorem dense_compl_skeletonLT [NeZero n] (hM : IsTopologicalManifoldWithBoundary n X) :
    Dense (RelCWComplex.skeletonLT (univ : Set X) (n : ℕ) : Set X)ᶜ := by
  classical
  rw [dense_iff_inter_open]
  intro V hV hne
  by_contra h
  have hsub : V ⊆ (RelCWComplex.skeletonLT (univ : Set X) (n : ℕ) : Set X) := fun y hy ↦
    by_contra fun hy' ↦ h ⟨y, hy, hy'⟩
  have hex : ∃ k, V ⊆ (RelCWComplex.skeletonLT (univ : Set X) (k : ℕ) : Set X) := ⟨n, hsub⟩
  have h0 : Nat.find hex ≠ 0 := fun h0 ↦ by
    have := Nat.find_spec hex
    rw [h0, Nat.cast_zero, CWComplex.skeletonLT_zero_eq_empty] at this
    exact hne.ne_empty (subset_empty_iff.1 this)
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero h0
  have hkn : k < n := by have := Nat.find_min' hex hsub; omega
  exact hkn.ne (eq_of_isOpen_subset_skeletonLT hM hV (by
    have := Nat.find_spec hex
    rwa [hk] at this) (Nat.find_min hex (by omega)))

/-- The cells of dimension at most `n` are all of an `n`-manifold. -/
theorem skeletonLT_succ_eq_univ [NeZero n] (hM : IsTopologicalManifoldWithBoundary n X) :
    (RelCWComplex.skeletonLT (univ : Set X) (n + 1 : ℕ) : Set X) = univ := by
  obtain ⟨N, hN⟩ := exists_skeletonLT_eq_univ X
  rcases le_or_gt N (n + 1) with h | h
  · exact eq_univ_of_univ_subset (hN.symm.subset.trans
      (RelCWComplex.skeletonLT_mono (Nat.cast_le.2 h)))
  · have key : ∀ k, n + 1 ≤ k → (RelCWComplex.skeletonLT (univ : Set X) (k : ℕ) : Set X) ⊆
        (RelCWComplex.skeletonLT (univ : Set X) (n + 1 : ℕ) : Set X) := by
      refine fun k hk ↦ Nat.le_induction le_rfl (fun k hk ih ↦ ?_) k hk
      have := isEmpty_cell_of_lt (m := k) hM (by omega)
      rw [Nat.cast_add, Nat.cast_one,
        ← RelCWComplex.skeletonLT_union_iUnion_closedCell_eq_skeletonLT_succ]
      exact union_subset ih (iUnion_subset fun a ↦ isEmptyElim a)
    exact eq_univ_of_univ_subset (hN.symm.subset.trans (key N h.le))

/-- The open cells of dimension `n` of an `n`-manifold are made of interior points. -/
theorem compl_skeletonLT_subset_manifoldInterior [NeZero n]
    (hM : IsTopologicalManifoldWithBoundary n X) :
    (RelCWComplex.skeletonLT (univ : Set X) (n : ℕ) : Set X)ᶜ ⊆ manifoldInterior n X := by
  intro y hy
  obtain ⟨e, he, -⟩ := exists_chart_subset_of_isOpen
    (RelCWComplex.skeletonLT (univ : Set X) (n : ℕ)).closed.isOpen_compl
    (fun z _ ↦ by rw [skeletonLT_succ_eq_univ hM]; exact mem_univ z) hy hy
  exact ⟨e, he⟩

end Canon

end
