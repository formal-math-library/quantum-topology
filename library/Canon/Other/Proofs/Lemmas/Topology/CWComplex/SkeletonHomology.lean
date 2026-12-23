import Canon.Other.Proofs.Lemmas.Manifold.Torsion.CellularComplex
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.ManifoldTop
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.RationalCoefficients
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.Topology.LocalAtTarget

/-!
# High-dimensional cycles in the skeleta of a finite CW complex

A cycle lying in the union of the cells of dimension less than `k` bounds as soon as its degree is
at least `k`, with integral and with real coefficients. Away from the centres of its top cells a
skeleton is deformed onto the one below.
-/

noncomputable section

open Metric Set Module Topology

namespace Canon

open SingularChainsOver (repr repr_simplexChain map_eq_zero_of_mem chainsSupportedIn_empty)

variable {X : Type} [TopologicalSpace X] [T2Space X] [CWComplex (univ : Set X)]

section Cells

variable {k : ℕ}

theorem cellMap_mem_skeletonLT_of_norm_eq (a : Cell X k) {v : closedBall (0 : Fin k → ℝ) 1}
    (hv : ‖(v : Fin k → ℝ)‖ = 1) :
    cellMap k a v ∈ (RelCWComplex.skeletonLT (univ : Set X) (k : ℕ) : Set X) :=
  RelCWComplex.cellFrontier_subset_skeletonLT k a ⟨v, mem_sphere_zero_iff_norm.2 hv, rfl⟩

theorem cellMap_notMem_skeletonLT (a : Cell X k) {v : closedBall (0 : Fin k → ℝ) 1}
    (hv : ‖(v : Fin k → ℝ)‖ < 1) :
    cellMap k a v ∉ (RelCWComplex.skeletonLT (univ : Set X) (k : ℕ) : Set X) := fun h ↦
  disjoint_left.1 (RelCWComplex.disjoint_skeletonLT_openCell le_rfl) h
    ⟨v, mem_ball_zero_iff.2 hv, rfl⟩

/-- A point of an open cell has only one preimage among the closed cells of its dimension. -/
theorem sigma_eq_of_cellMap_eq {a b : Cell X k} {v w : closedBall (0 : Fin k → ℝ) 1}
    (hv : ‖(v : Fin k → ℝ)‖ < 1) (h : cellMap k b w = cellMap k a v) :
    (⟨b, w⟩ : Σ _ : Cell X k, closedBall (0 : Fin k → ℝ) 1) = ⟨a, v⟩ := by
  rcases (mem_closedBall_zero_iff.1 w.2).eq_or_lt with hw | hw
  · exact absurd (h ▸ cellMap_mem_skeletonLT_of_norm_eq b hw) (cellMap_notMem_skeletonLT a hv)
  have hab : a = b := by
    by_contra hne
    exact disjoint_left.1 (RelCWComplex.disjoint_openCell_of_ne
      (C := (univ : Set X)) (n := k) (m := k) (i := a) (j := b)
      fun e ↦ hne (eq_of_heq (Sigma.mk.inj_iff.1 e).2))
      ⟨v, mem_ball_zero_iff.2 hv, rfl⟩ ⟨w, mem_ball_zero_iff.2 hw, h⟩
  subst hab
  have : (v : Fin k → ℝ) = w := (RelCWComplex.map k a).injOn
    ((RelCWComplex.source_eq k a).symm ▸ mem_ball_zero_iff.2 hv)
    ((RelCWComplex.source_eq k a).symm ▸ mem_ball_zero_iff.2 hw) h.symm
  rw [Subtype.ext this]

variable (X k) in
/-- The closed `k`-cells and the skeleton below them, mapped onto the skeleton. -/
def cellsMap : C((Σ _ : Cell X k, closedBall (0 : Fin k → ℝ) 1) ⊕
      (RelCWComplex.skeletonLT (univ : Set X) (k : ℕ) : Set X),
    (RelCWComplex.skeletonLT (univ : Set X) (k + 1 : ℕ) : Set X)) where
  toFun := Sum.elim (fun p ↦ ⟨cellMap k p.1 p.2, range_cellMap_subset p.1 ⟨p.2, rfl⟩⟩)
    (inclusion (RelCWComplex.skeletonLT_mono (by norm_cast; exact k.le_succ)))
  continuous_toFun := Continuous.sumElim
    (continuous_sigma fun a ↦ (cellMap k a).continuous.subtype_mk _) (continuous_inclusion _)

theorem eq_inl_of_cellsMap_eq {a : Cell X k} {v : closedBall (0 : Fin k → ℝ) 1}
    (hv : ‖(v : Fin k → ℝ)‖ < 1) {d} (h : cellsMap X k d = cellsMap X k (.inl ⟨a, v⟩)) :
    d = .inl ⟨a, v⟩ := by
  rcases d with ⟨b, w⟩ | y
  · exact congrArg Sum.inl (sigma_eq_of_cellMap_eq hv (congrArg Subtype.val h))
  · have e : (y : X) = cellMap k a v := congrArg Subtype.val h
    exact absurd (e ▸ y.2) (cellMap_notMem_skeletonLT a hv)

theorem cellsMap_surjective : Function.Surjective (cellsMap X k) := fun y ↦ by
  have hy := y.2
  simp only [Nat.cast_succ] at hy
  rw [← RelCWComplex.skeletonLT_union_iUnion_closedCell_eq_skeletonLT_succ] at hy
  rcases hy with hy | hy
  · exact ⟨.inr ⟨y, hy⟩, Subtype.ext rfl⟩
  · obtain ⟨a, v, hv, e⟩ := mem_iUnion.1 hy
    exact ⟨.inl ⟨a, ⟨v, hv⟩⟩, Subtype.ext e⟩

/-- The centres of the `k`-cells, in the skeleton made of the cells of dimension up to `k`. -/
def cellCenters (X : Type) [TopologicalSpace X] [T2Space X] [CWComplex (univ : Set X)] (k : ℕ) :
    Set (RelCWComplex.skeletonLT (univ : Set X) (k + 1 : ℕ) : Set X) :=
  range fun a : Cell X k ↦ cellsMap X k (.inl ⟨a, ⟨0, mem_closedBall_self zero_le_one⟩⟩)

variable [RelCWComplex.Finite (univ : Set X)]

omit [T2Space X] in
theorem finite_cell (k : ℕ) : Finite (Cell X k) :=
  have := RelCWComplex.finite_cells_of_finite (C := (univ : Set X))
  Finite.of_injective (fun a : Cell X k ↦ (⟨k, a⟩ : Σ n, Cell X n)) sigma_mk_injective

theorem isCompact_skeletonLT (k : ℕ) :
    IsCompact (RelCWComplex.skeletonLT (univ : Set X) (k : ℕ) : Set X) := by
  induction k with
  | zero => simp [CWComplex.skeletonLT_zero_eq_empty]
  | succ k ih =>
    have := finite_cell (X := X) k
    rw [Nat.cast_succ, ← RelCWComplex.skeletonLT_union_iUnion_closedCell_eq_skeletonLT_succ]
    exact ih.union (isCompact_iUnion fun a ↦ RelCWComplex.isCompact_closedCell)

theorem compactSpace_cells (k : ℕ) : CompactSpace ((Σ _ : Cell X k, closedBall (0 : Fin k → ℝ) 1) ⊕
    (RelCWComplex.skeletonLT (univ : Set X) (k : ℕ) : Set X)) :=
  have := finite_cell (X := X) k
  have := isCompact_iff_compactSpace.1 (isCompact_closedBall (0 : Fin k → ℝ) 1)
  have := isCompact_iff_compactSpace.1 (isCompact_skeletonLT (X := X) k)
  inferInstance

/-- An open cell is an open part of the skeleton of its dimension. -/
theorem isOpenEmbedding_cellsMap_ball (a : Cell X k) :
    IsOpenEmbedding fun v : ball (0 : Fin k → ℝ) 1 ↦
      cellsMap X k (.inl ⟨a, inclusion ball_subset_closedBall v⟩) := by
  have := compactSpace_cells (X := X) k
  have hq : IsQuotientMap (cellsMap X k) :=
    (cellsMap X k).continuous.isClosedMap.isQuotientMap (cellsMap X k).continuous
      cellsMap_surjective
  let j : ball (0 : Fin k → ℝ) 1 → closedBall (0 : Fin k → ℝ) 1 := inclusion ball_subset_closedBall
  have hj : IsOpenEmbedding j :=
    IsOpenEmbedding.inclusion ball_subset_closedBall (isOpen_ball.preimage continuous_subtype_val)
  have hnorm : ∀ v, ‖(j v : Fin k → ℝ)‖ < 1 := fun v ↦ mem_ball_zero_iff.1 v.2
  refine IsOpenEmbedding.of_continuous_injective_isOpenMap
      ((cellsMap X k).continuous.comp (continuous_inl.comp (continuous_sigmaMk.comp hj.continuous)))
      (fun v w h ↦ hj.injective (eq_of_heq
        (Sigma.mk.inj_iff.1 (Sum.inl_injective (eq_inl_of_cellsMap_eq (hnorm w) h))).2))
      fun O hO ↦ ?_
  let g : ball (0 : Fin k → ℝ) 1 → (RelCWComplex.skeletonLT (univ : Set X) (k + 1 : ℕ) : Set X) :=
    fun v ↦ cellsMap X k (.inl ⟨a, j v⟩)
  show IsOpen (g '' O)
  rw [← hq.isOpen_preimage]
  have e : cellsMap X k ⁻¹' (g '' O) = Sum.inl '' (Sigma.mk a '' (j '' O)) := by
    simp only [image_image]
    refine Subset.antisymm ?_ ?_
    · rintro d ⟨v, hv, hvd⟩
      exact ⟨v, hv, (eq_inl_of_cellsMap_eq (hnorm v) hvd.symm).symm⟩
    · rintro _ ⟨v, hv, rfl⟩
      exact ⟨v, hv, rfl⟩
  rw [e]
  exact isOpenMap_inl _ (isOpenMap_sigmaMk _ (hj.isOpenMap _ hO))

/-- An open cell is a chart of the skeleton of its dimension. -/
theorem exists_chart_mem_source (a : Cell X k) :
    ∃ φ : OpenPartialHomeomorph (RelCWComplex.skeletonLT (univ : Set X) (k + 1 : ℕ) : Set X)
        (EuclideanSpace ℝ (Fin k)),
      cellsMap X k (.inl ⟨a, ⟨0, mem_closedBall_self zero_le_one⟩⟩) ∈ φ.source := by
  let e := (EuclideanSpace.equiv (Fin k) ℝ).toHomeomorph.trans Homeomorph.unitBall
  have hg := (isOpenEmbedding_cellsMap_ball a).comp e.isOpenEmbedding
  refine ⟨(hg.toOpenPartialHomeomorph _).symm, ?_⟩
  rw [OpenPartialHomeomorph.symm_source, IsOpenEmbedding.toOpenPartialHomeomorph_target]
  exact ⟨0, congrArg (fun v ↦ cellsMap X k (.inl ⟨a, v⟩)) (Subtype.ext (by simp [e]))⟩

/-- The centres of the cells of positive dimension are exact from that dimension on. -/
theorem isTopExact_cellCenters (hk : k ≠ 0) : IsTopExact k (cellCenters X k) := by
  have := finite_cell (X := X) k
  have := Fintype.ofFinite (Cell X k)
  let c : Cell X k → (RelCWComplex.skeletonLT (univ : Set X) (k + 1 : ℕ) : Set X) := fun a ↦
    cellsMap X k (.inl ⟨a, ⟨0, mem_closedBall_self zero_le_one⟩⟩)
  have h := isTopExact_biUnion (n := k) (𝒦 := {K | ∃ a, K ⊆ {c a}})
    (fun K ⟨a, ha⟩ ↦ ((finite_singleton _).subset ha).isClosed)
    (fun K ⟨a, ha⟩ L _ ↦ ⟨a, inter_subset_left.trans ha⟩)
    (fun K ⟨a, ha⟩ ↦ by
      obtain ⟨φ, hφ⟩ := exists_chart_mem_source a
      have := isTopExact_of_subset_source (by rwa [finrank_euclideanSpace_fin]) φ
        ((finite_singleton _).subset ha).isCompact (ha.trans (singleton_subset_iff.2 hφ))
      rwa [finrank_euclideanSpace_fin] at this)
    ((Finset.univ.toList : List (Cell X k)).map fun a ↦ {c a}) (by
      simp only [List.mem_map]
      rintro _ ⟨a, -, rfl⟩
      exact ⟨a, subset_rfl⟩)
  convert h using 1
  ext y
  simp [cellCenters, c, eq_comm]

/-- The point `v` of the closed ball moved towards the sphere for the time `t`. -/
def radialMove (t : unitInterval) (v : closedBall (0 : Fin k → ℝ) 1) :
    closedBall (0 : Fin k → ℝ) 1 :=
  ⟨(1 - (t : ℝ) + t * ‖(v : Fin k → ℝ)‖⁻¹) • (v : Fin k → ℝ), by
    have h1 := mem_closedBall_zero_iff.1 v.2
    have h0 := sub_nonneg.2 t.2.2
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (by have := t.2.1; positivity), add_mul, mul_assoc]
    have h2 : ‖(v : Fin k → ℝ)‖⁻¹ * ‖(v : Fin k → ℝ)‖ ≤ 1 := by
      rcases (norm_nonneg (v : Fin k → ℝ)).eq_or_lt with h | h
      · simp [← h]
      · rw [inv_mul_cancel₀ h.ne']
    nlinarith [t.2.1, norm_nonneg (v : Fin k → ℝ)]⟩

omit [RelCWComplex.Finite (univ : Set X)] in
theorem radialMove_of_norm_eq (t : unitInterval) {v : closedBall (0 : Fin k → ℝ) 1}
    (hv : ‖(v : Fin k → ℝ)‖ = 1) : radialMove t v = v :=
  Subtype.ext (by simp [radialMove, hv])

omit [RelCWComplex.Finite (univ : Set X)] in
theorem continuousAt_radialMove {q : unitInterval × closedBall (0 : Fin k → ℝ) 1}
    (hv : (q.2 : Fin k → ℝ) ≠ 0) : ContinuousAt (fun r ↦ radialMove r.1 r.2) q := by
  rw [IsInducing.subtypeVal.continuousAt_iff]
  have := norm_ne_zero_iff.2 hv
  simp only [Function.comp_def, radialMove]
  fun_prop (disch := assumption)

/-- Pushing the closed cells along their radii, seen in the skeleton. -/
def moveCells (q : unitInterval × ((Σ _ : Cell X k, closedBall (0 : Fin k → ℝ) 1) ⊕
    (RelCWComplex.skeletonLT (univ : Set X) (k : ℕ) : Set X))) :
    (RelCWComplex.skeletonLT (univ : Set X) (k + 1 : ℕ) : Set X) :=
  cellsMap X k (Sum.map (Sigma.map id fun _ ↦ radialMove q.1) id q.2)

omit [RelCWComplex.Finite (univ : Set X)] in
theorem ne_zero_of_cellsMap_notMem {a : Cell X k} {v : closedBall (0 : Fin k → ℝ) 1}
    (h : cellsMap X k (.inl ⟨a, v⟩) ∉ cellCenters X k) : (v : Fin k → ℝ) ≠ 0 := fun h0 ↦
  h ⟨a, congrArg (fun w ↦ cellsMap X k (.inl ⟨a, w⟩)) (Subtype.ext h0.symm)⟩

omit [RelCWComplex.Finite (univ : Set X)] in
theorem continuousAt_moveCells {q} (hq : cellsMap X k q.2 ∉ cellCenters X k) :
    ContinuousAt (moveCells (X := X) (k := k)) q := by
  obtain ⟨t, ⟨a, v⟩ | y⟩ := q
  · have hmk : IsOpenEmbedding
        (Sigma.mk (β := fun _ : Cell X k ↦ ↥(closedBall (0 : Fin k → ℝ) 1)) a) :=
      IsOpenEmbedding.sigmaMk
    have hι := (IsOpenEmbedding.inl (Y := (RelCWComplex.skeletonLT (univ : Set X) (k : ℕ) :
        Set X))).comp hmk
    refine ((IsOpenEmbedding.id.prodMap hι).continuousAt_iff (x := (t, v))).1 ?_
    exact ((cellsMap X k).continuous.comp
      (continuous_inl.comp continuous_sigmaMk)).continuousAt.comp
        (continuousAt_radialMove (q := (t, v)) (ne_zero_of_cellsMap_notMem hq))
  · refine ((IsOpenEmbedding.id.prodMap IsOpenEmbedding.inr).continuousAt_iff (x := (t, y))).1 ?_
    exact ((cellsMap X k).continuous.comp (continuous_inr.comp continuous_snd)).continuousAt

omit [RelCWComplex.Finite (univ : Set X)] in
theorem moveCells_eq_of_cellsMap_eq (t : unitInterval) {d e} (h : cellsMap X k d = cellsMap X k e) :
    moveCells (t, d) = moveCells (t, e) := by
  have key : ∀ d e, cellsMap X k d = cellsMap X k e →
      d = e ∨ moveCells (t, e) = cellsMap X k e := by
    rintro d (⟨a, v⟩ | y) h
    · rcases (mem_closedBall_zero_iff.1 v.2).eq_or_lt with hv | hv
      · exact Or.inr (by simp [moveCells, Sigma.map, radialMove_of_norm_eq t hv])
      · exact Or.inl (eq_inl_of_cellsMap_eq hv h)
    · exact Or.inr rfl
  rcases key d e h with rfl | he
  · rfl
  rcases key e d h.symm with rfl | hd
  · rfl
  rw [hd, he, h]

/-- Away from the centres of the top cells a skeleton is deformed onto the skeleton below, which
stays fixed. -/
theorem exists_homotopicRel_mapsTo_skeletonLT :
    ∃ g : C(↥(cellCenters X k)ᶜ, (RelCWComplex.skeletonLT (univ : Set X) (k + 1 : ℕ) : Set X)),
      (subtypeInclusion (cellCenters X k)ᶜ).HomotopicRel g
        {y | (y.1 : X) ∈ (RelCWComplex.skeletonLT (univ : Set X) (k : ℕ) : Set X)} ∧
      ∀ y, (g y : X) ∈ (RelCWComplex.skeletonLT (univ : Set X) (k : ℕ) : Set X) := by
  have := compactSpace_cells (X := X) k
  let U : Set (unitInterval × (RelCWComplex.skeletonLT (univ : Set X) (k + 1 : ℕ) : Set X)) :=
    {q | q.2 ∉ cellCenters X k}
  let p := (ContinuousMap.id unitInterval).prodMap (cellsMap X k)
  let G : C(p ⁻¹' U, (RelCWComplex.skeletonLT (univ : Set X) (k + 1 : ℕ) : Set X)) :=
    ⟨fun q ↦ moveCells q.1, continuousOn_iff_continuous_domRestrict.1 fun q hq ↦
      (continuousAt_moveCells hq).continuousWithinAt⟩
  let Q : C(p ⁻¹' U, U) := ⟨U.restrictPreimage p, p.continuous.restrictPreimage⟩
  have hp : IsClosedMap p := p.continuous.isClosedMap
  have hQ : IsQuotientMap Q := (IsClosedMap.restrictPreimage hp U).isQuotientMap Q.continuous
    (restrictPreimage_surjective U (Function.surjective_id.prodMap cellsMap_surjective))
  have hfac : Function.FactorsThrough G Q := by
    rintro ⟨⟨t, d⟩, hd⟩ ⟨⟨t', d'⟩, hd'⟩ e
    obtain ⟨rfl, he⟩ := Prod.mk_inj.1 (congrArg Subtype.val e)
    exact moveCells_eq_of_cellsMap_eq t he
  obtain ⟨L, hL⟩ : ∃ L : C(U, (RelCWComplex.skeletonLT (univ : Set X) (k + 1 : ℕ) : Set X)),
      ∀ q, L (Q q) = G q :=
    ⟨hQ.lift G hfac, fun q ↦ DFunLike.congr_fun (hQ.lift_comp G hfac) q⟩
  obtain ⟨F, hF⟩ : ∃ F : C(unitInterval × ↥(cellCenters X k)ᶜ,
      (RelCWComplex.skeletonLT (univ : Set X) (k + 1 : ℕ) : Set X)),
      ∀ (t : unitInterval) d (hd : cellsMap X k d ∈ (cellCenters X k)ᶜ),
        F (t, ⟨cellsMap X k d, hd⟩) = moveCells (t, d) :=
    ⟨L.comp ⟨fun q ↦ (⟨(q.1, q.2.1), q.2.2⟩ : U),
        (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)).subtype_mk _⟩,
      fun t d hd ↦ hL ⟨(t, d), hd⟩⟩
  refine ⟨F.comp ((ContinuousMap.const _ 1).prodMk (ContinuousMap.id _)),
    ⟨⟨⟨F, fun y ↦ ?_, fun y ↦ rfl⟩, fun t y hy' ↦ ?_⟩⟩, fun y ↦ ?_⟩
  · obtain ⟨y, hy⟩ := y
    obtain ⟨d, rfl⟩ := cellsMap_surjective y
    refine (hF 0 d hy).trans ?_
    rcases d with ⟨a, v⟩ | y <;> simp [moveCells, radialMove, Sigma.map, subtypeInclusion]
  · obtain ⟨y, hy⟩ := y
    have e : y = cellsMap X k (.inr ⟨y.1, hy'⟩) := Subtype.ext rfl
    show F (t, ⟨y, hy⟩) = y
    rw [show (⟨y, hy⟩ : ↥(cellCenters X k)ᶜ) = ⟨_, e ▸ hy⟩ from Subtype.ext e, hF t _ (e ▸ hy)]
    exact e.symm
  · obtain ⟨y, hy⟩ := y
    obtain ⟨d, rfl⟩ := cellsMap_surjective y
    change (F (1, ⟨cellsMap X k d, hy⟩) : X) ∈ _
    rw [hF 1 d hy]
    rcases d with ⟨a, v⟩ | y
    · refine cellMap_mem_skeletonLT_of_norm_eq a ?_
      show ‖(radialMove 1 v : Fin k → ℝ)‖ = 1
      simp [radialMove, norm_smul, norm_ne_zero_iff.2 (ne_zero_of_cellsMap_notMem hy)]
    · exact y.2

end Cells

variable [RelCWComplex.Finite (univ : Set X)]

theorem exists_boundary_eq_of_skeletonLT_one {n : ℕ}
    {z : singularChains (RelCWComplex.skeletonLT (univ : Set X) (1 : ℕ) : Set X) (n + 1)}
    (hz : singularBoundary _ n z = 0) : ∃ u, singularBoundary _ (n + 1) u = z := by
  let S : Set X := RelCWComplex.skeletonLT (univ : Set X) (1 : ℕ)
  have := finite_cell (X := X) 0
  have hS : S.Finite := by
    show (RelCWComplex.skeletonLT (univ : Set X) ((0 + 1 : ℕ) : ℕ∞) : Set X).Finite
    rw [Nat.cast_succ, ← RelCWComplex.skeletonLT_union_iUnion_closedCell_eq_skeletonLT_succ,
      Nat.cast_zero, CWComplex.skeletonLT_zero_eq_empty, empty_union]
    exact finite_iUnion fun a ↦ by
      rw [RelCWComplex.closedCell_zero_eq_singleton]
      exact finite_singleton _
  have := hS.to_subtype
  have : Subsingleton (singularHomology (n + 1) S) :=
    ModuleCat.subsingleton_of_isZero
      (AlgebraicTopology.isZero_singularHomologyFunctor_of_totallyDisconnectedSpace
        (ModuleCat.{0} ℤ) (n + 1) (ModuleCat.of ℤ ℤ) (TopCat.of S) n.succ_ne_zero)
  have : Subsingleton (ReducedHomology S (n + 1)) :=
    (reducedHomologyEquiv S n).injective.subsingleton
  exact reducedClass_eq_zero.1 (Subsingleton.elim (reducedClass (⟨z, hz⟩ : reducedCycles S _)) 0)

/-- An integral cycle in the union of the cells of dimension less than `k` bounds as soon as its
degree is at least `k`. -/
theorem exists_boundary_eq_of_mem_skeletonLT {k n : ℕ} (hkn : k ≤ n + 1)
    {z : singularChains X (n + 1)}
    (hz : z ∈ chainsWithin (RelCWComplex.skeletonLT (univ : Set X) (k : ℕ) : Set X) (n + 1))
    (hd : singularBoundary X n z = 0) :
    ∃ u ∈ chainsWithin (RelCWComplex.skeletonLT (univ : Set X) (k : ℕ) : Set X) (n + 2),
      singularBoundary X (n + 1) u = z := by
  induction k generalizing z with
  | zero =>
    rw [Nat.cast_zero, CWComplex.skeletonLT_zero_eq_empty, chainsWithin_empty,
      AddSubgroup.mem_bot] at hz
    exact ⟨0, zero_mem _, by rw [map_zero, hz]⟩
  | succ k ih =>
    obtain ⟨z', rfl⟩ := exists_pushChain_eq hz
    have hd' : singularBoundary _ n z' = 0 := pushChain_subtypeInclusion_injective _
      (by rw [pushChain_singularBoundary, hd, map_zero])
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · obtain ⟨u, rfl⟩ := exists_boundary_eq_of_skeletonLT_one hd'
      exact ⟨pushChain (subtypeInclusion _) (n + 2) u, pushChain_mem _ (fun y ↦ y.2) u,
        (pushChain_singularBoundary _ u).symm⟩
    obtain ⟨b, hb⟩ := isTopExact_cellCenters (X := X) hk.ne' (n + 1) z' (by omega)
      (isCycleAway_succ.2 (by rw [hd']; exact zero_mem _)) fun e ↦ absurd e (by omega)
    obtain ⟨q, hq⟩ := exists_pushChain_eq hb
    have hqd : singularBoundary _ n q = 0 := pushChain_subtypeInclusion_injective _ (by
      rw [pushChain_singularBoundary, hq, map_sub, hd', singularBoundary_boundary, sub_zero,
        map_zero])
    obtain ⟨g, ⟨hg⟩, hgS⟩ := exists_homotopicRel_mapsTo_skeletonLT (X := X) (k := k)
    obtain ⟨w, hw⟩ := exists_boundary_eq_sub_of_homotopic ⟨hg.toHomotopy⟩ hqd
    obtain ⟨u, hu', hu⟩ := ih (by omega)
      (z := pushChain ((subtypeInclusion _).comp g) (n + 1) q) (pushChain_mem _ hgS q)
      (by rw [← pushChain_singularBoundary, hqd, map_zero])
    refine ⟨pushChain (subtypeInclusion _) (n + 2) (b + w) + u,
      add_mem (pushChain_mem _ (fun y ↦ y.2) _) (chainsWithin_mono
        (RelCWComplex.skeletonLT_mono (by norm_cast; exact k.le_succ)) hu'), ?_⟩
    rw [map_add, hu, ← pushChain_singularBoundary, map_add, hw, hq, pushChain_comp, map_add,
      map_sub, map_sub]
    abel

/-- A real chain is a combination of integral chains in the same subset with coefficients
independent over the integers. -/
theorem exists_eq_sum_smul_coeffChain {Y : Type} [TopologicalSpace Y] {A : Set Y} {n : ℕ}
    {z : (singularChainsOver ℝ Y).X n} (hz : z ∈ chainsSupportedIn ℝ n A) :
    ∃ (r : ℕ) (c : Fin r → ℝ) (a : Fin r → singularChains Y n), LinearIndependent ℤ c ∧
      (∀ j, a j ∈ chainsWithin A n) ∧ ∑ j, c j • coeffChain ℝ n (a j) = z := by
  classical
  let f := repr ℝ Y n z
  let M : Submodule ℤ ℝ := Submodule.span ℤ (f '' (f.support : Set _))
  have : Module.Finite ℤ M := Module.Finite.span_of_finite ℤ (f.support.finite_toSet.image f)
  let b := Module.finBasis ℤ M
  let m : f.support → M := fun σ ↦ ⟨f σ, Submodule.subset_span ⟨σ, σ.2, rfl⟩⟩
  have hsupp : ∀ σ ∈ f.support, range σ ⊆ A := by
    intro σ hσ
    by_contra h
    refine Finsupp.mem_support_iff.1 hσ (map_eq_zero_of_mem
      (f := Finsupp.lapply σ ∘ₗ (repr ℝ Y n).toLinearMap) (fun τ hτ ↦ ?_) hz)
    rw [LinearMap.comp_apply, LinearEquiv.coe_coe, repr_simplexChain, Finsupp.lapply_apply,
      Finsupp.single_apply, if_neg fun e ↦ h (by rw [← e]; exact hτ)]
  refine ⟨_, fun j ↦ (b j : ℝ),
    fun j ↦ ∑ σ : f.support, b.repr (m σ) j • SingularSimplex.toChain σ.1,
    b.linearIndependent.map' M.subtype M.ker_subtype,
    fun j ↦ sum_mem fun σ _ ↦ zsmul_mem (toChain_mem_chainsOf (hsupp σ.1 σ.2)) _, ?_⟩
  calc ∑ j, (b j : ℝ) •
        coeffChain ℝ n (∑ σ : f.support, b.repr (m σ) j • SingularSimplex.toChain σ.1)
      = ∑ σ : f.support, ∑ j, ((b.repr (m σ) j • (b j : ℝ)) • simplexChain ℝ σ.1) := by
        simp only [map_sum, map_zsmul, coeffChain, evalChain_toChain, Finset.smul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun σ _ ↦ Finset.sum_congr rfl fun j _ ↦ by
          rw [smul_comm, smul_assoc]
    _ = ∑ σ : f.support, f σ.1 • simplexChain ℝ σ.1 := Finset.sum_congr rfl fun σ _ ↦ by
        rw [← Finset.sum_smul]
        congr 1
        simpa only [Submodule.coe_sum, Submodule.coe_smul_of_tower] using
          congrArg Subtype.val (b.sum_repr (m σ))
    _ = z := by
        rw [Finset.sum_coe_sort f.support (fun σ ↦ f σ • simplexChain ℝ σ)]
        exact (repr ℝ Y n).symm_apply_apply z

/-- Integral chains combined with coefficients independent over the integers to zero are zero. -/
theorem eq_zero_of_sum_smul_coeffChain_eq_zero {Y : Type} [TopologicalSpace Y] {n r : ℕ}
    {c : Fin r → ℝ} (hc : LinearIndependent ℤ c) {a : Fin r → singularChains Y n}
    (h : ∑ j, c j • coeffChain ℝ n (a j) = 0) (j : Fin r) : a j = 0 := by
  have hrepr : ∀ (x : singularChains Y n) σ,
      repr ℝ Y n (coeffChain ℝ n x) σ = ((repr ℤ Y n x σ : ℤ) : ℝ) := fun x σ ↦
    DFunLike.congr_fun (singularChains_addHom_ext
      (f := (Finsupp.applyAddHom σ).comp
        ((repr ℝ Y n).toLinearMap.toAddMonoidHom.comp (coeffChain ℝ n)))
      (g := (Int.castAddHom ℝ).comp
        ((Finsupp.applyAddHom σ).comp (repr ℤ Y n).toLinearMap.toAddMonoidHom)) fun τ ↦ by
      classical
      simp only [AddMonoidHom.comp_apply, coeffChain, evalChain_toChain]
      show repr ℝ Y n (simplexChain ℝ τ) σ = ((repr ℤ Y n (simplexChain ℤ τ) σ : ℤ) : ℝ)
      rw [repr_simplexChain, repr_simplexChain, Finsupp.single_apply, Finsupp.single_apply]
      split_ifs <;> simp) x
  refine (repr ℤ Y n).map_eq_zero_iff.1 (Finsupp.ext fun σ ↦ ?_)
  refine Fintype.linearIndependent_iff.1 hc (fun i ↦ repr ℤ Y n (a i) σ) ?_ j
  have h' := DFunLike.congr_fun (congrArg (repr ℝ Y n) h) σ
  simpa [map_sum, map_smul, hrepr, mul_comm] using h'

theorem coeffChain_mem (R : Type) [CommRing R] {Y : Type} [TopologicalSpace Y] {A : Set Y} {n : ℕ}
    {c : singularChains Y n} (hc : c ∈ chainsWithin A n) :
    coeffChain R n c ∈ chainsSupportedIn R n A :=
  map_mem_of_mem_chainsOf (coeffChain R n) (H := (chainsSupportedIn R n A).toAddSubgroup)
    (fun σ hσ ↦ by
      rw [coeffChain, evalChain_toChain]
      exact SingularChainsOver.simplexChain_mem hσ) hc

theorem sum_smul_coeffChain_mem {Y : Type} [TopologicalSpace Y] {A : Set Y} {n r : ℕ}
    (c : Fin r → ℝ) {a : Fin r → singularChains Y n} (ha : ∀ j, a j ∈ chainsWithin A n) :
    ∑ j, c j • coeffChain ℝ n (a j) ∈ chainsSupportedIn ℝ n A :=
  Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (coeffChain_mem ℝ (ha j))

/-- A real cycle in the union of the cells of dimension less than `k` bounds there as soon as its
degree is at least `k`. -/
theorem exists_d_eq_of_mem_skeletonLT {k n : ℕ} (hkn : k ≤ n)
    {z : (singularChainsOver ℝ X).X n}
    (hz : z ∈ chainsSupportedIn ℝ n (RelCWComplex.skeletonLT (univ : Set X) (k : ℕ) : Set X))
    (hd : ((singularChainsOver ℝ X).d n (n - 1)).hom z = 0) :
    ∃ u ∈ chainsSupportedIn ℝ (n + 1) (RelCWComplex.skeletonLT (univ : Set X) (k : ℕ) : Set X),
      ((singularChainsOver ℝ X).d (n + 1) n).hom u = z := by
  rcases n with _ | n
  · obtain rfl := Nat.le_zero.1 hkn
    rw [Nat.cast_zero, CWComplex.skeletonLT_zero_eq_empty, chainsSupportedIn_empty,
      Submodule.mem_bot] at hz
    exact ⟨0, zero_mem _, by rw [map_zero, hz]⟩
  obtain ⟨r, c, a, hc, ha, rfl⟩ := exists_eq_sum_smul_coeffChain hz
  have ha' : ∀ j, singularBoundary X n (a j) = 0 := by
    refine eq_zero_of_sum_smul_coeffChain_eq_zero hc ?_
    refine Eq.trans ?_ hd
    simp only [map_sum, map_smul, ← d_coeffChain]
    rfl
  choose u hu' hu using fun j ↦ exists_boundary_eq_of_mem_skeletonLT hkn (ha j) (ha' j)
  refine ⟨∑ j, c j • coeffChain ℝ (n + 2) (u j), sum_smul_coeffChain_mem c hu', ?_⟩
  simp only [map_sum, map_smul]
  exact Finset.sum_congr rfl fun j _ ↦ congrArg (c j • ·) ((d_coeffChain ℝ (u j)).trans
    (congrArg (coeffChain ℝ (n + 1)) (hu j)))

end Canon

end
