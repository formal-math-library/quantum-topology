import Canon.Topology.CWComplex.StronglyCellular
import Canon.Lemmas.Topology.CWComplex.OrbiCells
import Canon.Lemmas.Topology.CWComplex.SineTube
import Mathlib.Topology.CWComplex.Classical.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Topology.Maps.Proper.Basic

/-!
# Tests for orbi-cell complexes and cellular maps in the strong sense

Examples: a space with Mathlib's structure of a CW complex, the real line with the integers as
vertices and the interval `[0, 1]` with the vertex `1` and one orbi-cell.  Properties: the
closure of a cell is the image of a closed disc, so it is compact and path connected and a tube
around the topologist's sine curve is no cell of its compact closure; the skeleta increase, cover the space and are closed; the frontier of an edge consists of vertices; a
closed cell is a point, so a non-empty complex has a vertex and the circle is no single orbi-cell;
the line is no complex of vertices alone and a point is no cell of dimension one.  A strongly cellular map is cellular in the usual sense
and keeps the dimension of the cell of every point; the identity is one and they compose.  On the
line the translation by one is strongly cellular, while the doubling map, which is cellular, and
the halving map are not; the folding of the line onto the interval is strongly cellular.
-/

namespace Topology

open Set

variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

namespace OrbiCellComplex

/-- The skeleta increase. -/
theorem skeleton_mono (K : OrbiCellComplex X) {i i' : ℕ} (h : i ≤ i') :
    K.skeleton i ⊆ K.skeleton i' := fun x hx => by
  simp only [skeleton, mem_iUnion] at hx ⊢
  obtain ⟨j, hj, hxj⟩ := hx
  exact ⟨j, hj.trans h, hxj⟩

/-- The skeleta cover the space. -/
theorem iUnion_skeleton (K : OrbiCellComplex X) : ⋃ i, K.skeleton i = univ :=
  eq_univ_of_forall fun x => by
    obtain ⟨j, hj⟩ := K.exists_mem_cell x
    simp only [skeleton, mem_iUnion]
    exact ⟨K.dim j, j, le_rfl, hj⟩

/-- A point lies in one cell only. -/
theorem eq_of_mem_cell (K : OrbiCellComplex X) {j k : K.ι} {x : X} (hj : x ∈ K.cell j)
    (hk : x ∈ K.cell k) : j = k := by
  by_contra hne
  exact Set.disjoint_left.1 (K.pairwise_disjoint hne) hj hk

/-- A point of the closure of a cell of dimension at most `i` lies in the `i`-skeleton. -/
theorem closure_cell_subset_skeleton (K : OrbiCellComplex X) {i : ℕ} {j : K.ι}
    (hj : K.dim j ≤ i) : closure (K.cell j) ⊆ K.skeleton i := fun x hx => by
  simp only [skeleton, mem_iUnion]
  by_cases hxj : x ∈ K.cell j
  · exact ⟨j, hj, hxj⟩
  · obtain ⟨k, hk, hxk⟩ := K.exists_dim_lt j x hx hxj
    exact ⟨k, hk.le.trans hj, hxk⟩

/-- The skeleta are closed. -/
theorem isClosed_skeleton (K : OrbiCellComplex X) (i : ℕ) : IsClosed (K.skeleton i) := by
  refine K.isClosed_of_inter_closure _ fun j => ?_
  have h : K.skeleton i ∩ closure (K.cell j) =
      (⋃ k ∈ {k | K.dim k ≤ i ∧ (closure (K.cell j) ∩ K.cell k).Nonempty},
        closure (K.cell k)) ∩ closure (K.cell j) := by
    refine Subset.antisymm (fun x ⟨hx, hxj⟩ => ⟨?_, hxj⟩) (fun x ⟨hx, hxj⟩ => ⟨?_, hxj⟩)
    · simp only [skeleton, mem_iUnion] at hx
      obtain ⟨k, hk, hxk⟩ := hx
      exact mem_biUnion ⟨hk, x, hxj, hxk⟩ (subset_closure hxk)
    · obtain ⟨k, hk, hxk⟩ := mem_iUnion₂.1 hx
      exact K.closure_cell_subset_skeleton hk.1 hxk
  rw [h]
  exact (((K.finite_inter_closure j).subset fun k hk => hk.2).isClosed_biUnion
    fun k _ => isClosed_closure).inter isClosed_closure

/-- A cell of dimension zero is a single point. -/
theorem exists_cell_eq_singleton (K : OrbiCellComplex X) {j : K.ι} (hj : K.dim j = 0) :
    ∃ a, K.cell j = {a} := by
  obtain ⟨Γ, φ, -, hφ, -⟩ := K.exists_orbitMap j
  have : Subsingleton (EuclideanSpace ℝ (Fin (K.dim j))) := by rw [hj]; infer_instance
  refine ⟨φ 0, Subset.antisymm (fun x hx => ?_) (singleton_subset_iff.2 (φ 0).2)⟩
  obtain ⟨v, hv⟩ := hφ.surjective ⟨x, hx⟩
  rw [Subsingleton.elim v 0] at hv
  exact congrArg Subtype.val hv.symm

/-- The line is no complex of vertices alone, which would be discrete. -/
theorem exists_zero_lt_dim_real (K : OrbiCellComplex ℝ) : ∃ j, 0 < K.dim j := by
  by_contra! h
  have hd : IsClosed ({0}ᶜ : Set ℝ) := by
    refine K.isClosed_of_inter_closure _ fun j => ?_
    obtain ⟨a, ha⟩ := K.exists_cell_eq_singleton (Nat.le_zero.1 (h j))
    rw [ha, closure_singleton]
    exact ((finite_singleton a).subset inter_subset_right).isClosed
  exact not_isOpen_singleton (0 : ℝ) (isClosed_compl_iff.1 hd)

/-- The closure of a cell is the image of the closed disc under a continuous map: the open disc is
dense in the closed one, whose image is closed. -/
theorem exists_range_eq_closure_cell (K : OrbiCellComplex X) (j : K.ι) :
    ∃ Φ : C(Metric.closedBall (0 : EuclideanSpace ℝ (Fin (K.dim j))) 1, X),
      range Φ = closure (K.cell j) := by
  have := K.t2Space
  obtain ⟨Γ, φ, -, hφ, -, Φ, hΦ⟩ := K.exists_orbitMap j
  refine ⟨Φ, Subset.antisymm ?_ (closure_minimal (fun x hx => ?_)
    (isCompact_range Φ.continuous).isClosed)⟩
  · rintro _ ⟨w, rfl⟩
    refine map_mem_closure (s := Subtype.val ⁻¹' Metric.ball (0 : EuclideanSpace ℝ _) 1)
      Φ.continuous ?_ fun u hu => ?_
    · rw [Topology.IsInducing.subtypeVal.closure_eq_preimage_closure_image, mem_preimage,
        Subtype.image_preimage_coe, inter_eq_right.2 Metric.ball_subset_closedBall,
        closure_ball _ one_ne_zero]
      exact w.2
    · obtain ⟨v, hv⟩ := Homeomorph.unitBall.surjective
        (⟨u.1, hu⟩ : Metric.ball (0 : EuclideanSpace ℝ (Fin (K.dim j))) 1)
      have h : u = inclusion Metric.ball_subset_closedBall (Homeomorph.unitBall v) :=
        Subtype.ext (congrArg Subtype.val hv).symm
      rw [h, hΦ]
      exact (φ v).2
  · obtain ⟨v, hv⟩ := hφ.surjective ⟨x, hx⟩
    exact ⟨inclusion Metric.ball_subset_closedBall (Homeomorph.unitBall v),
      (hΦ v).trans (congrArg Subtype.val hv)⟩

/-- The closure of a cell is compact. -/
theorem isCompact_closure (K : OrbiCellComplex X) (j : K.ι) : IsCompact (closure (K.cell j)) := by
  obtain ⟨Φ, hΦ⟩ := K.exists_range_eq_closure_cell j
  exact hΦ ▸ isCompact_range Φ.continuous

/-- The closure of a cell is path connected. -/
theorem isPathConnected_closure_cell (K : OrbiCellComplex X) (j : K.ι) :
    IsPathConnected (closure (K.cell j)) := by
  obtain ⟨Φ, hΦ⟩ := K.exists_range_eq_closure_cell j
  have : PathConnectedSpace (Metric.closedBall (0 : EuclideanSpace ℝ (Fin (K.dim j))) 1) :=
    isPathConnected_iff_pathConnectedSpace.1 ((convex_closedBall _ _).isPathConnected
      (Metric.nonempty_closedBall.2 zero_le_one))
  exact hΦ ▸ isPathConnected_range Φ.continuous

/-- The tube around the sine curve, a plane dense in a compact space, is no cell: its closure is
not path connected. -/
theorem cell_ne_range_sineTube (K : OrbiCellComplex.{0} sineTubeSpace) (j : K.ι) :
    K.cell j ≠ (↑) ⁻¹' range sineTube := fun h => by
  refine not_pathConnected_sineTubeSpace fun p q => ?_
  have hd : closure (K.cell j) = univ := eq_univ_of_forall fun x => by
    rw [h]
    exact mem_closure_sineTube x
  exact ((K.isPathConnected_closure_cell j).joinedIn p (hd ▸ trivial) q (hd ▸ trivial)).joined

/-- A closed cell is a point: the quotient map of a finite group is proper, the closure of a cell
is compact, and `ℝⁿ` is compact only for `n = 0`. -/
theorem dim_eq_zero_of_isClosed_cell (K : OrbiCellComplex X) {j : K.ι}
    (hj : IsClosed (K.cell j)) : K.dim j = 0 := by
  obtain ⟨Γ, φ, hΓ, hφ, horbit, -⟩ := K.exists_orbitMap j
  have : Finite Γ := hΓ
  have hclosed : IsClosedMap φ := fun C hC => by
    have hpre : φ ⁻¹' (φ '' C) = ⋃ g : Γ, g.1 '' C := by
      ext w
      constructor
      · rintro ⟨v, hv, h⟩
        obtain ⟨g, hg, rfl⟩ := (horbit v w).1 h
        exact mem_iUnion.2 ⟨⟨g, hg⟩, v, hv, rfl⟩
      · intro hw
        obtain ⟨g, v, hv, rfl⟩ := mem_iUnion.1 hw
        exact ⟨v, hv, (horbit v _).2 ⟨g.1, g.2, rfl⟩⟩
    rw [← hφ.isClosed_preimage, hpre]
    exact isClosed_iUnion_of_finite fun g => g.1.isClosedMap C hC
  have hfib : ∀ y, IsCompact (φ ⁻¹' {y}) := fun y => by
    obtain ⟨v, rfl⟩ := hφ.surjective y
    refine ((finite_range fun g : Γ => g.1 v).subset fun w hw => ?_).isCompact
    obtain ⟨g, hg, rfl⟩ := (horbit v w).1 (Eq.symm hw)
    exact ⟨⟨g, hg⟩, rfl⟩
  have : CompactSpace (K.cell j) :=
    isCompact_iff_compactSpace.1 (hj.closure_eq ▸ K.isCompact_closure j)
  have hcpt : IsCompact (univ : Set (EuclideanSpace ℝ (Fin (K.dim j)))) := by
    simpa using (isProperMap_iff_isClosedMap_and_compact_fibers.2
      ⟨hφ.continuous, hclosed, hfib⟩).isCompact_preimage isCompact_univ
  by_contra hd
  have : NeZero (K.dim j) := ⟨hd⟩
  exact not_compactSpace_iff.2 inferInstance (isCompact_univ_iff.1 hcpt)

/-- A non-empty complex has a vertex: a cell of least dimension is closed. -/
theorem exists_dim_eq_zero [Nonempty X] (K : OrbiCellComplex X) : ∃ j, K.dim j = 0 := by
  classical
  obtain ⟨j₀, -⟩ := K.exists_mem_cell (Classical.arbitrary X)
  have h : ∃ n, ∃ j, K.dim j = n := ⟨_, j₀, rfl⟩
  obtain ⟨j, hj⟩ := Nat.find_spec h
  refine ⟨j, K.dim_eq_zero_of_isClosed_cell (isClosed_of_closure_subset fun x hx => ?_)⟩
  by_contra hxj
  obtain ⟨k, hk, -⟩ := K.exists_dim_lt j x hx hxj
  exact Nat.find_min h (hj ▸ hk) ⟨k, rfl⟩

/-- A point is a vertex. -/
theorem exists_vertex_unit (K : OrbiCellComplex.{0} Unit) : ∃ j, K.dim j = 0 :=
  K.exists_dim_eq_zero

/-- The circle is not one orbi-cell, though it is the quotient of the line by the integers. -/
theorem cell_ne_univ_circle (K : OrbiCellComplex Circle) (j : K.ι) : K.cell j ≠ univ := fun h => by
  obtain ⟨a, ha⟩ := K.exists_cell_eq_singleton
    (K.dim_eq_zero_of_isClosed_cell (j := j) (h ▸ isClosed_univ))
  have h1 : (1 : Circle) = a := by simpa [ha] using (h.ge (mem_univ (1 : Circle)))
  have h2 : Circle.exp Real.pi = a := by simpa [ha] using (h.ge (mem_univ (Circle.exp Real.pi)))
  have h3 := congrArg (fun z : Circle => (z : ℂ)) (h2.trans h1.symm)
  simp [Circle.coe_exp, Complex.exp_pi_mul_I] at h3
  norm_num at h3

/-- In a complex on the interval `[0, 2]` the frontier of an edge consists of vertices. -/
theorem closure_diff_subset_skeleton_zero (K : OrbiCellComplex.{0} (Icc (0 : ℝ) 2)) {j : K.ι}
    (hj : K.dim j = 1) : closure (K.cell j) \ K.cell j ⊆ K.skeleton 0 := fun x hx => by
  obtain ⟨k, hk, hxk⟩ := K.exists_dim_lt j x hx.1 hx.2
  simp only [skeleton, mem_iUnion]
  exact ⟨k, by omega, hxk⟩

/-- A cell of positive dimension of a complex on the line misses the vertices. -/
theorem disjoint_skeleton_zero (K : OrbiCellComplex.{0} ℝ) {j : K.ι} (hj : 0 < K.dim j) :
    Disjoint (K.cell j) (K.skeleton 0) := Set.disjoint_left.2 fun x hxj hx => by
  simp only [skeleton, mem_iUnion] at hx
  obtain ⟨k, hk, hxk⟩ := hx
  rw [K.eq_of_mem_cell hxj hxk] at hj
  omega

/-- Every complex on the line has a vertex: the line is not a single cell. -/
theorem exists_vertex_real (K : OrbiCellComplex.{0} ℝ) : ∃ j, K.dim j = 0 :=
  K.exists_dim_eq_zero

/-- The line with the integers as vertices. -/
noncomputable def line : OrbiCellComplex ℝ where
  ι := Bool × ℤ
  cell := Real.lineCell
  dim := Real.lineCellDim
  t2Space := inferInstance
  pairwise_disjoint := pairwise_disjoint_lineCell
  exists_mem_cell := exists_mem_lineCell
  exists_orbitMap := exists_orbitMap_lineCell
  exists_dim_lt := exists_dim_lt_lineCell
  finite_inter_closure := finite_inter_closure_lineCell
  isClosed_of_inter_closure := isClosed_of_inter_closure_lineCell

/-- The interval `[0, 1]` folded from `[-1, 1]`: the vertex `1` and the orbi-cell `[0, 1)`, the
line modulo the reflection. -/
noncomputable def foldedInterval : OrbiCellComplex (Icc (0 : ℝ) 1) where
  ι := Bool
  cell b := if b then (↑) ⁻¹' Ico (0 : ℝ) (0 + 1) else {⟨1, zero_le_one, le_rfl⟩}
  dim b := if b then 1 else 0
  t2Space := inferInstance
  pairwise_disjoint b c h := by
    have hd : ∀ x : Icc (0 : ℝ) 1, x = ⟨1, zero_le_one, le_rfl⟩ →
        (x : ℝ) ∈ Ico (0 : ℝ) (0 + 1) → False := fun x hx hy => by
      rw [hx] at hy
      simp at hy
    rcases b <;> rcases c
    · exact absurd rfl h
    · exact Set.disjoint_left.2 fun x hx hy => hd x hx hy
    · exact Set.disjoint_left.2 fun x hx hy => hd x hy hx
    · exact absurd rfl h
  exists_mem_cell x := (eq_or_lt_of_le x.2.2).elim (fun h => ⟨false, Subtype.ext h⟩)
    fun h => ⟨true, x.2.1, by rwa [zero_add]⟩
  exists_orbitMap
    | false => exists_orbitMap_singleton _
    | true => exists_orbitMap_Ico 0 fun y hy => ⟨hy.1, by simpa using hy.2⟩
  exists_dim_lt b x hx hne := by
    rcases b with _ | _
    · simp_all
    · refine ⟨false, Nat.zero_lt_one, Subtype.ext ?_⟩
      refine le_antisymm x.2.2 (not_lt.1 fun h => hne ⟨x.2.1, ?_⟩)
      simpa using h
  finite_inter_closure _ := toFinite _
  isClosed_of_inter_closure A h := by
    have hA : A = (A ∩ closure {(⟨1, zero_le_one, le_rfl⟩ : Icc (0 : ℝ) 1)}) ∪
        (A ∩ closure ((↑) ⁻¹' Ico (0 : ℝ) (0 + 1))) := by
      ext x
      refine ⟨fun hx => ?_, fun hx => hx.elim And.left And.left⟩
      rcases eq_or_lt_of_le x.2.2 with h1 | h1
      · exact Or.inl ⟨hx, subset_closure (Subtype.ext h1)⟩
      · exact Or.inr ⟨hx, subset_closure ⟨x.2.1, by rwa [zero_add]⟩⟩
    rw [hA]
    exact (h false).union (h true)

/-- The interval `[0, 1)` is one cell, of dimension one, of a complex on `[0, 1]`. -/
theorem exists_foldedInterval :
    ∃ (K : OrbiCellComplex.{0} (Icc (0 : ℝ) 1)) (j : K.ι),
      K.cell j = {x : Icc (0 : ℝ) 1 | (x : ℝ) < 1} ∧ K.dim j = 1 :=
  ⟨foldedInterval, true, Set.ext fun x =>
    ⟨fun h => by simpa [foldedInterval] using h.2, fun h => ⟨x.2.1, by simpa using h⟩⟩, rfl⟩

/-- The group of the orbi-cell `[0, 1)` is never trivial: a continuous injection of the line
takes no least value. -/
theorem foldedInterval_group_ne_bot
    (Γ : Subgroup (EuclideanSpace ℝ (Fin 1) ≃ₜ EuclideanSpace ℝ (Fin 1)))
    (φ : EuclideanSpace ℝ (Fin 1) → foldedInterval.cell true) (hφ : IsQuotientMap φ)
    (hiff : ∀ v w, φ v = φ w ↔ ∃ g ∈ Γ, g v = w) : Γ ≠ ⊥ := by
  rintro rfl
  let ψ : ℝ → ℝ := fun r => ((φ (lineHomeomorph.symm r) : Icc (0 : ℝ) 1) : ℝ)
  have hψ : Continuous ψ := continuous_subtype_val.comp (continuous_subtype_val.comp
    (hφ.continuous.comp lineHomeomorph.symm.continuous))
  have hi : Function.Injective ψ := fun r r' h => by
    obtain ⟨g, hg, hgv⟩ := (hiff _ _).1 (Subtype.ext (Subtype.ext h))
    rw [Subgroup.mem_bot] at hg
    rw [hg] at hgv
    exact lineHomeomorph.symm.injective hgv
  have h0 : (⟨0, le_rfl, zero_le_one⟩ : Icc (0 : ℝ) 1) ∈ foldedInterval.cell true := by
    simp [foldedInterval]
  obtain ⟨v, hv⟩ := hφ.surjective ⟨_, h0⟩
  have ha : ψ (lineHomeomorph v) = 0 := by simp [ψ, hv]
  have hnn : ∀ r, 0 ≤ ψ r := fun r => (φ _).1.2.1
  rcases hψ.strictMono_of_inj hi with h | h
  · linarith [hnn (lineHomeomorph v - 1),
      h (show lineHomeomorph v - 1 < lineHomeomorph v by linarith)]
  · linarith [hnn (lineHomeomorph v + 1),
      h (show lineHomeomorph v < lineHomeomorph v + 1 by linarith)]

/-- A Mathlib CW complex on the whole space is an orbi-cell complex with trivial groups; its
characteristic maps are those of Mathlib, carried from the cube to the disc. -/
noncomputable def ofCWComplex [T2Space X] [CWComplex (univ : Set X)] : OrbiCellComplex X where
  ι := Σ n, RelCWComplex.cell (univ : Set X) n
  cell j := RelCWComplex.openCell j.1 j.2
  dim := Sigma.fst
  t2Space := inferInstance
  pairwise_disjoint _ _ h := RelCWComplex.disjoint_openCell_of_ne h
  exists_mem_cell x := by
    have hx : x ∈ ⋃ (n : ℕ) (j : RelCWComplex.cell (univ : Set X) n),
        RelCWComplex.openCell n j := by
      rw [CWComplex.iUnion_openCell_eq_complex]; trivial
    simp only [mem_iUnion] at hx
    obtain ⟨n, j, hj⟩ := hx
    exact ⟨⟨n, j⟩, hj⟩
  exists_orbitMap := fun ⟨n, j⟩ => by
    obtain ⟨k, hk, hk'⟩ := exists_homeomorph_image_ball_closedBall n
    let c := RelCWComplex.map (C := (univ : Set X)) n j
    have hsrc : c.source = Metric.ball 0 1 := RelCWComplex.source_eq n j
    have himg : c.target = RelCWComplex.openCell (C := (univ : Set X)) n j := by
      rw [← c.image_source_eq_target, hsrc]; rfl
    let e : Metric.ball (0 : Fin n → ℝ) 1 ≃ₜ RelCWComplex.openCell (C := (univ : Set X)) n j :=
      { toFun := fun v => ⟨c v, himg ▸ c.map_source (hsrc.symm ▸ v.2)⟩
        invFun := fun y => ⟨c.symm y, hsrc ▸ c.map_target (himg.symm ▸ y.2)⟩
        left_inv := fun v => Subtype.ext (c.left_inv (hsrc.symm ▸ v.2))
        right_inv := fun y => Subtype.ext (c.right_inv (himg.symm ▸ y.2))
        continuous_toFun := Continuous.subtype_mk
          (((RelCWComplex.continuousOn n j).mono Metric.ball_subset_closedBall).domRestrict) _
        continuous_invFun := Continuous.subtype_mk
          ((((RelCWComplex.continuousOn_symm n j).mono himg.symm.subset)).domRestrict) _ }
    exact exists_orbitMap_of_ball (c ∘ k)
      ((RelCWComplex.continuousOn n j).comp k.continuous.continuousOn
        fun w hw => hk' ▸ mem_image_of_mem k hw)
      (((k.image _).trans (Homeomorph.setCongr hk)).trans e) fun w => rfl
  exists_dim_lt := fun ⟨n, j⟩ x hx hne => by
    rw [RelCWComplex.closure_openCell_eq_closedCell,
      ← RelCWComplex.cellFrontier_union_openCell_eq_closedCell] at hx
    obtain ⟨I, hI⟩ := CWComplex.cellFrontier_subset_finite_openCell n j
    have h := hI (hx.resolve_right hne)
    simp only [mem_iUnion] at h
    obtain ⟨m, hm, k, -, hk⟩ := h
    exact ⟨⟨m, k⟩, hm, hk⟩
  finite_inter_closure := fun ⟨n, j⟩ => by
    obtain ⟨I, hI⟩ := CWComplex.cellFrontier_subset_finite_openCell n j
    refine ((finite_singleton (⟨n, j⟩ : Σ n, RelCWComplex.cell (univ : Set X) n)).union
      ((Finset.range n).sigma I).finite_toSet).subset ?_
    rintro ⟨m, k⟩ ⟨x, hx, hk⟩
    rw [RelCWComplex.closure_openCell_eq_closedCell,
      ← RelCWComplex.cellFrontier_union_openCell_eq_closedCell] at hx
    rcases hx with hx | hx
    · have h := hI hx
      simp only [mem_iUnion] at h
      obtain ⟨m', hm', k', hk', hx'⟩ := h
      by_cases hne : (⟨m, k⟩ : Σ n, RelCWComplex.cell (univ : Set X) n) = ⟨m', k'⟩
      · exact Or.inr (hne ▸ Finset.mem_sigma.2 ⟨Finset.mem_range.2 hm', hk'⟩)
      · exact absurd hx' (Set.disjoint_left.1 (RelCWComplex.disjoint_openCell_of_ne hne) hk)
    · by_cases hne : (⟨m, k⟩ : Σ n, RelCWComplex.cell (univ : Set X) n) = ⟨n, j⟩
      · exact Or.inl hne
      · exact absurd hx (Set.disjoint_left.1 (RelCWComplex.disjoint_openCell_of_ne hne) hk)
  isClosed_of_inter_closure A h := (CWComplex.closed univ A (subset_univ A)).2 fun n j => by
    simpa only [RelCWComplex.closure_openCell_eq_closedCell] using h ⟨n, j⟩

/-- For a CW complex the skeleta are those of Mathlib. -/
theorem skeleton_ofCWComplex [T2Space X] [CWComplex (univ : Set X)] (i : ℕ) :
    (ofCWComplex (X := X)).skeleton i = (RelCWComplex.skeleton (univ : Set X) i : Set X) := by
  rw [← CWComplex.iUnion_openCell_eq_skeleton]
  ext x
  simp only [skeleton, ofCWComplex, mem_iUnion, Sigma.exists, exists_prop]
  constructor
  · rintro ⟨m, j, hm, hx⟩
    exact ⟨m, by exact_mod_cast Nat.lt_succ_of_le hm, j, hx⟩
  · rintro ⟨m, hm, j, hx⟩
    exact ⟨m, j, Nat.le_of_lt_succ (by exact_mod_cast hm), hx⟩

end OrbiCellComplex

open OrbiCellComplex

variable {K : OrbiCellComplex X} {L : OrbiCellComplex Y} {M : OrbiCellComplex Z}

/-- The identity is strongly cellular. -/
theorem isStronglyCellular_id (K : OrbiCellComplex X) :
    IsStronglyCellular K K (ContinuousMap.id X) :=
  fun _ => rfl

/-- Strongly cellular maps compose. -/
theorem IsStronglyCellular.comp {g : C(Y, Z)} {f : C(X, Y)} (hg : IsStronglyCellular L M g)
    (hf : IsStronglyCellular K L f) : IsStronglyCellular K M (g.comp f) := fun i => by
  rw [ContinuousMap.coe_comp, preimage_comp, hg i, hf i]

/-- A strongly cellular map is cellular: it carries each skeleton into the skeleton of the same
dimension. -/
theorem IsStronglyCellular.mapsTo {f : C(X, Y)} (h : IsStronglyCellular K L f) (i : ℕ) :
    MapsTo f (K.skeleton i) (L.skeleton i) := by
  rw [← h i]
  exact mapsTo_preimage f _

/-- A map is strongly cellular exactly when it carries each point of a cell into a cell of the
same dimension. -/
theorem isStronglyCellular_iff_dim_eq (f : C(X, Y)) :
    IsStronglyCellular K L f ↔ ∀ x j k, x ∈ K.cell j → f x ∈ L.cell k → K.dim j = L.dim k := by
  simp only [IsStronglyCellular, skeleton, Set.ext_iff, mem_preimage, mem_iUnion, exists_prop]
  constructor
  · intro h x j k hj hk
    obtain ⟨j', hj', hxj'⟩ := (h (L.dim k) x).1 ⟨k, le_rfl, hk⟩
    obtain ⟨k', hk', hxk'⟩ := (h (K.dim j) x).2 ⟨j, le_rfl, hj⟩
    exact le_antisymm (K.eq_of_mem_cell hj hxj' ▸ hj') (L.eq_of_mem_cell hk hxk' ▸ hk')
  · intro h i x
    constructor
    · rintro ⟨k, hk, hxk⟩
      obtain ⟨j, hj⟩ := K.exists_mem_cell x
      exact ⟨j, h x j k hj hxk ▸ hk, hj⟩
    · rintro ⟨j, hj, hxj⟩
      obtain ⟨k, hk⟩ := L.exists_mem_cell (f x)
      exact ⟨k, h x j k hxj hk ▸ hj, hk⟩

/-- Between CW complexes of Mathlib a map is strongly cellular exactly when the preimage of each
skeleton is the skeleton of the same dimension. -/
theorem isStronglyCellular_ofCWComplex_iff [T2Space X] [T2Space Y] [CWComplex (univ : Set X)]
    [CWComplex (univ : Set Y)] (f : C(X, Y)) :
    IsStronglyCellular ofCWComplex ofCWComplex f ↔
      ∀ i : ℕ, f ⁻¹' (RelCWComplex.skeleton (univ : Set Y) i : Set Y) =
        RelCWComplex.skeleton (univ : Set X) i := by
  simp only [IsStronglyCellular, skeleton_ofCWComplex]

/-- The vertices of the line are the integers. -/
theorem skeleton_line_zero : line.skeleton 0 = range ((↑) : ℤ → ℝ) :=
  Real.iUnion_lineCell_zero

/-- The other skeleta of the line are the whole line. -/
theorem skeleton_line_succ (i : ℕ) : line.skeleton (i + 1) = univ :=
  Real.iUnion_lineCell_succ i

/-- The line is a complex of dimension one with a vertex. -/
theorem exists_complex_line_with_vertex :
    ∃ K : OrbiCellComplex.{0} ℝ, (∀ j, K.dim j ≤ 1) ∧ ∃ j, K.dim j = 0 :=
  ⟨line, fun j => by rcases j with ⟨_ | _, n⟩ <;> simp [line, Real.lineCellDim],
    (false, 0), rfl⟩

/-- On the line with the integers as vertices, the translation by one is strongly cellular. -/
theorem isStronglyCellular_line_add_one :
    IsStronglyCellular line line ⟨fun x : ℝ => x + 1, by fun_prop⟩ := by
  rintro (_ | i)
  · rw [skeleton_line_zero]
    ext x
    simp only [mem_preimage, ContinuousMap.coe_mk, mem_range]
    constructor
    · rintro ⟨n, hn⟩
      exact ⟨n - 1, by push_cast; linarith⟩
    · rintro ⟨n, rfl⟩
      exact ⟨n + 1, by push_cast; rfl⟩
  · rw [skeleton_line_succ, preimage_univ]

/-- On the line with the integers as vertices, the doubling map is cellular: it carries each
skeleton into itself. -/
theorem mapsTo_line_two_mul (i : ℕ) :
    MapsTo (fun x : ℝ => 2 * x) (line.skeleton i) (line.skeleton i) := by
  rcases i with _ | i
  · rw [skeleton_line_zero]
    rintro _ ⟨n, rfl⟩
    exact ⟨2 * n, by push_cast; rfl⟩
  · rw [skeleton_line_succ]
    exact mapsTo_univ _ _

/-- Whatever complex on the line has the integers as vertices, the doubling map is not strongly
cellular. -/
theorem not_isStronglyCellular_two_mul (K : OrbiCellComplex.{0} ℝ)
    (hK : K.skeleton 0 = range ((↑) : ℤ → ℝ)) :
    ¬ IsStronglyCellular K K ⟨fun x : ℝ => 2 * x, by fun_prop⟩ := by
  intro h
  have h0 := h 0
  rw [hK] at h0
  have hmem : (1 / 2 : ℝ) ∈ (fun x : ℝ => 2 * x) ⁻¹' range ((↑) : ℤ → ℝ) := ⟨1, by norm_num⟩
  rw [show ((fun x : ℝ => 2 * x) ⁻¹' range ((↑) : ℤ → ℝ)) = range ((↑) : ℤ → ℝ) from h0] at hmem
  obtain ⟨n, hn⟩ := hmem
  have h2 : (2 * n : ℤ) = 1 := by
    have : (2 : ℝ) * n = 1 := by rw [hn]; norm_num
    exact_mod_cast this
  omega

/-- On the line with the integers as vertices, the doubling map is not strongly cellular. -/
theorem not_isStronglyCellular_line_two_mul :
    ¬ IsStronglyCellular line line ⟨fun x : ℝ => 2 * x, by fun_prop⟩ :=
  fun h => not_isStronglyCellular_two_mul line skeleton_line_zero h

/-- Whatever complex on the line has the integers as vertices, the halving map is not strongly
cellular, although only vertices go to vertices. -/
theorem not_isStronglyCellular_div_two (K : OrbiCellComplex.{0} ℝ)
    (hK : K.skeleton 0 = range ((↑) : ℤ → ℝ)) :
    ¬ IsStronglyCellular K K ⟨fun x : ℝ => x / 2, by fun_prop⟩ := by
  intro h
  have h0 := h 0
  rw [hK] at h0
  have hmem : ((1 : ℤ) : ℝ) ∈ range ((↑) : ℤ → ℝ) := mem_range_self 1
  rw [← h0] at hmem
  obtain ⟨n, hn⟩ := hmem
  have h2 : (2 * n : ℤ) = 1 := by
    have : (2 : ℝ) * n = 1 := by rw [hn]; norm_num
    exact_mod_cast this
  omega

/-- On the line with the integers as vertices, the halving map is not strongly cellular. -/
theorem not_isStronglyCellular_line_div_two :
    ¬ IsStronglyCellular line line ⟨fun x : ℝ => x / 2, by fun_prop⟩ :=
  fun h => not_isStronglyCellular_div_two line skeleton_line_zero h

/-- The folding `x ↦ |cos (π x)|` of the line onto the interval, with an orbi-cell, is strongly
cellular. -/
theorem isStronglyCellular_fold :
    IsStronglyCellular line foldedInterval
      ⟨fun x : ℝ => ⟨|Real.cos (Real.pi * x)|, abs_nonneg _, Real.abs_cos_le_one _⟩,
        by fun_prop⟩ := by
  rintro (_ | i)
  · rw [skeleton_line_zero]
    ext x
    simp only [skeleton, mem_preimage, mem_iUnion, ContinuousMap.coe_mk, mem_range]
    constructor
    · rintro ⟨_ | _, hb, hx⟩
      · obtain ⟨k, hk⟩ := Real.abs_cos_eq_one_iff.1 (congrArg Subtype.val hx)
        exact ⟨k, mul_left_cancel₀ Real.pi_ne_zero (by linarith)⟩
      · simp [foldedInterval] at hb
    · rintro ⟨k, rfl⟩
      exact ⟨false, le_rfl, Subtype.ext (Real.abs_cos_eq_one_iff.2 ⟨k, mul_comm _ _⟩)⟩
  · rw [skeleton_line_succ]
    refine eq_univ_of_forall fun x => ?_
    obtain ⟨j, hj⟩ := foldedInterval.exists_mem_cell
      ⟨|Real.cos (Real.pi * x)|, abs_nonneg _, Real.abs_cos_le_one _⟩
    simp only [skeleton, mem_preimage, mem_iUnion]
    exact ⟨j, by rcases j <;> simp [foldedInterval], hj⟩

end Topology
