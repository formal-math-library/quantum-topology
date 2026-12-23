import Canon.Topology.CWComplex.Classical.Neighborhood
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Topology.Coherent
import Mathlib.Topology.Instances.RatLemmas

open Set Metric Topology

noncomputable section

namespace Topology

/-- A finite family of cells covering the space gives it the weak topology. -/
theorem hasWeakTopology_of_finite {X : Type*} [TopologicalSpace X] {ι : Type*} [Finite ι]
    (e : ι → Set X) (he : ⋃ i, e i = univ) : HasWeakTopology e := by
  refine IsCoherentWith.of_isClosed fun t ht ↦ ?_
  have hcl : ∀ i, IsClosed (closure (e i) ∩ t) := fun i ↦ by
    rw [← Subtype.image_preimage_coe]
    exact isClosed_closure.isClosedEmbedding_subtypeVal.isClosedMap _ (ht _ ⟨i, rfl⟩)
  have : t = ⋃ i, closure (e i) ∩ t := by
    refine Subset.antisymm (fun x hx ↦ ?_) (iUnion_subset fun i ↦ inter_subset_right)
    obtain ⟨i, hi⟩ := mem_iUnion.1 (he.symm ▸ mem_univ x : x ∈ ⋃ i, e i)
    exact mem_iUnion.2 ⟨i, subset_closure hi, hx⟩
  rw [this]
  exact isClosed_iUnion_of_finite hcl

/-- The open cells of a CW complex give it the weak topology. -/
theorem hasWeakTopology_openCell {X : Type*} [TopologicalSpace X] [CWSpace X] :
    HasWeakTopology
      (fun c : Σ n, RelCWComplex.cell (univ : Set X) n ↦ RelCWComplex.openCell c.1 c.2) := by
  refine IsCoherentWith.of_isClosed fun t ht ↦ ?_
  refine (CWComplex.closed (univ : Set X) t (subset_univ t)).2 fun n j ↦ ?_
  have h := ht _ ⟨⟨n, j⟩, rfl⟩
  have h' := isClosed_closure.isClosedEmbedding_subtypeVal.isClosedMap _ h
  simp only [Subtype.image_preimage_coe, RelCWComplex.closure_openCell_eq_closedCell] at h'
  rwa [inter_comm]

/-- Non-instance: the decomposition of `ℝ` into its points does not give `ℝ` the weak topology
(every set meets every point in a closed set). -/
theorem not_hasWeakTopology_points_real : ¬ HasWeakTopology (fun x : ℝ ↦ ({x} : Set ℝ)) := by
  intro h
  have hc : IsClosed (Ioi (0 : ℝ)) := h.isClosed_iff.2 fun s ⟨x, hx⟩ ↦ by
    subst hx
    dsimp only
    have : Subsingleton (closure ({x} : Set ℝ)) := by
      rw [closure_singleton]
      infer_instance
    exact (Set.subsingleton_of_subsingleton).isClosed
  have := hc.closure_eq
  rw [closure_Ioi] at this
  have h0 : (0 : ℝ) ∈ Ioi 0 := by
    rw [← this]
    exact self_mem_Ici
  exact lt_irrefl (0 : ℝ) h0

/-- A finite family of cells is closure-finite. -/
theorem isClosureFinite_of_finite {X : Type*} [TopologicalSpace X] {ι : Type*} [Finite ι]
    (e : ι → Set X) : IsClosureFinite e :=
  fun _ ↦ Set.toFinite _

/-- The cells of `ℝ` with `0`-cells the integers and `1`-cells the intervals `(n, n + 1)`. -/
def integerCells : ℤ ⊕ ℤ → Set ℝ
  | .inl n => {(n : ℝ)}
  | .inr n => Ioo (n : ℝ) (n + 1)

/-- The CW decomposition of `ℝ` along the integers, with infinitely many cells, is
closure-finite. -/
theorem isClosureFinite_integerCells : IsClosureFinite integerCells := by
  rintro (n | n)
  · refine (finite_singleton (Sum.inl n : ℤ ⊕ ℤ)).subset ?_
    rintro (m | m) ⟨x, hx, hm⟩
    · simp only [integerCells, closure_singleton, mem_singleton_iff] at hx hm
      have : n = m := by exact_mod_cast hx.symm.trans hm
      simp [this]
    · simp only [integerCells, closure_singleton, mem_singleton_iff, mem_Ioo] at hx hm
      subst hx
      have h1 : m < n := by exact_mod_cast hm.1
      have h2 : n < m + 1 := by exact_mod_cast hm.2
      omega
  · refine (Set.toFinite ({Sum.inl n, Sum.inl (n + 1), Sum.inr n} : Set (ℤ ⊕ ℤ))).subset ?_
    have hne : (n : ℝ) ≠ n + 1 := by linarith
    rintro (m | m) ⟨x, hx, hm⟩
    · simp only [integerCells, closure_Ioo hne, mem_Icc, mem_singleton_iff] at hx hm
      subst hm
      have h1 : n ≤ m := by exact_mod_cast hx.1
      have h2 : m ≤ n + 1 := by exact_mod_cast hx.2
      have : m = n ∨ m = n + 1 := by omega
      rcases this with rfl | rfl <;> simp
    · simp only [integerCells, closure_Ioo hne, mem_Icc, mem_Ioo] at hx hm
      have h1 : m < n + 1 := by exact_mod_cast hm.1.trans_le hx.2
      have h2 : n < m + 1 := by exact_mod_cast hx.1.trans_lt hm.2
      have : m = n := by omega
      simp [this]

/-- `ℝ` cut into the irrationals and the single rational points. -/
def irrationalRationalCells : Option ℚ → Set ℝ
  | none => {x | Irrational x}
  | some q => {(q : ℝ)}

/-- Non-instance: the closure of the irrationals (all of `ℝ`) meets every rational point, so the
decomposition of `ℝ` into the irrationals and the rational points is not closure-finite. -/
theorem not_isClosureFinite_irrationalRationalCells :
    ¬ IsClosureFinite irrationalRationalCells := by
  intro h
  refine (h none).not_infinite (infinite_of_injective_forall_mem (Option.some_injective ℚ) ?_)
  intro q
  refine ⟨(q : ℝ), ?_, rfl⟩
  simp [irrationalRationalCells, dense_irrational.closure_eq]

section EpsNbhd

variable {X : Type*} [TopologicalSpace X] (C : Set X) [CWComplex C]

/-- Degenerate case: `N_ε(∅) = ∅`, for every `ε`. -/
theorem CWComplex.epsNbhd_empty (ε : ∀ n, RelCWComplex.cell C n → ℝ) :
    CWComplex.epsNbhd C ∅ ε = ∅ := by
  have h : ∀ n, CWComplex.epsNbhdStage C ∅ ε n = ∅ := by
    intro n
    induction n with
    | zero => simp [CWComplex.epsNbhdStage]
    | succ n ih => simp [CWComplex.epsNbhdStage, ih]
  simp [CWComplex.epsNbhd, h]

/-- `N_ε(A)` contains `A ∩ C` when every `ε n i` is positive. -/
theorem CWComplex.inter_subset_epsNbhd (A : Set X) (ε : ∀ n, RelCWComplex.cell C n → ℝ)
    (hε : ∀ n i, 0 < ε n i) : A ∩ C ⊆ CWComplex.epsNbhd C A ε := by
  rintro x ⟨hA, hC⟩
  rw [← CWComplex.iUnion_openCell_eq_complex (C := C)] at hC
  obtain ⟨n, j, hx⟩ := mem_iUnion₂.1 hC
  refine mem_iUnion.2 ⟨n, ?_⟩
  cases n with
  | zero => exact ⟨hA, mem_iUnion.2 ⟨j, hx⟩⟩
  | succ n =>
    obtain ⟨y, hy, rfl⟩ := hx
    rw [CWComplex.epsNbhdStage]
    refine mem_union_right _ (mem_iUnion.2 ⟨j, y, ⟨hy, Or.inl ⟨y, hy, hA, ?_⟩⟩, rfl⟩)
    simpa using hε (n + 1) j

/-- The collar of width `ε` over `N_ε^n(A)`: if the characteristic map of an `(n+1)`-cell sends a
boundary point `θ` into `N_ε^n(A)`, it sends `r • θ` into `N_ε^{n+1}(A)` for `1 - ε < r ≤ 1`. -/
theorem CWComplex.map_smul_mem_epsNbhdStage_succ (A : Set X)
    (ε : ∀ n, RelCWComplex.cell C n → ℝ) (n : ℕ) (i : RelCWComplex.cell C (n + 1))
    {θ : Fin (n + 1) → ℝ} (hθ : θ ∈ sphere (0 : Fin (n + 1) → ℝ) 1)
    (hmem : RelCWComplex.map (n + 1) i θ ∈ CWComplex.epsNbhdStage C A ε n)
    {r : ℝ} (hr0 : 0 ≤ r) (hr : 1 - ε (n + 1) i < r) (hr1 : r ≤ 1) :
    RelCWComplex.map (n + 1) i (r • θ) ∈ CWComplex.epsNbhdStage C A ε (n + 1) := by
  rw [CWComplex.epsNbhdStage]
  rcases hr1.eq_or_lt with rfl | hlt
  · rw [one_smul]
    exact mem_union_left _ hmem
  · refine mem_union_right _ (mem_iUnion.2 ⟨i, r • θ, ⟨?_, Or.inr ⟨r, θ, hθ, hr0, hr, hr1,
      rfl, hmem⟩⟩, rfl⟩)
    rw [mem_sphere_zero_iff_norm] at hθ
    rw [mem_ball_zero_iff, norm_smul, hθ, mul_one, Real.norm_eq_abs, abs_of_nonneg hr0]
    exact hlt

end EpsNbhd

/-- A point is an ENR. It embeds in `ℝ¹` as the
origin, a retract of all of `ℝ¹` (the constant map). -/
theorem isEuclideanNeighborhoodRetract_unit : IsEuclideanNeighborhoodRetract Unit :=
  ⟨1, fun _ ↦ 0, (continuous_const.isClosedEmbedding fun _ _ _ ↦ rfl).isEmbedding, univ,
    isOpen_univ, subset_univ _, fun _ ↦ 0, continuousOn_const, fun _ _ ↦ ⟨(), rfl⟩,
    fun _ ⟨_, hx⟩ ↦ hx⟩

/-- Test, easiest instance (a `0`-dimensional finite simplicial complex): two points, embedded
in `ℝ¹` as `0` and `1`, form an ENR. They are no retract of `ℝ¹`, which is connected. -/
theorem isEuclideanNeighborhoodRetract_bool : IsEuclideanNeighborhoodRetract Bool := by
  let e : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ ↦ 1
  let i : Bool → EuclideanSpace ℝ (Fin 1) := fun b ↦ if b then e else 0
  let f : ℝ → ℝ := fun t ↦ max 0 (min 1 (3 * t - 1))
  have he0 : e 0 = 1 := rfl
  have he : e ≠ 0 := by
    intro h
    have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0) h
    simp [he0] at h0
  have hinj : Function.Injective i := by
    intro a b h
    cases a <;> cases b <;> simp [i] at h ⊢ <;> first | exact he h.symm | exact he h
  have hc : Continuous fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0 := PiLp.continuous_apply 2 _ 0
  refine ⟨1, i, (continuous_of_discreteTopology.isClosedEmbedding hinj).isEmbedding,
    {x | x 0 < 1 / 3} ∪ {x | 2 / 3 < x 0}, (isOpen_lt hc continuous_const).union
      (isOpen_lt continuous_const hc), ?_, fun x ↦ f (x 0) • e, ?_, ?_, ?_⟩
  · rintro _ ⟨b, rfl⟩
    cases b
    · left; simp [i]
    · right; simp [i, he0]; norm_num
  · exact (((continuous_const.max (continuous_const.min
      ((continuous_const.mul hc).sub continuous_const))).smul continuous_const)).continuousOn
  · rintro x (hx | hx)
    · refine ⟨false, ?_⟩
      have hx' : x 0 < 1 / 3 := hx
      have : f (x 0) = 0 := by
        simp only [f]
        rw [max_eq_left (min_le_of_right_le (by linarith))]
      simp [i, this]
    · refine ⟨true, ?_⟩
      have hx' : 2 / 3 < x 0 := hx
      have : f (x 0) = 1 := by
        simp only [f]
        rw [min_eq_left (by linarith), max_eq_right zero_le_one]
      simp [i, this]
  · rintro _ ⟨b, rfl⟩
    cases b
    · simp [i, f]
    · simp only [i, f, if_true, he0]
      norm_num

/-- Non-instance: `ℚ` is not an ENR. A small ball around a point of its image in `ℝⁿ` is
connected, so its image under a retraction would be a connected subset of `ℚ` with two points. -/
theorem not_isEuclideanNeighborhoodRetract_rat : ¬ IsEuclideanNeighborhoodRetract ℚ := by
  rintro ⟨n, i, hi, U, hU, hiU, r, hr, hrU, hri⟩
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hU (i 0) (hiU ⟨0, rfl⟩)
  have hnhds : i ⁻¹' ball (i 0) δ ∈ 𝓝 (0 : ℚ) :=
    hi.continuous.continuousAt (ball_mem_nhds _ hδ)
  obtain ⟨η, hη, hηsub⟩ := Metric.mem_nhds_iff.1 hnhds
  obtain ⟨q, hq0, hqη⟩ := exists_rat_btwn hη
  have hq : q ∈ i ⁻¹' ball (i 0) δ := hηsub (by
    rw [mem_ball, Rat.dist_eq]
    push_cast
    rwa [sub_zero, abs_of_pos hq0])
  set S := r '' ball (i 0) δ
  have hSpre : IsPreconnected S := isPreconnected_ball.image r (hr.mono hball)
  have hSsub : S ⊆ range i := (hrU.mono_left hball).image_subset
  have hT : IsPreconnected (i ⁻¹' S) := by
    rw [← hi.isInducing.isPreconnected_image, image_preimage_eq_of_subset hSsub]
    exact hSpre
  have h0 : (0 : ℚ) ∈ i ⁻¹' S := ⟨i 0, mem_ball_self hδ, hri _ ⟨0, rfl⟩⟩
  have h1 : q ∈ i ⁻¹' S := ⟨i q, hq, hri _ ⟨q, rfl⟩⟩
  have := hT.subsingleton h0 h1
  exact (ne_of_lt (by exact_mod_cast hq0 : (0 : ℚ) < q)) this

end Topology
