import Canon.Lemmas.Topology.RealInfinityStages
import Canon.Topology.CWComplex.Classical.Basic.Widening.FurtherChecks
import Canon.Lemmas.Topology.CWComplex.FiniteSpaces
import Canon.Lemmas.Topology.CWComplex.SphereWedge
import Canon.Lemmas.Topology.FinsuppDirectLimit
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.CWComplex.Classical.Subcomplex
import Mathlib.Topology.Order.DenselyOrdered
import Mathlib.Topology.Instances.RatLemmas
import Mathlib.Topology.Instances.Real.Lemmas

namespace Topology.DirectLimit.Sanity

open Set Topology

section General

variable {X : Type*} (S : ℕ → Set X) (t : ∀ k, TopologicalSpace (S k))

/-- A set is open in the direct limit topology exactly when its trace on every stage is open in
that stage. -/
theorem isOpen_iff (A : Set X) :
    IsOpen[directLimitTopology S t] A ↔ ∀ k, IsOpen[t k] (((↑) : S k → X) ⁻¹' A) := by
  simp only [isOpen_iSup_iff, isOpen_coinduced]

/-- A set is closed in the direct limit topology exactly when its trace on every stage is closed
in that stage. -/
theorem isClosed_iff (A : Set X) :
    IsClosed[directLimitTopology S t] A ↔ ∀ k, IsClosed[t k] (((↑) : S k → X) ⁻¹' A) := by
  simp only [← isOpen_compl_iff, isOpen_iff, preimage_compl]

/-- Every stage includes continuously into the union. -/
theorem continuous_inclusion (k : ℕ) :
    @Continuous (S k) X (t k) (directLimitTopology S t) (↑) :=
  continuous_iff_coinduced_le.2 (le_iSup (fun k ↦ (t k).coinduced ((↑) : S k → X)) k)

/-- The universal property of the colimit: a map out of the union is continuous exactly when its
restriction to every stage is continuous. -/
theorem continuous_iff {Y : Type*} [TopologicalSpace Y] (f : X → Y) :
    @Continuous X Y (directLimitTopology S t) _ f ↔
      ∀ k, @Continuous (S k) Y (t k) _ fun x ↦ f x := by
  simp only [continuous_iSup_dom, continuous_coinduced_dom]
  rfl

/-- The direct limit topology is the finest topology for which all inclusions of the stages are
continuous. -/
theorem le_iff (τ : TopologicalSpace X) :
    directLimitTopology S t ≤ τ ↔ ∀ k, @Continuous (S k) X (t k) τ (↑) := by
  simp only [directLimitTopology, iSup_le_iff, continuous_iff_coinduced_le]

end General

section Real

/-- A computed example: the real line is the direct limit of its subspaces `[-k, k]`. -/
theorem real_eq :
    directLimitTopology (fun k : ℕ ↦ Icc (-(k : ℝ)) k) (fun _ ↦ inferInstance) =
      (inferInstance : TopologicalSpace ℝ) := by
  refine le_antisymm ?_ ?_
  · rw [le_iff]
    exact fun k ↦ continuous_subtype_val
  · intro A hA
    rw [isOpen_iff] at hA
    have hA' : A = ⋃ k : ℕ, A ∩ Ioo (-(k : ℝ)) k := by
      ext x
      simp only [mem_iUnion, mem_inter_iff, mem_Ioo, exists_and_left, iff_self_and]
      intro _
      obtain ⟨k, hk⟩ := exists_nat_gt |x|
      exact ⟨k, by linarith [neg_abs_le x], by linarith [le_abs_self x]⟩
    rw [hA']
    refine isOpen_iUnion fun k ↦ ?_
    obtain ⟨V, hV, hVA⟩ := isOpen_induced_iff.1 (hA k)
    have : A ∩ Ioo (-(k : ℝ)) k = V ∩ Ioo (-(k : ℝ)) k := by
      ext x
      simp only [mem_inter_iff, and_congr_left_iff]
      intro hx
      have hx' : x ∈ Icc (-(k : ℝ)) k := Ioo_subset_Icc_self hx
      have := congrArg (fun s : Set (Icc (-(k : ℝ)) k) ↦ (⟨x, hx'⟩ : Icc (-(k : ℝ)) k) ∈ s) hVA
      simp only [mem_preimage] at this
      exact (iff_of_eq this).symm
    rw [this]
    exact hV.inter isOpen_Ioo

/-- Something that is not open: a point of the real line is not open in the direct limit of the
intervals `[-k, k]`, although it is open in the stage `[0, 0]`. -/
theorem not_isOpen_singleton_zero :
    ¬ IsOpen[directLimitTopology (fun k : ℕ ↦ Icc (-(k : ℝ)) k) (fun _ ↦ inferInstance)]
      ({0} : Set ℝ) := by
  rw [real_eq]
  exact not_isOpen_singleton 0

end Real

section RealInfinity

/-- The stage `ℝ^k` of `ℝ^∞` consists of the sequences supported on the first `k` indices
`0, …, k - 1`. -/
theorem mem_stage_iff_support (k : ℕ) (x : RealInfinity) :
    x ∈ RealInfinity.stage k ↔ (show ℕ →₀ ℝ from x).support ⊆ Finset.range k := by
  constructor
  · intro hx i hi
    rw [Finset.mem_range]
    by_contra hki
    exact (Finsupp.mem_support_iff.1 hi) (hx i (not_lt.1 hki))
  · intro hx i hki
    by_contra h0
    exact absurd (Finset.mem_range.1 (hx (Finsupp.mem_support_iff.2 h0))) (not_lt.2 hki)

/-- The first unit vector lies in the first stage `ℝ^1`. -/
theorem single_zero_mem_stage_one :
    (show RealInfinity from Finsupp.single 0 (1 : ℝ)) ∈ RealInfinity.stage 1 := by
  intro i hi
  exact Finsupp.single_eq_of_ne (by omega)

/-- The second unit vector does not lie in the first stage `ℝ^1`. -/
theorem single_one_notMem_stage_one :
    (show RealInfinity from Finsupp.single 1 (1 : ℝ)) ∉ RealInfinity.stage 1 := by
  intro h
  have := h 1 le_rfl
  exact one_ne_zero ((Finsupp.single_eq_same (a := 1) (b := (1 : ℝ))).symm.trans this)

/-- The stages increase with `k`. -/
theorem stage_mono : Monotone RealInfinity.stage :=
  fun _ _ hkl _ hx i hi ↦ hx i (hkl.trans hi)

/-- The space `ℝ^∞` of finitely supported real sequences carries the direct limit topology of its
stages `ℝ^k`. -/
theorem realInfinity_isOpen_iff (A : Set RealInfinity) :
    IsOpen A ↔ ∀ k, IsOpen[RealInfinity.stageTopology k]
      (((↑) : RealInfinity.stage k → RealInfinity) ⁻¹' A) :=
  RealInfinity.isOpen_iff_stageTopology A

/-- On `ℝ^∞` the sum of all coordinates is continuous: on each stage `ℝ^k` it is a finite sum of
coordinate functions. -/
theorem realInfinity_continuous_sum :
    Continuous fun x : RealInfinity ↦ Finsupp.sum (show ℕ →₀ ℝ from x) fun _ a ↦ a := by
  show Continuous[(inferInstance : TopologicalSpace RealInfinity), _] _
  rw [RealInfinity.topologicalSpace_eq]
  refine (continuous_iff RealInfinity.stage RealInfinity.stageTopology _).2 fun k ↦ ?_
  have h : (fun x : RealInfinity.stage k ↦
      Finsupp.sum (show ℕ →₀ ℝ from (x : RealInfinity)) fun _ a ↦ a) =
      fun x : RealInfinity.stage k ↦ ∑ i ∈ Finset.range k, (x : RealInfinity) i := by
    funext x
    refine Finsupp.sum_of_support_subset _ ?_ _ (fun _ _ ↦ rfl)
    intro i hi
    rw [Finset.mem_range]
    by_contra hki
    exact (Finsupp.mem_support_iff.1 hi) (x.2 i (not_lt.1 hki))
  rw [h]
  refine @continuous_finsetSum ℕ ℝ (RealInfinity.stage k) (RealInfinity.stageTopology k) _ _ _ _
    (Finset.range k) fun i _ ↦ ?_
  have h1 : @Continuous (RealInfinity.stage k) (ℕ → ℝ) (RealInfinity.stageTopology k) _
      (fun x : RealInfinity.stage k ↦ ⇑(x : RealInfinity)) := continuous_induced_dom
  exact @Continuous.comp _ _ _ (RealInfinity.stageTopology k) _ _ _ _ (continuous_apply i) h1

/-- The stages exhaust `ℝ^∞`: every sequence with finitely many nonzero terms lies in some
`ℝ^k`. -/
theorem iUnion_stage : ⋃ k, RealInfinity.stage k = univ :=
  RealInfinity.FurtherChecks.iUnion_stage

/-- The operations of the vector space `ℝ^∞` are those of sequences, term by term. -/
theorem realInfinity_add_smul_apply (c : ℝ) (x y : RealInfinity) (i : ℕ) :
    (x + c • y) i = x i + c * y i :=
  rfl

/-- Reading off the first `k` coordinates is a bijection from the stage `ℝ^k` onto the space
`Fin k → ℝ` of `k`-tuples of real numbers. -/
theorem bijective_stage_coords (k : ℕ) :
    Function.Bijective fun (x : RealInfinity.stage k) (i : Fin k) ↦ (x : RealInfinity) i :=
  (@IsHomeomorph.bijective _ _ (RealInfinity.stageTopology k) _ _
    (RealInfinity.FurtherChecks.isHomeomorph_stage_coords k))

/-- The stage `ℝ^k` is a linear subspace of `ℝ^∞`, of dimension `k`. -/
theorem exists_submodule_eq_stage (k : ℕ) :
    ∃ p : Submodule ℝ RealInfinity, (p : Set RealInfinity) = RealInfinity.stage k ∧
      Module.finrank ℝ p = k := by
  let p : Submodule ℝ RealInfinity :=
    { carrier := RealInfinity.stage k
      add_mem' := fun {x y} hx hy i hi ↦ by
        show x i + y i = 0
        rw [hx i hi, hy i hi, add_zero]
      zero_mem' := fun _ _ ↦ rfl
      smul_mem' := fun c x hx i hi ↦ by
        show c * x i = 0
        rw [hx i hi, mul_zero] }
  let f : p →ₗ[ℝ] (Fin k → ℝ) :=
    { toFun := fun x i ↦ (x : RealInfinity) i
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  refine ⟨p, rfl, ?_⟩
  rw [(LinearEquiv.ofBijective f (bijective_stage_coords k)).finrank_eq, Module.finrank_fin_fun]

/-- The topology of the stage `ℝ^k` is the Euclidean one: it is induced from the topology of
`Fin k → ℝ` by the bijection that reads off the first `k` coordinates, so that this bijection is
a homeomorphism of the stage onto `Fin k → ℝ`. -/
theorem stageTopology_eq_induced (k : ℕ) :
    RealInfinity.stageTopology k = TopologicalSpace.induced
      (fun (x : RealInfinity.stage k) (i : Fin k) ↦ (x : RealInfinity) i) inferInstance := by
  let _ := RealInfinity.stageTopology k
  exact (RealInfinity.FurtherChecks.isHomeomorph_stage_coords k).isInducing.eq_induced

/-- The origin is not an open point of the stage `ℝ^1`: every neighbourhood of it contains the
sequences `(ε / 2, 0, 0, …)` with `ε` small. -/
theorem not_isOpen_preimage_zero_stage_one :
    ¬ IsOpen[RealInfinity.stageTopology 1]
      (((↑) : RealInfinity.stage 1 → RealInfinity) ⁻¹' {0}) := by
  intro hopen
  have h0 : (0 : RealInfinity) ∈ RealInfinity.stage 1 := fun _ _ ↦ rfl
  rw [stageTopology_eq_induced 1] at hopen
  obtain ⟨t, ht, hts⟩ := isOpen_induced_iff.1 hopen
  have h0t : (fun _ : Fin 1 ↦ (0 : ℝ)) ∈ t := by
    have : (⟨0, h0⟩ : RealInfinity.stage 1) ∈
        (fun (x : RealInfinity.stage 1) (i : Fin 1) ↦ (x : RealInfinity) i) ⁻¹' t := by
      rw [hts]
      exact mem_singleton _
    exact this
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 ht _ h0t
  obtain ⟨x, hx⟩ := (bijective_stage_coords 1).2 (fun _ : Fin 1 ↦ ε / 2)
  have hxt : x ∈ (fun (x : RealInfinity.stage 1) (i : Fin 1) ↦ (x : RealInfinity) i) ⁻¹' t := by
    refine hball ?_
    show dist ((fun (x : RealInfinity.stage 1) (i : Fin 1) ↦ (x : RealInfinity) i) x) _ < ε
    rw [hx, dist_pi_lt_iff hε]
    intro i
    rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos hε)]
    exact half_lt_self hε
  rw [hts] at hxt
  have hx0 : (x : RealInfinity) = 0 := hxt
  have hval : (x : RealInfinity) 0 = ε / 2 := congrFun hx 0
  rw [hx0] at hval
  have hzero : (0 : RealInfinity) 0 = 0 := rfl
  linarith [hzero.symm.trans hval]

/-- The stage `ℝ^1` is not discrete. -/
theorem stageTopology_one_ne_bot : RealInfinity.stageTopology 1 ≠ ⊥ := by
  intro h
  refine not_isOpen_preimage_zero_stage_one ?_
  rw [h]
  exact @isOpen_discrete _ ⊥ (discreteTopology_bot _) _

/-- The topology of `ℝ^∞` is the finest one for which the inclusions of all stages `ℝ^k`, with
their Euclidean topologies, are continuous. -/
theorem realInfinity_topology_eq :
    (inferInstance : TopologicalSpace RealInfinity) =
      ⨆ k, TopologicalSpace.coinduced ((↑) : RealInfinity.stage k → RealInfinity)
        (RealInfinity.stageTopology k) :=
  RealInfinity.topologicalSpace_eq

/-- `ℝ^∞` is not discrete: the origin is not an open point of it, since it is not one of the
stage `ℝ^1`. -/
theorem realInfinity_topology_ne_bot : (inferInstance : TopologicalSpace RealInfinity) ≠ ⊥ := by
  intro h
  have hopen : IsOpen ({0} : Set RealInfinity) := by
    have := @isOpen_discrete _ ⊥ (discreteTopology_bot _) ({0} : Set RealInfinity)
    rwa [← h] at this
  exact not_isOpen_preimage_zero_stage_one ((realInfinity_isOpen_iff _).1 hopen 1)

/-- The topology of `ℝ^∞` is also the finest one for which the maps `(Fin k → ℝ) → ℝ^∞` that
extend a `k`-tuple by zeros are all continuous. -/
theorem realInfinity_topology_eq_iSup_coinduced :
    (inferInstance : TopologicalSpace RealInfinity) = ⨆ k : ℕ, TopologicalSpace.coinduced
      (Finsupp.lmapDomain ℝ ℝ Fin.val ∘ₗ
        (Finsupp.linearEquivFunOnFinite ℝ ℝ (Fin k)).symm.toLinearMap) inferInstance := by
  rfl

/-- Addition is continuous on `ℝ^∞`. -/
theorem realInfinity_continuousAdd : ContinuousAdd RealInfinity := by
  have h := Finsupp.isTopologicalAddGroup_iSup_coinduced
  rw [← realInfinity_topology_eq_iSup_coinduced] at h
  exact h.toContinuousAdd

/-- Scalar multiplication is continuous on `ℝ^∞`, which is thus a topological vector space. -/
theorem realInfinity_continuousSMul : ContinuousSMul ℝ RealInfinity := by
  have h := Finsupp.continuousSMul_iSup_coinduced
  rw [← realInfinity_topology_eq_iSup_coinduced] at h
  exact h

end RealInfinity

end Topology.DirectLimit.Sanity

namespace Topology.ClosedCell.Sanity

open Set Topology Metric

/-- The closed unit disk `D^p` itself is a closed `p`-cell. -/
theorem isClosedCell_closedBall (p : ℕ) :
    IsClosedCell p (closedBall (0 : EuclideanSpace ℝ (Fin p)) 1) :=
  ⟨Homeomorph.refl _⟩

/-- Being a closed `p`-cell is a topological property: it passes along homeomorphisms. -/
theorem isClosedCell_congr {p : ℕ} {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z]
    (e : Y ≃ₜ Z) : IsClosedCell p Y ↔ IsClosedCell p Z :=
  ⟨fun ⟨h⟩ ↦ ⟨e.symm.trans h⟩, fun ⟨h⟩ ↦ ⟨e.trans h⟩⟩

/-- Every closed ball of positive radius in `ℝ^p`, around any centre, is a closed `p`-cell. -/
theorem isClosedCell_closedBall_of_pos {p : ℕ} (x : EuclideanSpace ℝ (Fin p)) {r : ℝ}
    (hr : 0 < r) : IsClosedCell p (closedBall x r) := by
  let h : EuclideanSpace ℝ (Fin p) ≃ₜ EuclideanSpace ℝ (Fin p) :=
    (Homeomorph.addRight (-x)).trans (Homeomorph.smulOfNeZero r⁻¹ (inv_ne_zero hr.ne'))
  have himg : h '' closedBall x r = closedBall 0 1 := by
    ext y
    simp only [mem_image, mem_closedBall, dist_zero_right]
    constructor
    · rintro ⟨z, hz, rfl⟩
      change ‖r⁻¹ • (z + -x)‖ ≤ 1
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hr), ← sub_eq_add_neg,
        ← dist_eq_norm, inv_mul_le_iff₀ hr, mul_one]
      exact hz
    · intro hy
      refine ⟨r • y + x, ?_, ?_⟩
      · rw [dist_eq_norm, add_sub_cancel_right, norm_smul, Real.norm_eq_abs, abs_of_pos hr]
        exact mul_le_of_le_one_right hr.le hy
      · change r⁻¹ • (r • y + x + -x) = y
        rw [add_neg_cancel_right, smul_smul, inv_mul_cancel₀ hr.ne', one_smul]
  exact ⟨(h.image (closedBall x r)).trans (Homeomorph.setCongr himg)⟩

/-- A closed cell is a compact space. -/
theorem compactSpace_of_isClosedCell {p : ℕ} {Y : Type*} [TopologicalSpace Y]
    (h : IsClosedCell p Y) : CompactSpace Y := by
  obtain ⟨e⟩ := h
  have : CompactSpace (closedBall (0 : EuclideanSpace ℝ (Fin p)) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall _ _)
  exact e.symm.compactSpace

/-- A closed cell is not empty. -/
theorem nonempty_of_isClosedCell {p : ℕ} {Y : Type*} [TopologicalSpace Y]
    (h : IsClosedCell p Y) : Nonempty Y := by
  obtain ⟨e⟩ := h
  exact ⟨e.symm ⟨0, mem_closedBall_self zero_le_one⟩⟩

/-- A closed cell is connected. -/
theorem connectedSpace_of_isClosedCell {p : ℕ} {Y : Type*} [TopologicalSpace Y]
    (h : IsClosedCell p Y) : ConnectedSpace Y := by
  obtain ⟨e⟩ := h
  have : ConnectedSpace (closedBall (0 : EuclideanSpace ℝ (Fin p)) 1) :=
    isConnected_iff_connectedSpace.1
      ((convex_closedBall _ _).isConnected ⟨0, mem_closedBall_self zero_le_one⟩)
  exact e.symm.surjective.connectedSpace e.symm.continuous

/-- The closed `0`-cells are exactly the one-point spaces: `D^0` is a single point. -/
theorem isClosedCell_zero_iff {Y : Type*} [TopologicalSpace Y] :
    IsClosedCell 0 Y ↔ Nonempty (Unique Y) := by
  have : Unique (closedBall (0 : EuclideanSpace ℝ (Fin 0)) 1) :=
    { default := ⟨0, mem_closedBall_self zero_le_one⟩
      uniq := fun _ ↦ Subsingleton.elim _ _ }
  constructor
  · rintro ⟨e⟩
    exact ⟨e.toEquiv.unique⟩
  · rintro ⟨hY⟩
    exact ⟨Homeomorph.homeomorphOfUnique _ _⟩

/-- A one-point space is a closed `0`-cell. -/
theorem isClosedCell_zero_unit : IsClosedCell 0 Unit :=
  isClosedCell_zero_iff.2 ⟨inferInstance⟩

/-- For `p ≥ 1` a one-point space is no closed `p`-cell: `D^p` has more than one point. -/
theorem not_isClosedCell_succ_unit (p : ℕ) : ¬ IsClosedCell (p + 1) Unit := by
  rintro ⟨e⟩
  have h0 : (0 : EuclideanSpace ℝ (Fin (p + 1))) ∈ closedBall (0 : EuclideanSpace ℝ (Fin (p + 1))) 1 :=
    mem_closedBall_self zero_le_one
  have h1 : EuclideanSpace.single (0 : Fin (p + 1)) (1 : ℝ) ∈
      closedBall (0 : EuclideanSpace ℝ (Fin (p + 1))) 1 := by
    rw [mem_closedBall, dist_zero_right, EuclideanSpace.single, PiLp.norm_single, norm_one]
  have h := e.symm.injective (Subsingleton.elim (e.symm ⟨0, h0⟩) (e.symm ⟨_, h1⟩))
  have h' := congrArg (fun v : closedBall (0 : EuclideanSpace ℝ (Fin (p + 1))) 1 ↦ v.1 0) h
  simp at h'

/-- The empty space is no closed cell. -/
theorem not_isClosedCell_empty (p : ℕ) : ¬ IsClosedCell p Empty :=
  fun h ↦ (nonempty_of_isClosedCell h).elim Empty.elim

/-- The real line is no closed cell: it is not compact. -/
theorem not_isClosedCell_real (p : ℕ) : ¬ IsClosedCell p ℝ :=
  fun h ↦ not_compactSpace_iff.2 inferInstance (compactSpace_of_isClosedCell h)

/-- A discrete space with two points is no closed cell: it is not connected. -/
theorem not_isClosedCell_bool (p : ℕ) : ¬ IsClosedCell p Bool := by
  intro h
  have := connectedSpace_of_isClosedCell h
  have := (isPreconnected_univ (α := Bool)).subsingleton (mem_univ true) (mem_univ false)
  exact Bool.noConfusion this

/-- The closed interval `[-1, 1]` is a closed `1`-cell. -/
theorem isClosedCell_one_Icc : IsClosedCell 1 (Icc (-1 : ℝ) 1) := by
  let h : EuclideanSpace ℝ (Fin 1) ≃ₜ ℝ :=
    (EuclideanSpace.equiv (Fin 1) ℝ).toHomeomorph.trans (Homeomorph.funUnique (Fin 1) ℝ)
  have hh : ∀ v : EuclideanSpace ℝ (Fin 1), h v = v 0 := fun _ ↦ rfl
  have hnorm : ∀ v : EuclideanSpace ℝ (Fin 1), ‖v‖ = |v 0| := fun v ↦ by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.sqrt_sq (norm_nonneg _), Real.norm_eq_abs]
  have himg : h '' closedBall 0 1 = Icc (-1 : ℝ) 1 := by
    ext y
    simp only [mem_image, mem_closedBall, dist_zero_right, mem_Icc, hh, hnorm, abs_le]
    constructor
    · rintro ⟨v, hv, rfl⟩
      exact hv
    · intro hy
      exact ⟨h.symm y, by rwa [← hh, h.apply_symm_apply], by rw [← hh, h.apply_symm_apply]⟩
  exact ⟨((h.image (closedBall 0 1)).trans (Homeomorph.setCongr himg)).symm⟩

end Topology.ClosedCell.Sanity

namespace Topology.CWSpace.Sanity

open Set Metric Topology

universe u

section General

variable {X : Type*} [TopologicalSpace X]

/-- The class gives the notion of Mathlib back: a CW space is a Hausdorff space together with a
CW structure, in the sense of Mathlib, on the whole space. -/
theorem nonempty_cwSpace_iff :
    Nonempty (CWSpace X) ↔ T2Space X ∧ Nonempty (CWComplex (univ : Set X)) :=
  ⟨fun ⟨c⟩ ↦ ⟨c.toT2Space, ⟨c.toCWComplex⟩⟩,
    fun ⟨h, ⟨c⟩⟩ ↦ ⟨{ toT2Space := h, toCWComplex := c }⟩⟩

/-- Being a CW space is a topological property: a space homeomorphic to a CW space is a CW
space. -/
theorem nonempty_cwSpace_of_homeomorph {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    (h : Nonempty (CWSpace X)) (e : X ≃ₜ Y) : Nonempty (CWSpace Y) := by
  obtain ⟨c⟩ := h
  have := c.toT2Space
  exact ⟨{ toT2Space := e.symm.isEmbedding.t2Space
           toCWComplex := cwComplexOfHomeomorph c.toCWComplex e }⟩

/-- The open cells of a CW space are a partition of it: every point lies in exactly one open
cell. -/
theorem existsUnique_openCell [CWSpace X] (x : X) :
    ∃! ni : Σ n, RelCWComplex.cell (univ : Set X) n, x ∈ RelCWComplex.openCell ni.1 ni.2 := by
  have hx : x ∈ ⋃ (n : ℕ) (j : RelCWComplex.cell (univ : Set X) n),
      RelCWComplex.openCell n j := by
    rw [CWComplex.iUnion_openCell_eq_complex]
    exact mem_univ x
  obtain ⟨n, j, hj⟩ := by simpa only [mem_iUnion] using hx
  refine ⟨⟨n, j⟩, hj, ?_⟩
  rintro ⟨m, i⟩ hi
  by_contra hne
  exact (disjoint_left.1 (RelCWComplex.disjoint_openCell_of_ne hne) hi) hj

/-- The closed cells of a CW space are compact and closed, and each of them is the closure of
its open cell. -/
theorem closedCell_properties [CWSpace X] (n : ℕ) (j : RelCWComplex.cell (univ : Set X) n) :
    IsCompact (RelCWComplex.closedCell n j) ∧ IsClosed (RelCWComplex.closedCell n j) ∧
      closure (RelCWComplex.openCell n j) = RelCWComplex.closedCell n j :=
  ⟨RelCWComplex.isCompact_closedCell, RelCWComplex.isClosed_closedCell,
    RelCWComplex.closure_openCell_eq_closedCell⟩

/-- A CW space has the weak topology: a set is closed exactly when it meets every closed cell
in a closed set. -/
theorem isClosed_iff_forall_closedCell [CWSpace X] (A : Set X) :
    IsClosed A ↔ ∀ (n : ℕ) (j : RelCWComplex.cell (univ : Set X) n),
      IsClosed (A ∩ RelCWComplex.closedCell n j) :=
  CWComplex.closed (univ : Set X) A (subset_univ A)

/-- A CW space is closure finite: the frontier of a cell lies in finitely many closed cells of
lower dimension. -/
theorem cellFrontier_subset_finite [CWSpace X] (n : ℕ)
    (j : RelCWComplex.cell (univ : Set X) n) :
    ∃ I : ∀ m, Finset (RelCWComplex.cell (univ : Set X) m), RelCWComplex.cellFrontier n j ⊆
      ⋃ (m < n) (i ∈ I m), RelCWComplex.closedCell m i :=
  CWComplex.cellFrontier_subset_finite_closedCell n j

end General

section Examples

/-- A discrete space is a CW space all of whose cells are points: its `0`-cells are its points
and it has no cell of positive dimension. -/
theorem exists_cwSpace_of_discrete (X : Type*) [TopologicalSpace X] [DiscreteTopology X] :
    ∃ c : CWSpace X, (∀ n, IsEmpty (c.cell (n + 1))) ∧ Nonempty (c.cell 0 ≃ X) :=
  ⟨{ toCWComplex := CWComplex.ofDiscreteTopology }, fun _ ↦ (inferInstance : IsEmpty PEmpty),
    ⟨Equiv.Set.univ X⟩⟩

/-- The circle `ℝ / ℤ` is a CW space with one vertex and one edge, whose closed cell is the
whole circle. -/
theorem exists_cwSpace_circle :
    ∃ c : CWSpace UnitAddCircle, Nonempty (Unique (c.cell 0)) ∧ Nonempty (Unique (c.cell 1)) ∧
      (∀ n, IsEmpty (c.cell (n + 2))) ∧ ∀ j : c.cell 1, c.map 1 j '' closedBall 0 1 = univ :=
  ⟨{ toCWComplex := UnitAddCircle.cwComplex }, ⟨(inferInstance : Unique Unit)⟩,
    ⟨(inferInstance : Unique Unit)⟩, UnitAddCircle.isEmpty_cell_add_two,
    fun _ ↦ UnitAddCircle.image_edgeMap_closedBall⟩

/-- The unit sphere of every dimension is a CW space. -/
theorem nonempty_cwSpace_sphere (n : ℕ) :
    Nonempty (CWSpace (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)) := by
  obtain ⟨c, -⟩ := EuclideanSpace.exists_finite_cwComplex_sphere n
  exact ⟨{ toCWComplex := c }⟩

/-- A CW space may have infinite dimension, and it need not be locally finite: there is one with
exactly one cell of every dimension and with a point that lies in all closed cells. -/
theorem exists_cwSpace_infinite_dimension :
    ∃ (X : Type) (_ : TopologicalSpace X) (c : CWSpace X), (∀ n, Nonempty (Unique (c.cell n))) ∧
      ∃ x : X, ∀ n (j : c.cell n), x ∈ c.map n j '' closedBall 0 1 := by
  obtain ⟨X, _, _, c, h⟩ := SphereWedge.exists_cwComplex
  exact ⟨X, _, { toCWComplex := c }, h⟩

end Examples

section NonExamples

/-- The Sierpiński space is no CW space: it is not Hausdorff. -/
theorem isEmpty_cwSpace_sierpinski : IsEmpty (CWSpace Prop) := by
  refine ⟨fun c ↦ ?_⟩
  have h : IsOpen ({False} : Set Prop) := by
    have : ({False} : Set Prop) = {True}ᶜ := by
      ext p
      simp only [mem_singleton_iff, mem_compl_iff, eq_iff_iff, iff_false, iff_true]
    rw [this]
    exact isClosed_singleton.isOpen_compl
  have h' := h.mem_nhds (mem_singleton False)
  rw [nhds_false] at h'
  exact (mem_singleton_iff.1 (Filter.mem_top.1 h' ▸ mem_univ True) : True = False) ▸ trivial

/-- The Hausdorff property is asked for beside the cells: a space with the indiscrete topology
and two points has a cell structure in the sense of Mathlib, its points, but it is no CW
space. -/
theorem isEmpty_cwSpace_of_indiscreteTopology {X : Type*} [TopologicalSpace X]
    [IndiscreteTopology X] {x y : X} (hxy : x ≠ y) :
    Nonempty (CWComplex (univ : Set X)) ∧ IsEmpty (CWSpace X) :=
  ⟨nonempty_cwComplex_of_indiscreteTopology,
    ⟨fun c ↦ not_t2Space_of_indiscreteTopology hxy c.toT2Space⟩⟩

/-- The rational numbers are no CW space, although they are Hausdorff: a cell of a totally
disconnected space is a point, and the weak topology of a union of points is discrete. -/
theorem isEmpty_cwSpace_rat : IsEmpty (CWSpace ℚ) := by
  refine ⟨fun c ↦ ?_⟩
  have hcell : ∀ (n : ℕ) (j : c.cell n), (c.map n j '' closedBall 0 1).Subsingleton :=
    fun n j ↦ ((convex_closedBall (0 : Fin n → ℝ) 1).isPreconnected.image _
      (c.continuousOn n j)).subsingleton
  have hclosed : ∀ A : Set ℚ, IsClosed A := fun A ↦
    c.closed' A (subset_univ A) fun n j ↦ ((hcell n j).anti inter_subset_right).isClosed
  have hopen : IsOpen ({0} : Set ℚ) := isClosed_compl_iff.1 (hclosed _)
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hopen 0 rfl
  obtain ⟨q, hq0, hqε⟩ := exists_rat_btwn hε
  have hq : q ∈ ball (0 : ℚ) ε := by
    rw [mem_ball, Rat.dist_eq, Rat.cast_zero, sub_zero, abs_of_pos hq0]
    exact hqε
  have := hball hq
  rw [mem_singleton_iff] at this
  rw [this, Rat.cast_zero] at hq0
  exact lt_irrefl _ hq0

end NonExamples

section FinitePairs

open RelCWComplex

variable {X : Type*} [TopologicalSpace X]

/-- A CW space is finite, in the sense of Mathlib, exactly when its set of cells is finite. -/
theorem finite_iff_finite_cells [CWSpace X] :
    RelCWComplex.Finite (univ : Set X) ↔ _root_.Finite (Σ n, cell (univ : Set X) n) :=
  RelCWComplex.finite_iff_finite_cells

/-- A CW space with finitely many cells is compact. -/
theorem compactSpace_of_finite [CWSpace X] [RelCWComplex.Finite (univ : Set X)] :
    CompactSpace X :=
  CWComplex.compactSpace_of_finite

/-- A subcomplex `L` of a CW space is a closed subspace, and it is the union of some of the cells:
of the open cells that belong to `L`. -/
theorem subcomplex_isClosed_and_eq_iUnion [CWSpace X] (L : Subcomplex (univ : Set X)) :
    IsClosed (L : Set X) ∧
      (L : Set X) = ⋃ (n : ℕ) (j : L.I n), openCell (C := (univ : Set X)) n j :=
  ⟨L.closed, CWComplex.Subcomplex.union.symm⟩

/-- The subcomplexes of a CW space are exactly its closed subsets that are unions of open
cells. -/
theorem exists_subcomplex_iff [CWSpace X] (A : Set X) :
    (∃ L : Subcomplex (univ : Set X), (L : Set X) = A) ↔
      IsClosed A ∧ ∃ I : ∀ n, Set (cell (univ : Set X) n),
        A = ⋃ (n : ℕ) (j : I n), openCell (C := (univ : Set X)) n j := by
  constructor
  · rintro ⟨L, rfl⟩
    exact ⟨L.closed, L.I, CWComplex.Subcomplex.union.symm⟩
  · rintro ⟨hA, I, hI⟩
    exact ⟨⟨A, I, hA, by rw [empty_union]; exact hI.symm⟩, rfl⟩

/-- A finite CW pair `(X, L)`, a CW space `X` with finitely many cells and a subcomplex `L` of
it: `X` has finitely many cells, and `L` is a closed subspace of `X` that is a union of some of
the cells of `X`; and conversely. -/
theorem finite_and_exists_subcomplex_iff [CWSpace X] (L : Set X) :
    (RelCWComplex.Finite (univ : Set X) ∧ ∃ E : Subcomplex (univ : Set X), (E : Set X) = L) ↔
      _root_.Finite (Σ n, cell (univ : Set X) n) ∧ IsClosed L ∧
        ∃ I : ∀ n, Set (cell (univ : Set X) n),
          L = ⋃ (n : ℕ) (j : I n), openCell (C := (univ : Set X)) n j := by
  rw [finite_iff_finite_cells, exists_subcomplex_iff]

/-- In a finite CW pair `(X, L)` the subcomplex `L` is compact, and it is a CW complex with
finitely many cells in its own right. -/
theorem subcomplex_isCompact_and_finite [CWSpace X] [RelCWComplex.Finite (univ : Set X)]
    (L : Subcomplex (univ : Set X)) :
    IsCompact (L : Set X) ∧ ∃ _ : CWComplex (L : Set X), RelCWComplex.Finite (L : Set X) :=
  have := compactSpace_of_finite (X := X)
  ⟨L.closed.isCompact, inferInstance, inferInstance⟩

/-- For every CW space `X` the pairs `(X, ∅)` and `(X, X)` are CW pairs: the empty set and the
whole space are subcomplexes. -/
theorem exists_subcomplex_empty_and_univ [CWSpace X] :
    (∃ L : Subcomplex (univ : Set X), (L : Set X) = ∅) ∧
      ∃ L : Subcomplex (univ : Set X), (L : Set X) = univ := by
  refine ⟨(exists_subcomplex_iff ∅).2 ⟨isClosed_empty, fun _ => ∅, ?_⟩,
    (exists_subcomplex_iff univ).2 ⟨isClosed_univ, fun _ => univ, ?_⟩⟩
  · simp
  · refine (eq_univ_of_forall fun x => ?_).symm
    have hx : x ∈ ⋃ (n : ℕ) (j : cell (univ : Set X) n), openCell n j := by
      rw [CWComplex.iUnion_openCell_eq_complex]
      exact mem_univ x
    obtain ⟨n, j, hj⟩ := mem_iUnion₂.1 hx
    exact mem_iUnion₂.2 ⟨n, ⟨j, mem_univ j⟩, hj⟩

/-- The point `0` of the circle is not open, so that its complement is not closed. -/
theorem not_isClosed_compl_zero_circle : ¬ IsClosed ({0}ᶜ : Set UnitAddCircle) := fun h => by
  have h1 : IsClopen ({0} : Set UnitAddCircle) := ⟨isClosed_singleton, isClosed_compl_iff.1 h⟩
  rcases isClopen_iff.1 h1 with h2 | h2
  · exact singleton_ne_empty _ h2
  · have h3 : ((2⁻¹ : ℝ) : UnitAddCircle) ∈ ({0} : Set UnitAddCircle) := h2 ▸ mem_univ _
    rw [mem_singleton_iff, AddCircle.coe_eq_zero_iff_of_mem_Ico (by norm_num)] at h3
    norm_num at h3

/-- The circle `ℝ / ℤ` with its vertex `0` is a finite CW pair: the circle with one vertex and
one edge has finitely many cells, and the vertex is a subcomplex.  Every nonempty subcomplex of
it contains the vertex: a nonempty set that misses the vertex is not a subcomplex, whether it
is a union of cells (the open edge, which is not closed) or closed (a point of the open edge,
which is not a union of cells). -/
theorem exists_finite_pair_circle :
    ∃ _ : CWSpace UnitAddCircle, RelCWComplex.Finite (univ : Set UnitAddCircle) ∧
      (∃ L : Subcomplex (univ : Set UnitAddCircle), (L : Set UnitAddCircle) = {0}) ∧
      ∀ L : Subcomplex (univ : Set UnitAddCircle), (L : Set UnitAddCircle).Nonempty →
        (0 : UnitAddCircle) ∈ L := by
  let _ := UnitAddCircle.cwComplex
  refine ⟨{ toCWComplex := UnitAddCircle.cwComplex }, UnitAddCircle.finite_cwComplex,
    ⟨_, UnitAddCircle.skeletonLT_one⟩, fun L hL => ?_⟩
  by_contra h0
  obtain ⟨x, hx⟩ := hL
  have hx' := hx
  rw [← CWComplex.Subcomplex.union (E := L)] at hx'
  obtain ⟨n, j, hj⟩ := mem_iUnion₂.1 hx'
  have hsub : openCell (C := (univ : Set UnitAddCircle)) n j ⊆ L := by
    rw [← CWComplex.Subcomplex.union (E := L)]
    exact subset_iUnion₂ (s := fun n (j : L.I n) => openCell (C := (univ : Set UnitAddCircle)) n j)
      n j
  match n, j, hj, hsub with
  | 0, j, hj, hsub =>
    rw [openCell_zero_eq_singleton] at hsub
    exact h0 (hsub rfl)
  | 1, j, hj, hsub =>
    have h1 : openCell (C := (univ : Set UnitAddCircle)) 1 j = {0}ᶜ :=
      UnitAddCircle.image_edgeMap_ball
    have h2 : (L : Set UnitAddCircle) = {0}ᶜ := by
      refine subset_antisymm (fun y hy hy0 => ?_) (h1 ▸ hsub)
      rw [mem_singleton_iff] at hy0
      subst hy0
      exact h0 hy
    exact not_isClosed_compl_zero_circle (h2 ▸ L.closed)
  | n + 2, j, hj, hsub => exact (UnitAddCircle.isEmpty_cell_add_two n).elim j

/-- The open edge of the circle is not a subcomplex for any CW structure: a subcomplex is
closed. -/
theorem not_exists_subcomplex_compl_zero_circle [CWSpace UnitAddCircle] :
    ¬ ∃ L : Subcomplex (univ : Set UnitAddCircle), (L : Set UnitAddCircle) = {0}ᶜ := by
  rintro ⟨L, hL⟩
  exact not_isClosed_compl_zero_circle (hL ▸ L.closed)

/-- The real line with any CW structure is not the total space of a finite CW pair: no CW
structure on `ℝ` has finitely many cells. -/
theorem not_finite_real [CWSpace ℝ] : ¬ RelCWComplex.Finite (univ : Set ℝ) := fun _ =>
  have := compactSpace_of_finite (X := ℝ)
  noncompact_univ ℝ isCompact_univ

end FinitePairs

end Topology.CWSpace.Sanity
