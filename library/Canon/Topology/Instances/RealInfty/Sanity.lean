import Canon.Topology.Instances.RealInfty
import Canon.Topology.CWComplex.Classical.Basic
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Tests for the space `R^∞`

The vector space: its points are the sequences with finitely many nonzero terms, every such
sequence occurs, and the operations are coordinatewise.  The coordinate subspaces `ℝᵏ ⊆ R^∞`,
which form an increasing chain of closed subsets with union `R^∞`.  The topology: the open and
the closed sets and the continuous maps out of `R^∞`; every `ℝᵏ` is a closed subspace with its
Euclidean topology; every linear map out of `R^∞` is continuous; `R^∞` is Hausdorff and has no
isolated point; the comparison with the topology of coordinatewise convergence and with the
convergence in norm; and the link with the topology on `RealInfinity`.
-/

namespace RealInfty

open Topology Filter

/-! ### The vector space -/

/-- Two points of `R^∞` with the same terms are equal. -/
theorem ext {x y : RealInfty} (h : ∀ i, x i = y i) : x = y :=
  Finsupp.ext h

/-- A point of `R^∞` has finitely many nonzero terms. -/
theorem finite_setOf_apply_ne_zero (x : RealInfty) : {i | x i ≠ 0}.Finite :=
  (Finset.finite_toSet (Finsupp.support x)).subset fun _ hi => Finsupp.mem_support_iff.2 hi

/-- Every sequence of real numbers with finitely many nonzero terms is a point of `R^∞`. -/
theorem exists_apply_eq (f : ℕ → ℝ) (hf : {i | f i ≠ 0}.Finite) :
    ∃ x : RealInfty, ∀ i, x i = f i :=
  ⟨Finsupp.ofSupportFinite f hf, fun _ => rfl⟩

/-- Addition in `R^∞` is coordinatewise. -/
theorem add_apply (x y : RealInfty) (i : ℕ) : (x + y) i = x i + y i :=
  rfl

/-- Scalar multiplication in `R^∞` is coordinatewise. -/
theorem smul_apply (c : ℝ) (x : RealInfty) (i : ℕ) : (c • x) i = c * x i :=
  rfl

/-- The terms of the zero of `R^∞` vanish. -/
theorem zero_apply (i : ℕ) : (0 : RealInfty) i = 0 :=
  rfl

/-! ### The coordinate subspaces -/

/-- The first `k` terms of the sequence `incl k x` are those of `x`. -/
theorem incl_apply (k : ℕ) (x : Fin k → ℝ) (i : Fin k) : incl k x i = x i :=
  Finsupp.extendByZero_apply k x i

/-- The terms of `incl k x` from the `k`-th on vanish. -/
theorem incl_apply_of_le (k : ℕ) (x : Fin k → ℝ) {i : ℕ} (h : k ≤ i) : incl k x i = 0 :=
  Finsupp.extendByZero_apply_of_le k x h

/-- `ℝᵏ` is identified with the sequences `x` with `x i = 0` for `i ≥ k`. -/
theorem range_incl (k : ℕ) : Set.range (incl k) = {x | ∀ i, k ≤ i → x i = 0} := by
  ext x
  constructor
  · rintro ⟨y, rfl⟩ i hi
    exact incl_apply_of_le k y hi
  · intro hx
    refine ⟨fun i => x i, ext fun i => ?_⟩
    by_cases hi : i < k
    · exact incl_apply k _ ⟨i, hi⟩
    · rw [incl_apply_of_le k _ (not_lt.1 hi), hx i (not_lt.1 hi)]

/-- The inclusion `ℝᵏ → R^∞` is injective. -/
theorem incl_injective (k : ℕ) : Function.Injective (incl k) := fun x y h =>
  funext fun i => by rw [← incl_apply k x i, ← incl_apply k y i, h]

/-- The coordinate subspaces form a chain `ℝ⁰ ⊆ ℝ¹ ⊆ ℝ² ⊆ ⋯`. -/
theorem range_incl_mono : Monotone fun k => Set.range (incl k) := fun k l hkl => by
  simp only [range_incl]
  exact fun x hx i hi => hx i (hkl.trans hi)

/-- The union of the coordinate subspaces is all of `R^∞`. -/
theorem iUnion_range_incl : ⋃ k, Set.range (incl k) = Set.univ := by
  refine Set.eq_univ_of_forall fun x => Set.mem_iUnion.2 ?_
  obtain ⟨k, hk⟩ := (finite_setOf_apply_ne_zero x).bddAbove
  refine ⟨k + 1, ?_⟩
  rw [range_incl]
  intro i hi
  by_contra h
  have := hk h
  omega

/-! ### The direct limit topology -/

/-- A subset of `R^∞` is open exactly when its intersection with every `ℝᵏ` is open in `ℝᵏ`. -/
theorem isOpen_iff (U : Set RealInfty) : IsOpen U ↔ ∀ k, IsOpen (incl k ⁻¹' U) :=
  isOpen_iSup_iff.trans (forall_congr' fun _ => isOpen_coinduced)

/-- A subset of `R^∞` is closed exactly when its intersection with every `ℝᵏ` is closed in
`ℝᵏ`. -/
theorem isClosed_iff (C : Set RealInfty) : IsClosed C ↔ ∀ k, IsClosed (incl k ⁻¹' C) := by
  simp only [← isOpen_compl_iff, isOpen_iff, Set.preimage_compl]

/-- The chain may as well start at `ℝ¹`, as it does in the source: a subset of `R^∞` is open
exactly when its intersection with every `ℝᵏ`, `k ≥ 1`, is open in `ℝᵏ`. -/
theorem isOpen_iff_of_pos (U : Set RealInfty) :
    IsOpen U ↔ ∀ k, 1 ≤ k → IsOpen (incl k ⁻¹' U) := by
  refine (isOpen_iff U).trans ⟨fun h k _ => h k, fun h k => ?_⟩
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact isOpen_discrete _
  · exact h k hk

/-- A map out of `R^∞` is continuous exactly when its restriction to every `ℝᵏ` is. -/
theorem continuous_iff {Y : Type*} [TopologicalSpace Y] (f : RealInfty → Y) :
    Continuous f ↔ ∀ k, Continuous (f ∘ incl k) :=
  continuous_iSup_dom.trans (forall_congr' fun _ => continuous_coinduced_dom)

/-- The inclusions `ℝᵏ → R^∞` are continuous. -/
theorem continuous_incl (k : ℕ) : Continuous (incl k) :=
  (continuous_iff id).1 continuous_id k

/-- Every linear map from `R^∞` to a topological vector space is continuous. -/
theorem continuous_linearMap {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] (f : RealInfty →ₗ[ℝ] E) : Continuous f :=
  (continuous_iff f).2 fun k => (f ∘ₗ incl k).continuous_of_finiteDimensional

/-- The `i`-th term, as a linear map on `R^∞`. -/
theorem exists_linearMap_apply (i : ℕ) : ∃ p : RealInfty →ₗ[ℝ] ℝ, ∀ x, p x = x i :=
  ⟨Finsupp.lapply i, fun _ => rfl⟩

/-- The terms of a point of `R^∞` depend continuously on the point. -/
theorem continuous_apply (i : ℕ) : Continuous fun x : RealInfty => x i := by
  obtain ⟨p, hp⟩ := exists_linearMap_apply i
  exact (continuous_linearMap p).congr hp

/-- `R^∞` is a Hausdorff space. -/
theorem t2Space : T2Space RealInfty :=
  T2Space.of_injective_continuous (f := fun x : RealInfty => (x : ℕ → ℝ)) DFunLike.coe_injective
    (continuous_pi continuous_apply)

/-- Every `ℝᵏ` is a closed subspace of `R^∞`, and the topology that it inherits is its Euclidean
topology. -/
theorem isClosedEmbedding_incl (k : ℕ) : IsClosedEmbedding (incl k) := by
  have hp : Continuous fun x : RealInfty => fun i : Fin k => x i :=
    continuous_pi fun i => continuous_apply i
  have hl : Function.LeftInverse (fun x : RealInfty => fun i : Fin k => x i) (incl k) :=
    fun x => funext fun i => incl_apply k x i
  refine ⟨hl.isEmbedding hp (continuous_incl k), ?_⟩
  rw [range_incl]
  have h : {x : RealInfty | ∀ i, k ≤ i → x i = 0} = ⋂ i, ⋂ (_ : k ≤ i), {x | x i = 0} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_iInter]
  rw [h]
  exact isClosed_iInter fun i => isClosed_iInter fun _ =>
    isClosed_eq (continuous_apply i) continuous_const

/-- The coordinate subspaces form an increasing chain `ℝ⁰ ⊆ ℝ¹ ⊆ ℝ² ⊆ ⋯` of closed subsets of
`R^∞`, and their union is all of `R^∞`. -/
theorem isClosed_range_incl_chain :
    (∀ k, IsClosed (Set.range (incl k))) ∧ (Monotone fun k => Set.range (incl k)) ∧
      ⋃ k, Set.range (incl k) = Set.univ :=
  ⟨fun k => (isClosedEmbedding_incl k).isClosed_range, range_incl_mono, iUnion_range_incl⟩

/-- A box `{x | |xᵢ| < εᵢ for all i}` with arbitrary positive sides `εᵢ` is open in `R^∞`: only
finitely many sides matter in each `ℝᵏ`. -/
theorem isOpen_box (ε : ℕ → ℝ) (hε : ∀ i, 0 < ε i) : IsOpen {x : RealInfty | ∀ i, |x i| < ε i} := by
  refine (isOpen_iff _).2 fun k => ?_
  have h : incl k ⁻¹' {x : RealInfty | ∀ i, |x i| < ε i} =
      ⋂ i : Fin k, {y : Fin k → ℝ | |y i| < ε i} := by
    ext y
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_iInter]
    refine ⟨fun hy i => by simpa only [incl_apply] using hy i, fun hy i => ?_⟩
    by_cases hi : i < k
    · simpa only [incl_apply k y ⟨i, hi⟩] using hy ⟨i, hi⟩
    · rw [incl_apply_of_le k y (not_lt.1 hi), abs_zero]
      exact hε i
  rw [h]
  exact isOpen_iInter_of_finite fun i =>
    isOpen_lt (continuous_abs.comp (_root_.continuous_apply i)) continuous_const

/-- No point of `R^∞` is open: a point lies in some `ℝᵏ` with `k ≥ 1`, and it is not open
there. -/
theorem not_isOpen_singleton (x : RealInfty) : ¬ IsOpen ({x} : Set RealInfty) := fun h => by
  obtain ⟨k, hk⟩ := Set.mem_iUnion.1
    (iUnion_range_incl.symm ▸ Set.mem_univ x : x ∈ ⋃ k, Set.range (incl k))
  obtain ⟨y, rfl⟩ := range_incl_mono (Nat.le_succ k) hk
  have h1 := (isOpen_iff _).1 h (k + 1)
  have h2 : incl (k + 1) ⁻¹' ({incl (k + 1) y} : Set RealInfty) = {y} := by
    ext z
    simp only [Set.mem_preimage, Set.mem_singleton_iff]
    exact ⟨fun hz => incl_injective _ hz, fun hz => by rw [hz]⟩
  rw [h2] at h1
  have := Module.punctured_nhds_neBot ℝ (Fin (k + 1) → ℝ) y
  exact _root_.not_isOpen_singleton _ h1

/-- In particular the point `0` is not open in `R^∞`. -/
theorem not_isOpen_singleton_zero : ¬ IsOpen ({0} : Set RealInfty) :=
  not_isOpen_singleton 0

/-- The unit sequences `e₀, e₁, e₂, …` do not converge to `0` in `R^∞`, although each of their
terms does: the sum of the terms is a linear map on `R^∞`, so it is continuous. -/
theorem not_tendsto_unit :
    ¬ Tendsto (fun n : ℕ => incl (n + 1) (Pi.single (Fin.last n) 1)) atTop (𝓝 0) := fun h => by
  let s : RealInfty →ₗ[ℝ] ℝ := Finsupp.lsum ℝ fun _ => LinearMap.id
  have hs : ∀ k (y : Fin k → ℝ), s (incl k y) = ∑ i, y i := fun k y => by
    change (Finsupp.lsum ℝ fun _ => LinearMap.id)
      ((Finsupp.equivFunOnFinite.symm y).mapDomain Fin.val) = _
    rw [Finsupp.lsum_apply, Finsupp.sum_mapDomain_index (fun _ => rfl) (fun _ _ _ => rfl),
      Finsupp.sum_fintype _ _ fun _ => rfl]
    rfl
  have h1 := ((continuous_linearMap s).tendsto 0).comp h
  have h2 : (s ∘ fun n : ℕ => incl (n + 1) (Pi.single (Fin.last n) 1)) = fun _ => (1 : ℝ) := by
    funext n
    simp [hs]
  rw [h2, map_zero] at h1
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds h1)

/-- Nor do the multiples `e₀, e₁ / 2, e₂ / 3, …` of the unit sequences converge to `0` in `R^∞`,
although their Euclidean norms do: they stay out of an open box around `0`. -/
theorem not_tendsto_smul_unit :
    ¬ Tendsto (fun n : ℕ => incl (n + 1) (Pi.single (Fin.last n) (1 / (n + 1 : ℝ)))) atTop
      (𝓝 0) := fun h => by
  have hε : ∀ i : ℕ, 0 < 1 / (i + 1 : ℝ) := fun i => by positivity
  have hU := (isOpen_box _ hε).mem_nhds (x := 0) fun i => by
    rw [zero_apply, abs_zero]
    exact hε i
  obtain ⟨n, hn⟩ := (h.eventually hU).exists
  have h1 := hn n
  have h2 := incl_apply (n + 1) (Pi.single (Fin.last n) (1 / (n + 1 : ℝ))) (Fin.last n)
  rw [Pi.single_eq_same, Fin.val_last] at h2
  rw [h2, abs_of_pos (hε n)] at h1
  exact lt_irrefl _ h1

/-- The direct limit topology is strictly finer than the topology of coordinatewise convergence
(the subspace topology from the product `ℝ^ℕ`). -/
theorem topologicalSpace_lt_induced :
    (inferInstance : TopologicalSpace RealInfty) <
      TopologicalSpace.induced (fun x : RealInfty => (x : ℕ → ℝ)) inferInstance := by
  refine lt_of_le_of_ne (continuous_iff_le_induced.1 (continuous_pi continuous_apply)) fun h => ?_
  have key : @Tendsto ℕ RealInfty (fun n : ℕ => incl (n + 1) (Pi.single (Fin.last n) 1)) atTop
      (@nhds RealInfty
        (TopologicalSpace.induced (fun x : RealInfty => (x : ℕ → ℝ)) inferInstance) 0) := by
    rw [nhds_induced, tendsto_comap_iff, tendsto_pi_nhds]
    intro i
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop i] with n hn
    have h1 := incl_apply (n + 1) (Pi.single (Fin.last n) (1 : ℝ)) ⟨i, by omega⟩
    rw [Pi.single_eq_of_ne (Fin.ne_of_val_ne (by simp only [Fin.val_last]; omega))] at h1
    exact h1.symm
  rw [← h] at key
  exact not_tendsto_unit key

/-! ### The link with `RealInfinity` -/

/-- The points of `R^∞` are those of `RealInfinity`, with the same terms and the same operations,
and the topology of `R^∞` is that of `RealInfinity`, the direct limit topology of the subsets
`RealInfinity.stage k` with the topologies `RealInfinity.stageTopology k` that they inherit from
the product `ℝ^ℕ`. -/
theorem exists_homeomorph_realInfinity :
    ∃ e : RealInfty ≃ₜ RealInfinity, (∀ x i, e x i = x i) ∧ (∀ x y, e (x + y) = e x + e y) ∧
      ∀ (c : ℝ) x, e (c • x) = c • e x := by
  have key : (inferInstance : TopologicalSpace RealInfty) =
      (inferInstance : TopologicalSpace RealInfinity) := rfl
  exact ⟨{ toEquiv := Equiv.refl (ℕ →₀ ℝ)
           continuous_toFun := continuous_id_iff_le.2 key.le
           continuous_invFun := continuous_id_iff_le.2 key.ge },
    fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩

end RealInfty
