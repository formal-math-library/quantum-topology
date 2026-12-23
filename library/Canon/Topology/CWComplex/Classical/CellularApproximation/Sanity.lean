import Canon.Topology.CWComplex.Classical.CellularApproximation
import Canon.AlgebraicTopology.LoopSpace.Recognition
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Topology.CWComplex.Classical.Finite
import Mathlib.Topology.Instances.RatLemmas
import Mathlib.Topology.Order.IntermediateValue

open Set Metric Topology ContinuousMap

universe u

noncomputable section

local notation "𝔻" n:max => closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) 1
local notation "∂𝔻" n:max =>
  (Subtype.val : closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → EuclideanSpace ℝ (Fin (n + 1)))
    ⁻¹' sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1
local notation "E₁" => EuclideanSpace ℝ (Fin 1)

namespace CellularApproximationSanity

/-- The basepoint `e₀ = (1, 0, …, 0)` of `Dᵏ⁺¹`, the one of `ContinuousMap.diskEvalOfPairs`. -/
def e₀ (k : ℕ) : 𝔻 k :=
  ⟨EuclideanSpace.single 0 1,
    by simp only [mem_closedBall, dist_zero_right, PiLp.norm_single, norm_one, le_refl]⟩

/-- Membership in the fiber over `a` is `g(e₀) = a`. -/
theorem mem_fiber_iff {X : Type u} [TopologicalSpace X] {k : ℕ} {A : Set X} {a : A}
    (g : mapsOfPairs (∂𝔻 k) A) : g ∈ diskEvalOfPairsFiber k A a ↔ g.1 (e₀ k) = a := by
  rw [diskEvalOfPairsFiber, mem_preimage, mem_singleton_iff, Subtype.ext_iff]
  exact Iff.rfl

/-- The contraction `(t, x) ↦ t e₀ + (1 - t) x` of `Dᵏ⁺¹` onto `e₀`. -/
def contraction (k : ℕ) : C(unitInterval × 𝔻 k, 𝔻 k) where
  toFun p := ⟨(p.1 : ℝ) • ((e₀ k : 𝔻 k) : EuclideanSpace ℝ (Fin (k + 1))) +
      (1 - (p.1 : ℝ)) • (p.2 : EuclideanSpace ℝ (Fin (k + 1))),
    convex_closedBall (0 : EuclideanSpace ℝ (Fin (k + 1))) 1 (e₀ k).2 p.2.2 p.1.2.1
      (sub_nonneg.2 p.1.2.2) (by ring)⟩
  continuous_toFun := Continuous.subtype_mk (by fun_prop) _

theorem contraction_zero {k : ℕ} (x : 𝔻 k) : contraction k (0, x) = x :=
  Subtype.ext (by simp [contraction])

theorem contraction_one {k : ℕ} (x : 𝔻 k) : contraction k (1, x) = e₀ k :=
  Subtype.ext (by simp [contraction])

theorem contraction_e₀ {k : ℕ} (t : unitInterval) : contraction k (t, e₀ k) = e₀ k :=
  Subtype.ext <| by
    show (t : ℝ) • ((e₀ k : 𝔻 k) : EuclideanSpace ℝ (Fin (k + 1))) +
      (1 - (t : ℝ)) • ((e₀ k : 𝔻 k) : EuclideanSpace ℝ (Fin (k + 1))) = _
    rw [← add_smul, add_sub_cancel, one_smul]

/-- Every map of triples `(Dᵏ⁺¹, Sᵏ, e₀) → (X, X, a)` is joined to the constant map within the
fiber, by precomposition with the contraction. -/
theorem joinedIn_const {X : Type u} [TopologicalSpace X] {k : ℕ} (a : (univ : Set X))
    (g : mapsOfPairs (∂𝔻 k) (univ : Set X)) (hg : g ∈ diskEvalOfPairsFiber k univ a) :
    JoinedIn (diskEvalOfPairsFiber k univ a) g ⟨ContinuousMap.const _ a.1, mapsTo_univ _ _⟩ := by
  rw [mem_fiber_iff] at hg
  let γ : C(unitInterval, mapsOfPairs (∂𝔻 k) (univ : Set X)) :=
    ⟨fun t => ⟨(g.1.comp (contraction k)).curry t, mapsTo_univ _ _⟩,
      (g.1.comp (contraction k)).curry.continuous.subtype_mk _⟩
  refine ⟨⟨γ, ?_, ?_⟩, fun t => ?_⟩
  · exact Subtype.ext (ContinuousMap.ext fun x => congrArg (fun y => g.1 y) (contraction_zero x))
  · exact Subtype.ext (ContinuousMap.ext fun x =>
      (congrArg (fun y => g.1 y) (contraction_one x)).trans hg)
  · rw [mem_fiber_iff]
    exact (congrArg (fun y => g.1 y) (contraction_e₀ t)).trans hg

/-- There is no path from `false` to `true` in the discrete space `Bool`. -/
theorem not_joined_false_true : ¬ Joined false true := fun ⟨γ⟩ => by
  have h := PreconnectedSpace.constant inferInstance γ.continuous (x := 0) (y := 1)
  simp at h

/-- The point `1 ∈ S⁰ ⊆ ℝ¹`. -/
def pt : E₁ := EuclideanSpace.single 0 1

theorem pt_mem : pt ∈ sphere (0 : E₁) 1 := by
  simp only [pt, mem_sphere_iff_norm, sub_zero, PiLp.norm_single, norm_one]

/-- The point `-e₀ = -1 ∈ D¹`. -/
def negE₀ : 𝔻 0 :=
  ⟨-EuclideanSpace.single 0 1,
    by simp only [mem_closedBall, dist_zero_right, norm_neg, PiLp.norm_single, norm_one, le_refl]⟩

theorem negE₀_mem : negE₀ ∈ ∂𝔻 0 := by
  simp only [negE₀, mem_preimage, mem_sphere_iff_norm, sub_zero, norm_neg, PiLp.norm_single,
    norm_one]

/-- The inclusion `(D¹, S⁰, 1) → (ℝ¹, S⁰, 1)`. -/
def incl : mapsOfPairs (∂𝔻 0) (sphere (0 : E₁) 1) :=
  ⟨⟨Subtype.val, continuous_subtype_val⟩, fun _ hx => hx⟩

/-- The constant map `(D¹, S⁰, 1) → (ℝ¹, S⁰, 1)`. -/
def cst : mapsOfPairs (∂𝔻 0) (sphere (0 : E₁) 1) :=
  ⟨ContinuousMap.const _ pt, fun _ _ => pt_mem⟩

/-- The basepoint `1 ∈ S⁰`. -/
def a₀ : sphere (0 : E₁) 1 := ⟨pt, pt_mem⟩

theorem incl_mem : incl ∈ diskEvalOfPairsFiber 0 (sphere (0 : E₁) 1) a₀ := (mem_fiber_iff _).2 rfl

theorem cst_mem : cst ∈ diskEvalOfPairsFiber 0 (sphere (0 : E₁) 1) a₀ := (mem_fiber_iff _).2 rfl

theorem abs_coord_of_mem_sphere {y : E₁} (hy : y ∈ sphere (0 : E₁) 1) : |y 0| = 1 := by
  rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.norm_eq_abs,
    sq_abs, Real.sqrt_sq_eq_abs] at hy
  exact hy

/-- The coordinate of `g(-e₀)`, which is `±1` on maps of pairs `(D¹, S⁰) → (ℝ¹, S⁰)`. -/
def coord (g : mapsOfPairs (∂𝔻 0) (sphere (0 : E₁) 1)) : ℝ := (g.1 negE₀ : E₁) 0

theorem continuous_coord : Continuous coord :=
  (PiLp.continuous_apply (p := 2) (β := fun _ : Fin 1 => ℝ) 0).comp
    ((continuous_eval_const negE₀).comp continuous_subtype_val)

/-- The inclusion and the constant map are not joined among maps of pairs: `g(-e₀)` would move
from `-1` to `1` inside `S⁰`. -/
theorem not_joined_incl_cst : ¬ Joined incl cst := fun ⟨γ⟩ => by
  have h0 : (0 : ℝ) ∈ Icc ((coord ∘ γ) 0) ((coord ∘ γ) 1) := by
    norm_num [coord, incl, cst, pt, negE₀]
  obtain ⟨t, ht⟩ := intermediate_value_univ 0 1 (continuous_coord.comp γ.continuous) h0
  have h := abs_coord_of_mem_sphere ((γ t).2 negE₀_mem)
  rw [show ((γ t).1 negE₀ : E₁) 0 = 0 from ht, abs_zero] at h
  exact zero_ne_one h

/-- `(X, X)` is `n`-connected for every `n`.
Catalogue: ht-def-n-connected-pair. -/
theorem isNConnectedPair_univ {X : Type u} [TopologicalSpace X] (n : ℕ) :
    IsNConnectedPair n (univ : Set X) :=
  ⟨fun x => ⟨x, trivial, Joined.refl x⟩, fun _k _ a =>
    ⟨⟨ContinuousMap.const _ a.1, mapsTo_univ _ _⟩, (mem_fiber_iff _).2 rfl,
      fun g hg => (joinedIn_const a g hg).symm⟩⟩

/-- Non-instance: `(Bool, {true})` is not `0`-connected (`false` is joined to no point of `A`).
Catalogue: ht-def-n-connected-pair. -/
theorem not_isNConnectedPair_bool : ¬ IsNConnectedPair 0 ({true} : Set Bool) := fun h => by
  obtain ⟨a, ha, hj⟩ := h.1 false
  rw [mem_singleton_iff] at ha
  subst ha
  exact not_joined_false_true hj

/-- `(ℝ¹, S⁰)` is `0`-connected: `ℝ¹` is path connected and `S⁰` is nonempty.
Catalogue: ht-def-n-connected-pair. -/
theorem isNConnectedPair_zero_sphere : IsNConnectedPair 0 (sphere (0 : E₁) 1) :=
  ⟨fun x => ⟨pt, pt_mem, PathConnectedSpace.joined x pt⟩, fun k hk => absurd hk (Nat.not_lt_zero k)⟩

/-- Non-instance: `(ℝ¹, S⁰)` is not `1`-connected: `π₁(ℝ¹, S⁰, 1) ≠ 0`.
Catalogue: ht-def-n-connected-pair. -/
theorem not_isNConnectedPair_one_sphere : ¬ IsNConnectedPair 1 (sphere (0 : E₁) 1) := fun h =>
  not_joined_incl_cst ⟨((h.2 0 Nat.zero_lt_one a₀).joinedIn incl incl_mem cst cst_mem).somePath⟩

/-- Non-instance: `id : (Bool, {true}) → (Bool, Bool)` fails May's `π₀` condition, so it is not
even a `0`-equivalence.
Catalogue: ht-def-n-equivalence-2. -/
theorem not_isNEquivalenceOfPairs_bool :
    ¬ (ContinuousMap.id Bool).IsNEquivalenceOfPairs 0 {true} univ := by
  rintro ⟨-, h, -⟩
  obtain ⟨a, ha, hj⟩ := (h false).1 ⟨false, trivial, Joined.refl _⟩
  rw [mem_singleton_iff] at ha
  subst ha
  exact not_joined_false_true hj

/-- `id : (ℝ¹, S⁰) → (ℝ¹, ℝ¹)` is a `1`-equivalence: `π₁(ℝ¹, ℝ¹) = 0` is hit.
Catalogue: ht-def-n-equivalence-2. -/
theorem isNEquivalenceOfPairs_one :
    (ContinuousMap.id E₁).IsNEquivalenceOfPairs 1 (sphere (0 : E₁) 1) univ := by
  refine ⟨mapsTo_univ _ _, fun x => ⟨fun _ => ⟨pt, pt_mem, PathConnectedSpace.joined _ _⟩,
    fun _ => ⟨pt, trivial, PathConnectedSpace.joined _ _⟩⟩, fun _k _ a =>
    ⟨fun h hh => ?_, fun hk' => absurd hk' (by omega)⟩⟩
  refine ⟨⟨ContinuousMap.const _ a.1, fun _ _ => a.2⟩, (mem_fiber_iff _).2 rfl, ?_⟩
  exact (joinedIn_const _ h hh).symm

/-- Non-instance: `id : (ℝ¹, S⁰) → (ℝ¹, ℝ¹)` is not a `2`-equivalence: `π₁(ℝ¹, S⁰, 1) → 0` is not
injective.
Catalogue: ht-def-n-equivalence-2. -/
theorem not_isNEquivalenceOfPairs_two :
    ¬ (ContinuousMap.id E₁).IsNEquivalenceOfPairs 2 (sphere (0 : E₁) 1) univ := by
  rintro ⟨hf, -, h⟩
  have hi : mapsOfPairsComp (ContinuousMap.id E₁) hf incl ∈
      diskEvalOfPairsFiber 0 univ ⟨(ContinuousMap.id E₁) a₀, hf a₀.2⟩ := (mem_fiber_iff _).2 rfl
  have hc : mapsOfPairsComp (ContinuousMap.id E₁) hf cst ∈
      diskEvalOfPairsFiber 0 univ ⟨(ContinuousMap.id E₁) a₀, hf a₀.2⟩ := (mem_fiber_iff _).2 rfl
  exact not_joined_incl_cst ⟨((h 0 (by norm_num) a₀).2 (by norm_num) incl incl_mem cst cst_mem
    ((joinedIn_const _ _ hi).trans (joinedIn_const _ _ hc).symm)).somePath⟩

/-- A point `x` of `ℝ¹ = Fin 1 → ℝ` lies in the open unit ball iff `|x 0| < 1`. -/
theorem mem_ball_fin_one {x : Fin 1 → ℝ} : x ∈ ball (0 : Fin 1 → ℝ) 1 ↔ |x 0| < 1 := by
  rw [mem_ball_zero_iff, pi_norm_lt_iff zero_lt_one, Fin.forall_fin_one, Real.norm_eq_abs]

/-- A point `x` of `ℝ¹ = Fin 1 → ℝ` lies in the closed unit ball iff `|x 0| ≤ 1`. -/
theorem mem_closedBall_fin_one {x : Fin 1 → ℝ} :
    x ∈ closedBall (0 : Fin 1 → ℝ) 1 ↔ |x 0| ≤ 1 := by
  rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one, Fin.forall_fin_one,
    Real.norm_eq_abs]

/-- The unique point of `ℝ⁰` lies in the open unit ball. -/
theorem mem_zero_ball : ![] ∈ ball (0 : Fin 0 → ℝ) 1 := by
  rw [Subsingleton.elim ![] 0]
  exact mem_ball_self zero_lt_one

/-- The unique point of `ℝ⁰` lies in the closed unit ball. -/
theorem mem_zero_closedBall : ![] ∈ closedBall (0 : Fin 0 → ℝ) 1 :=
  ball_subset_closedBall mem_zero_ball

/-- The characteristic map of the edge of the interval: `x ↦ x₀` on `D¹ = [-1, 1]`. -/
def intervalCellMap : PartialEquiv (Fin 1 → ℝ) ℝ where
  toFun x := x 0
  invFun y := fun _ ↦ y
  source := ball 0 1
  target := Ioo (-1) 1
  map_source' x hx := abs_lt.1 (mem_ball_fin_one.1 hx)
  map_target' y hy := mem_ball_fin_one.2 (abs_lt.2 hy)
  left_inv' x _ := by funext i; rw [Fin.fin_one_eq_zero i]
  right_inv' _ _ := rfl

/-- The cells of the interval: two vertices (`true ↦ 1`, `false ↦ -1`), one edge. -/
def intervalCell : ℕ → Type
  | 0 => Bool
  | 1 => Unit
  | _ + 2 => PEmpty

/-- The vertex `±1` of the interval indexed by `b`. -/
def intervalVertex (b : Bool) : ℝ := if b then 1 else -1

/-- The characteristic maps of the interval: the points `±1`, and `intervalCellMap`. -/
noncomputable def intervalMap : (n : ℕ) → intervalCell n → PartialEquiv (Fin n → ℝ) ℝ
  | 0, b => PartialEquiv.single ![] (intervalVertex b)
  | 1, _ => intervalCellMap
  | _ + 2, i => PEmpty.elim i

/-- The image of the open ball under the characteristic map of a vertex is that vertex. -/
theorem intervalMap_zero_image (b : intervalCell 0) :
    intervalMap 0 b '' ball 0 1 = {intervalVertex b} :=
  Set.Nonempty.image_const ⟨_, mem_zero_ball⟩ _

/-- The image of the open ball under the characteristic map of the edge is `(-1, 1)`. -/
theorem intervalMap_one_image (i : intervalCell 1) :
    intervalMap 1 i '' ball 0 1 = Ioo (-1) 1 := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact intervalCellMap.map_source hx
  · intro hy
    exact ⟨fun _ ↦ y, intervalCellMap.map_target hy, rfl⟩

/-- The CW structure on the interval `[-1, 1] ⊆ ℝ`: vertices `±1`, one edge. -/
@[instance_reducible]
noncomputable def intervalCWComplex : _root_.Topology.CWComplex (Icc (-1 : ℝ) 1) :=
  _root_.Topology.CWComplex.mkFinite (Icc (-1 : ℝ) 1) intervalCell intervalMap
    (eventually_isEmpty_cell := Filter.eventually_atTop.2 ⟨2, fun n hn ↦ by
      obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
      exact (inferInstance : IsEmpty PEmpty.{1})⟩)
    (finite_cell := fun n ↦ match n with
      | 0 => (inferInstance : Finite Bool)
      | 1 => (inferInstance : Finite Unit)
      | _ + 2 => (inferInstance : Finite PEmpty.{1}))
    (source_eq := fun n i ↦ match n, i with
      | 0, _ => by simp [intervalMap, ball, Matrix.empty_eq, eq_univ_iff_forall]
      | 1, _ => rfl
      | _ + 2, i => PEmpty.elim i)
    (continuousOn := fun n i ↦ match n, i with
      | 0, _ => continuousOn_const
      | 1, _ => (continuous_apply 0).continuousOn
      | _ + 2, i => PEmpty.elim i)
    (continuousOn_symm := fun n i ↦ match n, i with
      | 0, _ => continuousOn_const
      | 1, _ => (continuous_pi fun _ ↦ continuous_id).continuousOn
      | _ + 2, i => PEmpty.elim i)
    (pairwiseDisjoint' := by
      rintro ⟨n, i⟩ - ⟨m, j⟩ - hne
      rw [Function.onFun]
      rcases n with _ | _ | n <;> rcases m with _ | _ | m
      · rw [intervalMap_zero_image, intervalMap_zero_image, disjoint_singleton]
        intro h
        refine hne ?_
        cases i <;> cases j <;> first | rfl | norm_num [intervalVertex] at h
      · rw [intervalMap_zero_image, intervalMap_one_image, disjoint_singleton_left]
        cases i <;> norm_num [intervalVertex]
      · exact PEmpty.elim j
      · rw [intervalMap_zero_image, intervalMap_one_image, disjoint_singleton_right]
        cases j <;> norm_num [intervalVertex]
      · obtain ⟨⟩ := i; obtain ⟨⟩ := j; exact (hne rfl).elim
      · exact PEmpty.elim j
      all_goals exact PEmpty.elim i)
    (mapsTo_iff_image_subset := fun n i ↦ match n, i with
      | 0, _ => by simp [sphere_eq_empty_of_subsingleton one_ne_zero]
      | 1, _ => by
        intro x hx
        have hx' : ‖x‖ = 1 := mem_sphere_zero_iff_norm.1 hx
        have h1 : |x 0| = 1 := le_antisymm
          (mem_closedBall_fin_one.1 (mem_closedBall_zero_iff.2 hx'.le))
          (not_lt.1 fun h ↦ (mem_ball_zero_iff.1 (mem_ball_fin_one.2 h)).ne hx')
        simp only [mem_iUnion, mem_image]
        refine ⟨0, zero_lt_one, (show intervalCell 0 from decide (0 < x 0)), ![],
          mem_zero_closedBall, ?_⟩
        change intervalVertex _ = x 0
        rcases abs_eq (zero_le_one' ℝ) |>.1 h1 with h | h <;> rw [h] <;>
          norm_num [intervalVertex]
      | _ + 2, i => PEmpty.elim i)
    (union' := by
      ext y
      simp only [mem_iUnion, mem_image]
      constructor
      · rintro ⟨n, i, x, hx, rfl⟩
        match n, i with
        | 0, b =>
          change intervalVertex b ∈ Icc (-1 : ℝ) 1
          cases b <;> norm_num [intervalVertex]
        | 1, _ => exact abs_le.1 (mem_closedBall_fin_one.1 hx)
        | _ + 2, i => exact PEmpty.elim i
      · intro hy
        exact ⟨1, (show intervalCell 1 from ()), fun _ ↦ y,
          mem_closedBall_fin_one.2 (abs_le.2 hy), rfl⟩)

attribute [local instance] intervalCWComplex

/-- The `0`-skeleton of the interval is `{-1, 1}`. -/
theorem mem_skeleton_zero {y : ℝ} :
    y ∈ (RelCWComplex.skeleton (Icc (-1 : ℝ) 1) ((0 : ℕ) : ℕ∞) : Set ℝ) ↔ y = -1 ∨ y = 1 := by
  simp only [RelCWComplex.skeleton, RelCWComplex.coe_skeletonLT, mem_union, mem_iUnion,
    exists_prop]
  constructor
  · rintro (h | ⟨m, hm, j, hy⟩)
    · simp at h
    · have hm0 : m = 0 := by norm_cast at hm; omega
      subst hm0
      rw [RelCWComplex.closedCell_zero_eq_singleton, mem_singleton_iff] at hy
      have hv : y = intervalVertex j := hy
      unfold intervalVertex at hv
      split_ifs at hv <;> simp [hv]
  · rintro (rfl | rfl)
    · refine Or.inr ⟨0, by norm_num,
        (show RelCWComplex.cell (Icc (-1 : ℝ) 1) 0 from false), ?_⟩
      rw [RelCWComplex.closedCell_zero_eq_singleton, mem_singleton_iff]
      show (-1 : ℝ) = intervalVertex false
      simp [intervalVertex]
    · refine Or.inr ⟨0, by norm_num,
        (show RelCWComplex.cell (Icc (-1 : ℝ) 1) 0 from true), ?_⟩
      rw [RelCWComplex.closedCell_zero_eq_singleton, mem_singleton_iff]
      show (1 : ℝ) = intervalVertex true
      simp [intervalVertex]

/-- From dimension `1` on, the skeleta of the interval are the whole interval. -/
theorem Icc_subset_skeleton {n : ℕ} (hn : 1 ≤ n) :
    Icc (-1 : ℝ) 1 ⊆ (RelCWComplex.skeleton (Icc (-1 : ℝ) 1) (n : ℕ∞) : Set ℝ) := by
  intro y hy
  simp only [RelCWComplex.skeleton, RelCWComplex.coe_skeletonLT, RelCWComplex.closedCell,
    mem_union, mem_iUnion, mem_image, exists_prop]
  exact Or.inr ⟨1, by norm_cast; omega, (() : intervalCell 1), fun _ => y,
    mem_closedBall_fin_one.2 (abs_le.2 hy), rfl⟩

/-- The reflection `x ↦ -x` of `ℝ`. -/
def negMap : C(ℝ, ℝ) := ⟨Neg.neg, continuous_neg⟩

/-- The contraction `x ↦ x / 2` of `ℝ`. -/
def halfMap : C(ℝ, ℝ) := ⟨fun x => x / 2, by fun_prop⟩

/-- The reflection of the interval, which swaps its two vertices, is cellular.
Catalogue: ht-def-cellular-map-2. -/
theorem isCellular_neg : negMap.IsCellular (Icc (-1 : ℝ) 1) (Icc (-1 : ℝ) 1) := by
  refine ⟨mapsTo_empty _ _, fun n x hx => ?_⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [mem_skeleton_zero] at hx ⊢
    rcases hx with rfl | rfl
    · right; show -(-1 : ℝ) = 1; norm_num
    · left; rfl
  · have hx' : x ∈ Icc (-1 : ℝ) 1 := RelCWComplex.Subcomplex.subset_complex _ hx
    exact Icc_subset_skeleton hn ⟨neg_le_neg hx'.2, neg_le.2 hx'.1⟩

/-- Non-instance: `x ↦ x / 2` is not cellular on the interval: it sends the vertex `1` into the
open edge.
Catalogue: ht-def-cellular-map-2. -/
theorem not_isCellular_half : ¬ halfMap.IsCellular (Icc (-1 : ℝ) 1) (Icc (-1 : ℝ) 1) := fun h => by
  have h1 := h.2 0 (mem_skeleton_zero.2 (Or.inr rfl))
  rw [mem_skeleton_zero] at h1
  change (1 : ℝ) / 2 = -1 ∨ (1 : ℝ) / 2 = 1 at h1
  norm_num at h1

/-- A based map `Sᵐ → Sⁿ`, `n ≤ m`, is cellular for any CW structures on the spheres with
cells only in dimensions `0` and the top one, the `0`-cells at the basepoints (`e⁰ ∪ eᵐ`,
`e⁰ ∪ eⁿ`). The `m`-cells land in `Sⁿ`, which is the `k`-skeleton once `k ≥ m ≥ n`.
Catalogue: ht-def-cellular-map-2. -/
theorem isCellular_sphere (m n : ℕ) (hnm : n ≤ m)
    [CWComplex (sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1)]
    [CWComplex (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)]
    (x₀ : EuclideanSpace ℝ (Fin (m + 1))) (y₀ : EuclideanSpace ℝ (Fin (n + 1)))
    (hX : ∀ k, k ≠ 0 → k ≠ m →
      IsEmpty (RelCWComplex.cell (sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) k))
    (hX0 : ∀ i, RelCWComplex.closedCell
      (C := sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) 0 i = {x₀})
    (hY : ∀ k, k ≠ 0 → k ≠ n →
      IsEmpty (RelCWComplex.cell (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) k))
    (hY0 : ∃ i, RelCWComplex.closedCell
      (C := sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) 0 i = {y₀})
    (f : C(EuclideanSpace ℝ (Fin (m + 1)), EuclideanSpace ℝ (Fin (n + 1))))
    (hf : MapsTo f (sphere 0 1) (sphere 0 1)) (hb : f x₀ = y₀) :
    f.IsCellular (sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1)
      (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) := by
  refine ⟨mapsTo_empty _ _, fun k x hx => ?_⟩
  simp only [RelCWComplex.skeleton, RelCWComplex.coe_skeletonLT, mem_union, mem_iUnion,
    exists_prop] at hx ⊢
  obtain ⟨i₀, hi₀⟩ := hY0
  rcases hx with h | ⟨j, hj, i, hxi⟩
  · exact absurd h (notMem_empty _)
  rcases Nat.eq_zero_or_pos j with rfl | hj0
  · rw [hX0, mem_singleton_iff] at hxi
    subst hxi
    refine Or.inr ⟨0, by norm_cast; omega, i₀, ?_⟩
    rw [hi₀, hb]; rfl
  · have hjm : j = m := by
      by_contra h
      exact (hX j hj0.ne' h).false i
    subst hjm
    have hy := hf (RelCWComplex.closedCell_subset_complex _ _ hxi)
    rw [← CWComplex.union (C := sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)] at hy
    simp only [mem_iUnion] at hy
    obtain ⟨l, i', hy⟩ := hy
    refine Or.inr ⟨l, ?_, i', hy⟩
    rcases Nat.eq_zero_or_pos l with rfl | hl
    · norm_cast; omega
    · have : l = n := by
        by_contra h
        exact (hY l hl.ne' h).false i'
      subst this
      have : (j : ℕ∞) < (k : ℕ∞) + 1 := hj
      norm_cast at this ⊢; omega

/-- The straight-line homotopy `(t, x) ↦ (1 - 2t) x` from the identity to `x ↦ -x`. -/
def lineHomotopy : (ContinuousMap.id ℝ).Homotopy negMap where
  toFun p := (1 - 2 * (p.1 : ℝ)) * p.2
  continuous_toFun := by fun_prop
  map_zero_left x := by simp
  map_one_left x := by norm_num [negMap]

/-- The straight-line homotopy from the identity to the reflection of the interval is cellular:
the vertices travel through the edge, which lies in the `1`-skeleton of `X × I`'s image.
Catalogue: ht-def-cellular-homotopy. -/
theorem isCellular_lineHomotopy :
    lineHomotopy.IsCellular (Icc (-1 : ℝ) 1) (Icc (-1 : ℝ) 1) := by
  intro n
  rintro ⟨t, x⟩ hx
  simp only [mem_union, mem_prod, mem_insert_iff, mem_singleton_iff, mem_univ, true_and] at hx
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rcases hx with ⟨ht, hx⟩ | hx
    · rw [mem_skeleton_zero] at hx ⊢
      change (1 - 2 * (t : ℝ)) * x = -1 ∨ (1 - 2 * (t : ℝ)) * x = 1
      rcases ht with rfl | rfl <;> rcases hx with rfl | rfl <;> norm_num
    · rw [Nat.cast_zero, CWComplex.skeletonLT_zero_eq_empty] at hx
      simp at hx
  · have hx' : x ∈ Icc (-1 : ℝ) 1 := by
      rcases hx with ⟨-, hx⟩ | hx <;> exact RelCWComplex.Subcomplex.subset_complex _ hx
    refine Icc_subset_skeleton hn (abs_le.1 ?_)
    change |(1 - 2 * (t : ℝ)) * x| ≤ 1
    rw [abs_mul]
    exact mul_le_one₀ (abs_le.2 ⟨by linarith [t.2.2], by linarith [t.2.1]⟩) (abs_nonneg _)
      (abs_le.2 hx')

/-- The ends of a cellular homotopy are cellular maps.
Catalogue: ht-def-cellular-homotopy. -/
theorem isCellular_ends_of_isCellular {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [T2Space X] [T2Space Y] {C : Set X} [CWComplex C] {E : Set Y} [CWComplex E]
    {f g : C(X, Y)} {H : f.Homotopy g} (h : H.IsCellular C E) :
    f.IsCellular C E ∧ g.IsCellular C E := by
  refine ⟨⟨mapsTo_empty _ _, fun n x hx => ?_⟩, ⟨mapsTo_empty _ _, fun n x hx => ?_⟩⟩
  · have h0 := h n (mem_union_left _ (mk_mem_prod (mem_insert _ _) hx))
    rwa [H.apply_zero] at h0
  · have h1 := h n (mem_union_left _ (mk_mem_prod (mem_insert_of_mem _ (mem_singleton _)) hx))
    rwa [H.apply_one] at h1

/-- The bump homotopy `(t, x) ↦ (1 + t (1 - t)) x` from the identity to the identity. -/
def bumpHomotopy : (ContinuousMap.id ℝ).Homotopy (ContinuousMap.id ℝ) where
  toFun p := (1 + (p.1 : ℝ) * (1 - (p.1 : ℝ))) * p.2
  continuous_toFun := by fun_prop
  map_zero_left x := by simp
  map_one_left x := by simp

/-- Non-instance: a homotopy with cellular ends need not be cellular. The ends of the bump
homotopy on `[-1, 1]` are the identity, which is cellular, but at `t = 1/2` the vertex
`1 ∈ X⁰` goes to `5/4`, outside the `1`-skeleton `[-1, 1]` of `Y`: the track `X⁰ × I` leaves
`Y¹`.
Catalogue: ht-def-cellular-homotopy. -/
theorem not_isCellular_bumpHomotopy :
    (ContinuousMap.id ℝ).IsCellular (Icc (-1 : ℝ) 1) (Icc (-1 : ℝ) 1) ∧
      ¬ bumpHomotopy.IsCellular (Icc (-1 : ℝ) 1) (Icc (-1 : ℝ) 1) := by
  refine ⟨⟨mapsTo_empty _ _, fun _ => mapsTo_id _⟩, fun h => ?_⟩
  have hv : (1 : ℝ) ∈ (RelCWComplex.skeletonLT (Icc (-1 : ℝ) 1) ((1 : ℕ) : ℕ∞) : Set ℝ) :=
    mem_skeleton_zero.2 (Or.inr rfl)
  have h1 := h 1 (mem_union_right _ (mk_mem_prod (mem_univ (⟨1 / 2, by norm_num, by norm_num⟩ :
    unitInterval)) hv))
  have h2 : (1 + (1 / 2 : ℝ) * (1 - 1 / 2)) * 1 ∈ Icc (-1 : ℝ) 1 :=
    RelCWComplex.Subcomplex.subset_complex _ h1
  norm_num at h2

/-- A CW complex is its own CW approximation, with `γ` the identity: `ΓX = X` and
`γ z = z` for every `z` (through the cast along `ΓX = X`).
Catalogue: ht-con-cw-approximation. -/
theorem exists_cwApproximation_self (X : Type u) [TopologicalSpace X] [CWSpace X] :
    ∃ a : CWApproximation X, ∃ h : a.space = X, ∀ z, a.map z = cast h z :=
  ⟨{ space := X
     map := ContinuousMap.id X
     bijective_zerothHomotopy := ⟨fun q q' h => by
        induction q
        induction q'
        exact h, fun q => ⟨q, by induction q; rfl⟩⟩
     bijective_homotopyGroup := fun n x => ⟨fun q q' h => by
        induction q using Quotient.inductionOn
        induction q' using Quotient.inductionOn
        exact h, fun q => ⟨q, by induction q using Quotient.inductionOn; rfl⟩⟩ }, rfl,
    fun _ => rfl⟩

/-- A CW approximation of a nonempty space is nonempty (`γ` is onto path components).
Catalogue: ht-con-cw-approximation. -/
theorem nonempty_space_of_cwApproximation {X : Type u} [TopologicalSpace X] [Nonempty X]
    (a : CWApproximation X) : Nonempty a.space := by
  obtain ⟨q, -⟩ := a.bijective_zerothHomotopy.2 (ZerothHomotopy.mk (Classical.arbitrary X))
  induction q with
  | mk z => exact ⟨z⟩

/-- The rationals with the discrete topology, `Γℚ`. -/
def DiscreteRat : Type := ℚ

instance : TopologicalSpace DiscreteRat := ⊥

instance : DiscreteTopology DiscreteRat := ⟨rfl⟩

/-- A rational as a point of `Γℚ`. -/
def toDisc : ℚ → DiscreteRat := id

/-- `Γℚ` is a CW complex: one `0`-cell per rational, no other cells. -/
instance : CWSpace DiscreteRat where

/-- `γ : Γℚ → ℚ`, the identity of the underlying set. -/
def ratMap : C(DiscreteRat, ℚ) := ⟨fun q => (q : ℚ), continuous_of_discreteTopology⟩

@[simp]
theorem ratMap_toDisc (x : ℚ) : ratMap (toDisc x) = x := rfl

/-- A map from a preconnected space to `ℚ` is constant. -/
theorem eq_of_preconnected {Y : Type*} [TopologicalSpace Y] [PreconnectedSpace Y]
    (f : C(Y, ℚ)) (a b : Y) : f a = f b :=
  (isPreconnected_range f.continuous).subsingleton ⟨a, rfl⟩ ⟨b, rfl⟩

/-- A map from a nonempty preconnected space to `ℚ` lifts continuously through `γ`. -/
theorem continuous_lift {Y : Type*} [TopologicalSpace Y] [PreconnectedSpace Y] [Nonempty Y]
    (f : C(Y, ℚ)) : Continuous (fun y => toDisc (f y)) := by
  obtain ⟨y₀⟩ := ‹Nonempty Y›
  have h : (fun y => toDisc (f y)) = fun _ => toDisc (f y₀) :=
    funext fun y => congrArg toDisc (eq_of_preconnected f y y₀)
  rw [h]
  exact continuous_const

/-- Joined points of `ℚ` are equal. -/
theorem eq_of_joined {x y : ℚ} (h : Joined x y) : x = y := by
  obtain ⟨p⟩ := h
  have := eq_of_preconnected p.toContinuousMap 0 1
  simpa using this

/-- `Γℚ → ℚ` is a CW approximation of `ℚ`, which is not a CW complex (it is not locally
path connected): `Γℚ` is the discrete rationals, `γ` the identity of the set (continuous, not a
homeomorphism). Every map from a connected space (`Iⁿ`, `I × Iⁿ`) to the totally disconnected `ℚ`
is constant, so it lifts to `Γℚ`, and homotopic maps into `ℚ` are equal.
See more: May, A Concise Course in Algebraic Topology, §5, unnumbered construction (pp. 77-78), run
on each path component (a point) of `ℚ`.
Catalogue: ht-con-cw-approximation. -/
def ratCWApproximation : CWApproximation ℚ where
  space := DiscreteRat
  map := ratMap
  bijective_zerothHomotopy := ⟨fun q q' h => by
      induction q
      induction q'
      exact congrArg _ (eq_of_joined (Quotient.exact h)),
    fun q => by
      induction q with
      | mk x => exact ⟨ZerothHomotopy.mk (toDisc x), rfl⟩⟩
  bijective_homotopyGroup := fun n z => ⟨fun q q' h => by
      induction q using Quotient.inductionOn with
      | h p =>
      induction q' using Quotient.inductionOn with
      | h p' =>
      obtain ⟨H⟩ := Quotient.exact h
      have hpp : p = p' := GenLoop.ext _ _ fun t => by
        have h0 := H.apply_zero t
        have h1 := H.apply_one t
        have := eq_of_preconnected H.toContinuousMap (0, t) (1, t)
        exact h0.symm.trans (this.trans h1)
      rw [hpp],
    fun q => by
      induction q using Quotient.inductionOn with
      | h p =>
      exact ⟨Quotient.mk _ ⟨⟨fun t => toDisc (p.1 t), continuous_lift p.1⟩,
        fun t ht => p.2 t ht⟩, rfl⟩⟩

/-- The map of a CW approximation is a weak homotopy equivalence.
Catalogue: ht-con-cw-approximation. -/
theorem isWeakHomotopyEquiv_map {X : Type u} [TopologicalSpace X] (a : CWApproximation X) :
    a.map.IsWeakHomotopyEquiv :=
  ⟨a.bijective_zerothHomotopy, a.bijective_homotopyGroup⟩

/-- A CW complex with a weak homotopy equivalence to `X` is a CW approximation of `X`.
Catalogue: ht-con-cw-approximation. -/
def ofIsWeakHomotopyEquiv {X Γ : Type u} [TopologicalSpace X] [TopologicalSpace Γ] [CWSpace Γ]
    (γ : C(Γ, X)) (h : γ.IsWeakHomotopyEquiv) : CWApproximation X :=
  ⟨Γ, γ, h.1, h.2⟩

end CellularApproximationSanity

namespace CellularApproximationSanity

/-- The cells of the interval over the base `{-1}`: the vertex `1` and the edge. -/
def relIntervalCell : ℕ → Type
  | 0 => Unit
  | 1 => Unit
  | _ + 2 => PEmpty

/-- The characteristic maps of the interval over `{-1}`: the point `1`, and `intervalCellMap`. -/
noncomputable def relIntervalMap : (n : ℕ) → relIntervalCell n → PartialEquiv (Fin n → ℝ) ℝ
  | 0, _ => PartialEquiv.single ![] 1
  | 1, _ => intervalCellMap
  | _ + 2, i => PEmpty.elim i

/-- The image of the open ball under the characteristic map of the vertex is `{1}`. -/
theorem relIntervalMap_zero_image (i : relIntervalCell 0) : relIntervalMap 0 i '' ball 0 1 = {1} :=
  Set.Nonempty.image_const ⟨_, mem_zero_ball⟩ _

/-- The image of the open ball under the characteristic map of the edge is `(-1, 1)`. -/
theorem relIntervalMap_one_image (i : relIntervalCell 1) :
    relIntervalMap 1 i '' ball 0 1 = Ioo (-1) 1 :=
  intervalMap_one_image ()

/-- The relative CW structure on `[-1, 1]` over the base `{-1}`: the vertex `1`, one edge. -/
@[instance_reducible]
noncomputable def relIntervalCWComplex : RelCWComplex (Icc (-1 : ℝ) 1) {-1} :=
  RelCWComplex.mkFinite (Icc (-1 : ℝ) 1) {-1} relIntervalCell relIntervalMap
    (eventually_isEmpty_cell := Filter.eventually_atTop.2 ⟨2, fun n hn ↦ by
      obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
      exact (inferInstance : IsEmpty PEmpty.{1})⟩)
    (finite_cell := fun n ↦ match n with
      | 0 => (inferInstance : Finite Unit)
      | 1 => (inferInstance : Finite Unit)
      | _ + 2 => (inferInstance : Finite PEmpty.{1}))
    (source_eq := fun n i ↦ match n, i with
      | 0, _ => by simp [relIntervalMap, ball, Matrix.empty_eq, eq_univ_iff_forall]
      | 1, _ => rfl
      | _ + 2, i => PEmpty.elim i)
    (continuousOn := fun n i ↦ match n, i with
      | 0, _ => continuousOn_const
      | 1, _ => (continuous_apply 0).continuousOn
      | _ + 2, i => PEmpty.elim i)
    (continuousOn_symm := fun n i ↦ match n, i with
      | 0, _ => continuousOn_const
      | 1, _ => (continuous_pi fun _ ↦ continuous_id).continuousOn
      | _ + 2, i => PEmpty.elim i)
    (pairwiseDisjoint' := by
      rintro ⟨n, i⟩ - ⟨m, j⟩ - hne
      rw [Function.onFun]
      rcases n with _ | _ | n <;> rcases m with _ | _ | m
      · exact (hne rfl).elim
      · rw [relIntervalMap_zero_image, relIntervalMap_one_image,
          disjoint_singleton_left]
        norm_num
      · exact PEmpty.elim j
      · rw [relIntervalMap_zero_image, relIntervalMap_one_image,
          disjoint_singleton_right]
        norm_num
      · exact (hne rfl).elim
      · exact PEmpty.elim j
      all_goals exact PEmpty.elim i)
    (disjointBase' := fun n i ↦ match n, i with
      | 0, _ => by
        rw [relIntervalMap_zero_image, disjoint_singleton]
        norm_num
      | 1, i => by
        rw [relIntervalMap_one_image i, disjoint_singleton_right]
        norm_num
      | _ + 2, i => PEmpty.elim i)
    (mapsTo := fun n i ↦ match n, i with
      | 0, _ => by
        rw [sphere_eq_empty_of_subsingleton one_ne_zero]
        exact mapsTo_empty _ _
      | 1, _ => by
        intro x hx
        have hx' : ‖x‖ = 1 := mem_sphere_zero_iff_norm.1 hx
        have h1 : |x 0| = 1 := le_antisymm
          (mem_closedBall_fin_one.1 (mem_closedBall_zero_iff.2 hx'.le))
          (not_lt.1 fun h ↦ (mem_ball_zero_iff.1 (mem_ball_fin_one.2 h)).ne hx')
        change x 0 ∈ _
        rcases abs_eq (zero_le_one' ℝ) |>.1 h1 with h | h <;> rw [h]
        · refine Or.inr (mem_iUnion₂.2 ⟨0, zero_lt_one, mem_iUnion.2 ⟨(), ![],
            mem_zero_closedBall, rfl⟩⟩)
        · exact Or.inl rfl
      | _ + 2, i => PEmpty.elim i)
    (isClosedBase := isClosed_singleton)
    (union' := by
      ext y
      simp only [mem_union, mem_singleton_iff, mem_iUnion, mem_image]
      constructor
      · rintro (rfl | ⟨n, i, x, hx, rfl⟩)
        · norm_num
        · match n, i with
          | 0, _ => change (1 : ℝ) ∈ Icc (-1 : ℝ) 1; norm_num
          | 1, _ => exact abs_le.1 (mem_closedBall_fin_one.1 hx)
          | _ + 2, i => exact PEmpty.elim i
      · intro hy
        exact Or.inr ⟨1, (), fun _ ↦ y, mem_closedBall_fin_one.2 (abs_le.2 hy), rfl⟩)

attribute [local instance] relIntervalCWComplex

/-- The `0`-skeleton of the interval over `{-1}` is `{-1, 1}`: the base and the vertex. -/
theorem mem_relSkeleton_zero {y : ℝ} :
    y ∈ (RelCWComplex.skeleton (Icc (-1 : ℝ) 1) ((0 : ℕ) : ℕ∞) : Set ℝ) ↔ y = -1 ∨ y = 1 := by
  simp only [RelCWComplex.skeleton, RelCWComplex.coe_skeletonLT, mem_union, mem_iUnion,
    exists_prop]
  constructor
  · rintro (h | ⟨m, hm, j, hy⟩)
    · exact Or.inl h
    · have hm0 : m = 0 := by norm_cast at hm; omega
      subst hm0
      rw [RelCWComplex.closedCell_zero_eq_singleton, mem_singleton_iff] at hy
      exact Or.inr hy
  · rintro (rfl | rfl)
    · exact Or.inl rfl
    · refine Or.inr ⟨0, by norm_num, (show RelCWComplex.cell (Icc (-1 : ℝ) 1) 0 from ()), ?_⟩
      rw [RelCWComplex.closedCell_zero_eq_singleton, mem_singleton_iff]
      rfl

/-- From dimension `1` on, the skeleta of the interval over `{-1}` are the whole interval. -/
theorem Icc_subset_relSkeleton {n : ℕ} (hn : 1 ≤ n) :
    Icc (-1 : ℝ) 1 ⊆ (RelCWComplex.skeleton (Icc (-1 : ℝ) 1) (n : ℕ∞) : Set ℝ) := by
  intro y hy
  simp only [RelCWComplex.skeleton, RelCWComplex.coe_skeletonLT, RelCWComplex.closedCell,
    mem_union, mem_iUnion, mem_image, exists_prop]
  exact Or.inr ⟨1, by norm_cast; omega, (() : relIntervalCell 1), fun _ => y,
    mem_closedBall_fin_one.2 (abs_le.2 hy), rfl⟩

/-- Non-instance exercising the base: on `[-1, 1]` over the base `{-1}`, the reflection `x ↦ -x`
sends every skeleton into itself, yet it is not cellular, since it moves the base `-1` to `1`.
Catalogue: ht-def-cellular-map-2. -/
theorem not_isCellular_neg_rel :
    (∀ n : ℕ, MapsTo negMap (RelCWComplex.skeleton (Icc (-1 : ℝ) 1) n : Set ℝ)
      (RelCWComplex.skeleton (Icc (-1 : ℝ) 1) n : Set ℝ)) ∧
    ¬ negMap.IsCellular (Icc (-1 : ℝ) 1) (Icc (-1 : ℝ) 1) := by
  refine ⟨fun n x hx => ?_, fun h => ?_⟩
  · rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [mem_relSkeleton_zero] at hx ⊢
      rcases hx with rfl | rfl
      · right; show -(-1 : ℝ) = 1; norm_num
      · left; rfl
    · have hx' : x ∈ Icc (-1 : ℝ) 1 := RelCWComplex.Subcomplex.subset_complex _ hx
      exact Icc_subset_relSkeleton hn ⟨neg_le_neg hx'.2, neg_le.2 hx'.1⟩
  · have h1 : negMap (-1) = -1 := h.1 (mem_singleton _)
    change -(-1 : ℝ) = -1 at h1
    norm_num at h1

end CellularApproximationSanity
