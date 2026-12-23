import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Topology.Algebra.MulAction
import Mathlib.Topology.Category.TopCat.Basic
import Mathlib.Topology.ContinuousMap.Basic
import Mathlib.Topology.Homotopy.Contractible
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.UnitInterval

/-!
# Milnor's universal bundle

For a group `G` carrying a topology, Milnor's infinite join `E G = G * G * ⋯` is a space with a
free action of `G`; it is contractible, and the projection to its orbit space `B G` is a
principal `G`-bundle. A point of the join is a formal convex combination
`t₀ g₀ + t₁ g₁ + ⋯` with finitely many non-zero weights `tᵢ ≥ 0` of sum one and with
`gᵢ ∈ G`, the element `gᵢ` being disregarded when `tᵢ = 0`.

## Main definitions

* `MilnorJoin G`: the infinite join, as a topological space: the set `MilnorJoin.Point G` of the
  formal convex combinations with Milnor's topology, the coarsest one for which the weights `tᵢ`
  are continuous and each `gᵢ` is continuous where `tᵢ ≠ 0`.
* The action `g • (tᵢ, gᵢ) = (tᵢ, g * gᵢ)` of `G` on the join.
* `MilnorJoin.mapFun φ`: the map of joins induced by a homomorphism `φ`.
* `MilnorJoin.Base G`: the orbit space `B G`, an object of `TopCat`, and
  `MilnorJoin.proj G : E G → B G`.

## Implementation notes

The element `gᵢ` of a point is normalised to `1` where `tᵢ = 0`, so that two points are equal
when their weights and their normalised group coordinates agree.

## Main results

* `MilnorJoin.continuous_iff`: a map into the join is continuous when its weights are, and its
  group coordinates are where the weights do not vanish.
* `MilnorJoin.eq_one_of_smul_eq`: the action is free; `MilnorJoin.instContinuousSMul`: it is
  continuous.
* `MilnorJoin.instContractibleSpace`: the join is contractible. The identity is joined to the
  shift `(t₀ g₀, t₁ g₁, …) ↦ (0, t₀ g₀, t₁ g₁, …)` by a homotopy that moves the coordinates one
  position to the right, the `j`-th during the time interval `[1 / (j + 2), 1 / (j + 1)]`, and the
  shift is joined to the constant map at the vertex `1 · 1` along the segments of the join.

That the projection to the orbit space is a principal bundle is proved in
`Canon.Lemmas.MilnorJoin.Principal`.
-/

open Function Set Topology unitInterval

universe u

/-- The points of Milnor's infinite join of `G`: the formal convex combinations
`t₀ g₀ + t₁ g₁ + ⋯`, given by their weights `tᵢ ≥ 0`, finitely many of them non-zero, of sum `1`,
and by their group coordinates `gᵢ`, normalised to `1` where `tᵢ = 0`. -/
def MilnorJoin.Point (G : Type*) [One G] : Type _ :=
  {x : (ℕ → ℝ) × (ℕ → G) // (∀ i, 0 ≤ x.1 i) ∧ (support x.1).Finite ∧ ∑ᶠ i, x.1 i = 1 ∧
    ∀ i, x.1 i = 0 → x.2 i = 1}

namespace MilnorJoin.Point

variable {G : Type*} [One G]

/-- The weights `tᵢ` of a point of the join. -/
def weight (x : Point G) : ℕ → ℝ :=
  x.1.1

/-- The group coordinates `gᵢ` of a point of the join, equal to `1` where the weight
vanishes. -/
def coord (x : Point G) : ℕ → G :=
  x.1.2

theorem weight_nonneg (x : Point G) (i : ℕ) : 0 ≤ x.weight i :=
  x.2.1 i

theorem finite_support (x : Point G) : (support x.weight).Finite :=
  x.2.2.1

theorem sum_weight (x : Point G) : ∑ᶠ i, x.weight i = 1 :=
  x.2.2.2.1

theorem coord_eq_one (x : Point G) (i : ℕ) (h : x.weight i = 0) : x.coord i = 1 :=
  x.2.2.2.2 i h

/-- The point of the join with given weights and group coordinates. -/
def mk (weight : ℕ → ℝ) (coord : ℕ → G) (weight_nonneg : ∀ i, 0 ≤ weight i)
    (finite_support : (support weight).Finite) (sum_weight : ∑ᶠ i, weight i = 1)
    (coord_eq_one : ∀ i, weight i = 0 → coord i = 1) : Point G :=
  ⟨(weight, coord), weight_nonneg, finite_support, sum_weight, coord_eq_one⟩

@[simp]
theorem mk_weight (weight : ℕ → ℝ) (coord : ℕ → G) (weight_nonneg : ∀ i, 0 ≤ weight i)
    (finite_support : (support weight).Finite) (sum_weight : ∑ᶠ i, weight i = 1)
    (coord_eq_one : ∀ i, weight i = 0 → coord i = 1) :
    (mk weight coord weight_nonneg finite_support sum_weight coord_eq_one).weight = weight :=
  rfl

@[simp]
theorem mk_coord (weight : ℕ → ℝ) (coord : ℕ → G) (weight_nonneg : ∀ i, 0 ≤ weight i)
    (finite_support : (support weight).Finite) (sum_weight : ∑ᶠ i, weight i = 1)
    (coord_eq_one : ∀ i, weight i = 0 → coord i = 1) :
    (mk weight coord weight_nonneg finite_support sum_weight coord_eq_one).coord = coord :=
  rfl

@[ext]
theorem ext {x y : Point G} (hw : x.weight = y.weight) (hc : x.coord = y.coord) : x = y :=
  Subtype.ext (Prod.ext hw hc)

end MilnorJoin.Point

/-- Milnor's topology on the join: the coarsest topology for which every weight `tᵢ` is
continuous and every coordinate `gᵢ` is continuous on the open set `tᵢ ≠ 0`. -/
instance MilnorJoin.instTopologicalSpace {G : Type*} [One G] [TopologicalSpace G] :
    TopologicalSpace (MilnorJoin.Point G) :=
  ⨅ i : ℕ, TopologicalSpace.induced (fun x : MilnorJoin.Point G => x.weight i) inferInstance ⊓
    TopologicalSpace.generateFrom
      {s | ∃ U : Set G, IsOpen U ∧ s = {x : MilnorJoin.Point G | x.weight i ≠ 0 ∧ x.coord i ∈ U}}

/-- Milnor's infinite join `E G = G * G * ⋯` of a topological group `G`, the total space of
Milnor's universal principal `G`-bundle: the space of the formal convex combinations
`t₀ g₀ + t₁ g₁ + ⋯` with weights `tᵢ ≥ 0`, finitely many of them non-zero, of sum `1`, and
`gᵢ ∈ G`, where `gᵢ` is disregarded when `tᵢ = 0` (here: normalised to `1`), with Milnor's
topology: the coarsest one for which every weight `tᵢ` is continuous and every `gᵢ` is continuous
on the open set `tᵢ ≠ 0`.

See more: standard textbooks
Convention: the coordinate gᵢ is normalised to 1 where tᵢ = 0; the join is over the index set ℕ; the group acts by left translation of the coordinates, `g • (tᵢ, gᵢ) = (tᵢ, g * gᵢ)`. -/
abbrev MilnorJoin (G : Type u) [Group G] [TopologicalSpace G] : TopCat.{u} :=
  TopCat.of (MilnorJoin.Point G)

namespace MilnorJoin

variable {G : Type*}

open Classical in
/-- The action of `G` on its infinite join by left translation of the group coordinates:
`g • (tᵢ, gᵢ) = (tᵢ, g * gᵢ)`. -/
noncomputable instance instMulAction [Group G] : MulAction G (Point G) where
  smul g x := Point.mk x.weight (fun i => if x.weight i = 0 then 1 else g * x.coord i)
    x.weight_nonneg x.finite_support x.sum_weight fun i h => if_pos h
  one_smul x := by
    ext i
    · rfl
    · change (if x.weight i = 0 then 1 else 1 * x.coord i) = x.coord i
      split_ifs with h
      · exact (x.coord_eq_one i h).symm
      · exact one_mul _
  mul_smul g h x := by
    ext i
    · rfl
    · change (if x.weight i = 0 then 1 else g * h * x.coord i) =
        if x.weight i = 0 then 1 else g * (if x.weight i = 0 then 1 else h * x.coord i)
      split_ifs with h0
      · rfl
      · exact mul_assoc _ _ _

/-- The map of infinite joins induced by a homomorphism `φ : G → H`:
`(tᵢ, gᵢ) ↦ (tᵢ, φ gᵢ)`. -/
def mapFun {H : Type*} [Group G] [Group H] (φ : G →* H) (x : Point G) : Point H :=
  Point.mk x.weight (fun i => φ (x.coord i)) x.weight_nonneg x.finite_support x.sum_weight
    fun i h => by rw [x.coord_eq_one i h, map_one]

/-- The vertex `1 · g` of the infinite join: the point with weight one on the coordinate `0`,
where its group coordinate is `g`. -/
def vertex [One G] (g : G) : Point G :=
  Point.mk (Pi.single 0 1) (Pi.mulSingle 0 g)
    (fun i => by
      rcases eq_or_ne i 0 with rfl | h
      · simp
      · simp [Pi.single_eq_of_ne h])
    ((Set.finite_singleton 0).subset fun i hi => by
      by_contra h
      exact hi (Pi.single_eq_of_ne h 1))
    (by
      rw [finsum_eq_single _ 0 fun i hi => Pi.single_eq_of_ne hi 1]
      simp)
    fun i h => by
      rcases eq_or_ne i 0 with rfl | hi
      · simp at h
      · exact Pi.mulSingle_eq_of_ne (M := fun _ => G) hi g

/-- The base `B G` of Milnor's universal bundle: the space of orbits of the group `G` on its
infinite join `E G`, with the quotient of Milnor's topology. It is a classifying space of `G`.

See more: standard textbooks
Convention: `E G` is Milnor's join with its left action; the universal property of the bundle is not part of the definition. -/
noncomputable def Base (G : Type u) [Group G] [TopologicalSpace G] : TopCat.{u} :=
  TopCat.of (MulAction.orbitRel.Quotient G (Point G))

variable (G) in
/-- The projection `E G → B G` of Milnor's universal bundle. -/
noncomputable def proj [Group G] [TopologicalSpace G] : Point G → Base G :=
  Quotient.mk _

section Topology

variable [One G] [TopologicalSpace G]

/-- Each weight `tᵢ` is a continuous function on the infinite join. -/
theorem continuous_weight (i : ℕ) : Continuous fun x : Point G => x.weight i :=
  continuous_iff_le_induced.2 <| (iInf_le _ i).trans inf_le_left

/-- The set where the weight `tᵢ` does not vanish is open in the infinite join. -/
theorem isOpen_weight_ne_zero (i : ℕ) : IsOpen {x : Point G | x.weight i ≠ 0} :=
  isOpen_ne_fun (continuous_weight i) continuous_const

/-- The set of points of the join with `tᵢ ≠ 0` and `gᵢ` in an open set `U` is open. -/
theorem isOpen_coord_mem (i : ℕ) {U : Set G} (hU : IsOpen U) :
    IsOpen {x : Point G | x.weight i ≠ 0 ∧ x.coord i ∈ U} := by
  have h : (instTopologicalSpace : TopologicalSpace (Point G)) ≤
      TopologicalSpace.generateFrom
        {s | ∃ U : Set G, IsOpen U ∧ s = {x : Point G | x.weight i ≠ 0 ∧ x.coord i ∈ U}} :=
    (iInf_le _ i).trans inf_le_right
  exact h _ (TopologicalSpace.isOpen_generateFrom_of_mem ⟨U, hU, rfl⟩)

/-- Each group coordinate `gᵢ` is continuous on the open set `tᵢ ≠ 0` of the infinite join. -/
theorem continuousOn_coord (i : ℕ) :
    ContinuousOn (fun x : Point G => x.coord i) {x | x.weight i ≠ 0} := by
  rw [continuousOn_iff']
  intro U hU
  exact ⟨_, isOpen_coord_mem i hU, by ext x; simp only [mem_inter_iff, mem_preimage]; exact ⟨fun h => ⟨⟨h.2, h.1⟩, h.2⟩, fun h => ⟨h.1.2, h.2⟩⟩⟩

/-- A map into the infinite join is continuous exactly when each of its weights is continuous
and each of its group coordinates is continuous where the corresponding weight does not
vanish. -/
theorem continuous_iff {Y : Type*} [TopologicalSpace Y] {f : Y → Point G} :
    Continuous f ↔ ∀ i, Continuous (fun y => (f y).weight i) ∧
      ContinuousOn (fun y => (f y).coord i) {y | (f y).weight i ≠ 0} := by
  constructor
  · intro hf i
    refine ⟨(continuous_weight i).comp hf, ?_⟩
    exact (continuousOn_coord i).comp hf.continuousOn fun y hy => hy
  · intro h
    refine continuous_iff_coinduced_le.2 (le_iInf fun i => le_inf ?_ ?_)
    · exact continuous_iff_coinduced_le.1 (continuous_induced_rng.2 (h i).1)
    · refine continuous_iff_coinduced_le.1 (continuous_generateFrom_iff.2 ?_)
      rintro _ ⟨U, hU, rfl⟩
      have hopen : IsOpen {y | (f y).weight i ≠ 0} := isOpen_ne_fun (h i).1 continuous_const
      exact (h i).2.isOpen_inter_preimage hopen hU

end Topology

section Action

variable [Group G]

@[simp]
theorem smul_weight (g : G) (x : Point G) (i : ℕ) : (g • x).weight i = x.weight i :=
  rfl

open Classical in
theorem smul_coord (g : G) (x : Point G) (i : ℕ) :
    (g • x).coord i = if x.weight i = 0 then 1 else g * x.coord i :=
  rfl

theorem smul_coord_of_ne {x : Point G} {i : ℕ} (h : x.weight i ≠ 0) (g : G) :
    (g • x).coord i = g * x.coord i := by
  rw [smul_coord, if_neg h]

/-- Some weight of a point of the infinite join does not vanish. -/
theorem exists_weight_ne_zero (x : Point G) : ∃ i, x.weight i ≠ 0 := by
  by_contra h
  have h' : ∀ i, x.weight i = 0 := fun i => by_contra fun hi => h ⟨i, hi⟩
  have := x.sum_weight
  simp [h'] at this

/-- The action of `G` on its infinite join is free. -/
theorem eq_one_of_smul_eq {g : G} {x : Point G} (h : g • x = x) : g = 1 := by
  obtain ⟨i, hi⟩ := exists_weight_ne_zero x
  have := congrArg (fun y : Point G => y.coord i) h
  simpa [smul_coord_of_ne hi] using this

/-- The stabiliser of every point of the infinite join is trivial. -/
theorem smul_left_injective (x : Point G) : Injective fun g : G => g • x := by
  intro g h hgh
  have : (h⁻¹ * g) • x = x := by
    rw [mul_smul, show g • x = h • x from hgh, inv_smul_smul]
  exact (inv_mul_eq_one.1 (eq_one_of_smul_eq this)).symm

variable [TopologicalSpace G]

/-- The action of a group with continuous multiplication on its infinite join is jointly
continuous. -/
instance instContinuousSMul [ContinuousMul G] : ContinuousSMul G (Point G) where
  continuous_smul := by
    refine continuous_iff.2 fun i =>
      ⟨show Continuous fun p : G × Point G => p.2.weight i from
        (continuous_weight i).comp continuous_snd, ?_⟩
    have h : ContinuousOn (fun p : G × Point G => p.1 * p.2.coord i)
        {p | p.2.weight i ≠ 0} :=
      continuous_fst.continuousOn.mul
        ((continuousOn_coord i).comp continuous_snd.continuousOn fun p hp => hp)
    exact h.congr fun p hp => smul_coord_of_ne hp p.1

end Action

section Map

variable {H : Type*} [Group G] [Group H]

@[simp]
theorem mapFun_weight (φ : G →* H) (x : Point G) (i : ℕ) :
    (mapFun φ x).weight i = x.weight i :=
  rfl

@[simp]
theorem mapFun_coord (φ : G →* H) (x : Point G) (i : ℕ) :
    (mapFun φ x).coord i = φ (x.coord i) :=
  rfl

/-- The map of infinite joins induced by a homomorphism `φ` is equivariant along `φ`. -/
theorem mapFun_smul (φ : G →* H) (g : G) (x : Point G) :
    mapFun φ (g • x) = φ g • mapFun φ x := by
  ext i
  · rfl
  · by_cases h : x.weight i = 0
    · simp [smul_coord, h]
    · rw [mapFun_coord, smul_coord_of_ne h, smul_coord_of_ne (x := mapFun φ x) h, map_mul,
        mapFun_coord]

@[simp]
theorem mapFun_id (x : Point G) : mapFun (MonoidHom.id G) x = x :=
  rfl

theorem mapFun_comp {K : Type*} [Group K] (ψ : H →* K) (φ : G →* H) (x : Point G) :
    mapFun (ψ.comp φ) x = mapFun ψ (mapFun φ x) :=
  rfl

/-- The map of infinite joins induced by a continuous homomorphism is continuous. -/
theorem continuous_mapFun [TopologicalSpace G] [TopologicalSpace H] {φ : G →* H}
    (hφ : Continuous φ) : Continuous (mapFun φ) :=
  continuous_iff.2 fun i => ⟨continuous_weight i, hφ.comp_continuousOn (continuousOn_coord i)⟩

/-- The map of infinite joins induced by an injective homomorphism is injective. -/
theorem mapFun_injective {φ : G →* H} (hφ : Injective φ) : Injective (mapFun φ) := by
  intro x y h
  ext i
  · exact congrArg (fun z : Point H => z.weight i) h
  · exact hφ (congrArg (fun z : Point H => z.coord i) h)

end Map

section Bound

variable [One G]

/-- The weights of a point of the infinite join vanish from some index on. -/
theorem exists_bound (x : Point G) : ∃ N, ∀ i, N ≤ i → x.weight i = 0 := by
  obtain ⟨N, hN⟩ := x.finite_support.bddAbove
  refine ⟨N + 1, fun i hi => ?_⟩
  by_contra h
  have : i ≤ N := hN (mem_support.2 h)
  omega

/-- The weights of a point of the infinite join, summed up to a bound of their support, give
one. -/
theorem sum_range_weight (x : Point G) {N : ℕ} (hN : ∀ i, N ≤ i → x.weight i = 0) :
    ∑ i ∈ Finset.range N, x.weight i = 1 := by
  rw [← x.sum_weight, finsum_eq_sum_of_support_subset]
  intro i hi
  simp only [Finset.coe_range, mem_Iio]
  by_contra h
  exact hi (hN i (not_lt.1 h))

/-- A point of the infinite join from weights that vanish from the index `N` on and sum to
one. -/
def ofBound (w : ℕ → ℝ) (c : ℕ → G) (N : ℕ) (h0 : ∀ i, 0 ≤ w i) (hN : ∀ i, N ≤ i → w i = 0)
    (hs : ∑ i ∈ Finset.range N, w i = 1) (hc : ∀ i, w i = 0 → c i = 1) : Point G :=
  Point.mk w c h0
    ((Finset.range N).finite_toSet.subset fun i hi => by
      simp only [Finset.coe_range, mem_Iio]
      by_contra h
      exact hi (hN i (not_lt.1 h)))
    (by
      rw [← hs, finsum_eq_sum_of_support_subset]
      intro i hi
      simp only [Finset.coe_range, mem_Iio]
      by_contra h
      exact hi (hN i (not_lt.1 h)))
    hc

end Bound

/-- The sequence `z, f 0, f 1, …`. -/
def cons0 {α : Type*} (z : α) (f : ℕ → α) : ℕ → α
  | 0 => z
  | k + 1 => f k

/-- The share of the `j`-th coordinate that is still in position `j` at time `s`: it is `1` up
to time `1 / (j + 2)`, then decreases linearly, and is `0` from time `1 / (j + 1)` on. -/
noncomputable def stay (j : ℕ) (s : ℝ) : ℝ :=
  max 0 (min 1 ((j + 2) * (1 - (j + 1) * s)))

theorem stay_nonneg (j : ℕ) (s : ℝ) : 0 ≤ stay j s := le_max_left _ _

theorem stay_le_one (j : ℕ) (s : ℝ) : stay j s ≤ 1 :=
  max_le zero_le_one (min_le_left _ _)

theorem continuous_stay (j : ℕ) : Continuous (stay j) := by
  unfold stay
  fun_prop

@[simp]
theorem stay_zero (j : ℕ) : stay j 0 = 1 := by
  have h : (1 : ℝ) ≤ (j + 2) * (1 - (j + 1) * 0) := by
    have : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    linarith
  rw [stay, min_eq_left h, max_eq_right zero_le_one]

@[simp]
theorem stay_one (j : ℕ) : stay j 1 = 0 := by
  have h : ((j : ℝ) + 2) * (1 - (j + 1) * 1) ≤ 0 := by
    have : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    nlinarith
  rw [stay, min_eq_right (h.trans zero_le_one), max_eq_left h]

/-- When the coordinate `j + 1` has not yet left its position, the coordinate `j` has not begun
to move. -/
theorem stay_eq_one_of_ne_zero {j : ℕ} {s : ℝ} (h : stay (j + 1) s ≠ 0) : stay j s = 1 := by
  have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  have h1 : 0 < ((j + 1 : ℕ) + 2 : ℝ) * (1 - ((j + 1 : ℕ) + 1) * s) := by
    by_contra hneg
    apply h
    rw [stay, max_eq_left]
    exact (min_le_right _ _).trans (not_lt.1 hneg)
  have h2 : ((j : ℝ) + 2) * s < 1 := by
    push_cast at h1
    by_contra hneg
    have h3 : 1 - ((j : ℝ) + 1 + 1) * s ≤ 0 := by linarith [not_lt.1 hneg]
    have h4 : (0 : ℝ) < (j : ℝ) + 1 + 2 := by linarith
    nlinarith
  have h5 : (1 : ℝ) ≤ (j + 2) * (1 - (j + 1) * s) := by nlinarith
  rw [stay, min_eq_left h5, max_eq_right zero_le_one]

section Slide

variable [One G]

open Classical in
/-- The point of the infinite join at time `s` of the homotopy from the identity to the shift:
the `j`-th coordinate has weight `tⱼ * stay j s` in position `j` and weight
`tⱼ * (1 - stay j s)` in position `j + 1`. -/
noncomputable def slide (x : Point G) (s : ℝ) : Point G :=
  ofBound
    (fun p => x.weight p * stay p s + cons0 0 (fun k => x.weight k * (1 - stay k s)) p)
    (fun p => if x.weight p * stay p s ≠ 0 then x.coord p
      else cons0 1 (fun k => if x.weight k * (1 - stay k s) ≠ 0 then x.coord k else 1) p)
    ((exists_bound x).choose + 1)
    (fun p => by
      refine add_nonneg (mul_nonneg (x.weight_nonneg p) (stay_nonneg p s)) ?_
      cases p with
      | zero => exact le_rfl
      | succ k => exact mul_nonneg (x.weight_nonneg k) (sub_nonneg.2 (stay_le_one k s)))
    (fun p hp => by
      have hN := (exists_bound x).choose_spec
      cases p with
      | zero => omega
      | succ k =>
        have h1 : x.weight (k + 1) = 0 := hN _ (by omega)
        have h2 : x.weight k = 0 := hN _ (by omega)
        simp [cons0, h1, h2])
    (by
      have hN := (exists_bound x).choose_spec
      rw [Finset.sum_add_distrib, Finset.sum_range_succ, Finset.sum_range_succ']
      simp only [cons0, hN _ le_rfl, zero_mul, add_zero]
      rw [← Finset.sum_add_distrib]
      refine Eq.trans ?_ (sum_range_weight x hN)
      exact Finset.sum_congr rfl fun i _ => by ring)
    (fun p hp => by
      have h1 : x.weight p * stay p s = 0 := by
        refine le_antisymm ?_ (mul_nonneg (x.weight_nonneg p) (stay_nonneg p s))
        rw [← hp]
        refine le_add_of_nonneg_right ?_
        cases p with
        | zero => exact le_rfl
        | succ k => exact mul_nonneg (x.weight_nonneg k) (sub_nonneg.2 (stay_le_one k s))
      rw [if_neg (not_not.2 h1)]
      cases p with
      | zero => rfl
      | succ k =>
        have h2 : x.weight k * (1 - stay k s) = 0 := by
          simpa [cons0, h1] using hp
        simp [cons0, h2])

theorem slide_weight (x : Point G) (s : ℝ) (p : ℕ) :
    (slide x s).weight p =
      x.weight p * stay p s + cons0 0 (fun k => x.weight k * (1 - stay k s)) p :=
  rfl

open Classical in
theorem slide_coord (x : Point G) (s : ℝ) (p : ℕ) :
    (slide x s).coord p = if x.weight p * stay p s ≠ 0 then x.coord p
      else cons0 1 (fun k => if x.weight k * (1 - stay k s) ≠ 0 then x.coord k else 1) p :=
  rfl

/-- At time `0` no coordinate has moved. -/
theorem slide_zero (x : Point G) : slide x 0 = x := by
  ext p
  · rw [slide_weight]
    cases p <;> simp [cons0]
  · rw [slide_coord]
    by_cases h : x.weight p = 0
    · cases p <;> simp [cons0, h, x.coord_eq_one _ h]
    · simp [h]

/-- The shift `(t₀ g₀, t₁ g₁, …) ↦ (0, t₀ g₀, t₁ g₁, …)` of the infinite join: the point at
time `1` of the homotopy `slide`. -/
noncomputable def shift (x : Point G) : Point G := slide x 1

theorem shift_weight (x : Point G) (p : ℕ) :
    (shift x).weight p = cons0 0 x.weight p := by
  rw [shift, slide_weight]
  cases p <;> simp [cons0]

theorem shift_coord (x : Point G) (p : ℕ) :
    (shift x).coord p = cons0 1 x.coord p := by
  rw [shift, slide_coord]
  cases p with
  | zero => simp [cons0]
  | succ k =>
    by_cases h : x.weight k = 0
    · simp [cons0, h, x.coord_eq_one _ h]
    · simp [cons0, h]

variable [TopologicalSpace G]

/-- The homotopy from the identity of the infinite join to the shift is continuous. -/
theorem continuous_slide : Continuous fun q : Point G × ℝ => slide q.1 q.2 := by
  have hw : ∀ p, Continuous fun q : Point G × ℝ => q.1.weight p := fun p =>
    (continuous_weight p).comp continuous_fst
  have hs : ∀ p, Continuous fun q : Point G × ℝ => stay p q.2 := fun p =>
    (continuous_stay p).comp continuous_snd
  have hc : ∀ p, ContinuousOn (fun q : Point G × ℝ => q.1.coord p)
      {q | q.1.weight p ≠ 0} := fun p =>
    (continuousOn_coord p).comp continuous_fst.continuousOn fun q hq => hq
  refine continuous_iff.2 fun p => ⟨?_, ?_⟩
  · simp only [slide_weight]
    refine ((hw p).mul (hs p)).add ?_
    cases p with
    | zero => exact continuous_const
    | succ k => exact (hw k).mul (continuous_const.sub (hs k))
  · have hA : IsOpen {q : Point G × ℝ | q.1.weight p * stay p q.2 ≠ 0} :=
      isOpen_ne_fun ((hw p).mul (hs p)) continuous_const
    have hcA : ContinuousOn (fun q : Point G × ℝ => (slide q.1 q.2).coord p)
        {q | q.1.weight p * stay p q.2 ≠ 0} :=
      ((hc p).mono fun q hq => left_ne_zero_of_mul hq).congr fun q hq => by
        have hq' : q.1.weight p * stay p q.2 ≠ 0 := hq
        simp only [slide_coord]
        rw [if_pos hq']
    cases p with
    | zero =>
      refine hcA.mono fun q hq => ?_
      have hq' : (slide q.1 q.2).weight 0 ≠ 0 := hq
      rw [slide_weight] at hq'
      simpa [cons0] using hq'
    | succ k =>
      have hB : IsOpen {q : Point G × ℝ | q.1.weight k * (1 - stay k q.2) ≠ 0} :=
        isOpen_ne_fun ((hw k).mul (continuous_const.sub (hs k))) continuous_const
      have hcB : ContinuousOn (fun q : Point G × ℝ => (slide q.1 q.2).coord (k + 1))
          {q | q.1.weight k * (1 - stay k q.2) ≠ 0} :=
        ((hc k).mono fun q hq => left_ne_zero_of_mul hq).congr fun q hq => by
          have hq' : q.1.weight k * (1 - stay k q.2) ≠ 0 := hq
          have h1 : q.1.weight (k + 1) * stay (k + 1) q.2 = 0 := by
            by_contra hne
            have := stay_eq_one_of_ne_zero (right_ne_zero_of_mul hne)
            exact hq' (by rw [this, sub_self, mul_zero])
          simp only [slide_coord, cons0]
          rw [if_neg (not_not.2 h1), if_pos hq']
      refine (hcA.union_of_isOpen hcB hA hB).mono fun q hq => ?_
      have hq' : (slide q.1 q.2).weight (k + 1) ≠ 0 := hq
      by_contra hne
      have h1 : q.1.weight (k + 1) * stay (k + 1) q.2 = 0 :=
        by_contra fun h => hne (Or.inl h)
      have h2 : q.1.weight k * (1 - stay k q.2) = 0 :=
        by_contra fun h => hne (Or.inr h)
      exact hq' (by rw [slide_weight, h1, zero_add]; exact h2)

end Slide

section Cone

variable [One G]

open Classical in
/-- The point at time `s` of the straight segment of the join from the shift of `x` to the
vertex `1 · 1`: weight `s` on the vertex and `(1 - s) * tₖ` on the `k`-th coordinate of `x`,
moved to position `k + 1`. -/
noncomputable def coneTo (x : Point G) (s : I) : Point G :=
  ofBound
    (cons0 (s : ℝ) fun k => (1 - (s : ℝ)) * x.weight k)
    (cons0 1 fun k => if (1 - (s : ℝ)) * x.weight k = 0 then 1 else x.coord k)
    ((exists_bound x).choose + 1)
    (fun p => by
      cases p with
      | zero => exact s.2.1
      | succ k => exact mul_nonneg (sub_nonneg.2 s.2.2) (x.weight_nonneg k))
    (fun p hp => by
      have hN := (exists_bound x).choose_spec
      cases p with
      | zero => omega
      | succ k =>
        have h2 : x.weight k = 0 := hN _ (by omega)
        simp [cons0, h2])
    (by
      have hN := (exists_bound x).choose_spec
      rw [Finset.sum_range_succ']
      simp only [cons0]
      rw [← Finset.mul_sum, sum_range_weight x hN]
      ring)
    (fun p hp => by
      cases p with
      | zero => rfl
      | succ k => exact if_pos hp)

theorem coneTo_weight (x : Point G) (s : I) (p : ℕ) :
    (coneTo x s).weight p = cons0 (s : ℝ) (fun k => (1 - (s : ℝ)) * x.weight k) p :=
  rfl

open Classical in
theorem coneTo_coord (x : Point G) (s : I) (p : ℕ) :
    (coneTo x s).coord p =
      cons0 1 (fun k => if (1 - (s : ℝ)) * x.weight k = 0 then 1 else x.coord k) p :=
  rfl

/-- The segment from the shift of `x` to the vertex starts at the shift of `x`. -/
theorem coneTo_zero (x : Point G) : coneTo x 0 = shift x := by
  ext p
  · rw [coneTo_weight, shift_weight]
    cases p <;> simp [cons0]
  · rw [coneTo_coord, shift_coord]
    cases p with
    | zero => rfl
    | succ k =>
      by_cases h : x.weight k = 0
      · simp [cons0, h, x.coord_eq_one _ h]
      · simp [cons0, h]

/-- The segment from the shift of `x` to the vertex ends at the vertex `1 · 1`. -/
theorem coneTo_one (x : Point G) : coneTo x 1 = vertex 1 := by
  ext p
  · rw [coneTo_weight]
    cases p <;> simp [cons0, vertex]
  · rw [coneTo_coord]
    cases p <;> simp [cons0, vertex]

variable [TopologicalSpace G]

/-- The homotopy from the shift of the infinite join to the constant map at the vertex is
continuous. -/
theorem continuous_coneTo : Continuous fun q : Point G × I => coneTo q.1 q.2 := by
  have hw : ∀ p, Continuous fun q : Point G × I => q.1.weight p := fun p =>
    (continuous_weight p).comp continuous_fst
  have hs : Continuous fun q : Point G × I => (q.2 : ℝ) :=
    continuous_subtype_val.comp continuous_snd
  have hc : ∀ p, ContinuousOn (fun q : Point G × I => q.1.coord p)
      {q | q.1.weight p ≠ 0} := fun p =>
    (continuousOn_coord p).comp continuous_fst.continuousOn fun q hq => hq
  refine continuous_iff.2 fun p => ⟨?_, ?_⟩
  · simp only [coneTo_weight]
    cases p with
    | zero => exact hs
    | succ k => exact (continuous_const.sub hs).mul (hw k)
  · cases p with
    | zero => exact continuousOn_const
    | succ k =>
      refine ((hc k).mono fun q hq => ?_).congr fun q hq => ?_
      · have hq' : (coneTo q.1 q.2).weight (k + 1) ≠ 0 := hq
        exact right_ne_zero_of_mul hq'
      · have hq' : (1 - (q.2 : ℝ)) * q.1.weight k ≠ 0 := hq
        simp only [coneTo_coord, cons0]
        rw [if_neg hq']

/-- The shift of the infinite join is continuous. -/
theorem continuous_shift : Continuous (shift : Point G → Point G) :=
  continuous_slide.comp (continuous_id.prodMk continuous_const)

/-- Milnor's infinite join is contractible: its identity is homotopic to the shift, and the
shift to the constant map at the vertex `1 · 1`. -/
instance instContractibleSpace : ContractibleSpace (Point G) := by
  refine (contractible_iff_id_nullhomotopic _).2 ⟨vertex 1, ?_⟩
  have F₁ : ContinuousMap.Homotopy (ContinuousMap.id (Point G))
      ⟨shift, continuous_shift⟩ :=
    { toFun := fun q => slide q.2 q.1
      continuous_toFun := continuous_slide.comp
        (continuous_snd.prodMk (continuous_subtype_val.comp continuous_fst))
      map_zero_left := fun x => slide_zero x
      map_one_left := fun x => rfl }
  have F₂ : ContinuousMap.Homotopy (⟨shift, continuous_shift⟩ : C(Point G, Point G))
      (ContinuousMap.const _ (vertex 1)) :=
    { toFun := fun q => coneTo q.2 q.1
      continuous_toFun := continuous_coneTo.comp (continuous_snd.prodMk continuous_fst)
      map_zero_left := fun x => coneTo_zero x
      map_one_left := fun x => coneTo_one x }
  exact ⟨F₁.trans F₂⟩

end Cone

end MilnorJoin
