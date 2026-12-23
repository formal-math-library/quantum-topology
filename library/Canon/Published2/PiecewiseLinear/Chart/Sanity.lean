/-
Tests for piecewise-linear charts of subsets of a vector space, for the subsets which are
piecewise-linear manifolds and for their boundary.
-/
import Canon.Lemmas.Links2.PiecewiseLinear.Chart
import Canon.Lemmas.TopManifold.Basic
import Canon.Published2.PiecewiseLinear.Chart
import Canon.StatementNotions.PLManifold

/-!
# Tests for subsets that are piecewise-linear manifolds

* The compact ones are the library's compact piecewise-linear manifolds, with the same boundary.
* Manifolds are topological manifolds of the same dimension, with the same boundary, which is read
  in any chart and is a manifold of one dimension less.
* Open sets, the half-space, boxes, and an interval of the line.
* An arc of a parabola, two crossing lines and spaces of another dimension are no manifolds.
-/

namespace Published2.PiecewiseLinear.ChartSanity

open Set Filter Topology PLBlob

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W]
  [NormedSpace ℝ W] {n : ℕ} {P : Set V} {Q : Set W}

/-! ### Domain and values of a chart -/

/-- The domain of a chart is relatively open. -/
theorem isOpen_domain {P : Set ℝ} (c : Chart n P) : IsOpen {x : P | (x : ℝ) ∈ c.source} :=
  c.isOpen_source.preimage continuous_subtype_val

/-- A chart has a value whose first coordinate is not negative. -/
theorem exists_mem_target_nonneg {P : Set (Fin (n + 1) → ℝ)} (c : Chart (n + 1) P)
    (h : (P ∩ c.source).Nonempty) : ∃ y ∈ c.target, 0 ≤ y 0 :=
  have ⟨x, hx⟩ := h
  ⟨_, (c.toPLHomeo ⟨x, hx⟩).2.2, (c.toPLHomeo ⟨x, hx⟩).2.1 0 rfl⟩

/-! ### Comparison with other notions of the library -/

/-- A subset is a manifold if and only if each of its points has a neighbourhood in it that is
piecewise linearly homeomorphic to a cube. -/
theorem isManifold_iff_isLocallyCube : IsManifold n P ↔ ∀ x ∈ P, IsLocallyCube n P x :=
  forall₂_congr fun _ hx => exists_chart_iff hx

/-- The library's compact piecewise-linear manifolds are manifolds. -/
theorem isManifold_carrier (X : PLBlob.Manifold n) : IsManifold n X.carrier :=
  isManifold_iff_isLocallyCube.2 X.isLocallyCube

/-- The compact manifolds in `ℝᴺ` are the library's compact piecewise-linear manifolds. -/
theorem exists_carrier_eq {N : ℕ} {P : Set (Fin N → ℝ)} (hP : IsCompact P) (h : IsManifold n P) :
    ∃ X : PLBlob.Manifold n,
      (⟨X.ambientDim, X.carrier⟩ : Σ N : ℕ, Set (Fin N → ℝ)) = ⟨N, P⟩ :=
  ⟨⟨N, P, hP, isManifold_iff_isLocallyCube.1 h⟩, rfl⟩

/-- An open part of a subset, as an open subspace. -/
theorem isOpenEmbedding_inclusion {E : Type*} [TopologicalSpace E] (R : Set E) {U : Set E}
    (hU : IsOpen U) : IsOpenEmbedding (inclusion (inter_subset_left : R ∩ U ⊆ R)) :=
  ⟨.inclusion _, by
    rw [range_inclusion]
    convert hU.preimage continuous_subtype_val using 1
    ext x
    simp⟩

/-- The half-space is a topological manifold. -/
theorem isTopologicalManifold_halfSpace :
    TopManifold.IsTopologicalManifold n {y : Fin n → ℝ | ∀ i : Fin n, i.val = 0 → 0 ≤ y i} := by
  cases n with
  | zero => exact TopManifold.isTopologicalManifold_zero_iff.2 ⟨inferInstance, inferInstance⟩
  | succ k =>
    refine (TopManifold.isTopologicalManifold_halfSpace (n := k + 1)).of_homeomorph
      ((EuclideanSpace.equiv (Fin (k + 1)) ℝ).toHomeomorph.subtype fun y => ?_)
    exact ⟨fun h i hi => by rwa [show i = 0 from Fin.ext hi], fun h => h 0 rfl⟩

/-- A manifold in a separable space is a topological manifold of the same dimension. -/
theorem isTopologicalManifold [SecondCountableTopology V] (hP : IsManifold n P) :
    TopManifold.IsTopologicalManifold n P := by
  refine ⟨inferInstance, inferInstance, fun x => ?_⟩
  obtain ⟨c, hc⟩ := hP x x.2
  have h : TopManifold.IsTopologicalManifold n ↥(P ∩ c.source) :=
    (isTopologicalManifold_halfSpace.of_isOpenEmbedding
      (isOpenEmbedding_inclusion _ c.isOpen_target)).of_homeomorph c.toPLHomeo.toHomeomorph.symm
  have hf := isOpenEmbedding_inclusion P c.isOpen_source
  have : Nonempty ↥(P ∩ c.source) := ⟨⟨x, x.2, hc⟩⟩
  have hx : (hf.toOpenPartialHomeomorph _).symm x = ⟨x, x.2, hc⟩ :=
    hf.toOpenPartialHomeomorph_left_inv (x := ⟨x, x.2, hc⟩)
  have hx' : x ∈ (hf.toOpenPartialHomeomorph _).symm.source := by
    simpa using hc
  rcases h.2.2 ⟨x, x.2, hc⟩ with ⟨Φ, hΦ⟩ | ⟨h, Φ, hΦ, h0⟩
  · exact .inl ⟨(hf.toOpenPartialHomeomorph _).symm.trans Φ, hx', by simpa [hx] using hΦ⟩
  · exact .inr ⟨h, (hf.toOpenPartialHomeomorph _).symm.trans Φ, ⟨hx', by simpa [hx] using hΦ⟩,
      by simpa [hx] using h0⟩

/-- A nonempty subset is a manifold of at most one dimension. -/
theorem dim_unique [SecondCountableTopology V] {m : ℕ} (hm : IsManifold m P) (hn : IsManifold n P)
    (hne : P.Nonempty) : m = n :=
  have := hne.to_subtype
  (isTopologicalManifold hm).dim_unique (isTopologicalManifold hn)

/-! ### The boundary -/

/-- Boundary points are read in any chart. -/
theorem mem_boundary_iff (c : Chart n P) {x : V} (hx : x ∈ P ∩ c.source) :
    x ∈ boundary n P ↔ ∃ i : Fin n, i.val = 0 ∧ (c.toPLHomeo ⟨x, hx⟩).1 i = 0 := by
  refine ⟨fun ⟨c', hx', i, hi⟩ => ?_, fun ⟨i, hi⟩ => ⟨c, hx, i, hi⟩⟩
  have : NeZero n := ⟨by rintro rfl; exact i.elim0⟩
  exact (mem_boundarySet_iff c hx).1 ((mem_boundarySet_iff c' hx').2 ⟨i, hi⟩)

/-- The boundary of a manifold is its boundary as a topological manifold. -/
theorem boundary_eq [NeZero n] (hP : IsManifold n P) :
    boundary n P = Subtype.val '' TopManifold.boundary n P := by
  ext x
  constructor
  · rintro ⟨c, hx, i, hi⟩
    exact (mem_boundarySet_iff c hx).2 ⟨i, hi⟩
  · intro h
    have hx : x ∈ P := boundarySet_subset P h
    obtain ⟨c, hc⟩ := hP x hx
    exact (mem_boundary_iff c ⟨hx, hc⟩).2 ((mem_boundarySet_iff c ⟨hx, hc⟩).1 h)

/-- The boundary of a compact manifold is that of the library. -/
theorem boundary_carrier (X : PLBlob.Manifold (n + 1)) :
    boundary (n + 1) X.carrier = X.boundary.carrier :=
  boundary_eq (isManifold_carrier X)

/-- In dimension `0` there are no boundary points. -/
theorem boundary_zero : boundary 0 P = ∅ :=
  eq_empty_of_forall_notMem fun _ ⟨_, _, i, _⟩ => i.elim0

/-- The boundary of a manifold is a manifold of one dimension less. -/
theorem isManifold_boundary (hP : IsManifold (n + 1) P) : IsManifold n (boundary (n + 1) P) := by
  rw [boundary_eq hP]
  exact isManifold_iff_isLocallyCube.2 fun x hx => isLocallyCube_boundarySet
    (isManifold_iff_isLocallyCube.1 hP x (boundarySet_subset P hx)) hx

/-! ### Invariance -/

/-- A set piecewise linearly homeomorphic to a manifold is a manifold. -/
theorem isManifold_of_plHomeo (e : PLHomeo P Q) (hQ : IsManifold n Q) : IsManifold n P :=
  isManifold_iff_isLocallyCube.2 fun x hx => .of_germ subset_rfl self_mem_nhdsWithin e hx
    subset_rfl self_mem_nhdsWithin (isManifold_iff_isLocallyCube.1 hQ _ (e ⟨x, hx⟩).2)

/-- Piecewise-linear homeomorphisms respect the boundary. -/
theorem mem_boundary_iff_of_plHomeo (e : PLHomeo P Q) (hQ : IsManifold n Q) (x : P) :
    (x : V) ∈ boundary n P ↔ (e x : W) ∈ boundary n Q := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [boundary_zero]
  · have : NeZero n := ⟨hn⟩
    rw [boundary_eq (isManifold_of_plHomeo e hQ), boundary_eq hQ]
    exact mem_boundarySet_iff_of_germ subset_rfl subset_rfl e.toHomeomorph x self_mem_nhdsWithin
      self_mem_nhdsWithin

/-! ### Examples -/

/-- Open subsets of `ℝⁿ` are `n`-manifolds. -/
theorem isManifold_of_isOpen {U : Set (Fin n → ℝ)} (hU : IsOpen U) : IsManifold n U :=
  isManifold_iff_isLocallyCube.2 fun _ hx => isLocallyCube_of_mem_nhds (hU.mem_nhds hx)

/-- They have no boundary. -/
theorem boundary_of_isOpen {U : Set (Fin n → ℝ)} (hU : IsOpen U) : boundary n U = ∅ := by
  rcases eq_or_ne n 0 with rfl | hn
  · exact boundary_zero
  · have : NeZero n := ⟨hn⟩
    rw [boundary_eq (isManifold_of_isOpen hU), image_eq_empty]
    refine TopManifold.boundary_eq_empty_of_forall_exists_chart fun x => ?_
    have : Nonempty U := ⟨x⟩
    exact ⟨(hU.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph _).trans
      (EuclideanSpace.equiv (Fin n) ℝ).symm.toHomeomorph.toOpenPartialHomeomorph, by simp⟩

/-- The closed half-space `y 0 ≥ 0` is a manifold. -/
theorem isManifold_halfSpace : IsManifold (n + 1) {y : Fin (n + 1) → ℝ | 0 ≤ y 0} :=
  fun _ _ => ⟨⟨univ, isOpen_univ, univ, isOpen_univ, .ofEq (by
    ext y
    simp)⟩, mem_univ _⟩

/-- Its boundary is the hyperplane `y 0 = 0`. -/
theorem boundary_halfSpace :
    boundary (n + 1) {y : Fin (n + 1) → ℝ | 0 ≤ y 0} = {y | y 0 = 0} := by
  have h : {y : Fin (n + 1) → ℝ | 0 ≤ y 0} = {y | ∀ i : Fin (n + 1), i.val = 0 → 0 ≤ y i} := by
    ext y
    exact ⟨fun h i hi => by rwa [show i = 0 from Fin.ext hi], fun h => h 0 rfl⟩
  rw [boundary_eq isManifold_halfSpace]
  ext y
  constructor
  · intro hy
    have hy0 := boundarySet_subset _ hy
    rw [h] at hy hy0
    obtain ⟨i, hi, h0⟩ := (mem_boundarySet_halfSpace_iff hy0).1 hy
    rwa [show i = 0 from Fin.ext hi] at h0
  · intro hy
    have hy0 : y ∈ {y : Fin (n + 1) → ℝ | ∀ i : Fin (n + 1), i.val = 0 → 0 ≤ y i} := by
      rw [← h]; exact hy.ge
    have := (mem_boundarySet_halfSpace_iff hy0).2 ⟨0, rfl, hy⟩
    rwa [← h] at this

/-- A box is a manifold. -/
theorem isManifold_Icc {a b : Fin n → ℝ} (hab : ∀ i, a i < b i) : IsManifold n (Icc a b) :=
  isManifold_of_plHomeo (boxToCube hab)
    (isManifold_iff_isLocallyCube.2 fun _ _ => isLocallyCube_cube)

/-- The boundary of a box consists of its faces. -/
theorem boundary_Icc {a b : Fin n → ℝ} (hab : ∀ i, a i < b i) :
    boundary n (Icc a b) = {y ∈ Icc a b | ∃ i, y i = a i ∨ y i = b i} := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [boundary_zero]
  · have : NeZero n := ⟨hn⟩
    rw [boundary_eq (isManifold_Icc hab)]
    ext y
    exact ⟨fun hy => ⟨boundarySet_subset _ hy,
      (mem_boundarySet_Icc_iff hab (boundarySet_subset _ hy)).1 hy⟩,
      fun hy => (mem_boundarySet_Icc_iff hab hy.1).2 hy.2⟩

/-- The space `ℝⁿ` is a manifold of dimension `n` only. -/
theorem isManifold_univ_iff {m : ℕ} : IsManifold m (univ : Set (Fin n → ℝ)) ↔ m = n :=
  ⟨fun h => dim_unique h (isManifold_of_isOpen isOpen_univ) univ_nonempty,
    fun h => h ▸ isManifold_of_isOpen isOpen_univ⟩

/-! ### Subsets that are no manifolds -/

/-- A parabola is no piecewise-linear manifold, although it is a curve. -/
theorem not_isManifold_parabola : ¬ IsManifold 1 {p : ℝ × ℝ | p.2 = p.1 ^ 2} := by
  intro h
  obtain ⟨B, hB, hB0, ⟨e⟩⟩ := isManifold_iff_isLocallyCube.1 h (0, 0) (by simp)
  obtain ⟨-, he⟩ := isPL_iff.1 e.symm.isPL
  let y : Fin 1 → ℝ := 0
  have hy : y ∈ cube 1 := ⟨le_rfl, zero_le_one⟩
  obtain ⟨u, hu, A, hA⟩ := he ⟨y, hy⟩
  obtain ⟨ε, hε, hεu⟩ := Metric.mem_nhds_iff.1 hu
  let c : ℝ → Fin 1 → ℝ := fun t _ => t
  have hc : ∀ t ∈ Icc 0 (min 1 (ε / 2)), ∃ ht : c t ∈ cube 1, (⟨c t, ht⟩ : cube 1) ∈ u :=
    fun t ht => by
      refine ⟨⟨fun _ => ht.1, fun _ => ht.2.trans (min_le_left _ _)⟩, hεu ?_⟩
      have : dist (c t) y ≤ ε / 2 := (dist_pi_le_iff (half_pos hε).le).2 fun _ => by
        simpa [c, y, abs_of_nonneg ht.1] using ht.2.trans (min_le_right _ _)
      exact this.trans_lt (half_lt_self hε)
  have hinf : (Icc 0 (min 1 (ε / 2))).Infinite :=
    Icc_infinite (lt_min one_pos (half_pos hε))
  have hcover : Icc 0 (min 1 (ε / 2)) ⊆ ⋃ a ∈ A, {t | ∃ ht : c t ∈ cube 1,
      (e.symm ⟨c t, ht⟩ : ℝ × ℝ) = a (c t)} := fun t ht => by
    obtain ⟨ht1, ht2⟩ := hc t ht
    obtain ⟨a, ha, hae⟩ := hA _ ht2
    exact mem_iUnion₂.2 ⟨a, ha, ht1, hae⟩
  obtain ⟨a, -, ha⟩ : ∃ a ∈ A, {t | ∃ ht : c t ∈ cube 1,
      (e.symm ⟨c t, ht⟩ : ℝ × ℝ) = a (c t)}.Infinite := by
    by_contra! hfin
    exact hinf ((A.finite_toSet.biUnion fun a ha => hfin a ha).subset hcover)
  obtain ⟨r, ⟨hr, hr'⟩⟩ := ha.nonempty
  obtain ⟨s, ⟨hs, hs'⟩, hsr⟩ := (ha.sdiff (finite_singleton r)).nonempty
  obtain ⟨t, ⟨ht, ht'⟩, htr⟩ := (ha.sdiff (toFinite {r, s})).nonempty
  have hval : ∀ t : ℝ, a (c t) = t • a.linear (c 1) + a 0 := fun t => by
    have h1 : c t = t • c 1 := by ext; simp [c]
    rw [h1, ← map_smul]
    exact congrFun a.decomp _
  have hmem : ∀ {t : ℝ} (ht : c t ∈ cube 1), (e.symm ⟨c t, ht⟩ : ℝ × ℝ) = a (c t) →
      t * (a.linear (c 1)).2 + (a 0).2 = (t * (a.linear (c 1)).1 + (a 0).1) ^ 2 := fun ht h => by
    have := hB (e.symm ⟨_, ht⟩).2
    rw [h, hval] at this
    simpa using this
  have h1 := hmem hr hr'
  have h2 := hmem hs hs'
  have h3 := hmem ht ht'
  simp only [mem_singleton_iff, mem_insert_iff, not_or] at hsr htr
  set v := a.linear (c 1)
  set q := a 0
  have h4 : v.1 ^ 2 * (r + s) + 2 * q.1 * v.1 - v.2 = 0 :=
    (mul_eq_zero.1 (show (r - s) * (v.1 ^ 2 * (r + s) + 2 * q.1 * v.1 - v.2) = 0 by
      linear_combination h2 - h1)).resolve_left (sub_ne_zero.2 (Ne.symm hsr))
  have h5 : v.1 ^ 2 * (r + t) + 2 * q.1 * v.1 - v.2 = 0 :=
    (mul_eq_zero.1 (show (r - t) * (v.1 ^ 2 * (r + t) + 2 * q.1 * v.1 - v.2) = 0 by
      linear_combination h3 - h1)).resolve_left (sub_ne_zero.2 (Ne.symm htr.1))
  have h6 : v.1 = 0 := by
    have : v.1 ^ 2 * (s - t) = 0 := by linear_combination h4 - h5
    exact pow_eq_zero_iff two_ne_zero |>.1
      ((mul_eq_zero.1 this).resolve_right (sub_ne_zero.2 (Ne.symm htr.2)))
  have h7 : v.2 = 0 := by
    rw [h6] at h4
    linarith
  have h8 : v = 0 := Prod.ext h6 h7
  have h9 : e.symm ⟨c r, hr⟩ = e.symm ⟨c s, hs⟩ := Subtype.ext (by
    rw [hr', hs', hval, hval]
    rw [h8, smul_zero, smul_zero])
  exact hsr (congrFun (congrArg Subtype.val (EquivLike.injective e.symm h9)) 0).symm

/-- A function on an arc that vanishes at one point only separates the points where it is positive
from those where it is negative by that point. -/
theorem mul_neg_of_separates {B : Set V} (e : PLHomeo B (cube 1)) {φ : B → ℝ} (hφ : Continuous φ)
    {o p q : B} (ho : ∀ b, φ b = 0 → b = o) (hp : 0 < φ p) (hq : φ q < 0) :
    ((e p).1 0 - (e o).1 0) * ((e q).1 0 - (e o).1 0) < 0 := by
  let c (t : ℝ) : cube 1 := ⟨fun _ => projIcc (0 : ℝ) 1 zero_le_one t,
    fun _ => (projIcc (0 : ℝ) 1 zero_le_one t).2.1, fun _ => (projIcc (0 : ℝ) 1 zero_le_one t).2.2⟩
  have hc : Continuous c := (continuous_pi fun _ =>
    continuous_subtype_val.comp continuous_projIcc).subtype_mk _
  have hce : ∀ b : B, e.symm (c ((e b).1 0)) = b := fun b => by
    have : c ((e b).1 0) = e b := Subtype.ext <| funext fun i => by
      rw [Subsingleton.elim i 0]
      exact congrArg Subtype.val (projIcc_of_mem zero_le_one ⟨(e b).2.1 0, (e b).2.2 0⟩)
    rw [this, e.symm_apply_apply]
  have hf : Continuous fun t => φ (e.symm (c t)) := hφ.comp ((map_continuous e.symm).comp hc)
  obtain ⟨t, ht, hft⟩ := intermediate_value_uIcc (a := (e p).1 0) (b := (e q).1 0)
    hf.continuousOn (show (0 : ℝ) ∈ _ by
      rw [hce, hce]
      exact mem_uIcc.2 (.inr ⟨hq.le, hp.le⟩))
  dsimp only at hft
  have hto : e.symm (c t) = o := ho _ hft
  have hot : (e o).1 0 = t := by
    rw [← hto, e.apply_symm_apply]
    exact congrArg Subtype.val (projIcc_of_mem zero_le_one
      (uIcc_subset_Icc ⟨(e p).2.1 0, (e p).2.2 0⟩ ⟨(e q).2.1 0, (e q).2.2 0⟩ ht))
  have hne : ∀ b : B, φ b ≠ 0 → (e b).1 0 - t ≠ 0 := fun b hb h => hb <| by
    rw [← hce b, sub_eq_zero.1 h, hft]
  rw [hot]
  refine lt_of_le_of_ne ?_ (mul_ne_zero (hne p hp.ne') (hne q hq.ne))
  rcases mem_uIcc.1 ht with h | h
  · exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 h.1) (sub_nonneg.2 h.2)
  · exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 h.2) (sub_nonpos.2 h.1)

/-- Two crossing lines are no manifold. -/
theorem not_isManifold_cross : ¬ IsManifold 1 {p : ℝ × ℝ | p.1 = 0 ∨ p.2 = 0} := by
  intro h
  obtain ⟨B, hB, hB0, ⟨e⟩⟩ := isManifold_iff_isLocallyCube.1 h 0 (.inl rfl)
  obtain ⟨ε, hε, hεB⟩ := Metric.mem_nhdsWithin_iff.1 hB0
  obtain ⟨δ, hδ, hδε⟩ := exists_between hε
  have hmem : ∀ u v : ℝ, u = 0 ∨ v = 0 → |u| ≤ δ → |v| ≤ δ → (u, v) ∈ B := fun u v h hu hv =>
    hεB ⟨mem_ball_zero_iff.2 ((max_le hu hv).trans_lt hδε), h⟩
  have hδ' : |δ| ≤ δ := (abs_of_pos hδ).le
  have h0 : |(0 : ℝ)| ≤ δ := by simpa using hδ.le
  let o : B := ⟨(0, 0), hmem 0 0 (.inl rfl) h0 h0⟩
  let a : B := ⟨(δ, 0), hmem δ 0 (.inr rfl) hδ' h0⟩
  let b : B := ⟨(0, δ), hmem 0 δ (.inl rfl) h0 hδ'⟩
  let c : B := ⟨(-δ, 0), hmem (-δ) 0 (.inr rfl) (by rwa [abs_neg]) h0⟩
  have hsub : ∀ q : B, q.1.1 - q.1.2 = 0 → q = o := fun q hq => Subtype.ext <| by
    rcases hB q.2 with h | h <;> exact Prod.ext (by linarith) (by linarith)
  have hadd : ∀ q : B, q.1.1 + q.1.2 = 0 → q = o := fun q hq => Subtype.ext <| by
    rcases hB q.2 with h | h <;> exact Prod.ext (by linarith) (by linarith)
  have h1 := mul_neg_of_separates e (φ := fun q => q.1.1 - q.1.2) (p := a) (q := b)
    (by fun_prop) hsub (by simpa [a] using hδ) (by simpa [b] using hδ)
  have h2 := mul_neg_of_separates e (φ := fun q => q.1.1 + q.1.2) (p := b) (q := c)
    (by fun_prop) hadd (by simpa [b] using hδ) (by simpa [c] using hδ)
  have h3 := mul_neg_of_separates e (φ := fun q => q.1.1 + q.1.2) (p := a) (q := c)
    (by fun_prop) hadd (by simpa [a] using hδ) (by simpa [c] using hδ)
  generalize (e a).1 0 - (e o).1 0 = x at h1 h3
  generalize (e b).1 0 - (e o).1 0 = y at h1 h2
  generalize (e c).1 0 - (e o).1 0 = z at h2 h3
  rcases mul_neg_iff.1 h1 with h | h <;> rcases mul_neg_iff.1 h2 with h' | h' <;>
    rcases mul_neg_iff.1 h3 with h'' | h'' <;> linarith

end Published2.PiecewiseLinear.ChartSanity
