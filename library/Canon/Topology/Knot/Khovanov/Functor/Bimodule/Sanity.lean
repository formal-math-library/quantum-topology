import Canon.Topology.Knot.Khovanov.Functor.Bimodule
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

noncomputable section

open Set Topology CategoryTheory Limits Filter Manifold ClosedOrientedManifold
open scoped ContDiff TensorProduct

namespace Khovanov

/-- The circle of radius `r` about the origin of `ℝ²`. -/
def circleSet (r : ℝ) : Set (ℝ × ℝ) := {x | x.1 ^ 2 + x.2 ^ 2 = r ^ 2}

theorem circleSet_eq_image {r : ℝ} (hr : 0 ≤ r) :
    circleSet r = Complex.equivRealProdCLM '' Metric.sphere (0 : ℂ) r := by
  ext ⟨a, b⟩
  simp only [circleSet, mem_ofPred_eq, mem_image, mem_sphere_iff_norm, sub_zero,
    Complex.equivRealProdCLM_apply, Prod.mk.injEq]
  constructor
  · intro h
    refine ⟨⟨a, b⟩, ?_, rfl, rfl⟩
    have h2 : ‖(⟨a, b⟩ : ℂ)‖ ^ 2 = r ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_mk]; nlinarith
    exact (pow_left_inj₀ (norm_nonneg _) hr two_ne_zero).1 h2
  · rintro ⟨z, hz, rfl, rfl⟩
    have h2 := Complex.sq_norm z
    rw [hz, Complex.normSq_apply] at h2
    nlinarith

theorem isPreconnected_circleSet {r : ℝ} (hr : 0 ≤ r) : _root_.IsPreconnected (circleSet r) := by
  rw [circleSet_eq_image hr]
  exact (isPreconnected_sphere (by rw [Complex.rank_real_complex]; exact Cardinal.one_lt_two)
    0 r).image _ Complex.equivRealProdCLM.continuous.continuousOn

theorem one_zero_mem_circleSet : ((1, 0) : ℝ × ℝ) ∈ circleSet 1 := by
  show (1 : ℝ) ^ 2 + 0 ^ 2 = 1 ^ 2; norm_num

/-- A nonzero line derivative forces a nonzero derivative. -/
theorem fderiv_ne_zero_of_hasLineDerivAt {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : F → ℝ} {p v : F} {c : ℝ} (hg : DifferentiableAt ℝ g p) (h : HasLineDerivAt ℝ g c p v)
    (hc : c ≠ 0) : fderiv ℝ g p ≠ 0 := fun h0 => hc (by
  simpa [hg.lineDeriv_eq_fderiv, h0] using h.lineDeriv.symm)

theorem hasDerivAt_sq_sub (c : ℝ) : HasDerivAt (fun t : ℝ => (1 + t) ^ 2 * c - c) (2 * c) 0 := by
  have := ((((hasDerivAt_id (0 : ℝ)).const_add 1).pow 2).mul_const c).sub_const c
  simpa using this

theorem prod_add_smul (a b c d t : ℝ) :
    ((a, b) : ℝ × ℝ) + t • ((c, d) : ℝ × ℝ) = (a + t * c, b + t * d) := rfl

theorem prod_sub_smul (a b c d t : ℝ) :
    ((a, b) : ℝ × ℝ) - t • ((c, d) : ℝ × ℝ) = (a - t * c, b - t * d) := rfl

theorem prod3_add_smul (a b c d e f t : ℝ) :
    (((a, b), c) : (ℝ × ℝ) × ℝ) + t • ((d, e), f) = ((a + t * d, b + t * e), c + t * f) := rfl

theorem prod3_sub_smul (a b c d e f t : ℝ) :
    (((a, b), c) : (ℝ × ℝ) × ℝ) - t • ((d, e), f) = ((a - t * d, b - t * e), c - t * f) := rfl

theorem exists_far (a R : ℝ) : ∃ s ≥ a, R < |s - a| :=
  ⟨a + |R| + 1, by linarith [abs_nonneg R], by
    rw [show a + |R| + 1 - a = |R| + 1 by ring, abs_of_pos (by positivity)]
    linarith [le_abs_self R]⟩

/-- Points joined to arbitrarily far points by a ray avoiding `K` in `Ω` are not inside `K`. -/
theorem notMem_insideIn_of_ray {α : Type*} [NormedAddCommGroup α] [NormedSpace ℝ α]
    {Ω K : Set α} {x : α} (γ : ℝ → α) (hγ : Continuous γ) {a : ℝ} (hx : γ a = x)
    (hΩ : ∀ s ≥ a, γ s ∈ Ω \ K) (hfar : ∀ r : ℝ, ∃ s ≥ a, r < dist (γ s) x) :
    x ∉ insideIn Ω K := by
  rintro ⟨-, hb⟩
  have hR : γ '' Ici a ⊆ connectedComponentIn (Ω \ K) x :=
    (isPreconnected_Ici.image _ hγ.continuousOn).subset_connectedComponentIn
      ⟨a, le_refl a, hx⟩ (by rintro _ ⟨s, hs, rfl⟩; exact hΩ s hs)
  obtain ⟨r, hr⟩ := (Metric.isBounded_iff_subset_closedBall x).1 (hb.subset hR)
  obtain ⟨s, hs, hrs⟩ := hfar r
  exact absurd (hr ⟨s, hs, rfl⟩) (by simpa [Metric.mem_closedBall, not_le] using hrs)

/-- A smooth hypersurface near `p` is one for any set agreeing with it near `p`. -/
theorem IsSmoothHypersurfaceAt.congr_nhds {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {S T W : Set F} {p : F} (h : IsSmoothHypersurfaceAt S p) (hW : W ∈ 𝓝 p)
    (hST : S ∩ W = T ∩ W) : IsSmoothHypersurfaceAt T p := by
  obtain ⟨V, hV, g, hg, hd, hSV⟩ := h
  refine ⟨V ∩ W, inter_mem hV hW, g, hg, hd, ?_⟩
  ext x
  constructor
  · rintro ⟨hxT, hxV, hxW⟩
    have h1 : x ∈ S ∩ W := by rw [hST]; exact ⟨hxT, hxW⟩
    have h2 : x ∈ S ∩ V := ⟨h1.1, hxV⟩
    rw [hSV] at h2
    exact ⟨⟨hxV, hxW⟩, h2.2⟩
  · rintro ⟨⟨hxV, hxW⟩, hgx⟩
    have h1 : x ∈ S ∩ V := by rw [hSV]; exact ⟨hxV, hgx⟩
    have h2 : x ∈ T ∩ W := by rw [← hST]; exact ⟨h1.1, hxW⟩
    exact ⟨h2.1, hxV, hxW⟩

/-- Sanity (non-instance): a set that is a neighbourhood of `p` is not a smooth hypersurface at
`p` (`g` vanishes near `p`, so `dg_p = 0`). Catches a definition without the regularity
condition `dg_p ≠ 0`, under which every closed set (a disc, the plane) would be a hypersurface.
Catalogue: qt-def-the-category-es-of-surfaces-embedded-in-r-2-x-0-1. -/
theorem not_isSmoothHypersurfaceAt_of_mem_nhds {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {S : Set F} {p : F} (hS : S ∈ 𝓝 p) : ¬ IsSmoothHypersurfaceAt S p := by
  rintro ⟨V, hV, g, -, hg, hSV⟩
  apply hg
  have h0 : g =ᶠ[𝓝 p] fun _ => 0 := by
    filter_upwards [hS, hV] with x hxS hxV
    have h1 : x ∈ S ∩ V := ⟨hxS, hxV⟩
    rw [hSV] at h1
    exact h1.2
  rw [h0.fderiv_eq]
  simp

/-- Sanity: the circle of radius `r > 0` is a smooth hypersurface at each of its points.
Catches a regularity condition that excludes round circles (e.g. demanding `g` linear).
Catalogue: qt-def-the-category-es-of-surfaces-embedded-in-r-2-x-0-1. -/
theorem isSmoothHypersurfaceAt_circleSet {r : ℝ} (hr : 0 < r) {p : ℝ × ℝ}
    (hp : p ∈ circleSet r) : IsSmoothHypersurfaceAt (circleSet r) p := by
  have hp' : p.1 ^ 2 + p.2 ^ 2 = r ^ 2 := hp
  refine ⟨univ, univ_mem, fun x => x.1 ^ 2 + x.2 ^ 2 - r ^ 2, by fun_prop,
    fderiv_ne_zero_of_hasLineDerivAt (by fun_prop) (c := 2 * r ^ 2) (v := p) ?_
      (by positivity), by ext x; simp [circleSet, sub_eq_zero]⟩
  have e : (fun t : ℝ => (p + t • p).1 ^ 2 + (p + t • p).2 ^ 2 - r ^ 2) =
      fun t => (1 + t) ^ 2 * r ^ 2 - r ^ 2 := by
    funext t
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    linear_combination (1 + t) ^ 2 * hp'
  show HasDerivAt (fun t : ℝ => (p + t • p).1 ^ 2 + (p + t • p).2 ^ 2 - r ^ 2) _ 0
  rw [e]; exact hasDerivAt_sq_sub _

/-- The circle of radius `r`, an object of `ES`. -/
def circleCurve (r : ℝ) (hr : 0 < r) : PlaneCurve where
  carrier := circleSet r
  isCompact := by
    rw [circleSet_eq_image hr.le]
    exact (isCompact_sphere 0 r).image Complex.equivRealProdCLM.continuous
  isSmooth _ hp := isSmoothHypersurfaceAt_circleSet hr hp

/-- The unit circle, an object of `ES`. -/
def unitCircle : PlaneCurve := circleCurve 1 one_pos

/-- The empty curve, an object of `ES`. -/
def emptyCurve : PlaneCurve := ⟨∅, isCompact_empty, fun _ h => by simp at h⟩

/-- Sanity (degenerate): the empty `1`-manifold is an object of `ES`. Catches a definition
demanding a nonempty curve. Catalogue: qt-def-the-category-es-of-surfaces-embedded-in-r-2-x-0-1. -/
theorem exists_planeCurve_empty : ∃ C : PlaneCurve, C.carrier = ∅ := ⟨emptyCurve, rfl⟩

/-- Sanity (non-instance): the closed unit disc is not an object of `ES`. Catches a
`PlaneCurve` that is only a compact set (no smoothness, or smoothness without `dg_p ≠ 0`).
Catalogue: qt-def-the-category-es-of-surfaces-embedded-in-r-2-x-0-1. -/
theorem not_exists_planeCurve_closedBall :
    ¬ ∃ C : PlaneCurve, C.carrier = Metric.closedBall 0 1 := by
  rintro ⟨C, hC⟩
  have h0 : (0 : ℝ × ℝ) ∈ C.carrier := by rw [hC]; exact Metric.mem_closedBall_self zero_le_one
  exact not_isSmoothHypersurfaceAt_of_mem_nhds
    (by rw [hC]; exact Metric.closedBall_mem_nhds 0 one_pos) (C.isSmooth 0 h0)

/-- On a connected curve no component separates its own points from
`∞`, so the nesting depth is `0`. Catches a depth counting all components (a single circle at
depth `1`). Catalogue: qt-def-natural-orientation-of-an-object-of-es. -/
theorem nestingDepth_eq_zero {F : Type*} [NormedAddCommGroup F] {Ω S : Set F} {p : F}
    (hS : _root_.IsPreconnected S) (hp : p ∈ S) : nestingDepth Ω S p = 0 := by
  have h : {K | ∃ q ∈ S, K = connectedComponentIn S q ∧ p ∈ insideIn Ω K} =
      (∅ : Set (Set F)) := by
    ext K
    simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_exists, not_and]
    rintro q hq rfl ⟨⟨-, h⟩, -⟩
    exact h (by rw [hS.connectedComponentIn hq]; exact hp)
  rw [nestingDepth, h, Set.ncard_empty]

/-- Sanity: points of the open disc of radius `r` are inside the circle of radius `r`.
Catches `insideIn` with bounded and unbounded components swapped.
Catalogue: qt-def-natural-orientation-of-an-object-of-es. -/
theorem mem_insideIn_circleSet {r : ℝ} (hr : 0 < r) {x : ℝ × ℝ}
    (hx : x.1 ^ 2 + x.2 ^ 2 < r ^ 2) : x ∈ insideIn univ (circleSet r) := by
  have hxK : x ∈ univ \ circleSet r := ⟨mem_univ _, fun h => by
    have : x.1 ^ 2 + x.2 ^ 2 = r ^ 2 := h
    linarith⟩
  refine ⟨hxK, ?_⟩
  have hsub : connectedComponentIn (univ \ circleSet r) x ⊆ {y | y.1 ^ 2 + y.2 ^ 2 < r ^ 2} := by
    have h := (isPreconnected_connectedComponentIn (x := x)
      (F := univ \ circleSet r)).subset_or_subset
      (isOpen_lt (by fun_prop) continuous_const) (isOpen_lt continuous_const (by fun_prop))
      (Set.disjoint_left.2 fun y (h1 : y.1 ^ 2 + y.2 ^ 2 < r ^ 2)
        (h2 : r ^ 2 < y.1 ^ 2 + y.2 ^ 2) => lt_asymm h1 h2)
      (fun y hy => by
        have hy' := (connectedComponentIn_subset _ _ hy).2
        rcases lt_trichotomy (y.1 ^ 2 + y.2 ^ 2) (r ^ 2) with h | h | h
        exacts [Or.inl h, absurd h hy', Or.inr h])
    exact h.resolve_right fun h' => lt_asymm hx (h' (mem_connectedComponentIn hxK))
  exact ((Metric.isBounded_Icc (-r) r).prod (Metric.isBounded_Icc (-r) r)).subset
    fun y hy => have hy : y.1 ^ 2 + y.2 ^ 2 < r ^ 2 := hsub hy
      ⟨⟨by nlinarith [sq_nonneg y.2], by nlinarith [sq_nonneg y.2]⟩,
        ⟨by nlinarith [sq_nonneg y.1], by nlinarith [sq_nonneg y.1]⟩⟩

/-- Sanity (non-instance): `(a, 0)` with `a > r` is not inside the circle of radius `r`.
Catches an `insideIn` that takes every point off `K` (or the unbounded side) as inside.
Catalogue: qt-def-natural-orientation-of-an-object-of-es. -/
theorem notMem_insideIn_circleSet {r : ℝ} (hr : 0 < r) {x : ℝ × ℝ} (h2 : x.2 = 0)
    (h1 : r < x.1) : x ∉ insideIn univ (circleSet r) := by
  obtain ⟨a, b⟩ := x
  dsimp only at h1 h2
  subst h2
  refine notMem_insideIn_of_ray (fun s => (s, 0)) (by fun_prop) rfl
    (fun s hs => ⟨mem_univ _, fun h => by
      have : s ^ 2 + 0 ^ 2 = r ^ 2 := h
      nlinarith⟩) fun R => ?_
  obtain ⟨s, hs, hR⟩ := exists_far a R
  refine ⟨s, hs, ?_⟩
  rw [Prod.dist_eq, dist_self, Real.dist_eq, max_eq_left (abs_nonneg _)]
  exact hR

theorem mem_outside_circleSet {r : ℝ} (hr : 0 < r) {x : ℝ × ℝ} (h2 : x.2 = 0) (h1 : r < x.1) :
    x ∈ univ \ (circleSet r ∪ insideIn univ (circleSet r)) :=
  ⟨mem_univ _, fun h => Or.elim h (fun hc => by
    have : x.1 ^ 2 + x.2 ^ 2 = r ^ 2 := hc
    rw [h2] at this
    nlinarith) (notMem_insideIn_circleSet hr h2 h1)⟩

/-- Sanity: the unit circle is counterclockwise at `(1, 0)` (depth `0`): `(0, 1)` is
positive. Catches the right normal `(v₂, -v₁)` in place of the left one, an inside/outside
swap, and a parity flip. Catalogue: qt-def-natural-orientation-of-an-object-of-es. -/
theorem unitCircle_naturalOrientation :
    ((0, 1) : ℝ × ℝ) ∈ unitCircle.naturalOrientation (1, 0) := by
  show ((-1, 0) : ℝ × ℝ) ∈ positiveNormals univ (circleSet 1) (1, 0)
  simp only [positiveNormals, mem_ofPred_eq,
    nestingDepth_eq_zero (Ω := univ) (isPreconnected_circleSet zero_le_one) one_zero_mem_circleSet,
    if_pos (show Even 0 from ⟨0, rfl⟩),
    (isPreconnected_circleSet zero_le_one).connectedComponentIn one_zero_mem_circleSet]
  refine ⟨?_, ?_⟩ <;> filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with t ht
  · rw [prod_add_smul]
    exact mem_insideIn_circleSet one_pos (by dsimp only; nlinarith [ht.1, ht.2])
  · rw [prod_sub_smul]
    exact mem_outside_circleSet one_pos (by simp) (by dsimp only; linarith [ht.1])

/-- Sanity (non-instance): the clockwise tangent `(0, -1)` at `(1, 0)` is not positive on the
unit circle. Catches an orientation containing both tangent directions (or the opposite one).
Catalogue: qt-def-natural-orientation-of-an-object-of-es. -/
theorem unitCircle_not_naturalOrientation :
    ((0, -1) : ℝ × ℝ) ∉ unitCircle.naturalOrientation (1, 0) := by
  show ((-(-1), 0) : ℝ × ℝ) ∉ positiveNormals univ (circleSet 1) (1, 0)
  simp only [positiveNormals, mem_ofPred_eq,
    nestingDepth_eq_zero (Ω := univ) (isPreconnected_circleSet zero_le_one) one_zero_mem_circleSet,
    if_pos (show Even 0 from ⟨0, rfl⟩),
    (isPreconnected_circleSet zero_le_one).connectedComponentIn one_zero_mem_circleSet, not_and]
  intro h _
  obtain ⟨t, ht, ht0⟩ := (h.and self_mem_nhdsWithin).exists
  rw [prod_add_smul] at ht
  exact notMem_insideIn_circleSet one_pos (by simp)
    (by dsimp only; linarith [show (0 : ℝ) < t from ht0]) ht

theorem isSmoothHypersurfaceAt_twoCircles {p : ℝ × ℝ} (hp : p ∈ circleSet 1 ∪ circleSet 2) :
    IsSmoothHypersurfaceAt (circleSet 1 ∪ circleSet 2) p := by
  rcases hp with hp | hp
  · have hp' : p.1 ^ 2 + p.2 ^ 2 = 1 ^ 2 := hp
    refine (isSmoothHypersurfaceAt_circleSet one_pos hp).congr_nhds
      ((isOpen_lt (by fun_prop) continuous_const :
        IsOpen {x : ℝ × ℝ | x.1 ^ 2 + x.2 ^ 2 < 2}).mem_nhds
        (show p.1 ^ 2 + p.2 ^ 2 < 2 by rw [hp']; norm_num)) ?_
    ext x
    simp only [circleSet, mem_inter_iff, mem_union, mem_ofPred_eq]
    constructor
    · rintro ⟨h, hw⟩; exact ⟨Or.inl h, hw⟩
    · rintro ⟨h | h, hw⟩
      · exact ⟨h, hw⟩
      · exfalso; norm_num [h] at hw
  · have hp' : p.1 ^ 2 + p.2 ^ 2 = 2 ^ 2 := hp
    refine (isSmoothHypersurfaceAt_circleSet two_pos hp).congr_nhds
      ((isOpen_lt continuous_const (by fun_prop) :
        IsOpen {x : ℝ × ℝ | 2 < x.1 ^ 2 + x.2 ^ 2}).mem_nhds
        (show 2 < p.1 ^ 2 + p.2 ^ 2 by rw [hp']; norm_num)) ?_
    ext x
    simp only [circleSet, mem_inter_iff, mem_union, mem_ofPred_eq]
    constructor
    · rintro ⟨h, hw⟩; exact ⟨Or.inr h, hw⟩
    · rintro ⟨h | h, hw⟩
      · exfalso; norm_num [h] at hw
      · exact ⟨h, hw⟩

/-- The circles of radii `1` and `2`, an object of `ES` with a component at depth `1`. -/
def twoCircles : PlaneCurve where
  carrier := circleSet 1 ∪ circleSet 2
  isCompact := (circleCurve 1 one_pos).isCompact.union (circleCurve 2 two_pos).isCompact
  isSmooth _ hp := isSmoothHypersurfaceAt_twoCircles hp

theorem connectedComponentIn_twoCircles {r : ℝ} (hr : r = 1 ∨ r = 2) {q : ℝ × ℝ}
    (hq : q ∈ circleSet r) : connectedComponentIn (circleSet 1 ∪ circleSet 2) q = circleSet r := by
  have hK := connectedComponentIn_subset (circleSet 1 ∪ circleSet 2) q
  have hqK := mem_connectedComponentIn (F := circleSet 1 ∪ circleSet 2)
    (show q ∈ circleSet 1 ∪ circleSet 2 by rcases hr with rfl | rfl; exacts [Or.inl hq, Or.inr hq])
  have hUV := (isPreconnected_connectedComponentIn (F := circleSet 1 ∪ circleSet 2)
    (x := q)).subset_or_subset
    (isOpen_lt (by fun_prop) continuous_const : IsOpen {x : ℝ × ℝ | x.1 ^ 2 + x.2 ^ 2 < 2})
    (isOpen_lt continuous_const (by fun_prop) : IsOpen {x : ℝ × ℝ | 2 < x.1 ^ 2 + x.2 ^ 2})
    (Set.disjoint_left.2 fun y (h1 : y.1 ^ 2 + y.2 ^ 2 < 2) (h2 : 2 < y.1 ^ 2 + y.2 ^ 2) =>
      lt_asymm h1 h2)
    (fun y hy => by
      rcases hK hy with h | h
      · exact Or.inl (show y.1 ^ 2 + y.2 ^ 2 < 2 by
          rw [show y.1 ^ 2 + y.2 ^ 2 = 1 ^ 2 from h]; norm_num)
      · exact Or.inr (show 2 < y.1 ^ 2 + y.2 ^ 2 by
          rw [show y.1 ^ 2 + y.2 ^ 2 = 2 ^ 2 from h]; norm_num))
  have key : ∀ z ∈ connectedComponentIn (circleSet 1 ∪ circleSet 2) q,
      (z.1 ^ 2 + z.2 ^ 2 < 2 ↔ q.1 ^ 2 + q.2 ^ 2 < 2) := by
    rcases hUV with h | h <;> intro z hz
    · exact iff_of_true (h hz) (h hqK)
    · exact iff_of_false (fun h' => lt_asymm h' (h hz)) (fun h' => lt_asymm h' (h hqK))
  refine Subset.antisymm (fun y hy => ?_) ((isPreconnected_circleSet (r := r)
    (by rcases hr with rfl | rfl <;> norm_num)).subset_connectedComponentIn hq
      (by rcases hr with rfl | rfl; exacts [subset_union_left, subset_union_right]))
  have hy' := key y hy
  rcases hK hy with h | h <;> rcases hr with rfl | rfl
  · exact h
  · exfalso
    have h1 : y.1 ^ 2 + y.2 ^ 2 = 1 ^ 2 := h
    have h2 : q.1 ^ 2 + q.2 ^ 2 = 2 ^ 2 := hq
    rw [h1, h2] at hy'; norm_num at hy'
  · exfalso
    have h1 : y.1 ^ 2 + y.2 ^ 2 = 2 ^ 2 := h
    have h2 : q.1 ^ 2 + q.2 ^ 2 = 1 ^ 2 := hq
    rw [h1, h2] at hy'; norm_num at hy'
  · exact h

/-- On two nested circles, `(1, 0)` on the inner one has depth `1` (only the
outer circle separates it from `∞`). Catches a depth counting every component, or none.
Catalogue: qt-def-natural-orientation-of-an-object-of-es. -/
theorem nestingDepth_twoCircles : nestingDepth univ (circleSet 1 ∪ circleSet 2) (1, 0) = 1 := by
  have h20 : ((2, 0) : ℝ × ℝ) ∈ circleSet 2 := by show (2 : ℝ) ^ 2 + 0 ^ 2 = 2 ^ 2; norm_num
  rw [nestingDepth, ncard_eq_one]
  refine ⟨circleSet 2, ?_⟩
  ext K
  simp only [mem_ofPred_eq, mem_singleton_iff]
  constructor
  · rintro ⟨q, hq, rfl, hp⟩
    rcases hq with hq | hq
    · rw [connectedComponentIn_twoCircles (Or.inl rfl) hq] at hp
      exact absurd one_zero_mem_circleSet hp.1.2
    · exact connectedComponentIn_twoCircles (Or.inr rfl) hq
  · rintro rfl
    exact ⟨(2, 0), Or.inr h20, (connectedComponentIn_twoCircles (Or.inr rfl) h20).symm,
      mem_insideIn_circleSet two_pos (by norm_num)⟩

/-- Sanity: the inner of two nested circles is clockwise (depth `1`): `(0, -1)` is
positive at `(1, 0)`. Catches an orientation ignoring the parity of the depth (every component
counterclockwise). Catalogue: qt-def-natural-orientation-of-an-object-of-es. -/
theorem twoCircles_naturalOrientation :
    ((0, -1) : ℝ × ℝ) ∈ twoCircles.naturalOrientation (1, 0) := by
  show ((-(-1), 0) : ℝ × ℝ) ∈ positiveNormals univ (circleSet 1 ∪ circleSet 2) (1, 0)
  rw [neg_neg]
  simp only [positiveNormals, mem_ofPred_eq, nestingDepth_twoCircles, if_neg Nat.not_even_one,
    connectedComponentIn_twoCircles (Or.inl rfl) one_zero_mem_circleSet]
  refine ⟨?_, ?_⟩ <;> filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with t ht
  · rw [prod_add_smul]
    exact mem_outside_circleSet one_pos (by simp) (by dsimp only; linarith [ht.1])
  · rw [prod_sub_smul]
    exact mem_insideIn_circleSet one_pos (by dsimp only; nlinarith [ht.1, ht.2])

/-- The slab `ℝ² × [0, 1]`. -/
def slab : Set ((ℝ × ℝ) × ℝ) := {q | q.2 ∈ Icc 0 1}

/-- The cylinder over the unit circle. -/
def cylSet : Set ((ℝ × ℝ) × ℝ) := circleSet 1 ×ˢ Icc 0 1

theorem isPreconnected_cylSet : _root_.IsPreconnected cylSet :=
  (isPreconnected_circleSet zero_le_one).prod isPreconnected_Icc

/-- The cylinder is a smooth hypersurface in the open slab. Catches a regularity
condition failing for products.
Catalogue: qt-def-the-category-es-of-surfaces-embedded-in-r-2-x-0-1. -/
theorem isSmoothHypersurfaceAt_cylSet {p : (ℝ × ℝ) × ℝ} (hp : p ∈ cylSet)
    (hp2 : p.2 ∈ Ioo (0 : ℝ) 1) : IsSmoothHypersurfaceAt cylSet p := by
  have hp' : p.1.1 ^ 2 + p.1.2 ^ 2 = 1 ^ 2 := hp.1
  refine ⟨{x | x.2 ∈ Ioo 0 1}, (isOpen_Ioo.preimage continuous_snd).mem_nhds hp2,
    fun x => x.1.1 ^ 2 + x.1.2 ^ 2 - 1 ^ 2, by fun_prop,
    fderiv_ne_zero_of_hasLineDerivAt (by fun_prop) (c := 2 * 1 ^ 2) (v := (p.1, 0)) ?_
      (by norm_num), ?_⟩
  · have e : (fun t : ℝ => (p + t • (p.1, (0 : ℝ))).1.1 ^ 2 +
        (p + t • (p.1, (0 : ℝ))).1.2 ^ 2 - 1 ^ 2) = fun t => (1 + t) ^ 2 * 1 ^ 2 - 1 ^ 2 := by
      funext t
      simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      linear_combination (1 + t) ^ 2 * hp'
    show HasDerivAt (fun t : ℝ => (p + t • (p.1, (0 : ℝ))).1.1 ^ 2 +
      (p + t • (p.1, (0 : ℝ))).1.2 ^ 2 - 1 ^ 2) _ 0
    rw [e]; exact hasDerivAt_sq_sub _
  · ext x
    simp only [cylSet, circleSet, mem_inter_iff, mem_prod, mem_ofPred_eq, sub_eq_zero]
    exact ⟨fun h => ⟨h.2, h.1.1⟩, fun h => ⟨⟨h.2, Ioo_subset_Icc_self h.1⟩, h.1⟩⟩

/-- The cylinder over the unit circle, a slim surface. -/
def unitCylinder : SlimSurface unitCircle unitCircle where
  carrier := cylSet
  isCompact := unitCircle.isCompact.prod isCompact_Icc
  subset _ h := h.2
  isSmooth _ hp hp2 := isSmoothHypersurfaceAt_cylSet hp hp2
  collar := ⟨1 / 2, by norm_num, fun p => ⟨fun hp => ⟨fun h => h.1, fun h =>
    ⟨h, hp.1, by linarith [hp.2]⟩⟩, fun hp => ⟨fun h => h.1, fun h =>
      ⟨h, by linarith [hp.1], hp.2⟩⟩⟩⟩

/-- Non-instance: the cylinder over the unit circle is not a slim surface from the
circle to the empty curve. Catches a collar condition that ignores (or swaps in `C₀` for) the
top end `C₁`. Catalogue: qt-def-the-category-es-of-surfaces-embedded-in-r-2-x-0-1. -/
theorem not_exists_slimSurface_unitCircle_empty :
    ¬ ∃ T : SlimSurface unitCircle emptyCurve, T.carrier = cylSet := by
  rintro ⟨T, hT⟩
  obtain ⟨δ, hδ, h⟩ := T.collar
  have hm : (((1, 0), 1) : (ℝ × ℝ) × ℝ) ∈ T.carrier := by
    rw [hT]; exact ⟨one_zero_mem_circleSet, by norm_num⟩
  exact ((h _).2 ⟨show 1 - δ ≤ (1 : ℝ) by linarith, le_rfl⟩).1 hm

/-- The empty slim surface `∅ → ∅`. -/
def emptySurface : SlimSurface emptyCurve emptyCurve where
  carrier := ∅
  isCompact := isCompact_empty
  subset := empty_subset _
  isSmooth _ h := False.elim h
  collar := ⟨1, one_pos, fun _ => ⟨fun _ => ⟨fun h => False.elim h, fun h => False.elim h⟩,
    fun _ => ⟨fun h => False.elim h, fun h => False.elim h⟩⟩⟩

/-- The sphere of radius `1/4` about `((0, 0), 1/2)`. -/
def sphereSet : Set ((ℝ × ℝ) × ℝ) :=
  {x | x.1.1 ^ 2 + x.1.2 ^ 2 + (x.2 - 1 / 2) ^ 2 = (1 / 4) ^ 2}

theorem sphereSet_bound {x : (ℝ × ℝ) × ℝ} (hx : x ∈ sphereSet) :
    x.1.1 ∈ Icc (-1 : ℝ) 1 ∧ x.1.2 ∈ Icc (-1 : ℝ) 1 ∧ x.2 ∈ Icc (1 / 4 : ℝ) (3 / 4) := by
  have h : x.1.1 ^ 2 + x.1.2 ^ 2 + (x.2 - 1 / 2) ^ 2 = (1 / 4) ^ 2 := hx
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;>
    nlinarith [sq_nonneg x.1.1, sq_nonneg x.1.2, sq_nonneg (x.2 - 1 / 2)]

theorem isSmoothHypersurfaceAt_sphereSet {p : (ℝ × ℝ) × ℝ} (hp : p ∈ sphereSet) :
    IsSmoothHypersurfaceAt sphereSet p := by
  have hp' : p.1.1 ^ 2 + p.1.2 ^ 2 + (p.2 - 1 / 2) ^ 2 = (1 / 4) ^ 2 := hp
  refine ⟨univ, univ_mem, fun x => x.1.1 ^ 2 + x.1.2 ^ 2 + (x.2 - 1 / 2) ^ 2 - (1 / 4) ^ 2,
    by fun_prop, fderiv_ne_zero_of_hasLineDerivAt (by fun_prop) (c := 2 * (1 / 4) ^ 2)
      (v := (p.1, p.2 - 1 / 2)) ?_ (by norm_num), by ext x; simp [sphereSet, sub_eq_zero]⟩
  have e : (fun t : ℝ => (p + t • (p.1, p.2 - 1 / 2)).1.1 ^ 2 +
      (p + t • (p.1, p.2 - 1 / 2)).1.2 ^ 2 + ((p + t • (p.1, p.2 - 1 / 2)).2 - 1 / 2) ^ 2 -
        (1 / 4) ^ 2) = fun t => (1 + t) ^ 2 * (1 / 4) ^ 2 - (1 / 4) ^ 2 := by
    funext t
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    linear_combination (1 + t) ^ 2 * hp'
  show HasDerivAt (fun t : ℝ => (p + t • (p.1, p.2 - 1 / 2)).1.1 ^ 2 +
    (p + t • (p.1, p.2 - 1 / 2)).1.2 ^ 2 + ((p + t • (p.1, p.2 - 1 / 2)).2 - 1 / 2) ^ 2 -
      (1 / 4) ^ 2) _ 0
  rw [e]; exact hasDerivAt_sq_sub _

/-- A sphere in the open slab, a slim surface `∅ → ∅`. -/
def sphereSurface : SlimSurface emptyCurve emptyCurve where
  carrier := sphereSet
  isCompact := Metric.isCompact_of_isClosed_isBounded (isClosed_eq (by fun_prop) continuous_const)
    ((((Metric.isBounded_Icc (-1 : ℝ) 1).prod (Metric.isBounded_Icc (-1 : ℝ) 1)).prod
      (Metric.isBounded_Icc (1 / 4 : ℝ) (3 / 4))).subset fun _ hx =>
        ⟨⟨(sphereSet_bound hx).1, (sphereSet_bound hx).2.1⟩, (sphereSet_bound hx).2.2⟩)
  subset _ hx := ⟨by linarith [(sphereSet_bound hx).2.2.1], by
    linarith [(sphereSet_bound hx).2.2.2]⟩
  isSmooth _ hp _ := isSmoothHypersurfaceAt_sphereSet hp
  collar := ⟨1 / 8, by norm_num, fun p => ⟨fun hp => ⟨fun h =>
    (by linarith [(sphereSet_bound h).2.2.1, hp.2] : False).elim, fun h => False.elim h⟩,
    fun hp => ⟨fun h => (by linarith [(sphereSet_bound h).2.2.2, hp.1] : False).elim,
      fun h => False.elim h⟩⟩⟩

/-- Sanity (non-instance): the empty surface and a sphere are different morphisms `∅ → ∅` (an
isotopy carries `∅` to `∅`). Catches an isotopy relation asking only `Φ₁(S) ⊆ S'`, or a
quotient identifying all slim surfaces with the same ends.
Catalogue: qt-def-the-category-es-of-surfaces-embedded-in-r-2-x-0-1. -/
theorem class_emptySurface_ne_sphereSurface :
    (Quot.mk _ emptySurface : SlimSurface.Class emptyCurve emptyCurve) ≠
      Quot.mk _ sphereSurface := by
  intro h
  have hf : ∀ S S' : SlimSurface emptyCurve emptyCurve, S.IsotopicRelBoundary S' →
      (S.carrier = ∅) = (S'.carrier = ∅) := by
    rintro S S' ⟨Φ, -, -, hΦ, -⟩
    rw [← hΦ, image_eq_empty]
  have h2 := congrArg (Quot.lift (fun S : SlimSurface emptyCurve emptyCurve => S.carrier = ∅) hf) h
  have h3 : sphereSurface.carrier = ∅ := cast h2 rfl
  have hm : (((0, 0), 3 / 4) : (ℝ × ℝ) × ℝ) ∈ sphereSurface.carrier := by
    show (0 : ℝ) ^ 2 + 0 ^ 2 + (3 / 4 - 1 / 2) ^ 2 = (1 / 4) ^ 2; norm_num
  rw [h3] at hm
  exact hm

/-- Sanity (characterisation): in a concatenation `A` then `B`, `A` sits in the lower half:
`(x, h) ∈ A` gives `(x, h/2) ∈ S`. Catches the opposite composition order (`B` squeezed into
`[0, 1/2]`). Catalogue: qt-def-the-category-es-of-surfaces-embedded-in-r-2-x-0-1. -/
theorem isConcatenation_mem_lower {C₀ C₁ C₂ : PlaneCurve} {A : SlimSurface C₀ C₁}
    {B : SlimSurface C₁ C₂} {S : SlimSurface C₀ C₂} (h : A.IsConcatenation B S)
    {p : (ℝ × ℝ) × ℝ} (hp : p ∈ A.carrier) : (p.1, p.2 / 2) ∈ S.carrier := by
  rw [h]; exact Or.inl ⟨p, hp, rfl⟩

/-- The cylinder followed by the cylinder is the cylinder. Catches a
concatenation that rescales heights wrongly (e.g. not covering `[0, 1]`).
Catalogue: qt-def-the-category-es-of-surfaces-embedded-in-r-2-x-0-1. -/
theorem unitCylinder_isConcatenation : unitCylinder.IsConcatenation unitCylinder unitCylinder := by
  ext ⟨x, h⟩
  constructor
  · rintro ⟨hx, h0, h1⟩
    rcases le_or_gt h (1 / 2) with hh | hh
    · exact Or.inl ⟨(x, 2 * h), ⟨hx, by linarith, by linarith⟩,
        Prod.ext rfl (by show 2 * h / 2 = h; ring)⟩
    · exact Or.inr ⟨(x, 2 * h - 1), ⟨hx, by linarith, by linarith⟩,
        Prod.ext rfl (by show (2 * h - 1 + 1) / 2 = h; ring)⟩
  · rintro (⟨⟨y, s⟩, ⟨hy, hs0, hs1⟩, he⟩ | ⟨⟨y, s⟩, ⟨hy, hs0, hs1⟩, he⟩)
    · have e1 : y = x := congrArg Prod.fst he
      have e2 : s / 2 = h := congrArg Prod.snd he
      subst e1 e2
      exact ⟨hy, by linarith, by linarith⟩
    · have e1 : y = x := congrArg Prod.fst he
      have e2 : (s + 1) / 2 = h := congrArg Prod.snd he
      subst e1 e2
      exact ⟨hy, by linarith, by linarith⟩

/-- In `ES` the identity of the unit circle is its cylinder. Catches
an `ES` whose identities are not pinned to cylinders.
Catalogue: qt-def-the-category-es-of-surfaces-embedded-in-r-2-x-0-1. -/
theorem EmbeddedSurfaceCategory.id_unitCircle (ES : EmbeddedSurfaceCategory) :
    ES.id unitCircle = Quot.mk _ unitCylinder := ES.id_eq _ _ rfl

/-- Non-example: in `ES` the identity of the empty curve is not the sphere. Catches
identities not pinned to cylinders, and a trivial isotopy relation.
Catalogue: qt-def-the-category-es-of-surfaces-embedded-in-r-2-x-0-1. -/
theorem EmbeddedSurfaceCategory.id_emptyCurve_ne_sphere (ES : EmbeddedSurfaceCategory) :
    ES.id emptyCurve ≠ Quot.mk _ sphereSurface := by
  rw [ES.id_eq emptyCurve emptySurface
    (by ext p; exact ⟨fun h => False.elim h, fun h => False.elim h.1⟩)]
  exact class_emptySurface_ne_sphereSurface

/-- Sanity (characterisation): in `ES`, the class of the cylinder composed with itself is
itself. Catches a composition not given by concatenation.
Catalogue: qt-def-the-category-es-of-surfaces-embedded-in-r-2-x-0-1. -/
theorem EmbeddedSurfaceCategory.comp_unitCylinder (ES : EmbeddedSurfaceCategory) :
    ES.comp (Quot.mk _ unitCylinder) (Quot.mk _ unitCylinder) = Quot.mk _ unitCylinder :=
  ES.comp_eq _ _ _ unitCylinder_isConcatenation

theorem mem_insideIn_cylSet {x : (ℝ × ℝ) × ℝ} (hx : x.1.1 ^ 2 + x.1.2 ^ 2 < 1)
    (h3 : x.2 ∈ Icc (0 : ℝ) 1) : x ∈ insideIn slab cylSet := by
  have hxK : x ∈ slab \ cylSet := ⟨h3, fun h => by
    have : x.1.1 ^ 2 + x.1.2 ^ 2 = 1 ^ 2 := h.1
    linarith⟩
  refine ⟨hxK, ?_⟩
  have hsub : connectedComponentIn (slab \ cylSet) x ⊆ {y | y.1.1 ^ 2 + y.1.2 ^ 2 < 1} := by
    have h := (isPreconnected_connectedComponentIn (x := x)
      (F := slab \ cylSet)).subset_or_subset
      (isOpen_lt (by fun_prop) continuous_const) (isOpen_lt continuous_const (by fun_prop))
      (Set.disjoint_left.2 fun y (h1 : y.1.1 ^ 2 + y.1.2 ^ 2 < 1)
        (h2 : 1 < y.1.1 ^ 2 + y.1.2 ^ 2) => lt_asymm h1 h2)
      (fun y hy => by
        have hy' := connectedComponentIn_subset _ _ hy
        rcases lt_trichotomy (y.1.1 ^ 2 + y.1.2 ^ 2) 1 with h | h | h
        · exact Or.inl h
        · exact absurd (show y ∈ cylSet from
            ⟨show y.1.1 ^ 2 + y.1.2 ^ 2 = 1 ^ 2 by rw [h, one_pow], hy'.1⟩) hy'.2
        · exact Or.inr h)
    exact h.resolve_right fun h' => lt_asymm hx (h' (mem_connectedComponentIn hxK))
  refine (((Metric.isBounded_Icc (-1 : ℝ) 1).prod (Metric.isBounded_Icc (-1 : ℝ) 1)).prod
    (Metric.isBounded_Icc (0 : ℝ) 1)).subset fun y hy => ?_
  have h1 : y.1.1 ^ 2 + y.1.2 ^ 2 < 1 := hsub hy
  have h2 : y.2 ∈ Icc (0 : ℝ) 1 := (connectedComponentIn_subset _ _ hy).1
  exact ⟨⟨⟨by nlinarith [sq_nonneg y.1.2], by nlinarith [sq_nonneg y.1.2]⟩,
    ⟨by nlinarith [sq_nonneg y.1.1], by nlinarith [sq_nonneg y.1.1]⟩⟩, h2⟩

theorem notMem_insideIn_cylSet {x : (ℝ × ℝ) × ℝ} (h2 : x.1.2 = 0) (h1 : 1 < x.1.1)
    (h3 : x.2 ∈ Icc (0 : ℝ) 1) : x ∉ insideIn slab cylSet := by
  obtain ⟨⟨a, b⟩, c⟩ := x
  dsimp only at h1 h2 h3
  subst h2
  refine notMem_insideIn_of_ray (fun s => ((s, 0), c)) (by fun_prop) rfl
    (fun s hs => ⟨h3, fun hc => by
      have : s ^ 2 + 0 ^ 2 = 1 ^ 2 := hc.1
      nlinarith⟩) fun R => ?_
  obtain ⟨s, hs, hR⟩ := exists_far a R
  refine ⟨s, hs, lt_of_lt_of_le hR ?_⟩
  rw [Prod.dist_eq, Prod.dist_eq]
  exact le_trans (le_of_eq (Real.dist_eq s a).symm) (le_trans (le_max_left _ _) (le_max_left _ _))

theorem mem_outside_cylSet {x : (ℝ × ℝ) × ℝ} (h2 : x.1.2 = 0) (h1 : 1 < x.1.1)
    (h3 : x.2 ∈ Icc (0 : ℝ) 1) : x ∈ slab \ (cylSet ∪ insideIn slab cylSet) :=
  ⟨h3, fun h => Or.elim h (fun hc => by
    have : x.1.1 ^ 2 + x.1.2 ^ 2 = 1 ^ 2 := hc.1
    rw [h2] at this
    nlinarith) (notMem_insideIn_cylSet h2 h1 h3)⟩

/-- Sanity: the cylinder over the counterclockwise circle is oriented by its outward
normal `((1, 0), 0)` at `((1, 0), 1/2)` (so that it induces the natural orientation on both
ends). Catches the inward normal convention (the sign of `-n` dropped).
Catalogue: qt-def-natural-orientation-of-a-slim-surface. -/
theorem unitCylinder_naturalOrientation :
    (((1, 0), 0) : (ℝ × ℝ) × ℝ) ∈ unitCylinder.naturalOrientation ((1, 0), 1 / 2) := by
  have hp : (((1, 0), 1 / 2) : (ℝ × ℝ) × ℝ) ∈ cylSet := ⟨one_zero_mem_circleSet, by norm_num⟩
  show -(((1, 0), 0) : (ℝ × ℝ) × ℝ) ∈ positiveNormals slab cylSet ((1, 0), 1 / 2)
  simp only [positiveNormals, mem_ofPred_eq,
    nestingDepth_eq_zero (Ω := slab) isPreconnected_cylSet hp,
    if_pos (show Even 0 from ⟨0, rfl⟩), isPreconnected_cylSet.connectedComponentIn hp]
  refine ⟨?_, ?_⟩ <;> filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with t ht
  · rw [Prod.neg_mk, Prod.neg_mk, prod3_add_smul]
    exact mem_insideIn_cylSet (by dsimp only; nlinarith [ht.1, ht.2]) (by norm_num)
  · rw [Prod.neg_mk, Prod.neg_mk, prod3_sub_smul]
    exact mem_outside_cylSet (by simp) (by dsimp only; linarith [ht.1]) (by norm_num)

/-- The inward normal `((-1, 0), 0)` does not orient the cylinder at
`((1, 0), 1/2)`. Catches an orientation containing both normals.
Catalogue: qt-def-natural-orientation-of-a-slim-surface. -/
theorem unitCylinder_not_naturalOrientation :
    (((-1, 0), 0) : (ℝ × ℝ) × ℝ) ∉ unitCylinder.naturalOrientation ((1, 0), 1 / 2) := by
  have hp : (((1, 0), 1 / 2) : (ℝ × ℝ) × ℝ) ∈ cylSet := ⟨one_zero_mem_circleSet, by norm_num⟩
  show -(((-1, 0), 0) : (ℝ × ℝ) × ℝ) ∉ positiveNormals slab cylSet ((1, 0), 1 / 2)
  simp only [positiveNormals, mem_ofPred_eq,
    nestingDepth_eq_zero (Ω := slab) isPreconnected_cylSet hp,
    if_pos (show Even 0 from ⟨0, rfl⟩), isPreconnected_cylSet.connectedComponentIn hp, not_and]
  intro h _
  obtain ⟨t, ht, ht0⟩ := (h.and self_mem_nhdsWithin).exists
  rw [Prod.neg_mk, Prod.neg_mk, prod3_add_smul] at ht
  exact notMem_insideIn_cylSet (by simp)
    (by dsimp only; linarith [show (0 : ℝ) < t from ht0]) (by norm_num) ht

theorem notMem_insideIn_cylSet_of_sq {x : (ℝ × ℝ) × ℝ} (h0 : 0 ≤ x.1.1)
    (h1 : 1 < x.1.1 ^ 2 + x.1.2 ^ 2) (h3 : x.2 ∈ Icc (0 : ℝ) 1) : x ∉ insideIn slab cylSet := by
  obtain ⟨⟨a, b⟩, c⟩ := x
  dsimp only at h0 h1 h3
  refine notMem_insideIn_of_ray (fun s => ((s, b), c)) (by fun_prop) rfl
    (fun s hs => ⟨h3, fun hc => by
      have : s ^ 2 + b ^ 2 = 1 ^ 2 := hc.1
      nlinarith [mul_le_mul hs hs h0 (h0.trans hs)]⟩) fun R => ?_
  obtain ⟨s, hs, hR⟩ := exists_far a R
  refine ⟨s, hs, lt_of_lt_of_le hR ?_⟩
  rw [Prod.dist_eq, Prod.dist_eq]
  exact le_trans (le_of_eq (Real.dist_eq s a).symm) (le_trans (le_max_left _ _) (le_max_left _ _))

/-- Non-example: the tangent vector `((0, 1), 0)` does not orient the cylinder at
`((1, 0), 1/2)`: `p - ε((0, 1), 0)` leaves the solid cylinder. Catches an orientation set
containing tangent directions of a convex surface (only the transversality of the set makes
`det(v₁, v₂, n) > 0` a test of positivity).
Catalogue: qt-def-natural-orientation-of-a-slim-surface. -/
theorem unitCylinder_tangent_notMem_naturalOrientation :
    (((0, 1), 0) : (ℝ × ℝ) × ℝ) ∉ unitCylinder.naturalOrientation ((1, 0), 1 / 2) := by
  have hp : (((1, 0), 1 / 2) : (ℝ × ℝ) × ℝ) ∈ cylSet := ⟨one_zero_mem_circleSet, by norm_num⟩
  show -(((0, 1), 0) : (ℝ × ℝ) × ℝ) ∉ positiveNormals slab cylSet ((1, 0), 1 / 2)
  simp only [positiveNormals, mem_ofPred_eq,
    nestingDepth_eq_zero (Ω := slab) isPreconnected_cylSet hp,
    if_pos (show Even 0 from ⟨0, rfl⟩), isPreconnected_cylSet.connectedComponentIn hp, not_and]
  intro h _
  obtain ⟨t, ht, ht0⟩ := (h.and self_mem_nhdsWithin).exists
  have ht0 : (0 : ℝ) < t := ht0
  rw [Prod.neg_mk, Prod.neg_mk, prod3_add_smul] at ht
  exact notMem_insideIn_cylSet_of_sq (by dsimp only; norm_num)
    (by dsimp only; nlinarith [mul_pos ht0 ht0]) (by norm_num) ht

theorem notMem_insideIn_slab_empty (x : (ℝ × ℝ) × ℝ) : x ∉ insideIn slab ∅ := by
  intro hx
  obtain ⟨⟨a, b⟩, c⟩ := x
  have h3 : c ∈ Icc (0 : ℝ) 1 := hx.1.1
  refine notMem_insideIn_of_ray (K := ∅) (fun s => ((s, b), c)) (by fun_prop) rfl
    (fun s _ => ⟨h3, fun h => h⟩) (fun R => ?_) hx
  obtain ⟨s, hs, hR⟩ := exists_far a R
  refine ⟨s, hs, lt_of_lt_of_le hR ?_⟩
  rw [Prod.dist_eq, Prod.dist_eq]
  exact le_trans (le_of_eq (Real.dist_eq s a).symm) (le_trans (le_max_left _ _) (le_max_left _ _))

/-- Sanity (degenerate): a slim surface has no natural orientation off its carrier (`p`'s
component is empty and the slab has no bounded part). Catches a set of normals not tied to
`p`'s own component (e.g. a fixed outward direction at every point of space).
Catalogue: qt-def-natural-orientation-of-a-slim-surface. -/
theorem SlimSurface.naturalOrientation_eq_empty_of_notMem {C₀ C₁ : PlaneCurve}
    (T : SlimSurface C₀ C₁) {p : (ℝ × ℝ) × ℝ} (hp : p ∉ T.carrier) :
    T.naturalOrientation p = ∅ := by
  refine eq_empty_iff_forall_notMem.2 fun n hn => ?_
  change -n ∈ positiveNormals slab T.carrier p at hn
  simp only [positiveNormals, mem_ofPred_eq, connectedComponentIn_eq_empty hp] at hn
  split_ifs at hn
  · obtain ⟨ε, hε⟩ := hn.1.exists
    exact notMem_insideIn_slab_empty _ hε
  · obtain ⟨ε, hε⟩ := hn.2.exists
    exact notMem_insideIn_slab_empty _ hε

/-- Sanity (degenerate): the empty surface has no natural orientation anywhere.
Catalogue: qt-def-natural-orientation-of-a-slim-surface. -/
theorem emptySurface_naturalOrientation (p : (ℝ × ℝ) × ℝ) :
    emptySurface.naturalOrientation p = ∅ :=
  SlimSurface.naturalOrientation_eq_empty_of_notMem _ fun h => h

variable {ES : EmbeddedSurfaceCategory} {M : OrientedBordismCategory.{0} 1}
  {S : DisjointUnionMonoidal M}

/-- Degenerate case: the forgetful functor sends the empty curve to the empty manifold.
Catches an object map not tied to the curve. Catalogue: qt-con-forgetful-functor-from-es-to-m. -/
theorem ForgetfulFunctor.isEmpty_emptyCurve (Φ : ForgetfulFunctor ES S) :
    IsEmpty (@id (ClosedOrientedManifold 1) (Φ.toFunctor.obj emptyCurve)).carrier :=
  range_eq_empty_iff.1 (show range (Φ.emb emptyCurve) = ∅ from Φ.range_emb emptyCurve)

/-- Sanity (characterisation): the embedding of the circle's manifold hits `(1, 0)`. Catches an
embedding only INTO the curve (a manifold covering part of `C`).
Catalogue: qt-con-forgetful-functor-from-es-to-m. -/
theorem ForgetfulFunctor.mem_range_emb_unitCircle (Φ : ForgetfulFunctor ES S) :
    ((1, 0) : ℝ × ℝ) ∈ range (Φ.emb unitCircle) :=
  (Set.ext_iff.1 (Φ.range_emb unitCircle) _).2 one_zero_mem_circleSet

/-- A basis of the circle's manifold mapped to `(0, 1)` at `(1, 0)` is positive
(the counterclockwise orientation). Catches the orientation reversed on objects.
Catalogue: qt-con-forgetful-functor-from-es-to-m. -/
theorem ForgetfulFunctor.orientation_unitCircle (Φ : ForgetfulFunctor ES S)
    (y : (@id (ClosedOrientedManifold 1) (Φ.toFunctor.obj unitCircle)).carrier)
    (b : Module.Basis (Fin 1) ℝ (TangentSpace (𝓡 1) y)) (hy : Φ.emb unitCircle y = (1, 0))
    (hb : mfderiv (𝓡 1) 𝓘(ℝ, ℝ × ℝ) (Φ.emb unitCircle) y (b 0) = (0, 1)) :
    b.orientation =
      (@id (ClosedOrientedManifold 1) (Φ.toFunctor.obj unitCircle)).orientation.toFun y :=
  (Φ.orientation_emb unitCircle y b).2 (by rw [hb, hy]; exact unitCircle_naturalOrientation)

/-- Sanity check: on the cylinder over the unit circle, a basis of the underlying cobordism at
a point over `((1, 0), 1/2)` is positive once its image, followed by the outward normal
`((1, 0), 0)`, has positive determinant. This catches a reversed orientation of cobordisms, and
an unsatisfiable reading of the orientation condition (the set can contain tangent vectors).
Catalogue: qt-con-forgetful-functor-from-es-to-m. -/
theorem ForgetfulFunctor.orientation_unitCylinder (Φ : ForgetfulFunctor ES S) :
    ∃ W : Cobordism (Φ.toFunctor.obj unitCircle) (Φ.toFunctor.obj unitCircle),
      Φ.toFunctor.map (X := (unitCircle : ES.Obj)) (Quot.mk _ unitCylinder) = W.toClass ∧
      ∃ e : W.W → (ℝ × ℝ) × ℝ, range e = cylSet ∧ ∀ x
        (b : Module.Basis (Fin (1 + 1)) ℝ (TangentSpace (ModelWithCorners.prod (𝓡 1) (𝓡∂ 1)) x)),
        e x = ((1, 0), 1 / 2) →
        (let d := mfderiv (ModelWithCorners.prod (𝓡 1) (𝓡∂ 1)) 𝓘(ℝ, (ℝ × ℝ) × ℝ) e x
         0 < Matrix.det !![(d (b 0)).1.1, (d (b 0)).1.2, (d (b 0)).2;
            (d (b 1)).1.1, (d (b 1)).1.2, (d (b 1)).2; 1, 0, 0]) →
        b.orientation = W.orientation.toFun x := by
  obtain ⟨W, hW, e, -, hr, -, -, ho⟩ :=
    Φ.map_mk (X₀ := (unitCircle : ES.Obj)) (X₁ := (unitCircle : ES.Obj)) unitCylinder
  refine ⟨W, hW, e, hr, fun x b hx hd => (ho x b).2 ⟨((1, 0), 0), ?_, hd⟩⟩
  rw [hx]
  exact unitCylinder_naturalOrientation

/-- `F` of a concatenation `T₁` then `T₂` is the TQFT's map of the
cobordism of `T₁` followed by that of `T₂`. Catches an `F` not factoring through `ES → M`
(e.g. constant at `A`), and an `ES` whose composite is not the concatenation.
Catalogue: qt-con-composite-functor-f-on-es. -/
theorem ForgetfulFunctor.tqft_map_of_isConcatenation (Φ : ForgetfulFunctor ES S)
    (Z : FrobeniusTQFT ℤ (DualNumber ℤ) (comul ℤ) (counit ℤ) S) {X₀ X₁ X₂ : ES.Obj}
    {T₁ : SlimSurface X₀ X₁} {T₂ : SlimSurface X₁ X₂} {T : SlimSurface X₀ X₂}
    (h : T₁.IsConcatenation T₂ T) :
    (Φ.tqft Z).map (Quot.mk _ T) = Z.toFunctor.map (Φ.toFunctor.map (Quot.mk _ T₁)) ≫
      Z.toFunctor.map (Φ.toFunctor.map (Quot.mk _ T₂)) := by
  rw [← ES.comp_eq T₁ T₂ T h]
  exact (Φ.tqft Z).map_comp (X := X₀) (Y := X₁) (Quot.mk _ T₁) (Quot.mk _ T₂)

/-- Sanity (characterisation): `F(S)` is the TQFT's map of a cobordism underlying `S`. Catches an
`F` on morphisms not computed from the underlying cobordism.
Catalogue: qt-con-composite-functor-f-on-es. -/
theorem ForgetfulFunctor.tqft_map (Φ : ForgetfulFunctor ES S)
    (Z : FrobeniusTQFT ℤ (DualNumber ℤ) (comul ℤ) (counit ℤ) S) {X₀ X₁ : ES.Obj}
    (T : SlimSurface X₀ X₁) : ∃ W : Cobordism (Φ.toFunctor.obj X₀) (Φ.toFunctor.obj X₁),
      (Φ.tqft Z).map (Quot.mk _ T) = Z.toFunctor.map W.toClass := by
  obtain ⟨W, hW, -⟩ := Φ.map_mk T
  exact ⟨W, congrArg Z.toFunctor.map hW⟩

/-- Sanity (characterisation): `F` sends the cylinder over the circle to the identity. Catches
an `ES` whose identity is not the cylinder. Catalogue: qt-con-composite-functor-f-on-es. -/
theorem ForgetfulFunctor.tqft_unitCylinder (Φ : ForgetfulFunctor ES S)
    (Z : FrobeniusTQFT ℤ (DualNumber ℤ) (comul ℤ) (counit ℤ) S) :
    (Φ.tqft Z).map (X := (unitCircle : ES.Obj)) (Quot.mk _ unitCylinder) = 𝟙 _ := by
  rw [← EmbeddedSurfaceCategory.id_unitCircle ES]
  exact (Φ.tqft Z).map_id (unitCircle : ES.Obj)

/-- Sanity (characterisation): `F([T])` is homogeneous of degree `-χ(T)`. Catches a grading that
`F([T])` does not move by `-χ(T)`. Catalogue: qt-con-composite-functor-f-on-es. -/
theorem ForgetfulFunctor.GradedTQFT.map_mem_grading {Φ : ForgetfulFunctor ES S}
    {Z : FrobeniusTQFT ℤ (DualNumber ℤ) (comul ℤ) (counit ℤ) S} (G : Φ.GradedTQFT Z)
    {X₀ X₁ : ES.Obj} (T : SlimSurface X₀ X₁) (j : ℤ) (v : (Φ.tqft Z).obj X₀)
    (hv : v ∈ G.grading X₀ j) : ((Φ.tqft Z).map (Quot.mk _ T)).hom v ∈
      G.grading X₁ (j - FlatTangle.Cobordism.eulerChar T.carrier) :=
  G.map_mem T j v hv

/-- `1 ⊗ ⋯ ⊗ 1 ∈ A^{⊗π₀(C)}` has degree `-#π₀(C)` in `F(C)` (`deg 1 = -1`).
Catches the grading of `tensorGrading` (`deg 1 = 1`) taken without the sign.
Catalogue: qt-con-composite-functor-f-on-es. -/
theorem ForgetfulFunctor.GradedTQFT.symm_tprod_one_mem {Φ : ForgetfulFunctor ES S}
    {Z : FrobeniusTQFT ℤ (DualNumber ℤ) (comul ℤ) (counit ℤ) S} (G : Φ.GradedTQFT Z)
    (X : ES.Obj) : (G.equiv X).symm (⨂ₜ[ℤ] _, 1) ∈
      G.grading X (-(Nat.card (_root_.ConnectedComponents (PlaneCurve.carrier X)) : ℤ)) := by
  show G.equiv X ((G.equiv X).symm _) ∈ tensorGrading ℤ _ _
  rw [LinearEquiv.apply_symm_apply, neg_neg]
  exact Submodule.subset_span ⟨fun _ => 1, fun _ => 1,
    fun _ => by simp [Khovanov.grading, Submodule.mem_span_singleton_self], by simp, rfl⟩

theorem isZero_biproduct {C : Type*} [Category C] [Preadditive C] {J : Type} [Fintype J]
    (f : J → C) [HasBiproduct f] (h : ∀ j, IsZero (f j)) : IsZero (⨁ f) :=
  (IsZero.iff_id_eq_zero _).2 (biproduct.hom_ext _ _ fun j => (h j).eq_of_tgt _ _)

section Bimodules

open scoped DirectSum TensorProduct Classical
open PiTensorProduct

/-- A grading carried along a linear equivalence stays a direct sum decomposition. -/
theorem isInternal_map_linearEquiv {M N : Type*} [AddCommGroup M] [AddCommGroup N]
    [Module ℤ M] [Module ℤ N] (e : M ≃ₗ[ℤ] N) {G : ℤ → Submodule ℤ M}
    (h : DirectSum.IsInternal G) : DirectSum.IsInternal fun j => (G j).map (e : M →ₗ[ℤ] N) := by
  rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top] at h ⊢
  refine ⟨h.1.map_orderIso (Submodule.orderIsoMapComap e), ?_⟩
  rw [← Submodule.map_iSup, h.2, Submodule.map_top, LinearEquiv.range]

/-- `ℤ` concentrated in degree `0`. -/
def degZero (j : ℤ) : Submodule ℤ ℤ := if j = 0 then ⊤ else ⊥

theorem isInternal_degZero : DirectSum.IsInternal degZero := by
  rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top]
  refine ⟨iSupIndep_def.2 fun j => ?_, eq_top_iff.2 (le_iSup_of_le 0 (by simp [degZero]))⟩
  by_cases hj : j = 0
  · subst hj
    have h : ⨆ k, ⨆ (_ : k ≠ 0), degZero k = ⊥ := iSup₂_eq_bot.2 fun k hk => if_neg hk
    rw [h]
    exact disjoint_bot_right
  · rw [show degZero j = ⊥ from if_neg hj]
    exact disjoint_bot_left

/-- The unique crossingless matching of `0` points. -/
def noArcs : CrossinglessMatching 0 where
  pair := id
  involutive := fun _ => rfl
  pair_ne := fun i => i.elim0
  noncrossing := fun i => i.elim0

instance : Unique (CrossinglessMatching 0) where
  default := noArcs
  uniq _ := CrossinglessMatching.ext (funext fun i => i.elim0)

instance : Unique (CrossinglessMatching 0 × CrossinglessMatching 0) where
  default := (noArcs, noArcs)
  uniq _ := Prod.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _)

instance (s : Setoid (Fin (2 * 0))) : IsEmpty (Quotient s) := ⟨fun q => q.out.elim0⟩

instance (s : Setoid (Fin (2 * 0) ⊕ Fin (2 * 0))) : IsEmpty (Quotient s) :=
  ⟨fun q => q.out.elim (fun i => i.elim0) fun i => i.elim0⟩

/-- The empty flat `(0, 0)`-tangle, parametrised. -/
def emptyEmbedding : FlatTangleEmbedding 0 0 where
  nA := 0
  nL := 0
  arc := fun i => i.elim0
  loop := fun i => i.elim0
  smooth_arc := fun i => i.elim0
  smooth_loop := fun i => i.elim0
  periodic := fun i => i.elim0
  immersion_arc := fun i => i.elim0
  immersion_loop := fun i => i.elim0
  arc_inj := fun i => i.elim0
  loop_inj := fun i => i.elim0
  arc_ne_loop := fun i => i.elim0
  arc_mem := fun i => i.elim0
  loop_mem := fun i => i.elim0
  ends := fun x => by simp only [FlatTangle.markedPoints, mul_zero, not_lt_zero, false_and,
    or_self, exists_const, ofPred_false, mem_empty_iff_false, IsEmpty.exists_iff]
  vertical := fun i => i.elim0

/-- The empty flat `(0, 0)`-tangle. -/
def emptyTangle : FlatTangle 0 0 :=
  ⟨∅, emptyEmbedding,
    by simp only [FlatTangleEmbedding.image, emptyEmbedding, iUnion_of_empty, union_self]⟩

instance : IsEmpty (Fin emptyTangle.numCircles) := by
  have : IsEmpty ↥(emptyTangle.carrier \ FlatTangle.discardCircles emptyTangle.carrier) :=
    ⟨fun x => x.2.1⟩
  have : IsEmpty
      (_root_.ConnectedComponents ↥(emptyTangle.carrier \
        FlatTangle.discardCircles emptyTangle.carrier)) :=
    ⟨fun c => (ConnectedComponents.surjective_coe c).elim fun x _ => isEmptyElim x⟩
  rw [FlatTangle.numCircles, Nat.card_of_isEmpty]
  infer_instance

/-- `F(∅) ≅ ℤ`: one summand (`c = b = ∅`) and no circles. -/
def emptyEquiv : DiagramBimodule emptyTangle ≃ₗ[ℤ] ℤ :=
  LinearEquiv.ofLinearMap
    ((isEmptyEquiv _).toLinearMap ∘ₗ DirectSum.component ℤ _
      (fun p : CrossinglessMatching 0 × CrossinglessMatching 0 =>
        DiagramBimodule.Summand emptyTangle p.1 p.2) (noArcs, noArcs))
    (DirectSum.lof ℤ _ (fun p : CrossinglessMatching 0 × CrossinglessMatching 0 =>
        DiagramBimodule.Summand emptyTangle p.1 p.2) (noArcs, noArcs) ∘ₗ
      (isEmptyEquiv _).symm.toLinearMap)
    (by ext; simp)
    (DirectSum.linearMap_ext ℤ fun p => by
      obtain rfl : p = (noArcs, noArcs) := Subsingleton.elim _ _
      ext x
      simp
      congr
      funext i
      exact isEmptyElim i)

/-- `H⁰ ≅ ℤ`. -/
def arcZeroEquiv : ArcRing 0 ≃ₗ[ℤ] ℤ :=
  LinearEquiv.ofLinearMap
    ((isEmptyEquiv _).toLinearMap ∘ₗ DirectSum.component ℤ _
      (fun p : CrossinglessMatching 0 × CrossinglessMatching 0 =>
        ArcAlgebra.Summand ℤ (DualNumber ℤ) p.1 p.2) (noArcs, noArcs))
    (ArcAlgebra.single ℤ (DualNumber ℤ) noArcs noArcs ∘ₗ (isEmptyEquiv _).symm.toLinearMap)
    (by ext; simp [ArcAlgebra.single])
    (DirectSum.linearMap_ext ℤ fun p => by
      obtain rfl : p = (noArcs, noArcs) := Subsingleton.elim _ _
      ext x
      simp [ArcAlgebra.single]
      congr
      funext i
      exact isEmptyElim i)

theorem emptyEquiv_symm_apply (r : ℤ) : emptyEquiv.symm r = DirectSum.lof ℤ _
    (fun p : CrossinglessMatching 0 × CrossinglessMatching 0 =>
      DiagramBimodule.Summand emptyTangle p.1 p.2) (noArcs, noArcs) (r • tprod ℤ isEmptyElim) :=
  rfl

theorem arcZeroEquiv_symm_apply (r : ℤ) : arcZeroEquiv.symm r =
    ArcAlgebra.single ℤ (DualNumber ℤ) noArcs noArcs (r • tprod ℤ isEmptyElim) :=
  rfl

theorem leftSummand_emptyTangle (f g) :
    DiagramBimodule.leftSummand emptyTangle noArcs noArcs noArcs noArcs (tprod ℤ f) (tprod ℤ g) =
      tprod ℤ isEmptyElim := by
  simp only [DiagramBimodule.leftSummand, surfaceMul, LinearMap.compr₂_apply,
    LinearMap.compl₁₂_apply, LinearMap.mul_apply', LinearMap.mulRight_apply, mulAlong,
    PiTensorProduct.lift.tprod, MultilinearMap.compLinearMap_apply,
    MultilinearMap.mkPiAlgebra_apply, Finset.univ_eq_empty, Finset.prod_empty, mul_one]
  rw [PiTensorProduct.one_def]
  congr
  funext i
  exact isEmptyElim i

theorem actLeft_emptyTangle (x : ArcRing 0) (v : DiagramBimodule emptyTangle) :
    DiagramBimodule.actLeft emptyTangle x v =
      emptyEquiv.symm (arcZeroEquiv x * emptyEquiv v) := by
  obtain ⟨a, rfl⟩ := arcZeroEquiv.symm.surjective x
  obtain ⟨b, rfl⟩ := emptyEquiv.symm.surjective v
  rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply, emptyEquiv_symm_apply,
    arcZeroEquiv_symm_apply, emptyEquiv_symm_apply]
  simp only [map_smul, LinearMap.smul_apply, smul_smul, mul_comm b a]
  congr 1
  simp only [DiagramBimodule.actLeft, ArcAlgebra.single]
  simp
  rw [leftSummand_emptyTangle]

theorem rightSummand_emptyTangle (f g) :
    DiagramBimodule.rightSummand emptyTangle noArcs noArcs noArcs noArcs (tprod ℤ f) (tprod ℤ g) =
      tprod ℤ isEmptyElim := by
  simp only [DiagramBimodule.rightSummand, surfaceMul, LinearMap.compr₂_apply,
    LinearMap.compl₁₂_apply, LinearMap.mul_apply', LinearMap.mulRight_apply, mulAlong,
    PiTensorProduct.lift.tprod, MultilinearMap.compLinearMap_apply,
    MultilinearMap.mkPiAlgebra_apply, Finset.univ_eq_empty, Finset.prod_empty, mul_one]
  rw [PiTensorProduct.one_def]
  congr
  funext i
  exact isEmptyElim i

theorem actRight_emptyTangle (v : DiagramBimodule emptyTangle) (y : ArcRing 0) :
    DiagramBimodule.actRight emptyTangle v y =
      emptyEquiv.symm (emptyEquiv v * arcZeroEquiv y) := by
  obtain ⟨a, rfl⟩ := emptyEquiv.symm.surjective v
  obtain ⟨b, rfl⟩ := arcZeroEquiv.symm.surjective y
  rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply, emptyEquiv_symm_apply,
    arcZeroEquiv_symm_apply, emptyEquiv_symm_apply]
  simp only [map_smul, LinearMap.smul_apply, smul_smul, mul_comm b a]
  congr 1
  simp only [DiagramBimodule.actRight, ArcAlgebra.single]
  simp
  rw [rightSummand_emptyTangle]

theorem mul_arcZero (x y : ArcRing 0) :
    ArcAlgebra.mul (comul ℤ) x y = arcZeroEquiv.symm (arcZeroEquiv x * arcZeroEquiv y) := by
  obtain ⟨a, rfl⟩ := arcZeroEquiv.symm.surjective x
  obtain ⟨b, rfl⟩ := arcZeroEquiv.symm.surjective y
  rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply, arcZeroEquiv_symm_apply,
    arcZeroEquiv_symm_apply, arcZeroEquiv_symm_apply]
  simp only [map_smul, LinearMap.smul_apply, smul_smul, mul_comm b a]
  congr 1
  simp only [ArcAlgebra.mul, ArcAlgebra.single]
  simp [ArcAlgebra.mulSummand, ArcAlgebra.mergeAlong, ArcAlgebra.contractionElement]
  rw [PiTensorProduct.one_def]
  congr
  funext i
  exact isEmptyElim i

theorem one_arcZero : ArcAlgebra.one ℤ (DualNumber ℤ) 0 = arcZeroEquiv.symm 1 := by
  rw [ArcAlgebra.one, finsum_unique, arcZeroEquiv_symm_apply, one_smul, PiTensorProduct.one_def]
  congr 2
  funext i
  exact isEmptyElim i

theorem tensorGrading_isEmpty {ι : Type*} [Fintype ι] [IsEmpty ι] (d : ℤ) :
    tensorGrading ℤ ι d = (degZero d).map (isEmptyEquiv ι).symm.toLinearMap := by
  unfold degZero
  by_cases hd : d = 0
  · subst hd
    rw [if_pos rfl, Submodule.map_top, LinearEquiv.range, eq_top_iff]
    intro x _
    rw [← (isEmptyEquiv ι).symm_apply_apply x, isEmptyEquiv_symm_apply]
    refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨isEmptyElim, fun _ => 0,
      fun i => isEmptyElim i, by simp, rfl⟩)
  · rw [if_neg hd, Submodule.map_bot, tensorGrading, Submodule.span_eq_bot]
    rintro t ⟨w, d', -, hs, -⟩
    simp only [Finset.univ_eq_empty, Finset.sum_empty] at hs
    exact absurd hs.symm hd

theorem grading_emptyTangle (j : ℤ) :
    DiagramBimodule.grading emptyTangle j = (degZero j).map emptyEquiv.symm.toLinearMap := by
  rw [DiagramBimodule.grading, iSup_unique, tensorGrading_isEmpty, ← Submodule.map_comp]
  have h : degZero ((0 : ℕ) - j) = degZero j := by simp [degZero]
  rw [h]
  rfl

theorem arcRingGrading_zero_eq (i : ℤ) :
    arcRingGrading 0 i = (degZero i).map arcZeroEquiv.symm.toLinearMap := by
  rw [arcRingGrading, iSup_unique, tensorGrading_isEmpty, ← Submodule.map_comp]
  have h : degZero ((0 : ℕ) - i) = degZero i := by simp [degZero]
  rw [h]
  rfl

theorem degZero_mul {a b : ℤ} {i j : ℤ} (ha : a ∈ degZero i) (hb : b ∈ degZero j) :
    a * b ∈ degZero (i + j) := by
  unfold degZero at *
  split_ifs at ha hb with hi hj hj <;> simp_all

theorem isInternal_grading_emptyTangle :
    DirectSum.IsInternal (DiagramBimodule.grading emptyTangle) := by
  have h := isInternal_map_linearEquiv (N := DiagramBimodule emptyTangle) emptyEquiv.symm
    isInternal_degZero
  simp only [← grading_emptyTangle] at h
  exact h

/-- `F(∅)`, the bimodule of the empty `(0, 0)`-tangle, is `ℤ` in degree `0`: a graded
`(H⁰, H⁰)`-bimodule (the degenerate case of `IsArcBimodule`). -/
theorem isArcBimodule_emptyTangle : DiagramBimodule.IsArcBimodule emptyTangle where
  isInternal := isInternal_grading_emptyTangle
  actLeft_mul x y v := by
    simp only [actLeft_emptyTangle, mul_arcZero, LinearEquiv.apply_symm_apply, mul_assoc]
  actLeft_one v := by
    simp only [actLeft_emptyTangle, one_arcZero, LinearEquiv.apply_symm_apply, one_mul,
      LinearEquiv.symm_apply_apply]
  actRight_mul v x y := by
    simp only [actRight_emptyTangle, mul_arcZero, LinearEquiv.apply_symm_apply, mul_assoc]
  actRight_one v := by
    simp only [actRight_emptyTangle, one_arcZero, LinearEquiv.apply_symm_apply, mul_one,
      LinearEquiv.symm_apply_apply]
  act_comm x v y := by
    simp only [actLeft_emptyTangle, actRight_emptyTangle, LinearEquiv.apply_symm_apply, mul_assoc]
  actLeft_mem i j x v hx hv := by
    rw [arcRingGrading_zero_eq, Submodule.mem_map_equiv, LinearEquiv.symm_symm] at hx
    rw [grading_emptyTangle, Submodule.mem_map_equiv, LinearEquiv.symm_symm] at hv ⊢
    rw [actLeft_emptyTangle, LinearEquiv.apply_symm_apply]
    exact degZero_mul hx hv
  actRight_mem i j v y hv hy := by
    rw [arcRingGrading_zero_eq, Submodule.mem_map_equiv, LinearEquiv.symm_symm] at hy
    rw [grading_emptyTangle, Submodule.mem_map_equiv, LinearEquiv.symm_symm] at hv ⊢
    rw [actRight_emptyTangle, LinearEquiv.apply_symm_apply]
    exact degZero_mul hv hy

end Bimodules

section Vert2

open scoped DirectSum TensorProduct Classical
open PiTensorProduct

theorem dualGrading_one : Khovanov.grading ℤ 1 = ℤ ∙ (1 : DualNumber ℤ) := by
  simp [Khovanov.grading]

theorem dualGrading_neg_one : Khovanov.grading ℤ (-1) = ℤ ∙ (DualNumber.eps : DualNumber ℤ) := by
  simp [Khovanov.grading]

theorem dualGrading_of_ne {k : ℤ} (h1 : k ≠ 1) (h2 : k ≠ -1) : Khovanov.grading ℤ k = ⊥ := by
  simp [Khovanov.grading, h1, h2]

theorem disjoint_one_eps :
    Disjoint (ℤ ∙ (1 : DualNumber ℤ)) (ℤ ∙ (DualNumber.eps : DualNumber ℤ)) := by
  rw [Submodule.disjoint_def]
  intro x hx hy
  obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.1 hx
  obtain ⟨s, hs⟩ := Submodule.mem_span_singleton.1 hy
  have h := congrArg TrivSqZeroExt.fst hs
  simp at h
  simp [← h]

/-- The grading `deg 1 = 1`, `deg X = -1` of `A = ℤ[X]/(X²)` is a direct sum decomposition. -/
theorem isInternal_dualGrading : DirectSum.IsInternal (Khovanov.grading ℤ) := by
  rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top]
  refine ⟨iSupIndep_def.2 fun j => ?_, eq_top_iff.2 fun a _ => ?_⟩
  · by_cases hj1 : j = 1
    · subst hj1
      have : ⨆ k, ⨆ (_ : k ≠ 1), Khovanov.grading ℤ k = Khovanov.grading ℤ (-1) :=
        le_antisymm (iSup₂_le fun k hk => by
          by_cases hk' : k = -1
          · rw [hk']
          · rw [dualGrading_of_ne hk hk']; exact bot_le)
          (le_iSup₂_of_le (-1) (by decide) le_rfl)
      rw [this, dualGrading_one, dualGrading_neg_one]
      exact disjoint_one_eps
    · by_cases hj2 : j = -1
      · subst hj2
        have : ⨆ k, ⨆ (_ : k ≠ -1), Khovanov.grading ℤ k = Khovanov.grading ℤ 1 :=
          le_antisymm (iSup₂_le fun k hk => by
            by_cases hk' : k = 1
            · rw [hk']
            · rw [dualGrading_of_ne hk' hk]; exact bot_le)
            (le_iSup₂_of_le 1 (by decide) le_rfl)
        rw [this, dualGrading_one, dualGrading_neg_one]
        exact disjoint_one_eps.symm
      · rw [dualGrading_of_ne hj1 hj2]
        exact disjoint_bot_left
  · have ha : a = a.fst • (1 : DualNumber ℤ) + a.snd • DualNumber.eps := by
      ext <;> simp
    rw [ha]
    refine add_mem (Submodule.mem_iSup_of_mem 1 ?_) (Submodule.mem_iSup_of_mem (-1) ?_)
    · rw [dualGrading_one]; exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
    · rw [dualGrading_neg_one]; exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)

/-- The grading `j ↦ A_{1 - j}` (degree `j` of `A{1}` with `deg 1 = -1`). -/
theorem isInternal_dualGrading_one_sub :
    DirectSum.IsInternal fun j => Khovanov.grading ℤ (1 - j) := by
  have h :=
    (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).1 isInternal_dualGrading
  refine (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).2
    ⟨h.1.comp (Equiv.subLeft (1 : ℤ)).injective, ?_⟩
  rw [← h.2]
  exact (Equiv.subLeft (1 : ℤ)).iSup_comp (g := Khovanov.grading ℤ)

/-- In `A`, degrees add up to one less: `deg (a b) = deg a + deg b - 1` (`1` is the unit, of
degree `1`). -/
theorem mul_mem_dualGrading {a b : DualNumber ℤ} {d e : ℤ} (ha : a ∈ Khovanov.grading ℤ d)
    (hb : b ∈ Khovanov.grading ℤ e) : a * b ∈ Khovanov.grading ℤ (d + e - 1) := by
  by_cases hd1 : d = 1
  · subst hd1
    rw [dualGrading_one] at ha
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.1 ha
    simpa using Submodule.smul_mem _ r hb
  by_cases hd2 : d = -1
  · subst hd2
    rw [dualGrading_neg_one] at ha
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.1 ha
    by_cases he1 : e = 1
    · subst he1
      rw [dualGrading_one] at hb
      obtain ⟨s, rfl⟩ := Submodule.mem_span_singleton.1 hb
      rw [show (-1 : ℤ) + 1 - 1 = -1 by norm_num, dualGrading_neg_one]
      exact Submodule.mem_span_singleton.2 ⟨r * s, by rw [smul_mul_smul_comm, mul_one]⟩
    by_cases he2 : e = -1
    · subst he2
      rw [dualGrading_neg_one] at hb
      obtain ⟨s, rfl⟩ := Submodule.mem_span_singleton.1 hb
      rw [smul_mul_smul_comm, DualNumber.eps_mul_eps, smul_zero]
      exact zero_mem _
    · rw [dualGrading_of_ne he1 he2, Submodule.mem_bot] at hb
      simp [hb]
  · rw [dualGrading_of_ne hd1 hd2, Submodule.mem_bot] at ha
    simp [ha]

/-- Over a one-element index, `tensorGrading` is the grading of `A`. -/
theorem tensorGrading_subsingleton {ι : Type*} [Fintype ι] [Subsingleton ι] (i₀ : ι) (d : ℤ) :
    tensorGrading ℤ ι d = (Khovanov.grading ℤ d).map
      (subsingletonEquiv (R := ℤ) (s := fun _ : ι => DualNumber ℤ) i₀).symm.toLinearMap := by
  rw [tensorGrading, ← Submodule.span_eq (Khovanov.grading ℤ d), Submodule.map_span]
  congr 1
  ext t
  constructor
  · rintro ⟨w, d', hw, hs, rfl⟩
    refine ⟨w i₀, ?_, ?_⟩
    · rw [Fintype.sum_subsingleton _ i₀] at hs
      exact hs ▸ hw i₀
    · simp only [LinearEquiv.coe_coe, subsingletonEquiv_symm_apply']
      congr 1
      funext i
      rw [Subsingleton.elim i i₀]
  · rintro ⟨a, ha, rfl⟩
    exact ⟨fun _ => a, fun _ => d, fun _ => ha, by
      rw [Fintype.sum_subsingleton _ i₀], by simp⟩

/-- The crossingless matching `(0 1)` of `2` points. -/
def arc1 : CrossinglessMatching 1 where
  pair := Fin.rev
  involutive := Fin.rev_rev
  pair_ne := by decide
  noncrossing := by decide

/-- `(0 1)` is the only crossingless matching of `2` points. -/
instance : Unique (CrossinglessMatching 1) where
  default := arc1
  uniq c := CrossinglessMatching.ext (funext fun i => by
    have h := c.pair_ne i
    change c.pair i = Fin.rev i
    revert h
    generalize c.pair i = k
    fin_cases i <;> fin_cases k <;> decide)

instance : Unique (CrossinglessMatching 1 × CrossinglessMatching 1) where
  default := (arc1, arc1)
  uniq _ := Prod.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _)

lemma eqvGen_fin2 {r : Fin 2 → Fin 2 → Prop} (h1 : r 0 1) (i j : Fin 2) :
    Relation.EqvGen r i j := by
  have h : ∀ k, Relation.EqvGen r 0 k := by
    intro k
    fin_cases k
    · exact .refl _
    · exact .rel _ _ h1
  exact .trans _ _ _ (.symm _ _ (h i)) (h j)

instance : Subsingleton (Quotient (arc1.circles arc1)) :=
  ⟨fun x y => Quotient.inductionOn₂ x y fun i j => Quotient.sound (eqvGen_fin2 (by decide) i j)⟩

instance : Subsingleton (Quotient (ArcAlgebra.contractionComponents arc1 arc1 arc1)) :=
  ⟨fun x y => Quotient.inductionOn₂ x y fun i j => Quotient.sound (eqvGen_fin2 (by decide) i j)⟩

/-- The circle of `W(a)a`, `a = (0 1)`. -/
def q1 : Quotient (arc1.circles arc1) := Quotient.mk _ (0 : Fin 2)

/-- `Vert₂`: the segments `{k + 1} × [0, 1]`, `k = 0, 1`, as a parametrised flat
`(1, 1)`-tangle. -/
def vert2Emb : FlatTangleEmbedding 1 1 where
  nA := 2
  nL := 0
  arc i s := ((((i : ℕ) : ℝ) + 1, s) : ℝ × ℝ)
  loop j := j.elim0
  smooth_arc _ := contDiff_const.prodMk contDiff_id
  smooth_loop j := j.elim0
  periodic j := j.elim0
  immersion_arc _ _ _ := Or.inr (by simp)
  immersion_loop j := j.elim0
  arc_inj i i' s _ s' _ h := by
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    exact ⟨Fin.ext (by exact_mod_cast add_right_cancel h1), h2⟩
  loop_inj j := j.elim0
  arc_ne_loop _ j := j.elim0
  arc_mem _ _ hs := hs
  loop_mem j := j.elim0
  ends x := by
    constructor
    · rintro ⟨k, ⟨hk, rfl⟩ | ⟨hk, rfl⟩⟩
      · exact ⟨⟨k, hk⟩, Or.inl rfl⟩
      · exact ⟨⟨k, hk⟩, Or.inr rfl⟩
    · rintro ⟨i, rfl | rfl⟩
      · exact ⟨i, Or.inl ⟨i.2, rfl⟩⟩
      · exact ⟨i, Or.inr ⟨i.2, rfl⟩⟩
  vertical _ := ⟨1, one_pos, fun _ _ => ⟨rfl, rfl⟩⟩

/-- `Vert₂ ∈ B̂¹₁`. -/
def vert2 : FlatTangle 1 1 := ⟨vert2Emb.image, vert2Emb, rfl⟩

lemma seg_sub (i : Fin 2) {x : ℝ × ℝ} (hx : x ∈ vert2Emb.arc i '' Icc 0 1) :
    vert2Emb.arc i '' Icc 0 1 ⊆ connectedComponentIn vert2.carrier x :=
  (isPreconnected_Icc.image _
    (continuous_const.prodMk continuous_id).continuousOn).subset_connectedComponentIn hx
    (subset_union_of_subset_left (subset_iUnion (fun i => vert2Emb.arc i '' Icc 0 1) i) _)

lemma numCircles_vert2 : vert2.numCircles = 0 := by
  have : IsEmpty ↥(vert2.carrier \ FlatTangle.discardCircles vert2.carrier) := by
    refine ⟨fun ⟨x, hx, hr⟩ => hr ⟨hx, ?_⟩⟩
    rcases hx with hx | hx
    · obtain ⟨i, s, hs, rfl⟩ := mem_iUnion.1 hx
      exact ⟨vert2Emb.arc i 0, seg_sub i ⟨s, hs, rfl⟩ ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩,
        Or.inl rfl⟩
    · obtain ⟨j, -⟩ := mem_iUnion.1 hx
      exact j.elim0
  have : IsEmpty
      (_root_.ConnectedComponents ↥(vert2.carrier \ FlatTangle.discardCircles vert2.carrier)) :=
    ⟨fun c => (ConnectedComponents.surjective_coe c).elim fun x _ => isEmptyElim x⟩
  exact Nat.card_of_isEmpty

instance : Subsingleton (Quotient (closureSetoid arc1 arc1 vert2 arc1 arc1)) := by
  have hv : ∀ k : Fin (2 * 1), (closureSetoid arc1 arc1 vert2 arc1 arc1).r (.inl k) (.inr k) :=
    fun k => .rel _ _ (Or.inr (Or.inr (seg_sub ⟨k, k.2⟩ (x := FlatTangle.endpoint (.inl k))
      ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩ ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩)))
  have ht : (closureSetoid arc1 arc1 vert2 arc1 arc1).r (.inl 0) (.inl 1) :=
    .rel _ _ (Or.inl ⟨0, rfl, Or.inl (by decide)⟩)
  have h : ∀ x, (closureSetoid arc1 arc1 vert2 arc1 arc1).r (.inl 0) x := by
    rintro (k | k) <;> fin_cases k
    · exact .refl _
    · exact ht
    · exact hv 0
    · exact .trans _ _ _ ht (hv 1)
  exact ⟨fun x y => Quotient.inductionOn₂ x y fun i j =>
    Quotient.sound (.trans _ _ _ (.symm _ _ (h i)) (h j))⟩

instance : IsEmpty (Fin vert2.numCircles) := by rw [numCircles_vert2]; infer_instance

instance subsingleton_vert2 : Subsingleton (Quotient (closureSetoid arc1 arc1 vert2 arc1 arc1) ⊕
    Fin vert2.numCircles) := by
  constructor
  rintro (a | a) (b | b)
  · exact congrArg _ (Subsingleton.elim a b)
  · exact isEmptyElim b
  · exact isEmptyElim a
  · exact isEmptyElim a

instance : Nonempty (Quotient (closureSetoid arc1 arc1 vert2 arc1 arc1) ⊕
    Fin vert2.numCircles) := ⟨.inl (Quotient.mk _ (.inl 0))⟩

instance : Nonempty (Quotient (arc1.circles arc1)) := ⟨Quotient.mk _ 0⟩

lemma card_fiber {α β : Type*} [Subsingleton β] (f : α → β) (K : β) :
    Nat.card {x // f x = K} = Nat.card α :=
  Nat.card_congr (Equiv.subtypeUnivEquiv fun _ => Subsingleton.elim _ _)

lemma card_fiber_fintype {α β : Type*} [Fintype α] [Subsingleton β] (f : α → β) (K : β)
    [Fintype {x // f x = K}] : Fintype.card {x // f x = K} = Fintype.card α :=
  Fintype.card_congr (Equiv.subtypeUnivEquiv fun _ => Subsingleton.elim _ _)

lemma card_vert2 : Fintype.card (Quotient (closureSetoid arc1 arc1 vert2 arc1 arc1) ⊕
    Fin vert2.numCircles) = 1 :=
  Fintype.card_eq_one_iff.2 ⟨.inl (Quotient.mk _ (.inl 0)), fun _ => Subsingleton.elim _ _⟩

/-- The left action on `F(Vert₂)`: `x ∈ _c(H¹)_c = A` acts on `y ∈ _cF(Vert₂)_b = A`
(`b = c = (01)`) by the product of `A` (`Id S(c) Id` is a pair of pants, genus `0`): `1_c` acts as
the identity and `X · 1 = X`. -/
theorem actLeft_vert2 (x y : DualNumber ℤ) :
    DiagramBimodule.actLeft vert2
      (ArcAlgebra.single ℤ (DualNumber ℤ) arc1 arc1 (⨂ₜ[ℤ] _, x))
      (DirectSum.lof ℤ _ (fun p : CrossinglessMatching 1 × CrossinglessMatching 1 =>
        DiagramBimodule.Summand vert2 p.1 p.2) (arc1, arc1) (⨂ₜ[ℤ] _, y)) =
    DirectSum.lof ℤ _ (fun p : CrossinglessMatching 1 × CrossinglessMatching 1 =>
        DiagramBimodule.Summand vert2 p.1 p.2) (arc1, arc1) (⨂ₜ[ℤ] _, x * y) := by
  have h : DiagramBimodule.actLeft vert2
      (ArcAlgebra.single ℤ (DualNumber ℤ) arc1 arc1 (⨂ₜ[ℤ] _, x))
      (DirectSum.lof ℤ _ (fun p : CrossinglessMatching 1 × CrossinglessMatching 1 =>
        DiagramBimodule.Summand vert2 p.1 p.2) (arc1, arc1) (⨂ₜ[ℤ] _, y)) =
      DirectSum.lof ℤ _ (fun p : CrossinglessMatching 1 × CrossinglessMatching 1 =>
        DiagramBimodule.Summand vert2 p.1 p.2) (arc1, arc1)
        (DiagramBimodule.leftSummand vert2 arc1 arc1 arc1 arc1 (⨂ₜ[ℤ] _, x)
          (⨂ₜ[ℤ] _, y)) := by
    simp [DiagramBimodule.actLeft, ArcAlgebra.single]
  rw [h]
  congr 1
  simp only [DiagramBimodule.leftSummand, surfaceMul, LinearMap.compr₂_apply,
    LinearMap.compl₁₂_apply, LinearMap.mul_apply', LinearMap.mulRight_apply]
  rw [Fintype.prod_subsingleton _ (.inl (Quotient.mk _ (.inl 0))), if_pos (Subsingleton.elim _ _)]
  simp only [Sum.map_inl, Sum.elim_inl, card_fiber]
  rw [Nat.card_unique (α := Quotient (arc1.circles arc1)), Nat.card_unique (α :=
    Quotient (closureSetoid arc1 arc1 vert2 arc1 arc1) ⊕ Fin vert2.numCircles)]
  simp only [Nat.card_fin, Nat.reduceMul,
    Nat.reduceDiv, Nat.reduceAdd, Nat.reduceSub, Nat.zero_div, pow_zero, map_one, mul_one, mulAlong,
    PiTensorProduct.lift.tprod, MultilinearMap.compLinearMap_apply,
    MultilinearMap.mkPiAlgebra_apply, AlgHom.toLinearMap_apply,
    Fintype.prod_subsingleton _ (Quotient.mk (arc1.circles arc1) 0),
    Fintype.prod_subsingleton _ (Sum.inl (Quotient.mk _ (.inl 0)) :
      Quotient (closureSetoid arc1 arc1 vert2 arc1 arc1) ⊕ Fin vert2.numCircles),
    PiTensorProduct.singleAlgHom_apply, PiTensorProduct.tprod_mul_tprod]
  congr 1
  funext j
  simp only [MonoidHom.mulSingle_apply, Pi.mul_apply, Pi.mulSingle_apply]
  rw [if_pos (subsingleton_vert2.elim _ _), if_pos (subsingleton_vert2.elim _ _)]

/-- The right action on `F(Vert₂)`: `y ∈ _b(H¹)_b = A` acts on `x ∈ _cF(Vert₂)_b = A`
(`b = c = (01)`) by the product of `A`: `1_b` acts as the identity and `1 · X = X`. -/
theorem actRight_vert2 (x y : DualNumber ℤ) :
    DiagramBimodule.actRight vert2 (DirectSum.lof ℤ _
        (fun p : CrossinglessMatching 1 × CrossinglessMatching 1 =>
          DiagramBimodule.Summand vert2 p.1 p.2) (arc1, arc1) (⨂ₜ[ℤ] _, x))
      (ArcAlgebra.single ℤ (DualNumber ℤ) arc1 arc1 (⨂ₜ[ℤ] _, y)) =
    DirectSum.lof ℤ _ (fun p : CrossinglessMatching 1 × CrossinglessMatching 1 =>
        DiagramBimodule.Summand vert2 p.1 p.2) (arc1, arc1) (⨂ₜ[ℤ] _, x * y) := by
  have h : DiagramBimodule.actRight vert2 (DirectSum.lof ℤ _
        (fun p : CrossinglessMatching 1 × CrossinglessMatching 1 =>
          DiagramBimodule.Summand vert2 p.1 p.2) (arc1, arc1) (⨂ₜ[ℤ] _, x))
      (ArcAlgebra.single ℤ (DualNumber ℤ) arc1 arc1 (⨂ₜ[ℤ] _, y)) =
      DirectSum.lof ℤ _ (fun p : CrossinglessMatching 1 × CrossinglessMatching 1 =>
        DiagramBimodule.Summand vert2 p.1 p.2) (arc1, arc1)
        (DiagramBimodule.rightSummand vert2 arc1 arc1 arc1 arc1 (⨂ₜ[ℤ] _, x)
          (⨂ₜ[ℤ] _, y)) := by
    simp [DiagramBimodule.actRight, ArcAlgebra.single]
  rw [h]
  congr 1
  simp only [DiagramBimodule.rightSummand, surfaceMul, LinearMap.compr₂_apply,
    LinearMap.compl₁₂_apply, LinearMap.mul_apply', LinearMap.mulRight_apply]
  rw [Fintype.prod_subsingleton _ (.inl (Quotient.mk _ (.inl 0))), if_pos (Subsingleton.elim _ _)]
  simp only [Sum.map_inl, Sum.elim_inl, card_fiber]
  rw [Nat.card_unique (α := Quotient (arc1.circles arc1)), Nat.card_unique (α :=
    Quotient (closureSetoid arc1 arc1 vert2 arc1 arc1) ⊕ Fin vert2.numCircles)]
  simp only [Nat.card_fin, Nat.reduceMul,
    Nat.reduceDiv, Nat.reduceAdd, Nat.reduceSub, Nat.zero_div, pow_zero, map_one, mul_one, mulAlong,
    PiTensorProduct.lift.tprod, MultilinearMap.compLinearMap_apply,
    MultilinearMap.mkPiAlgebra_apply, AlgHom.toLinearMap_apply,
    Fintype.prod_subsingleton _ (Quotient.mk (arc1.circles arc1) 0),
    Fintype.prod_subsingleton _ (Sum.inl (Quotient.mk _ (.inl 0)) :
      Quotient (closureSetoid arc1 arc1 vert2 arc1 arc1) ⊕ Fin vert2.numCircles),
    PiTensorProduct.singleAlgHom_apply, PiTensorProduct.tprod_mul_tprod]
  congr 1
  funext j
  simp only [MonoidHom.mulSingle_apply, Pi.mul_apply, Pi.mulSingle_apply]
  rw [if_pos (subsingleton_vert2.elim _ _), if_pos (subsingleton_vert2.elim _ _)]

lemma mergeAlong_tprod {ι κ : Type*} [Fintype ι] [DecidableEq κ] (f : ι → κ)
    (x : ι → DualNumber ℤ) : ArcAlgebra.mergeAlong ℤ (DualNumber ℤ) f (tprod ℤ x) =
      ∏ i, singleAlgHom (R := ℤ) (A := fun _ : κ => DualNumber ℤ) (f i) (x i) := by
  simp [ArcAlgebra.mergeAlong]

lemma singleAlgHom_eq_tprod {κ : Type*} [Subsingleton κ] [DecidableEq κ] (i : κ)
    (z : DualNumber ℤ) : singleAlgHom (R := ℤ) (A := fun _ : κ => DualNumber ℤ) i z =
      ⨂ₜ[ℤ] _, z := by
  rw [singleAlgHom_apply]
  congr 1
  funext j
  rw [Subsingleton.elim j i]
  simp

/-- `H¹ = _a(H¹)_a = A` as a ring: the product is the product of `A` (a pair of pants). -/
theorem mul_arc1 (x y : DualNumber ℤ) :
    ArcAlgebra.mul (comul ℤ) (ArcAlgebra.single ℤ (DualNumber ℤ) arc1 arc1 (⨂ₜ[ℤ] _, x))
      (ArcAlgebra.single ℤ (DualNumber ℤ) arc1 arc1 (⨂ₜ[ℤ] _, y)) =
      ArcAlgebra.single ℤ (DualNumber ℤ) arc1 arc1 (⨂ₜ[ℤ] _, x * y) := by
  have hg : ∀ K, ArcAlgebra.genus arc1 arc1 arc1 arc1 K = 0 := by
    intro K
    rw [ArcAlgebra.genus]
    simp only [card_fiber]
    simp only [Nat.card_unique]
    norm_num [Nat.card_eq_fintype_card]
  have hC : ArcAlgebra.contractionElement (comul ℤ) arc1 arc1 arc1 arc1 = 1 := by
    rw [ArcAlgebra.contractionElement, Fintype.prod_subsingleton _ q1,
      if_pos (Subsingleton.elim _ _), hg, pow_zero, map_one]
  have h : ArcAlgebra.mul (comul ℤ) (ArcAlgebra.single ℤ (DualNumber ℤ) arc1 arc1 (⨂ₜ[ℤ] _, x))
      (ArcAlgebra.single ℤ (DualNumber ℤ) arc1 arc1 (⨂ₜ[ℤ] _, y)) =
      ArcAlgebra.single ℤ (DualNumber ℤ) arc1 arc1
        (ArcAlgebra.mulSummand (comul ℤ) arc1 arc1 arc1 arc1 (⨂ₜ[ℤ] _, x) (⨂ₜ[ℤ] _, y)) := by
    simp [ArcAlgebra.mul, ArcAlgebra.single]
  rw [h]
  congr 1
  simp only [ArcAlgebra.mulSummand, LinearMap.compr₂_apply, LinearMap.compl₁₂_apply,
    LinearMap.mul_apply', LinearMap.mulRight_apply, mergeAlong_tprod, hC, mul_one]
  rw [Fintype.prod_subsingleton _ q1, Fintype.prod_subsingleton _ q1, ← map_mul,
    singleAlgHom_eq_tprod]

/-- The one circle of `W(a) Vert₂ a`, `a = (0 1)`. -/
def u1 : Quotient (closureSetoid arc1 arc1 vert2 arc1 arc1) ⊕ Fin vert2.numCircles :=
  .inl (Quotient.mk _ (.inl 0))

/-- `F(Vert₂) = _aF(Vert₂)_a ≅ A`, `a = (0 1)`. -/
def vert2Equiv : DiagramBimodule vert2 ≃ₗ[ℤ] DualNumber ℤ :=
  LinearEquiv.ofLinearMap
    ((subsingletonEquiv (R := ℤ) (s := fun _ => DualNumber ℤ) u1).toLinearMap ∘ₗ
      DirectSum.component ℤ _ (fun p : CrossinglessMatching 1 × CrossinglessMatching 1 =>
        DiagramBimodule.Summand vert2 p.1 p.2) (arc1, arc1))
    (DirectSum.lof ℤ _ (fun p : CrossinglessMatching 1 × CrossinglessMatching 1 =>
        DiagramBimodule.Summand vert2 p.1 p.2) (arc1, arc1) ∘ₗ
      (subsingletonEquiv (R := ℤ) (s := fun _ => DualNumber ℤ) u1).symm.toLinearMap)
    (LinearMap.ext fun _ => by simp)
    (DirectSum.linearMap_ext ℤ fun p => by
      obtain rfl : p = (arc1, arc1) := Subsingleton.elim _ _
      ext x
      simp only [LinearMap.comp_apply, LinearMap.compMultilinearMap_apply, LinearEquiv.coe_coe,
        DirectSum.component.lof_self, subsingletonEquiv_apply_tprod,
        subsingletonEquiv_symm_apply', LinearMap.id_apply]
      rw [show (fun _ => x u1) = x from funext fun i => by rw [Subsingleton.elim i u1]])

/-- `H¹ = _a(H¹)_a ≅ A`, `a = (0 1)`. -/
def arcEquiv : ArcRing 1 ≃ₗ[ℤ] DualNumber ℤ :=
  LinearEquiv.ofLinearMap
    ((subsingletonEquiv (R := ℤ) (s := fun _ => DualNumber ℤ) q1).toLinearMap ∘ₗ
      DirectSum.component ℤ _ (fun p : CrossinglessMatching 1 × CrossinglessMatching 1 =>
        ArcAlgebra.Summand ℤ (DualNumber ℤ) p.1 p.2) (arc1, arc1))
    (ArcAlgebra.single ℤ (DualNumber ℤ) arc1 arc1 ∘ₗ
      (subsingletonEquiv (R := ℤ) (s := fun _ => DualNumber ℤ) q1).symm.toLinearMap)
    (LinearMap.ext fun _ => by simp [ArcAlgebra.single])
    (DirectSum.linearMap_ext ℤ fun p => by
      obtain rfl : p = (arc1, arc1) := Subsingleton.elim _ _
      ext x
      simp only [LinearMap.comp_apply, LinearMap.compMultilinearMap_apply, LinearEquiv.coe_coe,
        ArcAlgebra.single, DirectSum.component.lof_self, subsingletonEquiv_apply_tprod,
        subsingletonEquiv_symm_apply', LinearMap.id_apply]
      rw [show (fun _ => x q1) = x from funext fun i => by rw [Subsingleton.elim i q1]])

theorem vert2Equiv_symm_apply (a : DualNumber ℤ) : vert2Equiv.symm a = DirectSum.lof ℤ _
    (fun p : CrossinglessMatching 1 × CrossinglessMatching 1 =>
      DiagramBimodule.Summand vert2 p.1 p.2) (arc1, arc1) (⨂ₜ[ℤ] _, a) := by
  simp [vert2Equiv]

theorem arcEquiv_symm_apply (a : DualNumber ℤ) :
    arcEquiv.symm a = ArcAlgebra.single ℤ (DualNumber ℤ) arc1 arc1 (⨂ₜ[ℤ] _, a) := by
  simp [arcEquiv]

theorem actLeft_vert2_eq (x : ArcRing 1) (v : DiagramBimodule vert2) :
    DiagramBimodule.actLeft vert2 x v = vert2Equiv.symm (arcEquiv x * vert2Equiv v) := by
  obtain ⟨a, rfl⟩ := arcEquiv.symm.surjective x
  obtain ⟨b, rfl⟩ := vert2Equiv.symm.surjective v
  rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply, arcEquiv_symm_apply,
    vert2Equiv_symm_apply, vert2Equiv_symm_apply]
  exact actLeft_vert2 a b

theorem actRight_vert2_eq (v : DiagramBimodule vert2) (y : ArcRing 1) :
    DiagramBimodule.actRight vert2 v y = vert2Equiv.symm (vert2Equiv v * arcEquiv y) := by
  obtain ⟨a, rfl⟩ := vert2Equiv.symm.surjective v
  obtain ⟨b, rfl⟩ := arcEquiv.symm.surjective y
  rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply, arcEquiv_symm_apply,
    vert2Equiv_symm_apply, vert2Equiv_symm_apply]
  exact actRight_vert2 a b

theorem arcMul_eq (x y : ArcRing 1) :
    ArcAlgebra.mul (comul ℤ) x y = arcEquiv.symm (arcEquiv x * arcEquiv y) := by
  obtain ⟨a, rfl⟩ := arcEquiv.symm.surjective x
  obtain ⟨b, rfl⟩ := arcEquiv.symm.surjective y
  rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply, arcEquiv_symm_apply,
    arcEquiv_symm_apply, arcEquiv_symm_apply]
  exact mul_arc1 a b

theorem arcOne_eq : ArcAlgebra.one ℤ (DualNumber ℤ) 1 = arcEquiv.symm 1 := by
  rw [ArcAlgebra.one, finsum_unique, arcEquiv_symm_apply, PiTensorProduct.one_def]
  rfl

theorem grading_vert2 (j : ℤ) :
    DiagramBimodule.grading vert2 j =
      (Khovanov.grading ℤ (1 - j)).map vert2Equiv.symm.toLinearMap := by
  rw [DiagramBimodule.grading, iSup_unique]
  erw [tensorGrading_subsingleton u1]
  rw [← Submodule.map_comp]
  simp only [Nat.cast_one]
  rfl

theorem arcRingGrading_one (i : ℤ) :
    arcRingGrading 1 i = (Khovanov.grading ℤ (1 - i)).map arcEquiv.symm.toLinearMap := by
  rw [arcRingGrading, iSup_unique]
  erw [tensorGrading_subsingleton q1]
  rw [← Submodule.map_comp]
  simp only [Nat.cast_one]
  rfl

theorem isInternal_grading_vert2 : DirectSum.IsInternal (DiagramBimodule.grading vert2) := by
  have h := isInternal_map_linearEquiv (N := DiagramBimodule vert2) vert2Equiv.symm
    isInternal_dualGrading_one_sub
  simp only [← grading_vert2] at h
  exact h

/-- `F(Vert₂)`, the bimodule of the identity `(1, 1)`-tangle (two vertical segments), is a graded
`(H¹, H¹)`-bimodule: it is `H¹ = A{1}` acting on itself from both sides. -/
theorem isArcBimodule_vert2 : DiagramBimodule.IsArcBimodule vert2 where
  isInternal := isInternal_grading_vert2
  actLeft_mul x y v := by
    simp only [actLeft_vert2_eq, arcMul_eq, LinearEquiv.apply_symm_apply, mul_assoc]
  actLeft_one v := by
    simp only [actLeft_vert2_eq, arcOne_eq, LinearEquiv.apply_symm_apply, one_mul,
      LinearEquiv.symm_apply_apply]
  actRight_mul v x y := by
    simp only [actRight_vert2_eq, arcMul_eq, LinearEquiv.apply_symm_apply, mul_assoc]
  actRight_one v := by
    simp only [actRight_vert2_eq, arcOne_eq, LinearEquiv.apply_symm_apply, mul_one,
      LinearEquiv.symm_apply_apply]
  act_comm x v y := by
    simp only [actLeft_vert2_eq, actRight_vert2_eq, LinearEquiv.apply_symm_apply, mul_assoc]
  actLeft_mem i j x v hx hv := by
    rw [arcRingGrading_one, Submodule.mem_map_equiv, LinearEquiv.symm_symm] at hx
    rw [grading_vert2, Submodule.mem_map_equiv, LinearEquiv.symm_symm] at hv ⊢
    rw [actLeft_vert2_eq, LinearEquiv.apply_symm_apply]
    convert mul_mem_dualGrading hx hv using 2
    ring
  actRight_mem i j v y hv hy := by
    rw [arcRingGrading_one, Submodule.mem_map_equiv, LinearEquiv.symm_symm] at hy
    rw [grading_vert2, Submodule.mem_map_equiv, LinearEquiv.symm_symm] at hv ⊢
    rw [actRight_vert2_eq, LinearEquiv.apply_symm_apply]
    convert mul_mem_dualGrading hv hy using 2
    ring

end Vert2

section SaddleMaps

open scoped DirectSum TensorProduct Classical
open PiTensorProduct

/-- In `A`, a product of `k` homogeneous elements has degree `Σ dᵢ - k + 1`. -/
theorem prod_mem_dualGrading {ι : Type*} (s : Finset ι) (w : ι → DualNumber ℤ) (d : ι → ℤ)
    (hw : ∀ i, w i ∈ Khovanov.grading ℤ (d i)) :
    ∏ i ∈ s, w i ∈ Khovanov.grading ℤ (∑ i ∈ s, d i - s.card + 1) := by
  induction s using Finset.induction_on with
  | empty => simpa [dualGrading_one] using Submodule.mem_span_singleton_self (1 : DualNumber ℤ)
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, Finset.card_insert_of_notMem ha]
    convert mul_mem_dualGrading (hw a) ih using 2
    push_cast; ring

theorem mulAlong_tprod {ι κ : Type*} [Fintype ι] [DecidableEq κ] (f : ι → κ)
    (w : ι → DualNumber ℤ) : mulAlong ℤ f (tprod ℤ w) =
      tprod ℤ fun k => ∏ i ∈ Finset.univ.filter (f · = k), w i := by
  simp only [mulAlong, lift.tprod, MultilinearMap.compLinearMap_apply,
    MultilinearMap.mkPiAlgebra_apply, AlgHom.toLinearMap_apply, singleAlgHom_apply]
  refine ((map_prod (tprodMonoidHom (R := ℤ) (A := fun _ : κ => DualNumber ℤ)) _ _).symm).trans
    ?_
  change PiTensorProduct.tprod ℤ _ = _
  congr 1
  funext k
  rw [Finset.prod_apply, Finset.prod_filter]
  refine Finset.prod_congr rfl fun i _ => ?_
  simp [MonoidHom.mulSingle_apply, Pi.mulSingle_apply, eq_comm]

theorem tprod_mem_tensorGrading {κ : Type*} [Fintype κ] (w : κ → DualNumber ℤ) (e : κ → ℤ)
    (hw : ∀ k, w k ∈ Khovanov.grading ℤ (e k)) :
    tprod ℤ w ∈ tensorGrading ℤ κ (∑ k, e k) :=
  Submodule.subset_span ⟨w, e, hw, rfl, rfl⟩

/-- The merge map along `f : ι → κ` moves `tensorGrading` by `|κ| - |ι|`. -/
theorem mulAlong_mem_tensorGrading {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (f : ι → κ) {j : ℤ} {v} (hv : v ∈ tensorGrading ℤ ι j) :
    mulAlong ℤ f v ∈ tensorGrading ℤ κ (j - Fintype.card ι + Fintype.card κ) := by
  induction hv using Submodule.span_induction with
  | mem t ht =>
    obtain ⟨w, d, hw, rfl, rfl⟩ := ht
    rw [mulAlong_tprod]
    convert tprod_mem_tensorGrading _ _ fun k => prod_mem_dualGrading
      (Finset.univ.filter (f · = k)) w d hw using 1
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_fiberwise,
      ← Nat.cast_sum, ← Finset.card_eq_sum_card_fiberwise (fun i _ => Finset.mem_univ (f i))]
    simp
  | zero => simp
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul r x _ hx => rw [map_smul]; exact Submodule.smul_mem _ r hx

theorem mul_mem_tensorGrading {κ : Type*} [Fintype κ] {p q : ℤ}
    {x y : ⨂[ℤ] _ : κ, DualNumber ℤ}
    (hx : x ∈ tensorGrading ℤ κ p) (hy : y ∈ tensorGrading ℤ κ q) :
    x * y ∈ tensorGrading ℤ κ (p + q - Fintype.card κ) := by
  induction hx using Submodule.span_induction generalizing y with
  | mem t ht =>
    obtain ⟨w, d, hw, rfl, rfl⟩ := ht
    induction hy using Submodule.span_induction with
    | mem t' ht' =>
      obtain ⟨w', d', hw', rfl, rfl⟩ := ht'
      rw [tprod_mul_tprod, show w * w' = fun k => w k * w' k from rfl]
      convert tprod_mem_tensorGrading _ _ fun k => mul_mem_dualGrading (hw k) (hw' k) using 1
      rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]
      simp
    | zero => simp
    | add a b _ _ ha hb => rw [mul_add]; exact add_mem ha hb
    | smul r a _ ha => rw [mul_smul_comm]; exact Submodule.smul_mem _ r ha
  | zero => simp
  | add a b _ _ ha hb => rw [add_mul]; exact add_mem (ha hy) (hb hy)
  | smul r a _ ha => rw [smul_mul_assoc]; exact Submodule.smul_mem _ r (ha hy)

theorem singleAlgHom_mem_tensorGrading {κ : Type*} [Fintype κ] [DecidableEq κ] (k : κ)
    {a : DualNumber ℤ} {e : ℤ} (ha : a ∈ Khovanov.grading ℤ e) :
    singleAlgHom (R := ℤ) (A := fun _ : κ => DualNumber ℤ) k a ∈
      tensorGrading ℤ κ (Fintype.card κ - 1 + e) := by
  rw [singleAlgHom_apply]
  have h1 : (1 : DualNumber ℤ) ∈ Khovanov.grading ℤ 1 := by
    simpa [dualGrading_one] using Submodule.mem_span_singleton_self (1 : DualNumber ℤ)
  convert tprod_mem_tensorGrading (MonoidHom.mulSingle (fun _ : κ => DualNumber ℤ) k a)
    (fun o => if o = k then e else 1) (fun o => by
    by_cases h : o = k
    · subst h; simpa using ha
    · rw [if_neg h, MonoidHom.mulSingle_apply, Pi.mulSingle_eq_of_ne h]; exact h1) using 1
  rw [Finset.sum_ite]
  simp [Finset.filter_eq', Finset.filter_ne', Finset.card_erase_of_mem]
  rw [Nat.cast_sub (Fintype.card_pos_iff.2 ⟨k⟩)]
  push_cast; ring_nf

theorem comul_one_eq :
    comul ℤ 1 = (1 : DualNumber ℤ) ⊗ₜ DualNumber.eps + DualNumber.eps ⊗ₜ 1 := by
  simp [comul]

/-- The split map lowers `tensorGrading` by `1`. -/
theorem comulAlong_mem_tensorGrading {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (f : κ → ι) (σ : ι → κ) (hc : Fintype.card κ = Fintype.card ι + 1) {j : ℤ} {v}
    (hv : v ∈ tensorGrading ℤ ι j) : comulAlong ℤ f σ v ∈ tensorGrading ℤ κ (j - 1) := by
  have h1 : (1 : DualNumber ℤ) ∈ Khovanov.grading ℤ 1 := by
    simp [dualGrading_one, Submodule.mem_span_singleton_self]
  have he : (DualNumber.eps : DualNumber ℤ) ∈ Khovanov.grading ℤ (-1) := by
    simp [dualGrading_neg_one, Submodule.mem_span_singleton_self]
  unfold comulAlong
  rw [LinearMap.comp_apply, ← mul_def]
  convert mul_mem_tensorGrading (p := (Fintype.card κ : ℤ) - 2) ?_
    (mulAlong_mem_tensorGrading σ hv) using 2
  · rw [hc]; push_cast; ring
  · refine Submodule.sum_mem _ fun k _ => ?_
    rw [comul_one_eq, map_add, TensorProduct.lift.tmul, TensorProduct.lift.tmul]
    simp only [LinearMap.compl₁₂_apply, AlgHom.toLinearMap_apply, ← mul_def]
    refine add_mem ?_ ?_
    · convert mul_mem_tensorGrading (singleAlgHom_mem_tensorGrading (σ (f k)) h1)
        (singleAlgHom_mem_tensorGrading k he) using 2; ring
    · convert mul_mem_tensorGrading (singleAlgHom_mem_tensorGrading (σ (f k)) he)
        (singleAlgHom_mem_tensorGrading k h1) using 2; ring

theorem sumMap_out_eq {α β : Type*} {s : Setoid α} :
    Sum.map (fun K : Quotient s => (⟦K.out⟧ : Quotient s)) (id : β → β) = id := by
  funext x; cases x <;> simp

theorem mulAlong_id_tprod {ι : Type*} [Fintype ι] {_ : DecidableEq ι} (w : ι → DualNumber ℤ) :
    mulAlong ℤ id (tprod ℤ w) = tprod ℤ w := by
  rw [mulAlong_tprod]; congr 1; funext k; rw [Finset.prod_filter]; simp

theorem mulAlong_isEmpty_tprod {ι κ : Type*} [Fintype ι] [IsEmpty ι] {_ : DecidableEq κ}
    (f : ι → κ) (w : ι → DualNumber ℤ) : mulAlong ℤ f (tprod ℤ w) = 1 := by
  rw [mulAlong_tprod, PiTensorProduct.one_def]; congr 1; funext k; simp

theorem leftSummand_zero (a : FlatTangle 0 0) (f g) :
    DiagramBimodule.leftSummand a noArcs noArcs noArcs noArcs (tprod ℤ f) (tprod ℤ g) =
      tprod ℤ g := by
  simp only [DiagramBimodule.leftSummand, surfaceMul, LinearMap.compr₂_apply,
    LinearMap.compl₁₂_apply, LinearMap.mul_apply', LinearMap.mulRight_apply, sumMap_out_eq,
    Function.id_comp, id]
  rw [mulAlong_isEmpty_tprod, mulAlong_id_tprod, one_mul]
  refine (congrArg (_ * ·) (Finset.prod_eq_one fun x _ => ?_)).trans (mul_one _)
  rcases x with q | i
  · exact isEmptyElim q
  · simp [PiTensorProduct.one_def]

theorem rightSummand_zero (a : FlatTangle 0 0) (f g) :
    DiagramBimodule.rightSummand a noArcs noArcs noArcs noArcs (tprod ℤ f) (tprod ℤ g) =
      tprod ℤ f := by
  simp only [DiagramBimodule.rightSummand, surfaceMul, LinearMap.compr₂_apply,
    LinearMap.compl₁₂_apply, LinearMap.mul_apply', LinearMap.mulRight_apply, sumMap_out_eq,
    Function.id_comp, id]
  rw [mulAlong_id_tprod, mulAlong_isEmpty_tprod, mul_one]
  refine (congrArg (_ * ·) (Finset.prod_eq_one fun x _ => ?_)).trans (mul_one _)
  rcases x with q | i
  · exact isEmptyElim q
  · simp [PiTensorProduct.one_def]

theorem actLeft_zero_single (a : FlatTangle 0 0) (v : DiagramBimodule a) :
    DiagramBimodule.actLeft a (ArcAlgebra.single ℤ (DualNumber ℤ) noArcs noArcs
      (tprod ℤ isEmptyElim)) v = v := by
  induction v using DirectSum.induction_on with
  | zero => simp
  | add x y hx hy => rw [map_add, hx, hy]
  | of p w =>
    obtain rfl : p = (noArcs, noArcs) := Subsingleton.elim _ _
    induction w using PiTensorProduct.induction_on with
    | smul_tprod r g =>
      rw [← DirectSum.lof_eq_of ℤ, map_smul, map_smul]
      congr 1
      simp only [DiagramBimodule.actLeft, ArcAlgebra.single]
      simp
      rw [leftSummand_zero]
    | add x y hx hy => rw [map_add, map_add, hx, hy]

theorem rightSummand_zero_single (a : FlatTangle 0 0) (v : DiagramBimodule a) :
    DiagramBimodule.actRight a v (ArcAlgebra.single ℤ (DualNumber ℤ) noArcs noArcs
      (tprod ℤ isEmptyElim)) = v := by
  induction v using DirectSum.induction_on with
  | zero => simp
  | add x y hx hy => rw [map_add, LinearMap.add_apply, hx, hy]
  | of p w =>
    obtain rfl : p = (noArcs, noArcs) := Subsingleton.elim _ _
    induction w using PiTensorProduct.induction_on with
    | smul_tprod r g =>
      rw [← DirectSum.lof_eq_of ℤ, map_smul, map_smul, LinearMap.smul_apply]
      congr 1
      simp only [DiagramBimodule.actRight, ArcAlgebra.single]
      simp
      rw [rightSummand_zero]
    | add x y hx hy => rw [map_add, map_add, LinearMap.add_apply, hx, hy]

/-- On a flat `(0, 0)`-tangle, `H⁰ = ℤ` acts from the left by scalars. -/
theorem actLeft_zero (a : FlatTangle 0 0) (x : ArcRing 0) (v : DiagramBimodule a) :
    DiagramBimodule.actLeft a x v = arcZeroEquiv x • v := by
  obtain ⟨r, rfl⟩ := arcZeroEquiv.symm.surjective x
  rw [LinearEquiv.apply_symm_apply, arcZeroEquiv_symm_apply, map_smul, map_smul,
    LinearMap.smul_apply, actLeft_zero_single]

/-- On a flat `(0, 0)`-tangle, `H⁰ = ℤ` acts from the right by scalars. -/
theorem actRight_zero (a : FlatTangle 0 0) (v : DiagramBimodule a) (y : ArcRing 0) :
    DiagramBimodule.actRight a v y = arcZeroEquiv y • v := by
  obtain ⟨r, rfl⟩ := arcZeroEquiv.symm.surjective y
  rw [LinearEquiv.apply_symm_apply, arcZeroEquiv_symm_apply, map_smul, map_smul,
    rightSummand_zero_single]

/-- The closed circles of a flat `(0, 0)`-tangle. -/
abbrev Circles (a : FlatTangle 0 0) : Type :=
  _root_.ConnectedComponents ↥(a.carrier \ FlatTangle.discardCircles a.carrier)

/-- The labelling of the tensor factors `Fin a.numCircles` of `F(a)` by the circles of `a`. -/
def circleLabel (a : FlatTangle 0 0) : Fin a.numCircles → Circles a :=
  if h : Finite (Circles a) then (Finite.equivFin (Circles a)).symm
  else fun i => absurd i.2 (by
    have := not_finite_iff_infinite.1 h
    have h0 : a.numCircles = 0 :=
      show Nat.card (Circles a) = 0 from Nat.card_eq_zero_of_infinite
    omega)

/-- The tensor factors of `F(a) = F(W(∅)a∅)`: no arc-circles, one factor per circle. -/
abbrev SIdx (a : FlatTangle 0 0) : Type :=
  _root_.Quotient (closureSetoid noArcs noArcs a noArcs noArcs) ⊕ Fin a.numCircles

/-- A factor of `F(a)` and one of `F(b)` whose circles meet at a point off `int K`. -/
def meetOff (K : Set (ℝ × ℝ)) (a b : FlatTangle 0 0) : SIdx a → SIdx b → Prop
  | .inr i, .inr k => ComponentsMeetOff K (circleLabel a i) (circleLabel b k)
  | _, _ => False

/-- The saddle map `F(a) → F(b)` at the disc `K`: Lee's `m` or `Δ` along the circles of `a` and
`b` that meet off `int K` (`IsSaddleMapAlong`), and `0` if no such merge or split exists. -/
def saddleLinear (K : Set (ℝ × ℝ)) (a b : FlatTangle 0 0) :
    DiagramBimodule.Summand a noArcs noArcs →ₗ[ℤ] DiagramBimodule.Summand b noArcs noArcs :=
  if h : ∃ g, IsSaddleMapAlong ℤ (meetOff K a b) g then h.choose else 0

theorem saddleLinear_mem (K : Set (ℝ × ℝ)) (a b : FlatTangle 0 0) {j : ℤ} {w}
    (hw : w ∈ tensorGrading ℤ (SIdx a) j) :
    saddleLinear K a b w ∈ tensorGrading ℤ (SIdx b) (j - 1) := by
  unfold saddleLinear
  split_ifs with h
  · rcases h.choose_spec with ⟨f, -, -, hc, he⟩ | ⟨f, σ, -, -, hc, he⟩
    · rw [he]
      convert mulAlong_mem_tensorGrading f hw using 2
      rw [hc]; push_cast; ring
    · rw [he]
      exact comulAlong_mem_tensorGrading f σ hc hw
  · simp

/-- `1 ⊗ ⋯ ⊗ 1 ≠ 0` in `A^{⊗ι}`: the product of the constant terms sends it to `1`. -/
theorem tprod_one_ne_zero (ι : Type*) [Fintype ι] :
    tprod ℤ (1 : ι → DualNumber ℤ) ≠ 0 := fun h => by
  have := congrArg (lift ((MultilinearMap.mkPiAlgebra ℤ ι ℤ).compLinearMap fun _ =>
    (TrivSqZeroExt.fstHom ℤ ℤ ℤ).toLinearMap)) h
  simp at this

/-- Non-degeneracy: across a disc where two circles of `a` merge into one of `b` (a surjection
along `meetOff` dropping one factor), the saddle map sends `1 ⊗ ⋯ ⊗ 1` to `1 ⊗ ⋯ ⊗ 1 ≠ 0`. -/
theorem saddleLinear_tprod_one (K : Set (ℝ × ℝ)) (a b : FlatTangle 0 0)
    (h : ∃ f : SIdx a → SIdx b, (∀ i, meetOff K a b i (f i)) ∧ Function.Surjective f ∧
      Fintype.card (SIdx a) = Fintype.card (SIdx b) + 1) :
    saddleLinear K a b (PiTensorProduct.tprod ℤ 1) = PiTensorProduct.tprod ℤ 1 := by
  obtain ⟨f, hr, hs, hc⟩ := h
  have hex : ∃ g, IsSaddleMapAlong ℤ (meetOff K a b) g := ⟨_, Or.inl ⟨f, hr, hs, hc, rfl⟩⟩
  unfold saddleLinear
  rw [dif_pos hex]
  rcases hex.choose_spec with ⟨f', -, -, -, he⟩ | ⟨f', σ, -, -, hc', -⟩
  · rw [he, mulAlong_tprod]
    congr 1
    funext k
    simp
  · omega

end SaddleMaps

section SaddleMapsOneOne

open scoped DirectSum Classical
open PiTensorProduct

namespace SaddleOneOne

/-- The tensor factors of `F(a) = _aF(a)_a` for a flat `(1, 1)`-tangle `a`. -/
abbrev Idx (a : FlatTangle 1 1) : Type :=
  _root_.Quotient (closureSetoid arc1 arc1 a arc1 arc1) ⊕ Fin a.numCircles

/-- The factor of the closure component through the topIdx endpoints. -/
def topIdx (a : FlatTangle 1 1) : Idx a := .inl (_root_.Quotient.mk _ (.inl 0))

/-- The factor of the closure component through the bottom endpoints. -/
def botIdx (a : FlatTangle 1 1) : Idx a := .inl (_root_.Quotient.mk _ (.inr 0))

theorem mk_inl_eq (a : FlatTangle 1 1) (i : Fin 2) :
    (_root_.Quotient.mk (closureSetoid arc1 arc1 a arc1 arc1) (.inl i)) =
      _root_.Quotient.mk _ (.inl 0) := by
  apply _root_.Quotient.sound
  fin_cases i
  · exact Relation.EqvGen.refl _
  · exact Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ (Or.inl ⟨0, rfl, Or.inl rfl⟩))

theorem mk_inr_eq (a : FlatTangle 1 1) (i : Fin 2) :
    (_root_.Quotient.mk (closureSetoid arc1 arc1 a arc1 arc1) (.inr i)) =
      _root_.Quotient.mk _ (.inr 0) := by
  apply _root_.Quotient.sound
  fin_cases i
  · exact Relation.EqvGen.refl _
  · exact Relation.EqvGen.symm _ _
      (Relation.EqvGen.rel _ _ (Or.inr (Or.inl ⟨0, rfl, Or.inl rfl⟩)))

theorem mulAlong_id_eq {ι : Type*} [Fintype ι] {_ : DecidableEq ι}
    (w : ⨂[ℤ] _ : ι, DualNumber ℤ) : mulAlong ℤ id w = w := by
  induction w using PiTensorProduct.induction_on with
  | smul_tprod r u => rw [map_smul, mulAlong_id_tprod]
  | add x y hx hy => rw [map_add, hx, hy]

theorem mulAlong_const_tprod {ι κ : Type*} [Fintype ι] [Subsingleton ι] [DecidableEq κ] (i₀ : ι)
    (k₀ : κ) (x : DualNumber ℤ) :
    mulAlong ℤ (fun _ : ι => k₀) (tprod ℤ fun _ => x) =
      singleAlgHom (R := ℤ) (A := fun _ : κ => DualNumber ℤ) k₀ x := by
  rw [mulAlong_tprod, singleAlgHom_apply]
  congr 1
  funext k
  rw [Finset.prod_filter, Fintype.prod_subsingleton _ i₀]
  simp [MonoidHom.mulSingle_apply, Pi.mulSingle_apply, eq_comm]

theorem leftSummand_eq (a : FlatTangle 1 1) (x : DualNumber ℤ)
    (w : DiagramBimodule.Summand a arc1 arc1) :
    DiagramBimodule.leftSummand a arc1 arc1 arc1 arc1 (⨂ₜ[ℤ] _, x) w =
      singleAlgHom (R := ℤ) (A := fun _ : Idx a => DualNumber ℤ) (topIdx a) x * w := by
  simp only [DiagramBimodule.leftSummand, surfaceMul, LinearMap.compr₂_apply,
    LinearMap.compl₁₂_apply, LinearMap.mul_apply', LinearMap.mulRight_apply, sumMap_out_eq,
    Function.id_comp, id]
  have he : ∀ o : Idx a, ∀ c : ℕ,
      (2 + Sum.elim (fun K => Nat.card { i // (_root_.Quotient.mk _ (Sum.inl i) :
        _root_.Quotient (closureSetoid arc1 arc1 a arc1 arc1)) = K } / 2) (fun _ => 0) o -
        (c + Nat.card { i // i = o } + Nat.card { i // i = o })) / 2 = 0 := by
    intro o c
    have h1 : Nat.card { i // i = o } = 1 := by simp
    have hs : Sum.elim (fun K => Nat.card { i // (_root_.Quotient.mk _ (Sum.inl i) :
        _root_.Quotient (closureSetoid arc1 arc1 a arc1 arc1)) = K } / 2) (fun _ => 0) o ≤ 1 := by
      rcases o with K | k
      · have := Finite.card_subtype_le (α := Fin (2 * 1))
          (fun i => (_root_.Quotient.mk _ (Sum.inl i) :
            _root_.Quotient (closureSetoid arc1 arc1 a arc1 arc1)) = K)
        simp only [Nat.card_eq_fintype_card, Fintype.card_fin] at this ⊢
        simp only [Sum.elim_inl]
        omega
      · simp
    omega
  simp only [if_true, he, pow_zero, map_one, Finset.prod_const_one, mul_one, mulAlong_id_eq]
  congr 1
  rw [show (fun q : _root_.Quotient (arc1.circles arc1) =>
      (Sum.inl ⟦Sum.inl q.out⟧ : Idx a)) = fun _ => topIdx a from
    funext fun q => congrArg Sum.inl (mk_inl_eq a _)]
  convert mulAlong_const_tprod q1 (topIdx a) x

theorem rightSummand_eq (a : FlatTangle 1 1) (w : DiagramBimodule.Summand a arc1 arc1)
    (y : DualNumber ℤ) :
    DiagramBimodule.rightSummand a arc1 arc1 arc1 arc1 w (⨂ₜ[ℤ] _, y) =
      w * singleAlgHom (R := ℤ) (A := fun _ : Idx a => DualNumber ℤ) (botIdx a) y := by
  simp only [DiagramBimodule.rightSummand, surfaceMul, LinearMap.compr₂_apply,
    LinearMap.compl₁₂_apply, LinearMap.mul_apply', LinearMap.mulRight_apply, sumMap_out_eq,
    Function.id_comp, id]
  have he : ∀ o : Idx a, ∀ c : ℕ,
      (2 + Sum.elim (fun K => Nat.card { i // (_root_.Quotient.mk _ (Sum.inr i) :
        _root_.Quotient (closureSetoid arc1 arc1 a arc1 arc1)) = K } / 2) (fun _ => 0) o -
        (Nat.card { i // i = o } + c + Nat.card { i // i = o })) / 2 = 0 := by
    intro o c
    have h1 : Nat.card { i // i = o } = 1 := by simp
    have hs : Sum.elim (fun K => Nat.card { i // (_root_.Quotient.mk _ (Sum.inr i) :
        _root_.Quotient (closureSetoid arc1 arc1 a arc1 arc1)) = K } / 2) (fun _ => 0) o ≤ 1 := by
      rcases o with K | k
      · have := Finite.card_subtype_le (α := Fin (2 * 1))
          (fun i => (_root_.Quotient.mk _ (Sum.inr i) :
            _root_.Quotient (closureSetoid arc1 arc1 a arc1 arc1)) = K)
        simp only [Nat.card_eq_fintype_card, Fintype.card_fin] at this ⊢
        simp only [Sum.elim_inl]
        omega
      · simp
    omega
  simp only [if_true, he, pow_zero, map_one, Finset.prod_const_one, mul_one, mulAlong_id_eq]
  congr 1
  rw [show (fun q : _root_.Quotient (arc1.circles arc1) =>
      (Sum.inl ⟦Sum.inr q.out⟧ : Idx a)) = fun _ => botIdx a from
    funext fun q => congrArg Sum.inl (mk_inr_eq a _)]
  convert mulAlong_const_tprod q1 (botIdx a) y

/-- `F(a) ≅ _aF(a)_a`: the unique summand, `a = (0 1)`. -/
def summandEquiv (a : FlatTangle 1 1) :
    DiagramBimodule a ≃ₗ[ℤ] DiagramBimodule.Summand a arc1 arc1 :=
  LinearEquiv.ofLinearMap
    (DirectSum.component ℤ _ (fun p : CrossinglessMatching 1 × CrossinglessMatching 1 =>
      DiagramBimodule.Summand a p.1 p.2) (arc1, arc1))
    (DirectSum.lof ℤ _ (fun p : CrossinglessMatching 1 × CrossinglessMatching 1 =>
      DiagramBimodule.Summand a p.1 p.2) (arc1, arc1))
    (LinearMap.ext fun _ => by simp)
    (DirectSum.linearMap_ext ℤ fun p => by
      obtain rfl : p = (arc1, arc1) := Subsingleton.elim _ _
      ext x
      simp)

theorem summandEquiv_symm_apply (a : FlatTangle 1 1) (w) : (summandEquiv a).symm w =
    DirectSum.lof ℤ _ (fun p : CrossinglessMatching 1 × CrossinglessMatching 1 =>
      DiagramBimodule.Summand a p.1 p.2) (arc1, arc1) w := rfl

/-- On `F(a)`, `x ∈ H¹ = A` acts on the factor of the component through the topIdx endpoints. -/
theorem actLeft_eq (a : FlatTangle 1 1) (x : ArcRing 1) (v : DiagramBimodule a) :
    DiagramBimodule.actLeft a x v = (summandEquiv a).symm
      (singleAlgHom (R := ℤ) (A := fun _ : Idx a => DualNumber ℤ) (topIdx a) (arcEquiv x) *
        summandEquiv a v) := by
  obtain ⟨α, rfl⟩ := arcEquiv.symm.surjective x
  obtain ⟨w, rfl⟩ := (summandEquiv a).symm.surjective v
  rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply, arcEquiv_symm_apply,
    summandEquiv_symm_apply, summandEquiv_symm_apply, ← leftSummand_eq]
  simp [DiagramBimodule.actLeft, ArcAlgebra.single]

/-- On `F(a)`, `y ∈ H¹ = A` acts on the factor of the component through the bottom endpoints. -/
theorem actRight_eq (a : FlatTangle 1 1) (v : DiagramBimodule a) (y : ArcRing 1) :
    DiagramBimodule.actRight a v y = (summandEquiv a).symm (summandEquiv a v *
      singleAlgHom (R := ℤ) (A := fun _ : Idx a => DualNumber ℤ) (botIdx a) (arcEquiv y)) := by
  obtain ⟨α, rfl⟩ := arcEquiv.symm.surjective y
  obtain ⟨w, rfl⟩ := (summandEquiv a).symm.surjective v
  rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply, arcEquiv_symm_apply,
    summandEquiv_symm_apply, summandEquiv_symm_apply, ← rightSummand_eq]
  simp [DiagramBimodule.actRight, ArcAlgebra.single]

/-- The merge map is multiplicative on a factor: `m(x · w) = x · m(w)`. -/
theorem mulAlong_single_mul {ι κ : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq κ]
    (f : ι → κ) (i : ι) (x : DualNumber ℤ) (w : ⨂[ℤ] _ : ι, DualNumber ℤ) :
    mulAlong ℤ f (singleAlgHom (R := ℤ) (A := fun _ : ι => DualNumber ℤ) i x * w) =
      singleAlgHom (R := ℤ) (A := fun _ : κ => DualNumber ℤ) (f i) x * mulAlong ℤ f w := by
  induction w using PiTensorProduct.induction_on with
  | smul_tprod r u =>
    rw [mul_smul_comm, map_smul, map_smul, mul_smul_comm]
    congr 1
    rw [singleAlgHom_apply, singleAlgHom_apply, tprod_mul_tprod, mulAlong_tprod, mulAlong_tprod,
      tprod_mul_tprod]
    congr 1
    funext k
    simp only [Pi.mul_apply, Finset.prod_mul_distrib, MonoidHom.mulSingle_apply]
    congr 1
    rw [Finset.prod_pi_mulSingle', Pi.mulSingle_apply]
    simp [eq_comm]
  | add y z hy hz => rw [mul_add, map_add, hy, hz, map_add, mul_add]

/-- `Δ(1) · (x ⊗ 1) = Δ(1) · (1 ⊗ x)` on the two factors `p ≠ k`. -/
theorem comulPair_mul {κ : Type*} [Fintype κ] [DecidableEq κ] {p k : κ} (x : DualNumber ℤ) :
    (singleAlgHom (R := ℤ) (A := fun _ : κ => DualNumber ℤ) k DualNumber.eps +
      singleAlgHom (R := ℤ) (A := fun _ : κ => DualNumber ℤ) p DualNumber.eps) *
      singleAlgHom (R := ℤ) (A := fun _ : κ => DualNumber ℤ) p x =
    (singleAlgHom (R := ℤ) (A := fun _ : κ => DualNumber ℤ) k DualNumber.eps +
      singleAlgHom (R := ℤ) (A := fun _ : κ => DualNumber ℤ) p DualNumber.eps) *
      singleAlgHom (R := ℤ) (A := fun _ : κ => DualNumber ℤ) k x := by
  have hx : x = x.fst • (1 : DualNumber ℤ) + x.snd • DualNumber.eps := by
    ext <;> simp
  have h0 : ∀ q, singleAlgHom (R := ℤ) (A := fun _ : κ => DualNumber ℤ) q DualNumber.eps *
      singleAlgHom (R := ℤ) (A := fun _ : κ => DualNumber ℤ) q DualNumber.eps = 0 := fun q => by
    rw [← map_mul, DualNumber.eps_mul_eps, map_zero]
  rw [hx]
  simp only [map_add, map_smul, map_one, mul_add, mul_smul_comm, add_mul, h0]
  ring_nf

/-- The split map is a map of modules over a factor: `Δ(x · w) = x · Δ(w)`, where `x` acts on
the factor `f k` of the source and on either circle `k` of its preimage. -/
theorem comulAlong_single_mul {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
    [DecidableEq κ] (f : κ → ι) (σ : ι → κ) (hσ : Function.LeftInverse f σ)
    (hc : Fintype.card κ = Fintype.card ι + 1) (k : κ) (x : DualNumber ℤ)
    (w : ⨂[ℤ] _ : ι, DualNumber ℤ) :
    comulAlong ℤ f σ (singleAlgHom (R := ℤ) (A := fun _ : ι => DualNumber ℤ) (f k) x * w) =
      singleAlgHom (R := ℤ) (A := fun _ : κ => DualNumber ℤ) k x * comulAlong ℤ f σ w := by
  unfold comulAlong
  simp only [LinearMap.comp_apply, ← mul_def]
  rw [mulAlong_single_mul, ← mul_assoc]
  suffices hC : (∑ k' ∈ Finset.univ.filter fun k' => σ (f k') ≠ k',
      TensorProduct.lift (PiTensorProduct.mul.compl₁₂
        (singleAlgHom (R := ℤ) (A := fun _ : κ => DualNumber ℤ) (σ (f k'))).toLinearMap
        (singleAlgHom (R := ℤ) (A := fun _ : κ => DualNumber ℤ) k').toLinearMap)
        (comul ℤ 1)) * singleAlgHom (R := ℤ) (A := fun _ : κ => DualNumber ℤ) (σ (f k)) x =
      (∑ k' ∈ Finset.univ.filter fun k' => σ (f k') ≠ k',
      TensorProduct.lift (PiTensorProduct.mul.compl₁₂
        (singleAlgHom (R := ℤ) (A := fun _ : κ => DualNumber ℤ) (σ (f k'))).toLinearMap
        (singleAlgHom (R := ℤ) (A := fun _ : κ => DualNumber ℤ) k').toLinearMap)
        (comul ℤ 1)) * singleAlgHom (R := ℤ) (A := fun _ : κ => DualNumber ℤ) k x by
    rw [hC]; ring
  by_cases h : σ (f k) = k
  · rw [h]
  have hS : (Finset.univ.filter fun k' => σ (f k') ≠ k') = {k} := by
    have hS' : (Finset.univ.filter fun k' => σ (f k') ≠ k') =
        Finset.univ \ Finset.univ.image σ := by
      ext k'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff,
        Finset.mem_image]
      constructor
      · rintro hk ⟨j, rfl⟩
        exact hk (by rw [hσ j])
      · intro hk he
        exact hk ⟨f k', he⟩
    have hcard : (Finset.univ.filter fun k' => σ (f k') ≠ k').card = 1 := by
      rw [hS', Finset.card_sdiff_of_subset (Finset.subset_univ _),
        Finset.card_image_of_injective _ hσ.injective, Finset.card_univ, Finset.card_univ, hc]
      omega
    obtain ⟨k'', hk''⟩ := Finset.card_eq_one.1 hcard
    have hk : k ∈ Finset.univ.filter fun k' => σ (f k') ≠ k' := by simpa using h
    rw [hk''] at hk ⊢
    rw [Finset.mem_singleton.1 hk]
  rw [hS, Finset.sum_singleton, comul_one_eq, map_add, TensorProduct.lift.tmul,
    TensorProduct.lift.tmul]
  simp only [LinearMap.compl₁₂_apply, AlgHom.toLinearMap_apply, ← mul_def, map_one, one_mul,
    mul_one]
  exact comulPair_mul x

/-- The saddle map along a relation `r` between tensor factors: Khovanov's `m` or `Δ` along a
merge or split compatible with `r` (`IsSaddleMapAlong`), and `0` if there is none. -/
def saddleOf {ι κ : Type*} [Fintype ι] [Fintype κ] (r : ι → κ → Prop) :
    (⨂[ℤ] _ : ι, DualNumber ℤ) →ₗ[ℤ] ⨂[ℤ] _ : κ, DualNumber ℤ :=
  if h : ∃ g, IsSaddleMapAlong ℤ r g then h.choose else 0

theorem saddleOf_mem {ι κ : Type*} [Fintype ι] [Fintype κ] (r : ι → κ → Prop) {j : ℤ} {w}
    (hw : w ∈ tensorGrading ℤ ι j) : saddleOf r w ∈ tensorGrading ℤ κ (j - 1) := by
  unfold saddleOf
  split_ifs with h
  · rcases h.choose_spec with ⟨f, -, -, hc, he⟩ | ⟨f, σ, -, -, hc, he⟩
    · rw [he]
      convert mulAlong_mem_tensorGrading f hw using 2
      rw [hc]; push_cast; ring
    · rw [he]
      exact comulAlong_mem_tensorGrading f σ hc hw
  · simp

/-- If `r` sends the factor `i` only to `k` in a merge and comes to `k` only from `i` in a split,
the saddle map along `r` carries multiplication on `i` to multiplication on `k`. -/
theorem saddleOf_single_mul {ι κ : Type*} [Fintype ι] [Fintype κ] (r : ι → κ → Prop) (i : ι)
    (k : κ)
    (hm : ∀ i' k', Fintype.card ι = Fintype.card κ + 1 → r i' k' → i' = i → k' = k)
    (hs : ∀ i' k', Fintype.card κ = Fintype.card ι + 1 → r i' k' → k' = k → i' = i)
    (x : DualNumber ℤ) (w : ⨂[ℤ] _ : ι, DualNumber ℤ) :
    saddleOf r (singleAlgHom (R := ℤ) (A := fun _ : ι => DualNumber ℤ) i x * w) =
      singleAlgHom (R := ℤ) (A := fun _ : κ => DualNumber ℤ) k x * saddleOf r w := by
  unfold saddleOf
  split_ifs with h
  · rcases h.choose_spec with ⟨f, hr, -, hc, he⟩ | ⟨f, σ, hr, hσ, hc, he⟩
    · rw [he, mulAlong_single_mul, hm i (f i) hc (hr i) rfl]
    · rw [he, ← hs (f k) k hc (hr k) rfl, comulAlong_single_mul f σ hσ hc]
  · simp

/-- The closed circles of a flat `(1, 1)`-tangle. -/
abbrev CirclesOneOne (a : FlatTangle 1 1) : Type :=
  _root_.ConnectedComponents ↥(a.carrier \ FlatTangle.discardCircles a.carrier)

/-- The labelling of the tensor factors `Fin a.numCircles` of `F(a)` by the circles of `a`. -/
def circleLabelOneOne (a : FlatTangle 1 1) : Fin a.numCircles → CirclesOneOne a :=
  if h : Finite (CirclesOneOne a) then (Finite.equivFin (CirclesOneOne a)).symm
  else fun i => absurd i.2 (by
    have := not_finite_iff_infinite.1 h
    have h0 : a.numCircles = 0 :=
      show Nat.card (CirclesOneOne a) = 0 from Nat.card_eq_zero_of_infinite
    omega)

/-- The point `p` lies on the component of the closure `W(c)ac` (`c = (0 1)`) of the factor `i`:
on a component of `a` through an endpoint of the class `i`, or on the circle `i` of `a`. -/
def OnFactor (a : FlatTangle 1 1) : Idx a → ℝ × ℝ → Prop
  | .inl q, p => p ∈ a.carrier ∧ ∃ e, _root_.Quotient.mk _ e = q ∧
      FlatTangle.endpoint (m := 1) (n := 1) e ∈ connectedComponentIn a.carrier p
  | .inr c, p => ∃ h : p ∈ a.carrier \ FlatTangle.discardCircles a.carrier,
      _root_.ConnectedComponents.mk ⟨p, h⟩ = circleLabelOneOne a c

/-- The saddle's correspondence between the factors of `F(a)` and `F(b)` at the disc `K`: the
components meet off `int K`, and the components through the topIdx (bottom) endpoints are carried to
the components through the topIdx (bottom) endpoints. -/
def saddleRel (K : Set (ℝ × ℝ)) (a b : FlatTangle 1 1) (i : Idx a) (k : Idx b) : Prop :=
  (∃ p ∉ interior K, OnFactor a i p ∧ OnFactor b k p) ∧
  (Fintype.card (Idx a) = Fintype.card (Idx b) + 1 →
    (i = topIdx a → k = topIdx b) ∧ (i = botIdx a → k = botIdx b)) ∧
  (Fintype.card (Idx b) = Fintype.card (Idx a) + 1 →
    (k = topIdx b → i = topIdx a) ∧ (k = botIdx b → i = botIdx a))

theorem saddleOf_one {ι κ : Type*} [Fintype ι] [Fintype κ] (r : ι → κ → Prop)
    (hm : ∃ f : ι → κ, (∀ i, r i (f i)) ∧ Function.Surjective f ∧
      Fintype.card ι = Fintype.card κ + 1) :
    saddleOf r 1 = 1 := by
  obtain ⟨f, hr, hs, hc⟩ := hm
  have hex : ∃ g, IsSaddleMapAlong ℤ r g := ⟨_, Or.inl ⟨f, hr, hs, hc, rfl⟩⟩
  unfold saddleOf
  rw [dif_pos hex]
  rcases hex.choose_spec with ⟨f', -, -, -, he⟩ | ⟨f', σ, -, -, hc', -⟩
  · rw [he, PiTensorProduct.one_def, PiTensorProduct.one_def, mulAlong_tprod]
    congr 1
    funext k
    simp
  · omega

end SaddleOneOne

end SaddleMapsOneOne

end Khovanov
