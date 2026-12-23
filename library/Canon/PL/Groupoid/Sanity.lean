/-
Tests for the piecewise-linear structure groupoid and piecewise-linear manifolds.
-/
import Canon.PL.Groupoid
import Canon.Lemmas.Checks.PL.PolyhedralPieces
import Canon.Lemmas.Manifold.FlatTorus
import Canon.Lemmas.PL.AccumulatingBreakpoints
import Canon.Lemmas.PL.AffineGerm
import Canon.Lemmas.PL.Interval
import Canon.Lemmas.PL.MoebiusSign
import Canon.PL.Groupoid.Witnesses.NotPL
import Canon.PL.Groupoid.Witnesses.Segment
import Canon.PL.Groupoid.Witnesses.Slab
import Canon.PL.Groupoid.Witnesses.Zigzag
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# Tests for `PL.plGroupoid` and `PL.IsPLManifold`

Affine homeomorphisms of a normed space belong to the groupoid.  On the real line with its
identity model the kinked homeomorphism `x ↦ x + max x 0` belongs to it and is not affine, and so
does the fold `(x, y) ↦ (x, y + |x|)` of the plane; squaring on the positive reals does not belong
to it, nor does a homeomorphism of the half-line with breakpoints accumulating at the end point;
a homeomorphism of the line belongs to it exactly when, on every segment, it is affine on
the intervals of a finite subdivision; a zigzag with infinitely many corners belongs to it.  In
every finite dimension the members are the local homeomorphisms that are affine on polyhedra.  The
unit interval and a slab in three-space are piecewise-linear manifolds with boundary; the line
with the extra chart `x ↦ x ^ 3` is not piecewise linear.  The groupoid is a pseudogroup.

A charted space is a piecewise-linear manifold exactly when its coordinate changes are piecewise
linear; for charts with values in a normed space this says that every coordinate change is,
near every point, a selection among finitely many affine maps.  Model spaces, open subsets of
piecewise-linear manifolds, products of them, the open Möbius strip, the flat tori (compact and
without boundary), the unit interval and a slab in three-space are piecewise-linear manifolds,
the last two with boundary.  The line with the extra chart `x ↦ x ^ 3` is not one, although the
line with its usual chart is: being piecewise linear is a property of the atlas.  Neither is the
line with the extra chart `x ↦ x ^ 2` on the positive reals, a smooth atlas.  An affine atlas is
a piecewise-linear atlas.  The line with the extra chart `x ↦ x + max x 0` is a piecewise-linear
manifold whose atlas is not an affine atlas: this coordinate change agrees with no affine map
near `0`.  In a piecewise-linear manifold any two charts of the maximal piecewise-linear atlas
have a piecewise-linear coordinate change.  So is the line with the extra zigzag chart, whose pieces are finite in number only locally.
-/

namespace PL

namespace GroupoidSanity

open Set Filter Topology
open scoped Manifold

section Selection

/-- On the line, a function that is an affine selection near `x` takes, near `x`, only values of
finitely many affine functions: spelled out with slopes and intercepts. -/
theorem isAffineSelectionAt_real_iff {f : ℝ → ℝ} {x : ℝ} :
    IsAffineSelectionAt id f x ↔
      ∃ u ∈ 𝓝 x, ∃ A : Finset (ℝ × ℝ), ∀ y ∈ u, ∃ cd ∈ A, f y = cd.1 * y + cd.2 := by
  classical
  constructor
  · rintro ⟨u, hu, A, hA⟩
    refine ⟨u, hu, A.image fun a => (a.linear 1, a 0), fun y hy => ?_⟩
    obtain ⟨a, ha, hfa⟩ := hA y hy
    refine ⟨(a.linear 1, a 0), Finset.mem_image_of_mem _ ha, ?_⟩
    have h1 : a y = a.linear y + a 0 := by
      have := a.map_vadd (0 : ℝ) y
      simpa using this
    have h2 : a.linear y = a.linear 1 * y := by
      have := a.linear.map_smul y (1 : ℝ)
      simpa [mul_comm] using this
    simp only [id] at hfa
    rw [hfa, h1, h2]
  · rintro ⟨u, hu, A, hA⟩
    refine ⟨u, hu, A.image fun cd : ℝ × ℝ =>
      (cd.1 • (LinearMap.id : ℝ →ₗ[ℝ] ℝ)).toAffineMap + AffineMap.const ℝ ℝ cd.2, fun y hy => ?_⟩
    obtain ⟨cd, hcd, hf⟩ := hA y hy
    refine ⟨_, Finset.mem_image_of_mem _ hcd, ?_⟩
    simp [hf]

/-- A parabola is nowhere an affine selection: an affine function meets it in at most two
points, and a neighbourhood is infinite. -/
theorem not_isAffineSelectionAt_sq (x : ℝ) : ¬ IsAffineSelectionAt id (fun y : ℝ => y ^ 2) x := by
  rw [isAffineSelectionAt_real_iff]
  rintro ⟨u, hu, A, hA⟩
  have hfin : ∀ cd : ℝ × ℝ, {y : ℝ | y ^ 2 = cd.1 * y + cd.2}.Finite := by
    intro cd
    by_cases h : ∃ y₁, y₁ ^ 2 = cd.1 * y₁ + cd.2
    · obtain ⟨y₁, hy₁⟩ := h
      refine (Set.toFinite {y₁, cd.1 - y₁}).subset fun y hy => ?_
      change y ^ 2 = cd.1 * y + cd.2 at hy
      by_cases hyy : y = y₁
      · simp [hyy]
      · right
        have h3 : (y - y₁) * (y + y₁ - cd.1) = 0 := by ring_nf; linarith
        rcases mul_eq_zero.mp h3 with h4 | h4
        · exact absurd (sub_eq_zero.mp h4) hyy
        · simp only [mem_singleton_iff]; linarith
    · convert Set.finite_empty
      ext y
      simp only [mem_empty_iff_false, iff_false]
      exact fun hy => h ⟨y, hy⟩
  have hsub : u ⊆ ⋃ cd ∈ A, {y : ℝ | y ^ 2 = cd.1 * y + cd.2} := by
    intro y hy
    obtain ⟨cd, hcd, hf⟩ := hA y hy
    exact mem_biUnion hcd hf
  exact (infinite_of_mem_nhds x hu) ((A.finite_toSet.biUnion fun cd _ => hfin cd).subset hsub)

end Selection

section Members

/-- For the identity model of a normed space, membership in the piecewise-linear groupoid reads
without coordinates: the map and its inverse are local selections among finitely many affine
maps. -/
theorem mem_plGroupoid_self_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {e : OpenPartialHomeomorph E E} :
    e ∈ plGroupoid 𝓘(ℝ, E) ↔ (∀ x ∈ e.source, IsAffineSelectionAt id e x) ∧
      ∀ x ∈ e.target, IsAffineSelectionAt id e.symm x :=
  Iff.rfl

/-- **The usual notion, in every dimension**: a local homeomorphism of a finite-dimensional space
belongs to the piecewise-linear groupoid exactly when near every point it and its inverse are affine
on each of finitely many convex polyhedra that cover a neighbourhood. -/
theorem mem_plGroupoid_iff_isPolyhedralAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {e : OpenPartialHomeomorph E E} :
    e ∈ plGroupoid 𝓘(ℝ, E) ↔ (∀ x ∈ e.source, Checks.IsPolyhedralAt e x) ∧
      ∀ x ∈ e.target, Checks.IsPolyhedralAt e.symm x :=
  Checks.mem_plGroupoid_iff_isPolyhedralAt

/-- A homeomorphism of a normed space that is affine, with affine inverse, belongs to the
piecewise-linear groupoid. -/
theorem affine_mem_plGroupoid {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (φ : E ≃ₜ E) (a b : E →ᵃ[ℝ] E) (ha : ∀ x, φ x = a x) (hb : ∀ x, φ.symm x = b x) :
    φ.toOpenPartialHomeomorph ∈ plGroupoid 𝓘(ℝ, E) := by
  refine ⟨fun x _ => ?_, fun x _ => ?_⟩
  · exact isAffineSelectionAt_of_eventually_eq_affine a (Eventually.of_forall fun y => by simp [ha])
  · exact isAffineSelectionAt_of_eventually_eq_affine b (Eventually.of_forall fun y => by simp [hb])

/-- Translations of a normed space belong to the piecewise-linear groupoid. -/
theorem addRight_mem_plGroupoid {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (c : E) :
    (Homeomorph.addRight c).toOpenPartialHomeomorph ∈ plGroupoid 𝓘(ℝ, E) :=
  affine_mem_plGroupoid (Homeomorph.addRight c)
    (AffineMap.id ℝ E + AffineMap.const ℝ E c) (AffineMap.id ℝ E + AffineMap.const ℝ E (-c))
    (fun x => by simp) (fun x => rfl)

/-- The translation by `1` of the line belongs to the piecewise-linear groupoid: the pieces are
affine, not linear. -/
theorem addRight_one_mem_plGroupoid :
    (Homeomorph.addRight (1 : ℝ)).toOpenPartialHomeomorph ∈ plGroupoid 𝓘(ℝ, ℝ) :=
  addRight_mem_plGroupoid 1

/-- The kinked homeomorphism `x ↦ x + max x 0` of the line: the identity on the negative reals
and doubling on the positive reals. -/
noncomputable def kink : ℝ ≃ₜ ℝ where
  toFun x := x + max x 0
  invFun y := y - max y 0 / 2
  left_inv x := by
    rcases le_total x 0 with h | h
    · simp [max_eq_right h]
    · have h2 : 0 ≤ x + x := by linarith
      simp only [max_eq_left h, max_eq_left h2]; ring
  right_inv y := by
    rcases le_total y 0 with h | h
    · simp [max_eq_right h]
    · have h2 : 0 ≤ y - y / 2 := by linarith
      simp only [max_eq_left h, max_eq_left h2]; ring
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- The kinked homeomorphism belongs to the piecewise-linear groupoid of the line: two affine
pieces suffice, for the map and for its inverse. -/
theorem kink_mem_plGroupoid : kink.toOpenPartialHomeomorph ∈ plGroupoid 𝓘(ℝ, ℝ) := by
  refine ⟨fun x _ => ?_, fun x _ => ?_⟩
  · refine isAffineSelectionAt_real_iff.mpr ⟨univ, univ_mem, {(1, 0), (2, 0)}, fun y _ => ?_⟩
    rcases le_total y 0 with h | h
    · exact ⟨(1, 0), by simp, by simp [kink, max_eq_right h]⟩
    · exact ⟨(2, 0), by simp, by simp [kink, max_eq_left h]; ring⟩
  · refine isAffineSelectionAt_real_iff.mpr ⟨univ, univ_mem, {(1, 0), (1 / 2, 0)}, fun y _ => ?_⟩
    rcases le_total y 0 with h | h
    · exact ⟨(1, 0), by simp, by simp [kink, max_eq_right h]⟩
    · exact ⟨(1 / 2, 0), by simp, by simp [kink, max_eq_left h]; ring⟩

/-- The kinked homeomorphism is not an affine map: the groupoid is larger than the affine group. -/
theorem kink_not_affine : ¬ ∃ a : ℝ →ᵃ[ℝ] ℝ, ∀ x, kink x = a x := by
  rintro ⟨a, ha⟩
  have h0 : a 0 = 0 := by rw [← ha]; simp [kink]
  have h1 : a 1 = 2 := by rw [← ha]; simp [kink]; norm_num
  have hm : a (-1) = -1 := by rw [← ha]; simp [kink]
  have := a.apply_lineMap (-1 : ℝ) 1 (1 / 2 : ℝ)
  rw [h1, hm] at this
  norm_num [AffineMap.lineMap_apply] at this
  rw [h0] at this
  norm_num at this

/-- The fold `(x, y) ↦ (x, y + |x|)` of the plane: a shear to the right of the line `x = 0` and
the opposite shear to the left of it. -/
noncomputable def fold : ℝ × ℝ ≃ₜ ℝ × ℝ where
  toFun p := (p.1, p.2 + |p.1|)
  invFun p := (p.1, p.2 - |p.1|)
  left_inv p := by simp
  right_inv p := by simp
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- The shear `(x, y) ↦ (x, y + c * x)` of the plane, as an affine map. -/
noncomputable def shear (c : ℝ) : ℝ × ℝ →ᵃ[ℝ] ℝ × ℝ :=
  ((LinearMap.fst ℝ ℝ ℝ).prod (LinearMap.snd ℝ ℝ ℝ + c • LinearMap.fst ℝ ℝ ℝ)).toAffineMap

/-- The shear with coefficient `c` sends `(x, y)` to `(x, y + c * x)`. -/
theorem shear_apply (c : ℝ) (p : ℝ × ℝ) : shear c p = (p.1, p.2 + c * p.1) := by
  simp [shear]

/-- In dimension two the piecewise-linear groupoid has members that are not affine: the fold of
the plane belongs to it, a selection between two shears, and it is not an affine map. -/
theorem fold_mem_plGroupoid :
    fold.toOpenPartialHomeomorph ∈ plGroupoid 𝓘(ℝ, ℝ × ℝ) ∧
      ¬ ∃ a : ℝ × ℝ →ᵃ[ℝ] ℝ × ℝ, ∀ p, fold p = a p := by
  classical
  refine ⟨⟨fun x _ => ?_, fun x _ => ?_⟩, ?_⟩
  · refine ⟨univ, univ_mem, {shear 1, shear (-1)}, fun p _ => ?_⟩
    rcases le_total 0 p.1 with h | h
    · exact ⟨shear 1, by simp, by simp [fold, shear_apply, abs_of_nonneg h]⟩
    · exact ⟨shear (-1), by simp, by simp [fold, shear_apply, abs_of_nonpos h]⟩
  · refine ⟨univ, univ_mem, {shear 1, shear (-1)}, fun p _ => ?_⟩
    rcases le_total 0 p.1 with h | h
    · exact ⟨shear (-1), by simp, by simp [fold, shear_apply, abs_of_nonneg h]; ring⟩
    · exact ⟨shear 1, by simp, by simp [fold, shear_apply, abs_of_nonpos h]⟩
  · rintro ⟨a, ha⟩
    have h0 : a (0, 0) = (0, 0) := by rw [← ha]; simp [fold]
    have h1 : a (1, 0) = (1, 1) := by rw [← ha]; simp [fold]
    have hm : a (-1, 0) = (-1, 1) := by rw [← ha]; simp [fold]
    have := a.apply_lineMap ((-1, 0) : ℝ × ℝ) (1, 0) (1 / 2 : ℝ)
    rw [h1, hm] at this
    have h2 : AffineMap.lineMap ((-1, 0) : ℝ × ℝ) (1, 0) (1 / 2 : ℝ) = (0, 0) := by
      simp [AffineMap.lineMap_apply]; norm_num
    rw [h2, h0] at this
    have h3 := congrArg Prod.snd this
    simp [AffineMap.lineMap_apply] at h3

/-- Squaring, as a local homeomorphism of the line defined on the positive reals, with inverse
the square root. -/
noncomputable def sqHomeo : OpenPartialHomeomorph ℝ ℝ where
  toFun x := x ^ 2
  invFun := Real.sqrt
  source := Ioi 0
  target := Ioi 0
  map_source' _ hx := mem_Ioi.mpr (pow_pos (mem_Ioi.mp hx) 2)
  map_target' _ hy := mem_Ioi.mpr (Real.sqrt_pos.mpr (mem_Ioi.mp hy))
  left_inv' _ hx := Real.sqrt_sq (le_of_lt (mem_Ioi.mp hx))
  right_inv' _ hy := Real.sq_sqrt (le_of_lt (mem_Ioi.mp hy))
  open_source := isOpen_Ioi
  open_target := isOpen_Ioi
  continuousOn_toFun := (continuous_pow 2).continuousOn
  continuousOn_invFun := Real.continuous_sqrt.continuousOn

/-- Squaring on the positive reals is a smooth local homeomorphism that does not belong to the
piecewise-linear groupoid. -/
theorem sqHomeo_notMem_plGroupoid : sqHomeo ∉ plGroupoid 𝓘(ℝ, ℝ) := by
  intro hmem
  obtain ⟨h, -⟩ := mem_plGroupoid_self_iff.mp hmem
  exact not_isAffineSelectionAt_sq 1 (h 1 (mem_Ioi.mpr one_pos))

end Members

section Manifolds

/-- Pieces may not accumulate at the boundary: the homeomorphism of the half-line with
breakpoints at the powers `2⁻ⁿ` is piecewise linear at every positive point, but not at the end
point, so it does not belong to the groupoid. -/
theorem accumHalfLine_notMem_plGroupoid :
    accumHalfLine.toOpenPartialHomeomorph ∉ plGroupoid (𝓡∂ 1) := by
  classical
  rintro ⟨h, -⟩
  obtain ⟨u, hu, A, hA⟩ := h ⟨0, le_rfl⟩ (mem_univ _)
  let ι : ℝ → EuclideanHalfSpace 1 := fun t =>
    ⟨WithLp.toLp 2 fun _ => max t 0, le_max_right t 0⟩
  have hι : Continuous ι := by fun_prop
  have h0 : ι 0 = ⟨0, le_rfl⟩ := by apply Subtype.ext; ext i; simp [ι]
  let c : ℝ → EuclideanSpace ℝ (Fin 1) := fun t => WithLp.toLp 2 fun _ => t
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp ((hι.tendsto' 0 _ h0) hu)
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (show (0:ℝ) < ε/2 by linarith)
    (show (1:ℝ)/2 < 1 by norm_num)
  -- each piece contributes its intercept
  have hcover : ∀ n, N ≤ n → ∃ a ∈ A, a (c 0) 0 = -((1:ℝ)/2)^(n+1) / 2 := by
    intro n hn
    set b := ((1:ℝ)/2)^(n+1) with hb
    have hbpos : 0 < b := by positivity
    have hbε : b < ε/2 := lt_of_le_of_lt
      (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)) hN
    have hsub : Icc b (3/2*b) ⊆ ⋃ a ∈ A, {y | (a (c y)) 0 = 3/2*y - b/2} := by
      intro y hy
      have hy0 : 0 ≤ y := hbpos.le.trans hy.1
      obtain ⟨a, ha, hfa⟩ := hA (ι y) (hball (by
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hy0]; linarith [hy.2]))
      refine mem_iUnion₂.mpr ⟨a, ha, ?_⟩
      have := congrArg (fun v : EuclideanSpace ℝ (Fin 1) => v 0) hfa
      simp [accumHalfLine, ι, c, max_eq_left hy0, accum_apply, accumFun_of_mem hy.1 hy.2,
        modelWithCornersEuclideanHalfSpace] at this ⊢
      simp [hb, ← this]
    obtain ⟨a, ha, hinf⟩ : ∃ a ∈ A, ({y | (a (c y)) 0 = 3/2*y - b/2}).Infinite := by
      by_contra hcon
      push Not at hcon
      exact (Icc_infinite (by linarith : b < 3/2*b))
        ((A.finite_toSet.biUnion hcon).subset hsub)
    refine ⟨a, ha, ?_⟩
    obtain ⟨s, hs⟩ := hinf.nonempty
    obtain ⟨t, ht, hts⟩ := hinf.exists_notMem_finite (finite_singleton s)
    have hlin : ∀ y, (a (c y)) 0 = (a.linear (c 1)) 0 * y + (a (c 0)) 0 := by
      intro y
      have h1 : c y = y • c 1 +ᵥ c 0 := by
        ext i; simp [c, vadd_eq_add]
      rw [h1, a.map_vadd, a.linear.map_smul]
      simp [vadd_eq_add, mul_comm]
    change _ = _ at hs ht
    rw [hlin] at hs ht
    have hm : (a.linear (c 1)) 0 = 3/2 := by
      have : ((a.linear (c 1)) 0 - 3/2) * (t - s) = 0 := by linarith
      rcases mul_eq_zero.mp this with h' | h'
      · linarith
      · exact absurd (by linarith : t = s) hts
    rw [hm] at hs
    linarith
  choose a ha hval using fun n : ℕ => hcover (N + n) (Nat.le_add_right _ _)
  have hinj : Function.Injective a := fun m k hmk => by
    have h1 := hval m
    rw [hmk, hval k] at h1
    have := pow_right_injective₀ (show (0:ℝ) < 1/2 by norm_num) (show (1:ℝ)/2 ≠ 1 by norm_num)
      (show ((1:ℝ)/2)^(N+k+1) = (1/2)^(N+m+1) by linarith)
    omega
  exact infinite_range_of_injective hinj (A.finite_toSet.subset (range_subset_iff.mpr ha))

/-- Every open subset of the closed half-space of dimension three is a piecewise-linear
three-manifold with boundary. -/
theorem hasGroupoid_opens_halfSpace (U : TopologicalSpace.Opens (EuclideanHalfSpace 3)) :
    HasGroupoid U (plGroupoid (𝓡∂ 3)) :=
  inferInstance

/-- The unit interval with Mathlib's two charts `z ↦ z` and `z ↦ 1 - z` into the half-line is a
piecewise-linear one-manifold with boundary. -/
theorem hasGroupoid_unitInterval : HasGroupoid (Icc (0 : ℝ) 1) (plGroupoid (𝓡∂ 1)) :=
  hasGroupoid_Icc

/-- A charted space all of whose coordinate changes are local affine selections is a
piecewise-linear manifold: nothing has to be checked for the inverses separately. -/
theorem hasGroupoid_of_forall_isAffineSelectionAt {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H] {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] (I : ModelWithCorners ℝ E H)
    (h : ∀ e ∈ atlas H M, ∀ e' ∈ atlas H M, ∀ p ∈ (e.symm ≫ₕ e').source,
      IsAffineSelectionAt I (I ∘ (e.symm ≫ₕ e')) p) :
    HasGroupoid M (plGroupoid I) :=
  hasGroupoid_plGroupoid_of_forall I h

/-- The line `CubeLine`, charted by the identity and by the cubing map `x ↦ x ^ 3`, is not a
piecewise-linear manifold. -/
theorem not_hasGroupoid_line_cube : ¬ HasGroupoid CubeLine (plGroupoid 𝓘(ℝ, ℝ)) :=
  not_hasGroupoid_cubeLine

/-- The slab `0 ≤ x₀ ≤ 1` of Euclidean three-space, charted over the closed half-space by the
inclusion near one face and an affine reflection near the other, is a piecewise-linear
three-manifold with boundary. -/
theorem hasGroupoid_slab_halfSpace : HasGroupoid slab (plGroupoid (𝓡∂ 3)) :=
  hasGroupoid_slab

/-- The boundary of the slab is the union of its two faces. -/
theorem boundary_slab_eq : (𝓡∂ 3).boundary slab = {p : slab | p.1 0 = 0 ∨ p.1 0 = 1} :=
  boundary_slab

end Manifolds

section Line

/-- Near every point, a homeomorphism of the line that is affine on the intervals of finite
subdivisions is given by two affine functions, one on each side. -/
theorem exists_two_pieces {φ : ℝ → ℝ}
    (H : ∀ a b : ℝ, ∃ T : Finset ℝ, ∀ u v : ℝ, a ≤ u → u ≤ v → v ≤ b →
      (∀ t ∈ T, t ∉ Ioo u v) → ∃ α : ℝ →ᵃ[ℝ] ℝ, ∀ y ∈ Icc u v, φ y = α y) (x : ℝ) :
    ∃ δ > 0, ∃ α₁ α₂ : ℝ →ᵃ[ℝ] ℝ, (∀ y ∈ Icc (x - δ) x, φ y = α₁ y) ∧
      ∀ y ∈ Icc x (x + δ), φ y = α₂ y := by
  classical
  obtain ⟨T, hT⟩ := H (x - 1) (x + 1)
  have hopen : IsOpen ((T.erase x : Finset ℝ) : Set ℝ)ᶜ :=
    (T.erase x).finite_toSet.isClosed.isOpen_compl
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hopen x (by simp)
  have hfree : ∀ t ∈ T, t ≠ x → ε ≤ |t - x| := by
    intro t ht hne
    by_contra hlt
    have : t ∈ Metric.ball x ε := by
      rw [Metric.mem_ball, Real.dist_eq]
      exact not_le.mp hlt
    exact hball this (by simp [ht, hne])
  have hδ : 0 < min ε 1 := lt_min hε one_pos
  have hδε : min ε 1 ≤ ε := min_le_left _ _
  have hδ1 : min ε 1 ≤ 1 := min_le_right _ _
  obtain ⟨α₁, h₁⟩ := hT (x - min ε 1) x (by linarith) (by linarith) (by linarith)
    (fun t ht htI => by
      have := hfree t ht htI.2.ne
      rw [abs_of_neg (by linarith [htI.2])] at this
      linarith [htI.1])
  obtain ⟨α₂, h₂⟩ := hT x (x + min ε 1) (by linarith) (by linarith) (by linarith)
    (fun t ht htI => by
      have := hfree t ht htI.1.ne'
      rw [abs_of_pos (by linarith [htI.1])] at this
      linarith [htI.2])
  exact ⟨min ε 1, hδ, α₁, α₂, h₁, h₂⟩

/-- On the line the groupoid gives back the classical notion: a homeomorphism of the line belongs
to the piecewise-linear groupoid exactly when, on every segment, it is affine on the intervals of
a finite subdivision. -/
theorem homeomorph_mem_plGroupoid_iff_subdivision (φ : ℝ ≃ₜ ℝ) :
    φ.toOpenPartialHomeomorph ∈ plGroupoid 𝓘(ℝ, ℝ) ↔
      ∀ a b : ℝ, ∃ T : Finset ℝ, ∀ u v : ℝ, a ≤ u → u ≤ v → v ≤ b →
        (∀ t ∈ T, t ∉ Ioo u v) → ∃ α : ℝ →ᵃ[ℝ] ℝ, ∀ y ∈ Icc u v, φ y = α y := by
  classical
  constructor
  · rintro ⟨h, -⟩ a b
    by_cases hab : a ≤ b
    · have hsel : ∀ p : Icc a b,
          IsAffineSelectionAt (Subtype.val : Icc a b → ℝ) (fun y : Icc a b => φ y) p := by
        intro p
        obtain ⟨U, hU, A, hA⟩ := h p.1 (mem_univ _)
        exact ⟨Subtype.val ⁻¹' U, continuous_subtype_val.continuousAt hU, A, fun y hy => hA y hy⟩
      obtain ⟨T, hT⟩ := exists_subdivision_of_isAffineSelectionAt
        (φ.continuous.comp continuous_subtype_val) hsel
      refine ⟨T, fun u v hau huv hvb hfree => ?_⟩
      obtain ⟨α, hα⟩ := hT ⟨u, hau, huv.trans hvb⟩ ⟨v, hau.trans huv, hvb⟩ huv hfree
      exact ⟨α, fun y hy => hα ⟨y, hau.trans hy.1, hy.2.trans hvb⟩ hy.1 hy.2⟩
    · exact ⟨∅, fun u v hau huv hvb _ => absurd (hau.trans (huv.trans hvb)) hab⟩
  · intro H
    refine ⟨fun x _ => ?_, fun y _ => ?_⟩
    · obtain ⟨δ, hδ, α₁, α₂, h₁, h₂⟩ := exists_two_pieces H x
      refine ⟨Ioo (x - δ) (x + δ), Ioo_mem_nhds (by linarith) (by linarith), {α₁, α₂},
        fun z hz => ?_⟩
      rcases le_total z x with hzx | hzx
      · exact ⟨α₁, by simp, h₁ z ⟨hz.1.le, hzx⟩⟩
      · exact ⟨α₂, by simp, h₂ z ⟨hzx, hz.2.le⟩⟩
    · -- the inverse: invert the two affine pieces around the preimage of `y`
      set x := φ.symm y with hx
      obtain ⟨δ, hδ, α₁, α₂, h₁, h₂⟩ := exists_two_pieces H x
      have hc₁ : α₁.linear 1 ≠ 0 := by
        intro h0
        have e1 := h₁ (x - δ) ⟨le_refl _, by linarith⟩
        have e2 := h₁ x ⟨by linarith, le_refl _⟩
        rw [affine_apply_real α₁, h0] at e1 e2
        have : φ (x - δ) = φ x := by rw [e1, e2]; ring
        have := φ.injective this
        linarith
      have hc₂ : α₂.linear 1 ≠ 0 := by
        intro h0
        have e1 := h₂ (x + δ) ⟨by linarith, le_refl _⟩
        have e2 := h₂ x ⟨le_refl _, by linarith⟩
        rw [affine_apply_real α₂, h0] at e1 e2
        have : φ (x + δ) = φ x := by rw [e1, e2]; ring
        have := φ.injective this
        linarith
      refine isAffineSelectionAt_real_iff.mpr ⟨φ '' Ioo (x - δ) (x + δ), ?_,
        {((α₁.linear 1)⁻¹, -(α₁ 0) / α₁.linear 1), ((α₂.linear 1)⁻¹, -(α₂ 0) / α₂.linear 1)},
        ?_⟩
      · refine (φ.isOpenMap _ isOpen_Ioo).mem_nhds ⟨x, ⟨by linarith, by linarith⟩, ?_⟩
        simp [hx]
      · rintro z ⟨w, hw, rfl⟩
        rcases le_total w x with hwx | hwx
        · refine ⟨((α₁.linear 1)⁻¹, -(α₁ 0) / α₁.linear 1), by simp, ?_⟩
          have e := h₁ w ⟨hw.1.le, hwx⟩
          rw [affine_apply_real α₁] at e
          have hsymm : (𝓘(ℝ, ℝ) ∘ φ.toOpenPartialHomeomorph.symm) (φ w) = w := by simp
          rw [hsymm, e]
          field_simp
          ring
        · refine ⟨((α₂.linear 1)⁻¹, -(α₂ 0) / α₂.linear 1), by simp, ?_⟩
          have e := h₂ w ⟨hwx, hw.2.le⟩
          rw [affine_apply_real α₂] at e
          have hsymm : (𝓘(ℝ, ℝ) ∘ φ.toOpenPartialHomeomorph.symm) (φ w) = w := by simp
          rw [hsymm, e]
          field_simp
          ring

/-- The zigzag homeomorphism `x ↦ x + |x - round x| / 2` of the line, with a corner at every
half-integer, belongs to the groupoid, although no finite set of affine functions gives all its
values: the pieces are finite in number only locally. -/
theorem zigzag_mem_plGroupoid :
    zigzag.toOpenPartialHomeomorph ∈ plGroupoid 𝓘(ℝ, ℝ) ∧
      ¬ ∃ A : Finset (ℝ →ᵃ[ℝ] ℝ), ∀ x : ℝ, ∃ α ∈ A, zigzag x = α x :=
  ⟨(homeomorph_mem_plGroupoid_iff_subdivision zigzag).mpr exists_subdivision_zigzag,
    not_exists_finset_affine_zigzag⟩

end Line

section Pseudogroup

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]

/-- The piecewise-linear local homeomorphisms form a pseudogroup: they are closed under
restriction to open sets, composition and inversion, and membership is a local property. -/
theorem pseudogroup_plGroupoid (I : ModelWithCorners ℝ E H) :
    (∀ e ∈ plGroupoid I, ∀ s : Set H, IsOpen s → e.restr s ∈ plGroupoid I) ∧
      (∀ e ∈ plGroupoid I, ∀ e' ∈ plGroupoid I, e ≫ₕ e' ∈ plGroupoid I) ∧
      (∀ e ∈ plGroupoid I, e.symm ∈ plGroupoid I) ∧
      ∀ e : OpenPartialHomeomorph H H,
        (∀ x ∈ e.source, ∃ s, IsOpen s ∧ x ∈ s ∧ e.restr s ∈ plGroupoid I) → e ∈ plGroupoid I :=
  ⟨fun _ he _ hs => closedUnderRestriction' he hs, fun _ he _ he' => (plGroupoid I).trans he he',
    fun _ he => (plGroupoid I).symm he, fun _ he => (plGroupoid I).locality he⟩

end Pseudogroup

end GroupoidSanity


namespace ManifoldSanity

open Set Filter Topology
open scoped Manifold

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- A charted space is a piecewise-linear manifold exactly when the coordinate change between
any two charts of its atlas belongs to the piecewise-linear groupoid. -/
theorem isPLManifold_iff_forall_mem (I : ModelWithCorners ℝ E H) :
    IsPLManifold I M ↔
      ∀ e ∈ atlas H M, ∀ e' ∈ atlas H M, e.symm ≫ₕ e' ∈ plGroupoid I :=
  ⟨fun h _ he _ he' => h.compatible he he', fun h => { compatible := fun he he' => h _ he _ he' }⟩

/-- Being a piecewise-linear manifold is Mathlib's `HasGroupoid` for the piecewise-linear
groupoid. -/
theorem isPLManifold_iff_hasGroupoid (I : ModelWithCorners ℝ E H) :
    IsPLManifold I M ↔ HasGroupoid M (plGroupoid I) :=
  ⟨fun h => h.toHasGroupoid, fun h => { h with }⟩

/-- A charted space all of whose coordinate changes are local selections among finitely many
affine maps is a piecewise-linear manifold: nothing has to be checked for the inverses
separately. -/
theorem isPLManifold_of_forall_isAffineSelectionAt (I : ModelWithCorners ℝ E H)
    (h : ∀ e ∈ atlas H M, ∀ e' ∈ atlas H M, ∀ p ∈ (e.symm ≫ₕ e').source,
      IsAffineSelectionAt I (I ∘ (e.symm ≫ₕ e')) p) :
    IsPLManifold I M :=
  { hasGroupoid_plGroupoid_of_forall I h with }

/-- For charts with values in a normed space, the case of the sources: a charted space is a
piecewise-linear manifold exactly when every coordinate change is, near every point of its
domain, a selection among finitely many affine maps. -/
theorem isPLManifold_self_iff {N : Type*} [TopologicalSpace N] [ChartedSpace E N] :
    IsPLManifold 𝓘(ℝ, E) N ↔
      ∀ e ∈ atlas E N, ∀ e' ∈ atlas E N, ∀ p ∈ (e.symm ≫ₕ e').source,
        IsAffineSelectionAt id (e.symm ≫ₕ e') p :=
  ⟨fun h _ he _ he' p hp => (h.compatible he he').1 p hp,
    fun h => isPLManifold_of_forall_isAffineSelectionAt 𝓘(ℝ, E) h⟩

/-- **The usual notion, in every dimension**: a space with charts in a finite-dimensional space is a
piecewise-linear manifold exactly when near every point each coordinate change is affine on each of
finitely many convex polyhedra that cover a neighbourhood. -/
theorem isPLManifold_iff_isPolyhedralAt [FiniteDimensional ℝ E] {N : Type*} [TopologicalSpace N]
    [ChartedSpace E N] :
    IsPLManifold 𝓘(ℝ, E) N ↔
      ∀ e ∈ atlas E N, ∀ e' ∈ atlas E N, ∀ p ∈ (e.symm ≫ₕ e').source,
        Checks.IsPolyhedralAt (e.symm ≫ₕ e') p :=
  Checks.isPLManifold_iff_isPolyhedralAt

/-- An affine atlas is a piecewise-linear atlas: a charted space whose coordinate changes agree,
near every point of their domains, with one affine map of the model vector space is a
piecewise-linear manifold.  The line `KinkLine` below shows that the converse fails. -/
theorem isPLManifold_of_forall_eventually_eq_affine (I : ModelWithCorners ℝ E H)
    (h : ∀ e ∈ atlas H M, ∀ e' ∈ atlas H M, ∀ p ∈ (e.symm ≫ₕ e').source,
      ∃ a : E →ᵃ[ℝ] E, ∀ᶠ y in 𝓝 p, I ((e.symm ≫ₕ e') y) = a (I y)) :
    IsPLManifold I M := by
  refine isPLManifold_of_forall_isAffineSelectionAt I fun e he e' he' p hp => ?_
  obtain ⟨a, ha⟩ := h e he e' he' p hp
  exact isAffineSelectionAt_of_eventually_eq_affine a ha

/-- Every model space is a piecewise-linear manifold. -/
theorem isPLManifold_model (I : ModelWithCorners ℝ E H) : IsPLManifold I H :=
  { hasGroupoid_model_space H (plGroupoid I) with }

/-- An open subset of a piecewise-linear manifold is a piecewise-linear manifold. -/
theorem isPLManifold_opens (I : ModelWithCorners ℝ E H) [IsPLManifold I M]
    (U : TopologicalSpace.Opens M) : IsPLManifold I U :=
  { (inferInstance : HasGroupoid U (plGroupoid I)) with }

/-- In a piecewise-linear manifold the coordinate change between any two charts of the maximal
piecewise-linear atlas is piecewise linear: compatible charts may be added to the atlas. -/
theorem mem_plGroupoid_of_mem_maximalAtlas (I : ModelWithCorners ℝ E H) [IsPLManifold I M]
    {e e' : OpenPartialHomeomorph M H} (he : e ∈ (plGroupoid I).maximalAtlas M)
    (he' : e' ∈ (plGroupoid I).maximalAtlas M) : e.symm ≫ₕ e' ∈ plGroupoid I :=
  (plGroupoid I).compatible_of_mem_maximalAtlas he he'

/-- The product of two piecewise-linear manifolds is a piecewise-linear manifold, modelled on the
product of the two models. -/
theorem isPLManifold_prod {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*}
    [TopologicalSpace H'] {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
    (I : ModelWithCorners ℝ E H) (J : ModelWithCorners ℝ E' H') [IsPLManifold I M]
    [IsPLManifold J N] : IsPLManifold (I.prod J) (M × N) :=
  { hasGroupoid_prod I J M N with }

end General

section Examples

/-- Euclidean space of any dimension is a piecewise-linear manifold. -/
theorem isPLManifold_euclideanSpace (n : ℕ) : IsPLManifold (𝓡 n) (EuclideanSpace ℝ (Fin n)) :=
  isPLManifold_model _

/-- The closed half-space of dimension three is a piecewise-linear three-manifold with
boundary. -/
theorem isPLManifold_halfSpace_three : IsPLManifold (𝓡∂ 3) (EuclideanHalfSpace 3) :=
  isPLManifold_model _

/-- The unit interval with Mathlib's two charts `z ↦ z` and `z ↦ 1 - z` into the half-line is a
piecewise-linear one-manifold with boundary. -/
theorem isPLManifold_unitInterval : IsPLManifold (𝓡∂ 1) (Icc (0 : ℝ) 1) :=
  { hasGroupoid_Icc with }

/-- The slab `0 ≤ x₀ ≤ 1` of Euclidean three-space, charted over the closed half-space by the
inclusion near one face and an affine reflection near the other, is a piecewise-linear
three-manifold with boundary, and its boundary is the union of its two faces. -/
theorem isPLManifold_slab :
    IsPLManifold (𝓡∂ 3) slab ∧ (𝓡∂ 3).boundary slab = {p : slab | p.1 0 = 0 ∨ p.1 0 = 1} :=
  ⟨{ hasGroupoid_slab with }, boundary_slab⟩

/-- The open Möbius strip, glued from two charts by a translation and a glide reflection, is a
piecewise-linear surface. -/
theorem isPLManifold_moebiusStrip : IsPLManifold 𝓘(ℝ, ℝ × ℝ) Manifold.MoebiusStrip :=
  { hasGroupoid_moebiusStrip with }

/-- The flat torus `ℝᵈ / ℤᵈ`, charted by the local sections of the covering projection, is a
compact Hausdorff piecewise-linear manifold without boundary: its coordinate changes are
translations near every point, an affine atlas. -/
theorem isPLManifold_flatTorus (d : ℕ) :
    IsPLManifold (𝓡 d) (Manifold.FlatTorus d) ∧ CompactSpace (Manifold.FlatTorus d) ∧
      T2Space (Manifold.FlatTorus d) := by
  refine ⟨isPLManifold_of_forall_eventually_eq_affine (𝓡 d) ?_, inferInstance, inferInstance⟩
  rintro e ⟨x, rfl⟩ e' ⟨y, rfl⟩ p hp
  rw [OpenPartialHomeomorph.trans_source] at hp
  change p ∈ (chartAt (EuclideanSpace ℝ (Fin d)) x).symm.source ∩
    (chartAt (EuclideanSpace ℝ (Fin d)) x).symm ⁻¹' (chartAt (EuclideanSpace ℝ (Fin d)) y).source
    at hp
  have hsymm : ∀ z, (chartAt (EuclideanSpace ℝ (Fin d)) x).symm z = Manifold.FlatTorus.proj z :=
    fun z => by simpa using Manifold.FlatTorus.extChartAt_symm_apply x z
  have hy : Manifold.FlatTorus.proj p ∈ (extChartAt (𝓡 d) y).source := by
    have := hp.2
    rw [mem_preimage, hsymm] at this
    simpa using this
  refine ⟨AffineMap.id ℝ _ +
    AffineMap.const ℝ _ (extChartAt (𝓡 d) y (Manifold.FlatTorus.proj p) - p), ?_⟩
  filter_upwards [Manifold.FlatTorus.eventually_extChartAt_proj y hy] with w hw
  change chartAt (EuclideanSpace ℝ (Fin d)) y ((chartAt (EuclideanSpace ℝ (Fin d)) x).symm w) = _
  rw [hsymm]
  simpa using hw

/-- The line `CubeLine`, charted by the identity and by the cubing map `x ↦ x ^ 3`, is a
topological manifold that is not a piecewise-linear manifold. -/
theorem not_isPLManifold_cubeLine : ¬ IsPLManifold 𝓘(ℝ, ℝ) CubeLine :=
  fun h => not_hasGroupoid_cubeLine h.toHasGroupoid

/-- The real line with its usual chart is a piecewise-linear manifold, while the same space with
the cubing map added to the atlas is not: being piecewise linear is a property of the atlas. -/
theorem isPLManifold_real_and_not_cubeLine :
    IsPLManifold 𝓘(ℝ, ℝ) ℝ ∧ ¬ IsPLManifold 𝓘(ℝ, ℝ) CubeLine :=
  ⟨isPLManifold_model _, not_isPLManifold_cubeLine⟩

/-- Squaring on the positive reals, a local homeomorphism of the line with inverse the square
root. -/
noncomputable def squareChart : OpenPartialHomeomorph ℝ ℝ where
  toFun x := x ^ 2
  invFun := Real.sqrt
  source := Ioi 0
  target := Ioi 0
  map_source' _ hx := mem_Ioi.mpr (pow_pos (mem_Ioi.mp hx) 2)
  map_target' _ hy := mem_Ioi.mpr (Real.sqrt_pos.mpr (mem_Ioi.mp hy))
  left_inv' _ hx := Real.sqrt_sq (le_of_lt (mem_Ioi.mp hx))
  right_inv' _ hy := Real.sq_sqrt (le_of_lt (mem_Ioi.mp hy))
  open_source := isOpen_Ioi
  open_target := isOpen_Ioi
  continuousOn_toFun := (continuous_pow 2).continuousOn
  continuousOn_invFun := Real.continuous_sqrt.continuousOn

/-- The real line, as a space of its own that is charted by the identity and by squaring on the
positive reals. -/
def SquareLine : Type := ℝ

/-- The line `SquareLine` carries the topology of the real line. -/
instance : TopologicalSpace SquareLine := inferInstanceAs (TopologicalSpace ℝ)

/-- The identity chart of the line `SquareLine`. -/
def squareLineId : OpenPartialHomeomorph SquareLine ℝ := OpenPartialHomeomorph.refl ℝ

/-- The chart `x ↦ x ^ 2` of the line `SquareLine`, defined on the positive reals. -/
noncomputable def squareLineSq : OpenPartialHomeomorph SquareLine ℝ := squareChart

/-- The two charts of the line `SquareLine`: the identity, and squaring on the positive reals. -/
noncomputable instance : ChartedSpace ℝ SquareLine where
  atlas := {squareLineId, squareLineSq}
  chartAt _ := squareLineId
  mem_chart_source _ := mem_univ _
  chart_mem_atlas _ := mem_insert _ _

/-- The squaring map agrees with an affine function at finitely many points only. -/
theorem finite_sq_eq_affine (c d : ℝ) : {y : ℝ | y ^ 2 = c * y + d}.Finite := by
  classical
  have hp :
      (Polynomial.X ^ 2 - Polynomial.C c * Polynomial.X - Polynomial.C d : Polynomial ℝ) ≠ 0 := by
    intro h0
    have h1 := congrArg (fun p : Polynomial ℝ => p.coeff 2) h0
    simp at h1
  refine (Polynomial.finite_setOfPred_isRoot hp).subset fun y hy => ?_
  rw [mem_ofPred_eq] at hy
  simp [Polynomial.IsRoot, hy]

/-- The line `SquareLine`, charted by the identity and by squaring on the positive reals, is not
a piecewise-linear manifold, although its two charts are smoothly compatible: the coordinate
change `x ↦ x ^ 2` is nowhere a selection among finitely many affine maps. -/
theorem not_isPLManifold_squareLine : ¬ IsPLManifold 𝓘(ℝ, ℝ) SquareLine := by
  intro h
  have hmem := h.compatible (e := squareLineId) (e' := squareLineSq) (mem_insert _ _)
    (mem_insert_of_mem _ rfl)
  have h1 := hmem.1 1 (by
    rw [OpenPartialHomeomorph.trans_source]
    exact ⟨mem_univ _, mem_Ioi.mpr one_pos⟩)
  refine not_isAffineSelectionAt_of_finite_agree finite_sq_eq_affine 1
    (h1.congr_of_eventuallyEq (Eventually.of_forall fun y => ?_))
  rfl

/-- The real line, as a space of its own that is charted by the identity and by the kinked
homeomorphism `x ↦ x + max x 0`. -/
def KinkLine : Type := ℝ

/-- The line `KinkLine` carries the topology of the real line. -/
instance : TopologicalSpace KinkLine := inferInstanceAs (TopologicalSpace ℝ)

/-- The identity chart of the line `KinkLine`. -/
def kinkLineId : OpenPartialHomeomorph KinkLine ℝ := OpenPartialHomeomorph.refl ℝ

/-- The chart `x ↦ x + max x 0` of the line `KinkLine`: the identity on the negative reals and
doubling on the positive reals. -/
noncomputable def kinkLineKink : OpenPartialHomeomorph KinkLine ℝ :=
  GroupoidSanity.kink.toOpenPartialHomeomorph

/-- The two charts of the line `KinkLine`: the identity and the kinked homeomorphism. -/
noncomputable instance : ChartedSpace ℝ KinkLine where
  atlas := {kinkLineId, kinkLineKink}
  chartAt _ := kinkLineId
  mem_chart_source _ := mem_univ _
  chart_mem_atlas _ := mem_insert _ _

/-- The line `KinkLine`, charted by the identity and by the kinked homeomorphism
`x ↦ x + max x 0`, is a piecewise-linear manifold: its coordinate changes are the identity, the
kinked homeomorphism and its inverse, each a selection among two affine maps. -/
theorem isPLManifold_kinkLine : IsPLManifold 𝓘(ℝ, ℝ) KinkLine := by
  have h : ∀ f ∈ atlas ℝ KinkLine, f ∈ plGroupoid 𝓘(ℝ, ℝ) := by
    rintro f (rfl | rfl)
    exacts [(plGroupoid 𝓘(ℝ, ℝ)).id_mem, GroupoidSanity.kink_mem_plGroupoid]
  exact (isPLManifold_iff_forall_mem _).mpr fun e he e' he' =>
    (plGroupoid _).trans ((plGroupoid _).symm (h e he)) (h e' he')

/-- The coordinate change of the line `KinkLine` from the identity chart to the kinked chart
agrees with no affine map near `0`, where its slope jumps from `1` to `2`: the atlas of this
piecewise-linear manifold is not an affine atlas. -/
theorem not_affine_kinkLine :
    ¬ ∃ a : ℝ →ᵃ[ℝ] ℝ, ∀ᶠ y in 𝓝 (0 : ℝ), (kinkLineId.symm ≫ₕ kinkLineKink) y = a y := by
  rintro ⟨a, ha⟩
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp ha
  have hmem : ∀ t : ℝ, |t| < ε → GroupoidSanity.kink t = a t := fun t ht =>
    hball (by simpa [Real.dist_eq] using ht)
  have hpos : |ε / 2| < ε := by rw [abs_of_pos (by linarith)]; linarith
  have hneg : |-(ε / 2)| < ε := by rw [abs_neg]; exact hpos
  have h0 : a 0 = 0 := by rw [← hmem 0 (by simpa using hε)]; simp [GroupoidSanity.kink]
  have h1 : a (ε / 2) = ε := by
    rw [← hmem _ hpos]
    have : (0 : ℝ) ≤ ε / 2 := by linarith
    simp [GroupoidSanity.kink, max_eq_left this]
  have hm : a (-(ε / 2)) = -(ε / 2) := by
    rw [← hmem _ hneg]
    have : -(ε / 2) ≤ (0 : ℝ) := by linarith
    simp [GroupoidSanity.kink, max_eq_right this]
  have := a.apply_lineMap (-(ε / 2)) (ε / 2) (1 / 2 : ℝ)
  rw [h1, hm] at this
  have e1 : AffineMap.lineMap (-(ε / 2)) (ε / 2) (1 / 2 : ℝ) = (0 : ℝ) := by
    simp [AffineMap.lineMap_apply]; ring
  have e2 : AffineMap.lineMap (-(ε / 2)) ε (1 / 2 : ℝ) = ε / 4 := by
    simp [AffineMap.lineMap_apply]; ring
  rw [e1, e2, h0] at this
  linarith

/-- The real line, as a space of its own that is charted by the identity and by the zigzag. -/
def ZigzagLine : Type := ℝ

/-- The line `ZigzagLine` carries the topology of the real line. -/
instance : TopologicalSpace ZigzagLine := inferInstanceAs (TopologicalSpace ℝ)

/-- The identity chart of the line `ZigzagLine`. -/
def zigzagLineId : OpenPartialHomeomorph ZigzagLine ℝ := OpenPartialHomeomorph.refl ℝ

/-- The chart `x ↦ x + |x - round x| / 2` of the line `ZigzagLine`, with a corner at every
half-integer. -/
noncomputable def zigzagLineZigzag : OpenPartialHomeomorph ZigzagLine ℝ :=
  zigzag.toOpenPartialHomeomorph

/-- The two charts of the line `ZigzagLine`: the identity and the zigzag. -/
noncomputable instance : ChartedSpace ℝ ZigzagLine where
  atlas := {zigzagLineId, zigzagLineZigzag}
  chartAt _ := zigzagLineId
  mem_chart_source _ := mem_univ _
  chart_mem_atlas _ := mem_insert _ _

/-- The line `ZigzagLine` is a piecewise-linear manifold, although no finite set of affine
functions gives all values of its coordinate change: the pieces are finite in number only near
each point. -/
theorem isPLManifold_zigzagLine : IsPLManifold 𝓘(ℝ, ℝ) ZigzagLine := by
  have h : ∀ f ∈ atlas ℝ ZigzagLine, f ∈ plGroupoid 𝓘(ℝ, ℝ) := by
    rintro f (rfl | rfl)
    exacts [(plGroupoid 𝓘(ℝ, ℝ)).id_mem, GroupoidSanity.zigzag_mem_plGroupoid.1]
  exact (isPLManifold_iff_forall_mem _).mpr fun e he e' he' =>
    (plGroupoid _).trans ((plGroupoid _).symm (h e he)) (h e' he')

end Examples

end ManifoldSanity

end PL
