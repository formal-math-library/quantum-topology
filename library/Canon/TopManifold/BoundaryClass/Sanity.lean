/-
Tests for boundary classes.
-/
import Canon.Lemmas.Manifold.Orientation.Homological
import Canon.Lemmas.Manifold3.HeegaardPieces
import Canon.Lemmas.Manifold3.SmoothHandlebody
import Canon.Lemmas.Manifold3.SmoothHeegaard
import Canon.Lemmas.SingularHomology.Detection
import Canon.Lemmas.SingularHomology.DetectionTransport
import Canon.Lemmas.SingularHomology.LocalMap
import Canon.Lemmas.SingularHomology.SideExcision
import Canon.Lemmas.SingularHomology.SimplexDetect
import Canon.Lemmas.SingularHomology.SumContractible
import Canon.Lemmas.TopManifold.Boundary
import Canon.Lemmas.TopManifold.BoundaryClass
import Canon.Lemmas.TopManifold.BoundaryClassInterval
import Canon.Lemmas.TopManifold.RelativeFundamentalClassSum
import Canon.Lemmas.TopManifold.OrientationClass
import Canon.Manifold.Orientation
import Canon.Manifold.Orientation.Sphere
import Canon.TopManifold.BoundaryClass
import Canon.TopManifold.RelativeFundamentalClass
import Mathlib.Analysis.Normed.Module.Convex

/-!
# Tests for `TopManifold.IsBoundaryClass`

* The segment `U` from `0` to `1` in the line, whose boundary is `S = {0, 1}`: for the orientation
  of the line along the simplex from `0` to `1`, a class of `H_0(S)` is the boundary class of `U`
  exactly when it is the class of `1` minus the class of `0`
  (`exists_orientation_forall_isBoundaryClass_segment_iff`); in particular the opposite class
  and `0` are none.
* The segment has no boundary class on itself, which is not its boundary
  (`not_isBoundaryClass_segment_self`).
* On two segments the class of the ends of the first is no boundary class: every point counts
  (`BoundaryClassSanity.not_isBoundaryClass_two_segments`).
* The opposite orientation has the opposite boundary classes (`isBoundaryClass_neg`).
* It is the image under the connecting map of a relative fundamental class
  (`isBoundaryClass_of_isRelativeFundamentalClass`).
* A compact manifold taken whole has a boundary class on its own boundary, though its frontier in
  itself is empty: the unit interval on `{0, 1}` (`exists_isBoundaryClass_unitInterval`).
* The closed hemispheres of the three-sphere: on their common equator some generator of `H_2` is
  the boundary class of the lower one and its opposite that of the upper one
  (`BoundaryClassSanity.exists_isBoundaryClass_hemispheres`); it is the only one, and of infinite
  order, so the two hemispheres never induce the same class.
-/

namespace TopManifold

open AlgebraicTopology CategoryTheory Set

/-- **Value and uniqueness.**  With the orientation of the line along the segment from `0` to
`1`, whose value on the open segment is the class of the simplex from `0` to `1`, the boundary
class of the segment on its two end points is exactly `[1] - [0]`, the class of the end point
minus that of the starting point, and it differs from `[0] - [1]`. -/
theorem exists_orientation_forall_isBoundaryClass_segment_iff :
    segmentEndClass ≠ -segmentEndClass ∧
      ∃ o : Orientation (0 + 1) (EuclideanSpace ℝ (Fin 1)),
        (∀ (x : ↥(manifoldInterior (0 + 1) (EuclideanSpace ℝ (Fin 1))))
            (_ : (x : EuclideanSpace ℝ (Fin 1)) ∈ segmentSet)
            (_ : (x : EuclideanSpace ℝ (Fin 1)) ∉ segmentEnds),
          (relativeHomology.map ℤ
            (⟨Subtype.val, continuous_subtype_val⟩ :
              C(↥(manifoldInterior (0 + 1) (EuclideanSpace ℝ (Fin 1))), EuclideanSpace ℝ (Fin 1)))
            (subset_univ ({x}ᶜ : Set _)) (subset_univ ({(x : EuclideanSpace ℝ (Fin 1))}ᶜ : Set _))
            (mapsTo_univ _ _) (fun _ hy hyx => hy (Subtype.ext hyx)) (0 + 1)).hom (o.toFun x).val =
          relativeHomology.ofSimplex ℤ univ ({(x : EuclideanSpace ℝ (Fin 1))}ᶜ : Set _)
            (subset_univ _) (0 + 1) segmentSimplex) ∧
        ∀ s, IsBoundaryClass o segmentSet segmentEnds s ↔ s = segmentEndClass := by
  refine ⟨segmentEndClass_ne_neg, ?_⟩
  obtain ⟨o, ho, x₀, hxU, hxS, hbij⟩ := exists_orientation_segment
  refine ⟨o, ho, fun s => ⟨?_, ?_⟩⟩
  · rintro ⟨-, -, -, h, z, rfl, hz⟩
    obtain ⟨c, rfl⟩ := exists_zsmul_segmentClass z
    have hm : MapsTo (ContinuousMap.id _) segmentEnds
        ({(x₀ : EuclideanSpace ℝ (Fin 1))}ᶜ : Set _) :=
      fun _ hy hyx => hxS (mem_singleton_iff.1 hyx ▸ hy)
    have e := (hz x₀ hxU hxS).trans (ho x₀ hxU hxS)
    rw [map_zsmul] at e
    have hc : c = 1 := hbij.1 (((congrArg (c • ·) (map_segmentClass hm)).symm.trans e).trans
      (one_zsmul _).symm)
    rw [hc, one_zsmul]
    exact boundary_segmentClass
  · rintro rfl
    exact ⟨isCompact_lineInterval zero_lt_one, isTopologicalManifold_lineInterval zero_lt_one,
      image_boundary_lineInterval zero_lt_one, segmentEnds_subset, segmentClass,
      boundary_segmentClass, fun x hxU hxS => (map_segmentClass _).trans (ho x hxU hxS).symm⟩

/-- **Non-example.**  The segment is not its own boundary, so no class on it is its boundary
class, whatever the orientation. -/
theorem not_isBoundaryClass_segment_self (o : Orientation (0 + 1) (EuclideanSpace ℝ (Fin 1)))
    (s : relativeHomology ℤ segmentSet ∅ (empty_subset _) 0) :
    ¬ IsBoundaryClass o segmentSet segmentSet s := by
  rintro ⟨-, -, h, -⟩
  replace h : segmentSet = segmentEnds := h.symm.trans (image_boundary_lineInterval zero_lt_one)
  have hmem : EuclideanSpace.single (0 : Fin 1) (1 / 2 : ℝ) ∈ segmentSet := by
    show (EuclideanSpace.single (0 : Fin 1) (1 / 2 : ℝ)) 0 ∈ Icc (0 : ℝ) 1
    norm_num
  rw [h] at hmem
  rcases hmem with h0 | h1
  · norm_num at h0
  · norm_num at h1

/-- **Property.**  Reversing the orientation reverses the boundary class. -/
theorem isBoundaryClass_neg {n : ℕ} {M : Type} [TopologicalSpace M] {o o' : Orientation (n + 1) M}
    (ho : ∀ x, (o'.toFun x).val = -(o.toFun x).val) {U S : Set M}
    {s : relativeHomology ℤ S ∅ (empty_subset S) n} (hs : IsBoundaryClass o U S s) :
    IsBoundaryClass o' U S (-s) := by
  obtain ⟨hc, hm, hS, h, z, rfl, hz⟩ := hs
  refine ⟨hc, hm, hS, h, -z, by rw [map_neg, map_neg], fun x hxU hxS => ?_⟩
  rw [map_neg, hz x hxU hxS, ho x, map_neg]

/-- **Agreement with relative fundamental classes.**  If `e` carries a compact manifold with
boundary `N` injectively onto `U` in a Hausdorff `M`, so its boundary onto that of `U`, and its
orientation to that of `M`, then the connecting map takes the image of a relative fundamental class of `N` to the
boundary class of `U`: the notion is `∂[N] = [∂N]`, read inside `M`. -/
theorem isBoundaryClass_of_isRelativeFundamentalClass {n : ℕ} {N M : Type} [TopologicalSpace N]
    [TopologicalSpace M] [CompactSpace N] [T2Space M] (hN : IsTopologicalManifold (n + 1) N)
    (e : C(N, M)) (hinj : Function.Injective e)
    {μ : ROrientation ℤ (n + 1) ↥(manifoldBoundary (n + 1) N)ᶜ}
    {z : relativeHomology ℤ (univ : Set N) (manifoldBoundary (n + 1) N) (subset_univ _) (n + 1)}
    (hz : IsRelativeFundamentalClass μ z) {o : Orientation (n + 1) M} {S : Set M}
    (hS : e '' manifoldBoundary (n + 1) N = S) (hb : MapsTo e (manifoldBoundary (n + 1) N) S) (h : S ⊆ range e)
    (hor : ∀ (y : ↥(manifoldBoundary (n + 1) N)ᶜ) (hy : e y ∈ manifoldInterior (n + 1) M),
      (relativeHomology.map ℤ e (subset_univ ({(y : N)}ᶜ : Set N))
          (subset_univ ({e y}ᶜ : Set M)) (mapsTo_univ _ _)
          (fun _ h h' => h (hinj h')) (n + 1)).hom
        ((relativeHomology.map ℤ
          (⟨Subtype.val, continuous_subtype_val⟩ : C(↥(manifoldBoundary (n + 1) N)ᶜ, N))
          (subset_univ ({y}ᶜ : Set _)) (subset_univ ({(y : N)}ᶜ : Set N))
          (mapsTo_univ _ _) (fun _ h h' => h (Subtype.ext h')) (n + 1)).hom (μ.toFun y).val) =
      (relativeHomology.map ℤ
        (⟨Subtype.val, continuous_subtype_val⟩ : C(↥(manifoldInterior (n + 1) M), M))
        (subset_univ ({⟨e y, hy⟩}ᶜ : Set _)) (subset_univ ({e y}ᶜ : Set M))
        (mapsTo_univ _ _) (fun _ h h' => h (Subtype.ext h')) (n + 1)).hom
          (o.toFun ⟨e y, hy⟩).val) :
    IsBoundaryClass o (range e) S
      ((relativeHomology.fromAbsolute ℤ S ∅ (empty_subset S) n).hom
        ((relativeHomology.boundary ℤ (range e) S h n).hom
          ((relativeHomology.map ℤ e (subset_univ _) h (fun x _ => mem_range_self x) hb
            (n + 1)).hom z))) := by
  let f : N ≃ₜ range e := (e.continuous.isClosedEmbedding hinj).isEmbedding.toHomeomorph
  refine ⟨isCompact_range e.continuous, hN.of_homeomorph f, ?_, h, _, rfl, ?_⟩
  · rw [← image_boundary f, image_image]
    exact hS
  rintro ⟨x, hx⟩ hxU hxS
  obtain ⟨y, rfl⟩ := (hxU : x ∈ range e)
  have hy : y ∈ (manifoldBoundary (n + 1) N)ᶜ := fun hy => hxS (hb hy)
  refine Eq.trans ?_ (hor ⟨y, hy⟩ hx)
  rw [← hz ⟨y, hy⟩]
  exact relativeHomology.map_map_eq_map_map ℤ e (ContinuousMap.id M) (ContinuousMap.id N) e rfl
    _ _ _ _ _ _ _ _ _ _ _ _ _ _

end TopManifold

namespace TopManifold

open AlgebraicTopology CategoryTheory Set Topology

/-- **A manifold taken whole.**  The unit interval, oriented in either way, has a boundary class
on its two ends, although its frontier in itself is empty: with `U = M` the notion is the
orientation induced on `∂M`. -/
theorem exists_isBoundaryClass_unitInterval :
    ∃ (o : Orientation (0 + 1) unitInterval)
      (s : relativeHomology ℤ ({0, 1} : Set unitInterval) ∅ (empty_subset _) 0),
      IsBoundaryClass o univ {0, 1} s := by
  obtain ⟨z₀, hz₀⟩ := relativeHomology.exists_bijective_smul_unitInterval ℤ boundary_unitInterval
  obtain ⟨μ, -⟩ := exists_rOrientation_unitInterval_of_span_eq_top ℤ z₀
    ((span_singleton_eq_top_iff_bijective_smul hz₀ z₀).2 hz₀)
  obtain ⟨z, -, hz⟩ := exists_class_unitInterval ℤ μ
  have hI : manifoldInterior (0 + 1) unitInterval = (boundary 1 unitInterval)ᶜ := by
    ext x
    exact ⟨fun h => h, fun h _ => h⟩
  let g : ↥(manifoldInterior (0 + 1) unitInterval) ≃ₜ ↥(boundary 1 unitInterval)ᶜ :=
    Homeomorph.setCongr hI
  obtain ⟨ρ, hρ⟩ := ROrientation.exists_map_eq g g.isOpenEmbedding μ
  have hI' : ∀ x : ↥(manifoldInterior (0 + 1) unitInterval),
      ∃ e : OpenPartialHomeomorph ↥(manifoldInterior (0 + 1) unitInterval)
          (EuclideanSpace ℝ (Fin (0 + 1))), x ∈ e.source ∧ e.target = univ ∧ ∃ r : ℝ, 0 < r ∧
        ∃ μB : homologyAlong ℤ (e.symm '' Metric.ball (e x) r) (0 + 1),
          Submodule.span ℤ {μB} = ⊤ ∧ ∀ y (hy : y ∈ e.symm '' Metric.ball (e x) r),
            (homologyAlong.restrict ℤ (Set.singleton_subset_iff.2 hy) (0 + 1)).hom μB =
              (ρ.toFun y).val := fun x => by
    have hopen : IsOpen (manifoldInterior (0 + 1) unitInterval) := by
      rw [hI, boundary_unitInterval]
      exact (Set.toFinite ({0, 1} : Set unitInterval)).isClosed.isOpen_compl
    obtain ⟨Φ, hΦ⟩ := (isTopologicalManifold_unitInterval.exists_chart (x : unitInterval)).resolve_right
      fun h => x.2 h
    have : Nonempty ↥(manifoldInterior (0 + 1) unitInterval) := ⟨x⟩
    obtain ⟨e, hx, het⟩ := exists_chart_target_eq_univ
      ((hopen.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph _).trans Φ) (x := x)
      ⟨mem_univ x, hΦ⟩
    obtain ⟨r, hr, μB, hB, hμB⟩ := homologyAlong.exists_ball_of_isLocallyConsistent ℤ
      ρ.isLocallyConsistent (fun y => (ρ.toFun y).span_eq_top) e hx
    exact ⟨e, hx, het, r, hr, μB, hB, hμB⟩
  have hS : ContinuousMap.id unitInterval '' manifoldBoundary (0 + 1) unitInterval = {0, 1} := by
    show id '' boundary 1 unitInterval = _
    rw [image_id, boundary_unitInterval]
  have hb : MapsTo (ContinuousMap.id unitInterval) (manifoldBoundary (0 + 1) unitInterval) {0, 1} :=
    fun x hx => hS ▸ mem_image_of_mem _ hx
  have h := isBoundaryClass_of_isRelativeFundamentalClass (M := unitInterval)
    isTopologicalManifold_unitInterval (ContinuousMap.id unitInterval) Function.injective_id hz
    (o := ⟨ρ.toFun, hI'⟩) hS hb (fun x _ => mem_range_self x) fun y hy => by
      refine Eq.trans ?_ (homologyAlong.map_map ℤ g g.continuous g.injective Subtype.val
        continuous_subtype_val Subtype.val_injective ⟨(y : unitInterval), hy⟩ _
        (ρ.toFun ⟨(y : unitInterval), hy⟩).val)
      rw [hρ ⟨(y : unitInterval), hy⟩]
      exact homologyAlong.map_map ℤ Subtype.val continuous_subtype_val Subtype.val_injective id
        continuous_id Function.injective_id y _ _
  have key : ∀ U : Set unitInterval, range (ContinuousMap.id unitInterval) = U →
      ∃ s, IsBoundaryClass (⟨ρ.toFun, hI'⟩ : Orientation (0 + 1) unitInterval) U {0, 1} s := by
    rintro U rfl
    exact ⟨_, h⟩
  exact ⟨_, key univ range_id⟩

end TopManifold

/-! ### The hemispheres of the three-sphere -/

namespace TopManifold.BoundaryClassSanity

open AlgebraicTopology CategoryTheory Set Metric Topology
open scoped Manifold ContDiff

noncomputable section

/-- The three-sphere. -/
abbrev S3 : Type := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

/-- The lower hemisphere. -/
def lower : Set S3 := {x | (x : EuclideanSpace ℝ (Fin 4)) 3 ≤ 0}

/-- The upper hemisphere. -/
def upper : Set S3 := {x | 0 ≤ (x : EuclideanSpace ℝ (Fin 4)) 3}

/-- The three-sphere is connected. -/
local instance : ConnectedSpace S3 :=
  isConnected_iff_connectedSpace.1
    (isConnected_sphere (by rw [← Module.finrank_eq_rank]; simp) (0 : EuclideanSpace ℝ (Fin 4))
      zero_le_one)

/-- The hemispheres form a splitting of genus zero. -/
theorem hemispheres : Manifold3.IsSmoothHeegaardSplitting 0 lower upper := by
  simpa [lower, upper, EuclideanSpace.inner_single_right] using!
    (Manifold3.isSmoothHeegaardSplitting_hemispheres
      (⟨EuclideanSpace.single 3 1, by simp⟩ : S3)).symm

/-- The equator. -/
abbrev equator : Set S3 := lower ∩ upper

/-- The equator lies at height zero. -/
theorem coord_equator (p : equator) : ((p : S3) : EuclideanSpace ℝ (Fin 4)) 3 = 0 :=
  le_antisymm p.2.1 p.2.2

/-- A point of the equator pushed to the height of the parameter. -/
def pushVec (p : EuclideanSpace ℝ (Fin 4)) (t : ℝ) : EuclideanSpace ℝ (Fin 4) :=
  (Real.sqrt (1 + t ^ 2))⁻¹ • (p + t • EuclideanSpace.single 3 1)

/-- The scaling factor is positive. -/
theorem sqrt_pos_one_add (t : ℝ) : 0 < Real.sqrt (1 + t ^ 2) := Real.sqrt_pos.2 (by positivity)

/-- Pushed points lie on the sphere. -/
theorem norm_pushVec (p : equator) (t : ℝ) : ‖pushVec (p : S3) t‖ = 1 := by
  have h1 : ‖((p : S3) : EuclideanSpace ℝ (Fin 4))‖ = 1 := by simp
  have h2 : ‖((p : S3) : EuclideanSpace ℝ (Fin 4)) + t • EuclideanSpace.single 3 1‖ =
      Real.sqrt (1 + t ^ 2) := by
    rw [← Real.sqrt_sq (norm_nonneg _), norm_add_sq_real, h1, inner_smul_right, norm_smul]
    simp [EuclideanSpace.inner_single_right, coord_equator]
  rw [pushVec, norm_smul, h2, norm_inv, Real.norm_of_nonneg (sqrt_pos_one_add t).le,
    inv_mul_cancel₀ (sqrt_pos_one_add t).ne']

/-- The bicollar of the equator. -/
def collar : equator × ℝ → S3 := fun z =>
  ⟨pushVec (z.1 : S3) z.2, by simp [norm_pushVec]⟩

/-- The height of a pushed point. -/
theorem collar_three (p : equator) (t : ℝ) :
    (collar (p, t) : EuclideanSpace ℝ (Fin 4)) 3 = t / Real.sqrt (1 + t ^ 2) := by
  simp [collar, pushVec, coord_equator, div_eq_inv_mul]

/-- The bicollar is an open embedding. -/
theorem isOpenEmbedding_collar : IsOpenEmbedding collar := by
  let P : Set S3 := {x | |(x : EuclideanSpace ℝ (Fin 4)) 3| < 1}
  have hP : IsOpen P := isOpen_lt (by fun_prop) continuous_const
  have hc : Continuous collar := by
    refine Continuous.subtype_mk ?_ _
    unfold pushVec
    exact ((by fun_prop : Continuous fun z : equator × ℝ => Real.sqrt (1 + z.2 ^ 2)).inv₀
      fun z => (sqrt_pos_one_add z.2).ne').smul (by fun_prop)
  have hlt : ∀ t : ℝ, |t / Real.sqrt (1 + t ^ 2)| < 1 := fun t => by
    rw [abs_div, abs_of_pos (sqrt_pos_one_add t), div_lt_one (sqrt_pos_one_add t),
      ← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_lt_sqrt (sq_nonneg t) (lt_one_add _)
  let c : P → ℝ := fun x => Real.sqrt (1 - ((x : S3) : EuclideanSpace ℝ (Fin 4)) 3 ^ 2)
  have hpos : ∀ x : P, 0 < c x := fun x => Real.sqrt_pos.2 (by
    nlinarith [abs_lt.1 (show |((x : S3) : EuclideanSpace ℝ (Fin 4)) 3| < 1 from x.2)])
  have hnorm : ∀ x : P, ‖(c x)⁻¹ • (((x : S3) : EuclideanSpace ℝ (Fin 4)) -
      ((x : S3) : EuclideanSpace ℝ (Fin 4)) 3 • EuclideanSpace.single 3 1)‖ = 1 := fun x => by
    have h : ‖((x : S3) : EuclideanSpace ℝ (Fin 4)) -
        ((x : S3) : EuclideanSpace ℝ (Fin 4)) 3 • EuclideanSpace.single 3 1‖ = c x := by
      rw [← Real.sqrt_sq (norm_nonneg _), norm_sub_sq_real, inner_smul_right, norm_smul]
      simp [c, EuclideanSpace.inner_single_right]
      ring_nf
    rw [norm_smul, h, norm_inv, Real.norm_of_nonneg (hpos x).le, inv_mul_cancel₀ (hpos x).ne']
  let inv' : P → equator × ℝ := fun x =>
    (⟨⟨(c x)⁻¹ • (((x : S3) : EuclideanSpace ℝ (Fin 4)) -
        ((x : S3) : EuclideanSpace ℝ (Fin 4)) 3 • EuclideanSpace.single 3 1), by simp [hnorm x]⟩,
      by simp [lower, upper]⟩, ((x : S3) : EuclideanSpace ℝ (Fin 4)) 3 / c x)
  have key : ∀ t : ℝ, Real.sqrt (1 - (t / Real.sqrt (1 + t ^ 2)) ^ 2) =
      (Real.sqrt (1 + t ^ 2))⁻¹ := fun t => by
    rw [← Real.sqrt_inv]
    congr 1
    rw [div_pow, Real.sq_sqrt (by positivity)]
    field_simp
    ring
  let e : equator × ℝ ≃ₜ P :=
    { toFun := fun z => ⟨collar z, by
          show |((collar z : S3) : EuclideanSpace ℝ (Fin 4)) 3| < 1
          rw [collar_three z.1 z.2]; exact hlt z.2⟩
      invFun := inv'
      left_inv := fun z => by
        have h3 : c ⟨collar z, by
          show |((collar z : S3) : EuclideanSpace ℝ (Fin 4)) 3| < 1
          rw [collar_three z.1 z.2]; exact hlt z.2⟩ =
            (Real.sqrt (1 + z.2 ^ 2))⁻¹ := by
          simp only [c]
          rw [collar_three z.1 z.2, key]
        refine Prod.ext (Subtype.ext (Subtype.ext ?_)) ?_
        · simp only [inv']
          rw [h3, inv_inv]
          rw [collar_three z.1 z.2]
          show _ • (pushVec _ _ - _) = _
          rw [pushVec, smul_sub, smul_smul, smul_smul, mul_inv_cancel₀ (sqrt_pos_one_add _).ne',
            mul_div_cancel₀ _ (sqrt_pos_one_add _).ne', one_smul, add_sub_cancel_right]
        · simp only [inv']
          rw [h3, collar_three z.1 z.2]
          field_simp [(sqrt_pos_one_add z.2).ne']
      right_inv := fun x => by
        refine Subtype.ext (Subtype.ext ?_)
        have hc' := hpos x
        have hsq : c x ^ 2 = 1 - ((x : S3) : EuclideanSpace ℝ (Fin 4)) 3 ^ 2 :=
          Real.sq_sqrt (by
            nlinarith [abs_lt.1
              (show |((x : S3) : EuclideanSpace ℝ (Fin 4)) 3| < 1 from x.2)])
        have hs : Real.sqrt (1 + (((x : S3) : EuclideanSpace ℝ (Fin 4)) 3 / c x) ^ 2) =
            (c x)⁻¹ := by
          rw [← Real.sqrt_sq (inv_pos.2 hc').le]
          congr 1
          field_simp
          linarith
        show pushVec _ _ = _
        simp only [pushVec, inv']
        rw [hs, inv_inv, smul_add, smul_smul, smul_smul, mul_inv_cancel₀ hc'.ne',
          mul_div_cancel₀ _ hc'.ne', one_smul, sub_add_cancel]
      continuous_toFun := hc.subtype_mk fun z => by
        show |((collar z : S3) : EuclideanSpace ℝ (Fin 4)) 3| < 1
        rw [collar_three z.1 z.2]; exact hlt z.2
      continuous_invFun := by
        have hcc : Continuous c := Real.continuous_sqrt.comp (by fun_prop)
        refine (Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _).prodMk
          ((by fun_prop : Continuous fun x : P =>
            ((x : S3) : EuclideanSpace ℝ (Fin 4)) 3).div hcc fun x => (hpos x).ne')
        exact (hcc.inv₀ fun x => (hpos x).ne').smul (by fun_prop) }
  exact hP.isOpenEmbedding_subtypeVal.comp e.isOpenEmbedding

/-- The sides of the bicollar. -/
theorem collar_mem (p : equator) (t : ℝ) :
    (collar (p, t) ∈ lower ↔ t ≤ 0) ∧ (collar (p, t) ∈ upper ↔ 0 ≤ t) := by
  constructor <;> simp only [lower, upper, mem_ofPred_eq, collar_three]
  · rw [div_le_iff₀ (sqrt_pos_one_add t), zero_mul]
  · rw [le_div_iff₀ (sqrt_pos_one_add t), zero_mul]

/-- The middle of the bicollar is the equator. -/
theorem range_middle : (range fun p => collar (p, 0)) = equator := by
  ext x
  constructor
  · rintro ⟨p, rfl⟩
    exact ⟨(collar_mem p 0).1.2 le_rfl, (collar_mem p 0).2.2 le_rfl⟩
  · intro hx
    exact ⟨⟨x, hx⟩, Subtype.ext (by simp [collar, pushVec])⟩

/-- Excision onto the lower hemisphere. -/
theorem iso_lower (h : equator ⊆ lower) (hm : MapsTo (ContinuousMap.id S3) equator upper) (k : ℕ) :
    IsIso (relativeHomology.map ℤ (ContinuousMap.id S3) h (subset_univ upper)
      (mapsTo_univ _ lower) hm k) :=
  relativeHomology.isIso_map_of_bicollar ℤ (isClosed_le (by fun_prop) continuous_const)
    (closure_compl_eq_of_inter_eq_frontier hemispheres.union_eq_univ
      hemispheres.inter_eq_frontier_fst
      (isClosed_le continuous_const (by fun_prop))) hemispheres.inter_eq_frontier_fst
    collar isOpenEmbedding_collar (fun p t => (collar_mem p t).1) range_middle.symm h hm k

/-- Excision onto the upper hemisphere. -/
theorem iso_upper (h : equator ⊆ upper) (hm : MapsTo (ContinuousMap.id S3) equator lower) (k : ℕ) :
    IsIso (relativeHomology.map ℤ (ContinuousMap.id S3) h (subset_univ lower)
      (mapsTo_univ _ upper) hm k) :=
  relativeHomology.isIso_map_of_bicollar ℤ (isClosed_le continuous_const (by fun_prop))
    (closure_compl_eq_of_inter_eq_frontier ((union_comm _ _).trans hemispheres.union_eq_univ)
      ((inter_comm _ _).trans hemispheres.inter_eq_frontier_snd)
      (isClosed_le (by fun_prop) continuous_const)) hemispheres.inter_eq_frontier_snd
    (collar ∘ Prod.map id (Homeomorph.neg ℝ))
    (isOpenEmbedding_collar.comp ((Homeomorph.refl _).prodCongr (Homeomorph.neg ℝ)).isOpenEmbedding)
    (fun p t => (collar_mem p (-t)).2.trans neg_nonneg)
    (range_middle.symm.trans (by simp)) h hm k

/-- A handlebody of genus zero is acyclic. -/
theorem subsingleton_homology_hemisphere {H : Set S3} (h : Manifold3.IsSmoothHandlebody 0 H)
    {k : ℕ} (hk : k ≠ 0) : Subsingleton ((singularChainComplexB ℤ H).homology k) := by
  obtain ⟨f, hf, hinj, rfl⟩ := h
  have : CompactSpace (Manifold3.smoothHandlebody 0) :=
    isCompact_iff_compactSpace.1 (Manifold3.isCompact_smoothHandlebody 0)
  have : ContractibleSpace (Manifold3.smoothHandlebody 0) := by
    rw [Manifold3.smoothHandlebody_zero]
    exact (convex_closedBall _ _).contractibleSpace ⟨0, mem_closedBall_self zero_le_one⟩
  have hc : Continuous fun p : Manifold3.smoothHandlebody 0 => f p :=
    hf.contMDiffOn.continuousOn.domRestrict
  have hi : Function.Injective fun p : Manifold3.smoothHandlebody 0 => f p :=
    fun p p' hpp => Subtype.ext (hinj p.2 p'.2 hpp)
  have : ContractibleSpace (f '' Manifold3.smoothHandlebody 0) :=
    ((Homeomorph.setCongr (image_eq_range f _)).trans
      (hc.isClosedEmbedding hi).toIsEmbedding.toHomeomorph.symm).contractibleSpace
  exact ModuleCat.isZero_iff_subsingleton.1
    (isZero_singularHomologyFunctor_of_contractibleSpace _ hk _)

/-- On the three-sphere some generator of the second homology of the equator is the boundary
class of the lower hemisphere, and its negative that of the upper one. -/
theorem exists_isBoundaryClass_hemispheres (o : Orientation 3 S3) :
    ∃ s : relativeHomology ℤ equator ∅ (empty_subset equator) 2, Submodule.span ℤ {s} = ⊤ ∧
      IsBoundaryClass o lower equator s ∧ IsBoundaryClass o upper equator (-s) := by
  obtain ⟨F, hspan, hF⟩ := exists_fundamentalClass_of_orientation o
  have := iso_lower (inter_subset_left) (fun _ hx => hx.2) 3
  have := iso_upper (inter_subset_right) (fun _ hx => hx.1) 3
  exact exists_isBoundaryClass_pair o inter_subset_left inter_subset_right
    hemispheres.isHeegaardSplitting.isCompact_fst hemispheres.isHeegaardSplitting.isCompact_snd
    hemispheres.isHeegaardSplitting.isTopologicalManifold_fst
    hemispheres.isHeegaardSplitting.isTopologicalManifold_snd
    hemispheres.isHeegaardSplitting.image_boundary_fst
    hemispheres.isHeegaardSplitting.image_boundary_snd subset_rfl
    (subsingleton_homology_hemisphere hemispheres.isSmoothHandlebody_fst two_ne_zero)
    (subsingleton_homology_hemisphere hemispheres.isSmoothHandlebody_snd two_ne_zero)
    (subsingleton_homology_hemisphere hemispheres.isSmoothHandlebody_snd three_ne_zero) hspan hF

/-- The three-sphere is orientable. -/
theorem nonempty_orientation : Nonempty (Orientation 3 S3) := by
  have h : Manifold.IsOrientableB (𝓡 3) S3 := ⟨Manifold.sphereOrientation 3⟩
  simpa [finrank_euclideanSpace_fin] using Manifold.isOrientableB_iff_nonempty_orientation.1 h

/-- The south pole, an interior point of the lower hemisphere. -/
def south : S3 := ⟨-EuclideanSpace.single 3 1, by simp⟩

/-- The sphere has no boundary. -/
theorem mem_interior3 (x : S3) : x ∈ manifoldInterior 3 S3 := fun {_} => by
  simp [boundary_eq_empty_of_chartedSpace]

/-- The south pole lies below the equator. -/
theorem south_mem : south ∈ lower ∧ south ∉ equator := by
  constructor
  · simp [south, lower]
  · rintro ⟨-, h⟩
    norm_num [south, upper] at h

/-- Every point has a neighbourhood embedded into the half-space. -/
theorem exists_halfSpace_embedding (y : S3) :
    ∃ (U : Set S3) (φ : U → EuclideanHalfSpace 3), IsOpen U ∧ y ∈ U ∧ IsOpenEmbedding φ := by
  let Φ := chartAt (EuclideanSpace ℝ (Fin 3)) y
  let c : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1
  let b := OpenPartialHomeomorph.univBall c 1
  have hb : IsOpenEmbedding b := b.isOpenEmbedding (OpenPartialHomeomorph.univBall_source c 1)
  have hpos : ∀ z, 0 ≤ (b z : EuclideanSpace ℝ (Fin 3)) 0 := fun z => by
    have h : b z ∈ ball c 1 := OpenPartialHomeomorph.univBall_target c one_pos ▸
      b.map_source (by simp [b])
    have h1 := (PiLp.norm_apply_le (b z - c) 0).trans_lt (mem_ball_iff_norm.1 h)
    rw [Real.norm_eq_abs, abs_lt] at h1
    have h2 : (b z - c) 0 = b z 0 - 1 := by simp [c]
    linarith [h1.1]
  refine ⟨Φ.source, fun x => ⟨b (Φ x), hpos _⟩, Φ.open_source, mem_chart_source _ y, ?_⟩
  have he : IsOpenEmbedding fun x : Φ.source => b (Φ x) := hb.comp Φ.isOpenEmbedding_restrict
  let φ : Φ.source → EuclideanHalfSpace 3 := fun x => ⟨b (Φ x), hpos _⟩
  have hrange : range φ = (fun q => q.1) ⁻¹' range fun x : Φ.source => b (Φ x) := by
    ext q
    exact ⟨fun ⟨x, hx⟩ => ⟨x, congrArg Subtype.val hx⟩, fun ⟨x, hx⟩ => ⟨x, Subtype.ext hx⟩⟩
  exact ⟨IsEmbedding.of_comp (he.continuous.subtype_mk _) continuous_subtype_val he.toIsEmbedding,
    by
      show IsOpen (range φ)
      rw [hrange]
      exact he.isOpen_range.preimage continuous_subtype_val⟩

/-- A surjective linear map carries a generator to a generator. -/
theorem span_map {H H' : Type*} [AddCommGroup H] [Module ℤ H] [AddCommGroup H'] [Module ℤ H']
    (f : H →ₗ[ℤ] H') (hf : Function.Surjective f) {z : H} (hz : Submodule.span ℤ {z} = ⊤) :
    Submodule.span ℤ {f z} = ⊤ := by
  rw [← Set.image_singleton, ← Submodule.map_span, hz, Submodule.map_top,
    LinearMap.range_eq_top.2 hf]

/-- The local orientations of the sphere have infinite order. -/
theorem zsmul_local (o : Orientation 3 S3) (m : ℤ)
    (hm : m • (relativeHomology.map ℤ
        (⟨Subtype.val, continuous_subtype_val⟩ : C(↥(manifoldInterior 3 S3), S3))
        (subset_univ ({⟨south, mem_interior3 south⟩}ᶜ : Set ↥(manifoldInterior 3 S3)))
        (subset_univ ({south}ᶜ : Set S3))
        (mapsTo_univ _ _) (fun y hy hyx => hy (Subtype.ext (show (y : S3) = south from hyx))) 3).hom
          (o.toFun ⟨south, mem_interior3 south⟩).val = 0) : m = 0 := by
  have hemb : IsOpenEmbedding (Subtype.val : ↥(manifoldInterior 3 S3) → S3) := by
    have hu : manifoldInterior 3 S3 = univ := eq_univ_of_forall mem_interior3
    exact (hu ▸ isOpen_univ : IsOpen (manifoldInterior 3 S3)).isOpenEmbedding_subtypeVal
  have hbij := homologyAlong.bijective_map_singleton_of_isOpenEmbedding ℤ
    (⟨Subtype.val, continuous_subtype_val⟩ : C(↥(manifoldInterior 3 S3), S3)) hemb
    ⟨south, mem_interior3 south⟩ isClosed_singleton
    (fun y hy hyx => hy (Subtype.ext (show (y : S3) = south from hyx))) 3
  obtain ⟨μ₀, h₀⟩ := homologyAlong.exists_bijective_smul_singleton_of_mem_source ℤ
    (chartAt (EuclideanSpace ℝ (Fin 3)) south) (mem_chart_source _ south)
    finrank_euclideanSpace_fin
  have hspan := span_map _ hbij.2 (o.toFun ⟨south, mem_interior3 south⟩).span_eq_top
  have hb := (span_singleton_eq_top_iff_bijective_smul h₀ _).1 hspan
  refine hb.1 ?_
  dsimp only
  exact (int_smul_eq_zsmul (homologyAlong ℤ ({south} : Set S3) 3).isModule m _).trans (hm.trans
    ((zero_zsmul _).symm.trans
      (int_smul_eq_zsmul (homologyAlong ℤ ({south} : Set S3) 3).isModule 0 _).symm))

/-- The boundary class of the lower hemisphere is unique, and is a generator. -/
theorem existsUnique_isBoundaryClass_lower (o : Orientation 3 S3) :
    (∃! s, IsBoundaryClass o lower equator s) ∧
      ∀ s, IsBoundaryClass o lower equator s → Submodule.span ℤ {s} = ⊤ := by
  obtain ⟨s, hspan, hs, -⟩ := exists_isBoundaryClass_hemispheres o
  have := iso_lower inter_subset_left (fun _ hx => hx.2) 3
  have hu : ∀ t, IsBoundaryClass o lower equator t → t = s := fun t ht =>
    IsBoundaryClass.eq_of_pair inter_subset_left inter_subset_right subset_rfl
      (subsingleton_homology_hemisphere hemispheres.isSmoothHandlebody_snd two_ne_zero)
      ⟨south, mem_interior3 south⟩ south_mem.1 south_mem.2
      (fun a b hab => sub_eq_zero.1 (eq_zero_of_fromAbsolute_compl_singleton_eq_zero ℤ
        exists_halfSpace_embedding south (a - b) (by rw [map_sub, sub_eq_zero]; exact hab)))
      ht hs
  exact ⟨⟨s, hs, hu⟩, fun t ht => hu t ht ▸ hspan⟩

/-- The boundary class of the lower hemisphere is of infinite order: it is not zero, and not its
own negative. -/
theorem zsmul_isBoundaryClass_lower (o : Orientation 3 S3) {s} {m : ℤ}
    (hs : IsBoundaryClass o lower equator s) (hm : m • s = 0) : m = 0 :=
  IsBoundaryClass.eq_zero_of_zsmul_eq_zero
    (subsingleton_homology_hemisphere hemispheres.isSmoothHandlebody_fst three_ne_zero)
    ⟨south, mem_interior3 south⟩ south_mem.1 south_mem.2 (zsmul_local o) hs hm

/-- Zero is not the boundary class of the lower hemisphere. -/
theorem not_isBoundaryClass_zero (o : Orientation 3 S3) : ¬ IsBoundaryClass o lower equator 0 :=
  fun h => one_ne_zero (zsmul_isBoundaryClass_lower o h (zsmul_zero (1 : ℤ)))

/-- The two hemispheres do not induce the same class on the equator. -/
theorem not_isBoundaryClass_both (o : Orientation 3 S3)
    (s : relativeHomology ℤ equator ∅ (empty_subset equator) 2) :
    ¬ (IsBoundaryClass o lower equator s ∧ IsBoundaryClass o upper equator s) := by
  rintro ⟨hl, hu⟩
  obtain ⟨t, -, ht, ht'⟩ := exists_isBoundaryClass_hemispheres o
  have := iso_upper inter_subset_right (fun _ hx => hx.1) 3
  obtain rfl := (existsUnique_isBoundaryClass_lower o).1.unique hl ht
  have hn : ∃ x, x ∈ upper ∧ x ∉ equator :=
    ⟨⟨EuclideanSpace.single 3 1, by simp⟩, by simp [upper], by simp [lower]⟩
  obtain ⟨x, hxU, hxS⟩ := hn
  have e : s = -s :=
    IsBoundaryClass.eq_of_pair inter_subset_right inter_subset_left
      (inter_comm upper lower).subset
      (subsingleton_homology_hemisphere hemispheres.isSmoothHandlebody_fst two_ne_zero)
      ⟨x, mem_interior3 x⟩ hxU hxS
      (fun a b hab => sub_eq_zero.1 (eq_zero_of_fromAbsolute_compl_singleton_eq_zero ℤ
        exists_halfSpace_embedding x (a - b) (by rw [map_sub, sub_eq_zero]; exact hab)))
      hu ht'
  exact two_ne_zero (zsmul_isBoundaryClass_lower o ht
    (show (2 : ℤ) • s = 0 by rw [two_zsmul]; nth_rw 2 [e]; exact add_neg_cancel s))

/-- The boundary class lives on the boundary: there is none on the empty set. -/
theorem not_isBoundaryClass_empty (o : Orientation 3 S3)
    (s : relativeHomology ℤ (∅ : Set S3) ∅ subset_rfl 2) : ¬ IsBoundaryClass o lower ∅ s := by
  rintro ⟨-, -, h, -⟩
  have hx : (⟨EuclideanSpace.single 0 1, by simp⟩ : S3) ∈ equator := by
    constructor <;> simp [lower, upper]
  rw [equator, ← hemispheres.isHeegaardSplitting.image_boundary_fst, h] at hx
  exact hx

end

end TopManifold.BoundaryClassSanity

namespace TopManifold.BoundaryClassSanity

open AlgebraicTopology CategoryTheory Set Topology

/-! ### Two segments -/

/-- The segment from `2` to `3` in the line. -/
def farSegment : Set (EuclideanSpace ℝ (Fin 1)) := {x | x 0 ∈ Icc (2 : ℝ) 3}

/-- The ends of the first segment lie in the frontier of the two. -/
theorem segmentEnds_subset_frontier_two_segments :
    segmentEnds ⊆ frontier (segmentSet ∪ farSegment) := by
  intro x hx
  have hB : IsClosed farSegment := isClosed_Icc.preimage (by fun_prop)
  have hxB : x ∉ farSegment := by
    rcases hx with h | h <;> simp [farSegment, h]
  refine ⟨subset_closure (Or.inl (segmentEnds_subset hx)), fun hi => ?_⟩
  rw [← frontier_segmentSet] at hx
  refine hx.2 (mem_interior.2 ⟨interior (segmentSet ∪ farSegment) ∩ farSegmentᶜ, ?_,
    isOpen_interior.inter hB.isOpen_compl, hi, hxB⟩)
  exact fun y hy => (interior_subset hy.1).resolve_right hy.2

/-- **Non-example.** Each component counts: on two segments the class of the ends of the first is
not a boundary class, whatever the orientation. -/
theorem not_isBoundaryClass_two_segments (o : Orientation (0 + 1) (EuclideanSpace ℝ (Fin 1)))
    (hm : MapsTo (ContinuousMap.id _) segmentEnds (frontier (segmentSet ∪ farSegment))) :
    ¬ IsBoundaryClass o (segmentSet ∪ farSegment) (frontier (segmentSet ∪ farSegment))
      ((relativeHomology.map ℤ (ContinuousMap.id _) (empty_subset segmentEnds) (empty_subset _)
        hm (mapsTo_empty _ _) 0).hom segmentEndClass) := by
  rintro ⟨-, -, -, hS, z, hz, hloc⟩
  set U := segmentSet ∪ farSegment
  set S := frontier U
  have hA : MapsTo (ContinuousMap.id (EuclideanSpace ℝ (Fin 1))) segmentSet U := fun x hx => Or.inl hx
  set z₀ := (relativeHomology.map ℤ (ContinuousMap.id _) segmentEnds_subset hS hA hm 1).hom segmentClass
  -- the first homology of two segments vanishes
  have hsub : Subsingleton ((singularChainComplexB ℤ U).homology 1) := by
    have hclA : IsClosed segmentSet := isClosed_Icc.preimage (by fun_prop)
    have hclB : IsClosed farSegment := isClosed_Icc.preimage (by fun_prop)
    have cA : ContractibleSpace ↥segmentSet := (show Convex ℝ segmentSet from
      (convex_Icc (0:ℝ) 1).linear_preimage (PiLp.projₗ 2 (fun _ : Fin 1 => ℝ) 0)).contractibleSpace
        ⟨EuclideanSpace.single 0 0, by simp [segmentSet]⟩
    have cB : ContractibleSpace ↥farSegment := (show Convex ℝ farSegment from
      (convex_Icc (2:ℝ) 3).linear_preimage (PiLp.projₗ 2 (fun _ : Fin 1 => ℝ) 0)).contractibleSpace
        ⟨EuclideanSpace.single 0 2, by simp [farSegment]; norm_num⟩
    have hdisj : Disjoint segmentSet farSegment := Set.disjoint_left.2 fun x h1 h2 => by
      simp only [segmentSet, farSegment, mem_ofPred_eq, mem_Icc] at h1 h2; linarith
    let f : ↥segmentSet ⊕ ↥farSegment → U :=
      Sum.elim (fun x => ⟨x, Or.inl x.2⟩) (fun x => ⟨x, Or.inr x.2⟩)
    have hc1 : IsClosedEmbedding (fun x : segmentSet => (⟨x, Or.inl x.2⟩ : U)) :=
      IsClosedEmbedding.inclusion subset_union_left (hclA.preimage continuous_subtype_val)
    have hc2 : IsClosedEmbedding (fun x : farSegment => (⟨x, Or.inr x.2⟩ : U)) :=
      IsClosedEmbedding.inclusion subset_union_right (hclB.preimage continuous_subtype_val)
    have hf : IsHomeomorph f := isHomeomorph_iff_continuous_isClosedMap_bijective.2
      ⟨hc1.continuous.sumElim hc2.continuous,
        isClosedMap_sum.2 ⟨hc1.isClosedMap, hc2.isClosedMap⟩,
        ⟨by
          rintro (⟨a, ha⟩ | ⟨a, ha⟩) (⟨b, hb⟩ | ⟨b, hb⟩) hab <;>
            obtain rfl : a = b := congrArg Subtype.val hab
          · rfl
          · exact absurd hb (Set.disjoint_left.1 hdisj ha)
          · exact absurd ha (Set.disjoint_left.1 hdisj hb)
          · rfl,
         fun ⟨x, hx⟩ => hx.elim (fun h => ⟨Sum.inl ⟨x, h⟩, rfl⟩) (fun h => ⟨Sum.inr ⟨x, h⟩, rfl⟩)⟩⟩
    have := subsingleton_singularHomology_sum_of_contractibleSpace (R := ℤ)
      (ModuleCat.of ℤ (ULift.{0} ℤ)) one_ne_zero ↥segmentSet ↥farSegment
    exact (singularHomologyLinearEquivOfHomotopyEquiv (ModuleCat.of ℤ (ULift.{0} ℤ)) 1
      (hf.homeomorph f).toHomotopyEquiv).symm.toEquiv.subsingleton
  -- so a class of the pair is determined by its boundary
  have hd : (relativeHomology.boundary ℤ U S hS 0).hom z = (relativeHomology.boundary ℤ U S hS 0).hom z₀ := by
    apply (relativeHomology.bijective_fromAbsolute_of_isEmpty ℤ (empty_subset S) 0).1
    refine hz.trans ?_
    rw [← boundary_segmentClass]
    have e1 := congrArg (fun φ => φ.hom segmentClass)
      (relativeHomology.boundary_naturality ℤ (ContinuousMap.id _) segmentEnds_subset hS hA hm 0)
    have e2 := congrArg (fun φ => φ.hom ((relativeHomology.boundary ℤ segmentSet segmentEnds segmentEnds_subset 0).hom segmentClass))
      (relativeHomology.fromAbsolute_naturality ℤ (ContinuousMap.id _) (empty_subset segmentEnds)
        (empty_subset S) hm (mapsTo_empty _ _) 0)
    refine e2.trans ?_
    exact congrArg (relativeHomology.fromAbsolute ℤ S ∅ (empty_subset S) 0).hom e1
  have hzz : z = z₀ := by
    obtain ⟨y, hy⟩ := (relativeHomology.boundary_eq_zero_iff ℤ U S hS 0 (z - z₀)).1
      (by rw [map_sub, hd, sub_self])
    rw [hsub.elim y 0, map_zero, eq_comm, sub_eq_zero] at hy
    exact hy
  -- at the middle of the far segment the local orientation would vanish
  set p : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (5/2) with hp
  have hint : manifoldInterior (0 + 1) (EuclideanSpace ℝ (Fin 1)) = univ :=
    eq_univ_of_forall fun x => fun h =>
      Set.notMem_empty x (boundary_eq_empty_of_forall_exists_chart
        (fun y : EuclideanSpace ℝ (Fin 1) => ⟨OpenPartialHomeomorph.refl _, mem_univ y⟩) ▸ h)
  have hpU : p ∈ U := Or.inr (by simp [farSegment, hp]; norm_num)
  have hpi : p ∈ manifoldInterior (0 + 1) (EuclideanSpace ℝ (Fin 1)) := by rw [hint]; trivial
  have hpS : p ∉ S := by
    intro hps
    have hopen : IsOpen {x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ Ioo (2:ℝ) 3} :=
      isOpen_Ioo.preimage (by fun_prop)
    exact hps.2 (mem_interior.2 ⟨_, fun x hx => Or.inr (Ioo_subset_Icc_self hx), hopen,
      (show p 0 ∈ Ioo (2:ℝ) 3 by simp [hp]; norm_num)⟩)
  have hout : p ∉ segmentSet := by simp [segmentSet, hp]; norm_num
  have hl := hloc ⟨p, hpi⟩ hpU hpS
  rw [hzz] at hl
  have hm' : MapsTo (ContinuousMap.id (EuclideanSpace ℝ (Fin 1))) segmentEnds ({p}ᶜ : Set _) :=
    fun y hy hyp => hout (mem_singleton_iff.1 hyp ▸ segmentEnds_subset hy)
  have hcomp := relativeHomology.map_id_comp_map_id ℤ segmentEnds_subset hS
    (subset_univ ({p}ᶜ : Set (EuclideanSpace ℝ (Fin 1)))) hA hm (mapsTo_univ _ _)
    (fun y hy hyp => hpS (mem_singleton_iff.1 hyp ▸ hy)) (mapsTo_univ _ _) hm' 1
  have h0 := ((congrArg (fun φ => φ.hom segmentClass) hcomp).trans
    ((map_segmentClass hm').trans (relativeHomology.ofSimplex_eq_zero_of_mem ℤ univ _ (subset_univ _) 1
      segmentSimplex fun t ht => hout (mem_singleton_iff.1 ht ▸ segmentSimplex_mem t))))
  have hzero := hl.symm.trans h0
  have hemb : IsOpenEmbedding (Subtype.val : ↥(manifoldInterior (0+1) (EuclideanSpace ℝ (Fin 1))) → _) :=
    (show IsOpen (manifoldInterior (0+1) (EuclideanSpace ℝ (Fin 1))) by rw [hint]; exact isOpen_univ).isOpenEmbedding_subtypeVal
  have hbij := homologyAlong.bijective_map_singleton_of_isOpenEmbedding ℤ
    (⟨Subtype.val, continuous_subtype_val⟩ : C(↥(manifoldInterior (0+1) (EuclideanSpace ℝ (Fin 1))), _)) hemb
    ⟨p, hpi⟩ isClosed_singleton
    (fun y hy hyx => hy (Subtype.ext (show (y : EuclideanSpace ℝ (Fin 1)) = p from hyx))) (0+1)
  have ho := hbij.1 (hzero.trans (map_zero _).symm)
  have hspan := (o.toFun ⟨p, hpi⟩).span_eq_top
  rw [ho, Submodule.span_singleton_eq_bot.2 rfl] at hspan
  obtain ⟨μ₀, h₀⟩ := homologyAlong.exists_bijective_smul_singleton_of_mem_source ℤ
    (OpenPartialHomeomorph.refl (EuclideanSpace ℝ (Fin 1))) (mem_univ p)
    finrank_euclideanSpace_fin
  have hb := homologyAlong.bijective_map_singleton_of_isOpenEmbedding ℤ
    (⟨Subtype.val, continuous_subtype_val⟩ : C(↥(manifoldInterior (0+1) (EuclideanSpace ℝ (Fin 1))), _)) hemb
    ⟨p, hpi⟩ isClosed_singleton
    (fun y hy hyx => hy (Subtype.ext (show (y : EuclideanSpace ℝ (Fin 1)) = p from hyx))) (0+1)
  obtain ⟨w, hw⟩ := hb.2 μ₀
  have hw0 : w ∈ (⊥ : Submodule ℤ _) := hspan ▸ Submodule.mem_top
  rw [(Submodule.mem_bot ℤ).1 hw0, map_zero] at hw
  have h10 := h₀.1 (a₁ := (1 : ℤ)) (a₂ := 0) (by simp [← hw])
  exact one_ne_zero h10

end TopManifold.BoundaryClassSanity
