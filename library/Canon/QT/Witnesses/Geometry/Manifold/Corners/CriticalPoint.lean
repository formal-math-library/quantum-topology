import Canon.Geometry.Manifold.Corners.CriticalPoint
import Canon.Geometry.Manifold.Corners.CriticalPoint.Sanity
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace

open Set Topology Manifold ChartedSpace
open scoped ContDiff

noncomputable section

local notation "𝓠" m:max => modelWithCornersEuclideanQuadrant m

namespace QT.Witnesses.CornersCriticalPoint

/-- `ℝ₊` is Hausdorff (a subspace of `ℝ¹`). -/
instance halfLineT2Space : T2Space (EuclideanQuadrant 1) :=
  inferInstanceAs (T2Space {x : EuclideanSpace ℝ (Fin 1) // ∀ i, 0 ≤ x i})

/-- In `ℝ₊`, `x = 0` iff its coordinate vanishes. -/
theorem halfLine_eq_zero_iff (x : EuclideanQuadrant 1) : x = 0 ↔ x.1 0 = 0 := by
  constructor
  · rintro rfl
    rfl
  · intro h
    apply EuclideanQuadrant.ext
    ext i
    fin_cases i
    exact h

/-- The index of a point of `ℝ₊` is `1` if its coordinate vanishes and `0` otherwise. -/
theorem cornerIndex_halfLine (x : EuclideanQuadrant 1) :
    cornerIndex (m := 1) x = if x.1 0 = 0 then 1 else 0 := by
  simp only [cornerIndex, chartAt_self_eq, OpenPartialHomeomorph.cornerIndex,
    OpenPartialHomeomorph.refl_apply, id]
  split_ifs with h
  · rw [Finset.filter_true_of_mem fun i _ => by rwa [Subsingleton.elim i 0]]
    simp
  · rw [Finset.filter_false_of_mem fun i _ => by rwa [Subsingleton.elim i 0]]
    simp

/-- `c(0) = 1` in `ℝ₊`. -/
theorem cornerIndex_halfLine_zero : cornerIndex (m := 1) (0 : EuclideanQuadrant 1) = 1 := by
  rw [cornerIndex_halfLine, if_pos ((halfLine_eq_zero_iff 0).1 rfl)]

/-- `c(x) = 0` in `ℝ₊` for `x ≠ 0`. -/
theorem cornerIndex_halfLine_of_ne {x : EuclideanQuadrant 1} (h : x ≠ 0) :
    cornerIndex (m := 1) x = 0 := by
  rw [cornerIndex_halfLine, if_neg ((halfLine_eq_zero_iff x).not.1 h)]

/-- The stratum `{c = 1}` of `ℝ₊` is `{0}`. -/
theorem cornerIndex_eq_one_halfLine :
    {y : EuclideanQuadrant 1 | cornerIndex (m := 1) y = 1} = {0} := by
  ext y
  show cornerIndex (m := 1) y = 1 ↔ y = 0
  by_cases h : y = 0
  · subst h
    exact ⟨fun _ => rfl, fun _ => cornerIndex_halfLine_zero⟩
  · rw [cornerIndex_halfLine_of_ne h]
    exact ⟨fun h' => absurd h' (by decide), fun h' => absurd h' h⟩

/-- The connected faces of `ℝ₊` are the single face `{0}`. -/
theorem connectedFaces_halfLine :
    connectedFaces (m := 1) (EuclideanQuadrant 1) = {{0}} := by
  have hC : connectedComponentIn ({0} : Set (EuclideanQuadrant 1)) 0 = {0} :=
    Subset.antisymm (connectedComponentIn_subset _ _)
      (singleton_subset_iff.2 (mem_connectedComponentIn rfl))
  ext F
  show (∃ x : EuclideanQuadrant 1, cornerIndex (m := 1) x = 1 ∧
    F = closure (connectedComponentIn {y : EuclideanQuadrant 1 | cornerIndex (m := 1) y = 1} x)) ↔
      F = {0}
  rw [cornerIndex_eq_one_halfLine]
  constructor
  · rintro ⟨x, hx, rfl⟩
    have hx0 : x ∈ ({0} : Set (EuclideanQuadrant 1)) := cornerIndex_eq_one_halfLine ▸ hx
    rw [mem_singleton_iff.1 hx0, hC, closure_singleton]
  · rintro rfl
    exact ⟨0, cornerIndex_halfLine_zero, by rw [hC, closure_singleton]⟩

/-- The boundary of `ℝ₊` (Mathlib's `ModelWithCorners.boundary`) is `{0}`. -/
theorem boundary_halfLine : (𝓠 1).boundary (EuclideanQuadrant 1) = {0} := by
  ext x
  have hI : (𝓠 1).IsInteriorPoint x ↔ 0 < x.1 0 := by
    rw [ModelWithCorners.IsInteriorPoint, extChartAt_self_apply]
    change x.1 ∈ interior (range (Subtype.val : EuclideanQuadrant 1 → _)) ↔ _
    rw [range_euclideanQuadrant, interior_euclideanQuadrant]
    simp [Fin.forall_fin_one]
  change (𝓠 1).IsBoundaryPoint x ↔ x = 0
  rw [← not_iff_not, ← ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint, hI,
    halfLine_eq_zero_iff]
  exact ⟨fun h h' => h.ne' h', fun h => lt_of_le_of_ne (x.2 0) (Ne.symm h)⟩

/-- The half-line `ℝ₊` with the face `∂₀ = {0}` as an `⟨1⟩`-manifold (Lauda–Pfeiffer §3.1.3,
p. 13; Schommer-Pries Example 3.6 with `m = 1`). -/
def janichStructureHalfLine : JanichStructure (m := 1) (EuclideanQuadrant 1) 1 :=
  JanichStructure.ofNotSubsetInter
    (face := fun _ => {0})
    (encard_connectedFaces := fun x => by
      rw [connectedFaces_halfLine]
      by_cases h : x = 0
      · subst h
        have hs : {F ∈ ({{0}} : Set (Set (EuclideanQuadrant 1))) | (0 : EuclideanQuadrant 1) ∈ F} =
            {{0}} := by
          ext F
          exact ⟨fun hF => hF.1, fun hF => ⟨hF, by rw [mem_singleton_iff.1 hF]; rfl⟩⟩
        rw [hs, encard_singleton, cornerIndex_halfLine_zero, Nat.cast_one]
      · have hs : {F ∈ ({{0}} : Set (Set (EuclideanQuadrant 1))) | x ∈ F} = ∅ := by
          ext F
          refine ⟨fun hF => ?_, fun hF => hF.elim⟩
          have hx := hF.2
          rw [mem_singleton_iff.1 hF.1] at hx
          exact h hx
        rw [hs, encard_empty, cornerIndex_halfLine_of_ne h, Nat.cast_zero])
    (isFace := fun _ => ⟨{{0}}, by rw [connectedFaces_halfLine], pairwiseDisjoint_singleton _ _,
      sUnion_singleton _ |>.symm⟩)
    (iUnion_face := by rw [iUnion_const, boundary_halfLine])
    (not_subset_inter := fun i j h => absurd (Subsingleton.elim i j) h)

/-- The dilation `x ↦ c x` (`c ≥ 0`) of the quadrant `ℝ^m_+`. -/
def scale (m : ℕ) (c : ℝ) (hc : 0 ≤ c) (x : EuclideanQuadrant m) : EuclideanQuadrant m :=
  ⟨c • x.1, fun i => by
    show 0 ≤ (c • x.1) i
    rw [PiLp.smul_apply, smul_eq_mul]
    exact mul_nonneg hc (x.2 i)⟩

theorem scale_val (m : ℕ) (c : ℝ) (hc : 0 ≤ c) (x : EuclideanQuadrant m) :
    (scale m c hc x).1 = c • x.1 :=
  rfl

/-- Dilating by `c⁻¹` and then by `c` (`c > 0`) is the identity of `ℝ^m_+`. -/
theorem scale_scale_inv (m : ℕ) (c : ℝ) (hc : 0 < c) (x : EuclideanQuadrant m) :
    scale m c hc.le (scale m c⁻¹ (inv_nonneg.2 hc.le) x) = x :=
  EuclideanQuadrant.ext _ _ (by rw [scale_val, scale_val, smul_inv_smul₀ hc.ne'])

/-- Dilating by `c` and then by `c⁻¹` (`c > 0`) is the identity of `ℝ^m_+`. -/
theorem scale_inv_scale (m : ℕ) (c : ℝ) (hc : 0 < c) (x : EuclideanQuadrant m) :
    scale m c⁻¹ (inv_nonneg.2 hc.le) (scale m c hc.le x) = x :=
  EuclideanQuadrant.ext _ _ (by rw [scale_val, scale_val, inv_smul_smul₀ hc.ne'])

/-- The dilation is `(𝓠 m).symm ∘ (c • ·) ∘ 𝓠 m`: in the preferred chart it is the restriction of
the linear map `c • ·` of `ℝ^m`. -/
theorem scale_eq_comp (m : ℕ) (c : ℝ) (hc : 0 ≤ c) :
    scale m c hc = (𝓠 m).symm ∘ (fun v : EuclideanSpace ℝ (Fin m) => c • v) ∘ (𝓠 m) := by
  funext x
  exact ((𝓠 m).left_inv (scale m c hc x)).symm

/-- The dilation `x ↦ c x` of `ℝ^m_+` is `C^∞` for the model with corners `𝓠 m`. -/
theorem contMDiff_scale (m : ℕ) (c : ℝ) (hc : 0 ≤ c) :
    ContMDiff (𝓠 m) (𝓠 m) ∞ (scale m c hc) := by
  rw [scale_eq_comp]
  exact (𝓠 m).contMDiffOn_symm.comp_contMDiff
    ((contMDiff_iff_contDiff.2 (contDiff_const_smul c)).comp (𝓠 m).contMDiff)
    fun x => ⟨scale m c hc x, rfl⟩

/-- The dilation `x ↦ c x` (`c > 0`) of `ℝ^m_+` as a diffeomorphism of manifolds with corners,
with inverse `x ↦ c⁻¹ x`. -/
def scaleDiffeomorph (m : ℕ) (c : ℝ) (hc : 0 < c) :
    Diffeomorph (𝓠 m) (𝓠 m) (EuclideanQuadrant m) (EuclideanQuadrant m) ∞ where
  toFun := scale m c hc.le
  invFun := scale m c⁻¹ (inv_nonneg.2 hc.le)
  left_inv := scale_inv_scale m c hc
  right_inv := scale_scale_inv m c hc
  contMDiff_toFun := contMDiff_scale m c hc.le
  contMDiff_invFun := contMDiff_scale m c⁻¹ (inv_nonneg.2 hc.le)

theorem scaleDiffeomorph_apply (m : ℕ) (c : ℝ) (hc : 0 < c) (x : EuclideanQuadrant m) :
    scaleDiffeomorph m c hc x = scale m c hc.le x :=
  rfl

/-- The dilation `x ↦ 2x` of the half-line `ℝ₊` is a diffeomorphism of `⟨1⟩`-manifolds
`(ℝ₊, {0}) → (ℝ₊, {0})`: a diffeomorphism of the underlying manifolds with corners that maps the
face `∂₀ = {0}` onto `∂₀ = {0}` (Lauda–Pfeiffer §3.1.3, p. 13). -/
def janichDiffeomorphDouble : janichStructureHalfLine.Diffeomorph janichStructureHalfLine where
  toDiffeomorph := scaleDiffeomorph 1 2 two_pos
  image_face _ := by
    show ⇑(scaleDiffeomorph 1 2 two_pos) '' ({0} : Set (EuclideanQuadrant 1)) = {0}
    rw [image_singleton]
    congr 1
    refine EuclideanQuadrant.ext _ _ ?_
    rw [scaleDiffeomorph_apply, scale_val]
    exact smul_zero (2 : ℝ)

/-- The `⟨1⟩`-diffeomorphism `x ↦ 2x` is not the identity: it moves `1 ∈ ℝ₊` to `2`. -/
theorem janichDiffeomorphDouble_ne_id :
    ⇑janichDiffeomorphDouble.toDiffeomorph ≠ id := fun h => by
  have h1 := congrFun h (CriticalPointSanity.quadrantPt 1 zero_le_one)
  have h2 := congrArg (fun y : EuclideanQuadrant 1 => y.1 0) h1
  simp only [id, janichDiffeomorphDouble, scaleDiffeomorph_apply, scale_val,
    PiLp.smul_apply, smul_eq_mul, CriticalPointSanity.quadrantPt_apply] at h2
  norm_num at h2

end QT.Witnesses.CornersCriticalPoint
