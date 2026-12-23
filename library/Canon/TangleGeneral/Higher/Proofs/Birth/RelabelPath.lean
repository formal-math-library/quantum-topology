import Canon.Lemmas.TangleGeneral.IdempotentRange
import Canon.Lemmas.TangleGeneral.PlaneShear
import Canon.TangleGeneral.Generation.Proofs.Arc.Segment
import Canon.TangleGeneral.Higher.Proofs.Birth.ShearMap
import Canon.TangleGeneral.Higher.Proofs.Birth.SheetShear
import Canon.TangleGeneral.Higher.Proofs.Cap.Turns.Frames
import Canon.TangleGeneral.Higher.Proofs.TurnLoops

/-!
# Paths of maps from sheared labels to those of models

The labels of a graph over planes are pushed from a source by the shear between the tangent planes,
those of a model from one turn by the differential of its height.  The straight blend of that shear
and the composite of the shift by the differential with the shear onto the horizontal plane is
injective and takes the tangent plane of the source to that of the graph at every share.  With the
blend at share one the label is the turn pushed by the differential, and the turn may wait.

## Main definitions

* `TangleGeneral.Higher.planeAxis r P`: the vector of a plane with which a coordinate is read.
* `TangleGeneral.Higher.flatPath r P Q`: the shears to a horizontal plane.
* `TangleGeneral.Higher.relabelPath r P Q G ℓ a b`: **the paths of maps.**

## Main results

* `TangleGeneral.Higher.isShearMap_relabelPath`: they are injective.
* `TangleGeneral.Higher.continuous_relabelPath`: they move continuously.
-/

open HigherBord HigherTangle
open TangleGeneral.Continuous (Plane)
open TangleGeneral.Generation (waitTime continuous_waitTime waitTime_zero waitTime_one)
open scoped InnerProductSpace unitInterval

attribute [local instance] RealGrassmannian.topology

noncomputable section

namespace TangleGeneral.Higher

variable {k n : ℕ}

variable (k n) in
/-- The Euclidean space in which the planes of dimension `n + 1` over `k` directions lie. -/
abbrev SheetSpace : Type := EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + (n + 1)))

/-- A coordinate axis is a unit vector. -/
theorem norm_horizontalVector (r : Fin (k + n)) : ‖(horizontalVector r : SheetSpace k n)‖ = 1 := by
  simp [horizontalVector]

variable (r : Fin (k + n))

/-- **The projection onto the horizontal plane of a map**, on all vectors. -/
def flatProjection (P : (Fin (k + n) → ℝ) →L[ℝ] (Fin (k + n) → ℝ)) :
    SheetSpace k n →L[ℝ] SheetSpace k n :=
  (euclidVectorL (k + (n + 1))).comp ((horizontalIncl k n).comp
    (P.comp ((horizontal k n).comp (boxCoords _))))

/-- The horizontal coordinates of horizontal vectors. -/
theorem horizontal_boxCoords_euclidVectorL (a : Fin (k + (n + 1)) → ℝ) :
    horizontal k n (boxCoords _ (euclidVectorL (k + (n + 1)) a)) = horizontal k n a := by
  funext i
  simp [horizontal, boxCoords, euclidVectorL_inr]

/-- It is idempotent with the map. -/
theorem isIdempotentElem_flatProjection {P : (Fin (k + n) → ℝ) →L[ℝ] (Fin (k + n) → ℝ)}
    (hP : ∀ u, P (P u) = P u) : IsIdempotentElem (flatProjection (k := k) (n := n) P) :=
  ContinuousLinearMap.ext fun y ↦ by
    simp [flatProjection, horizontal_boxCoords_euclidVectorL, hP]

/-- The orthogonal projection of the coordinate vector onto the plane of an idempotent: it sees
the plane alone and has a positive such coordinate when the plane moves it. -/
def planeAxis (P : (Fin (k + n) → ℝ) →L[ℝ] (Fin (k + n) → ℝ)) : Fin (k + n) → ℝ :=
  horizontal k n (boxCoords _
    (rangeStarProjection (flatProjection P) (horizontalVector r : SheetSpace k n)))

/-- It lies in the plane. -/
theorem apply_planeAxis {P : (Fin (k + n) → ℝ) →L[ℝ] (Fin (k + n) → ℝ)}
    (hP : ∀ u, P (P u) = P u) : P (planeAxis r P) = planeAxis r P := by
  set y := rangeStarProjection (flatProjection P) (horizontalVector r : SheetSpace k n) with hy
  have e : flatProjection P y = y :=
    DFunLike.congr_fun (mul_rangeStarProjection (isIdempotentElem_flatProjection hP)) _
  rw [planeAxis, ← hy]
  conv_rhs => rw [← e]
  simp [flatProjection, horizontal_boxCoords_euclidVectorL]

/-- It has a positive free coordinate when the plane moves this coordinate. -/
theorem planeAxis_pos {P : (Fin (k + n) → ℝ) →L[ℝ] (Fin (k + n) → ℝ)} (hP : ∀ u, P (P u) = P u)
    {u : Fin (k + n) → ℝ} (hu : P u = u) (hur : u r ≠ 0) : 0 < planeAxis r P r := by
  set R := rangeStarProjection (flatProjection (k := k) (n := n) P)
  set f : SheetSpace k n := horizontalVector r
  have hR := isStarProjection_rangeStarProjection (isIdempotentElem_flatProjection
    (k := k) (n := n) hP)
  set z : SheetSpace k n := euclidVectorL (k + (n + 1)) (horizontalIncl k n u)
  have hz : R z = z := by
    have e : flatProjection P z = z := by
      simp [z, flatProjection, horizontal_boxCoords_euclidVectorL, hu]
    conv_lhs => rw [← e]
    exact (DFunLike.congr_fun (rangeStarProjection_mul_self
      (isIdempotentElem_flatProjection hP)) z).trans e
  have hsymm : ∀ x y, ⟪R x, y⟫_ℝ = ⟪x, R y⟫_ℝ := hR.isSelfAdjoint.isSymmetric
  have hfz : ⟪R f, z⟫_ℝ = u r := by
    rw [hsymm, hz, inner_horizontalVector]
    simp [z, euclidVectorL_inr, horizontalIncl]
  have hne : R f ≠ 0 := fun h ↦ hur (by rw [← hfz, h, inner_zero_left])
  have e : planeAxis r P r = ⟪f, R f⟫_ℝ := by
    rw [inner_horizontalVector]
    rfl
  rw [e, show R f = R (R f) from (DFunLike.congr_fun hR.isIdempotentElem.eq f).symm, ← hsymm]
  exact real_inner_self_pos.2 hne

/-- It sees the plane alone. -/
theorem planeAxis_congr {P P' : (Fin (k + n) → ℝ) →L[ℝ] (Fin (k + n) → ℝ)}
    (hP : ∀ u, P (P u) = P u) (hP' : ∀ u, P' (P' u) = P' u)
    (h : LinearMap.range P.toLinearMap = LinearMap.range P'.toLinearMap) :
    planeAxis r P = planeAxis r P' := by
  have key : ∀ {A B : (Fin (k + n) → ℝ) →L[ℝ] (Fin (k + n) → ℝ)}, (∀ u, B (B u) = B u) →
      LinearMap.range A.toLinearMap ≤ LinearMap.range B.toLinearMap →
        LinearMap.range (flatProjection (k := k) (n := n) A).toLinearMap ≤
          LinearMap.range (flatProjection (k := k) (n := n) B).toLinearMap := by
    rintro A B hB hle _ ⟨y, rfl⟩
    obtain ⟨v, hv⟩ := hle (LinearMap.mem_range_self A.toLinearMap (horizontal k n (boxCoords _ y)))
    refine ⟨flatProjection A y, ?_⟩
    simp only [ContinuousLinearMap.coe_coe] at hv ⊢
    simp [flatProjection, horizontal_boxCoords_euclidVectorL, ← hv, hB]
  simp only [planeAxis, rangeStarProjection_eq_starProjection (isIdempotentElem_flatProjection hP),
    rangeStarProjection_eq_starProjection (isIdempotentElem_flatProjection hP'),
    le_antisymm (key hP' h.le) (key hP h.ge)]

variable (P : (Fin (k + n) → ℝ) →L[ℝ] (Fin (k + n) → ℝ))

/-- The projection along the coordinate onto the line of that vector, a tangent projection with
its lift and no slope. -/
def axisProjection : SheetSpace k n →L[ℝ] SheetSpace k n :=
  (innerSL ℝ (horizontalVector r)).smulRight
    (euclidVectorL (k + (n + 1)) (horizontalIncl k n (planeAxis r P)))

/-- Its values have no vertical coordinate. -/
theorem inner_verticalVector_axisProjection (v : SheetSpace k n) :
    ⟪verticalVector k n, axisProjection r P v⟫_ℝ = 0 := by
  simp [axisProjection, real_inner_comm _ (verticalVector k n),
    inner_verticalVector, euclidVectorL_inr, horizontalIncl]

/-- Its free coordinate at the coordinate vector. -/
theorem inner_axisProjection_horizontalVector :
    ⟪horizontalVector r, axisProjection r P (horizontalVector r)⟫_ℝ = planeAxis r P r := by
  simp [axisProjection, norm_horizontalVector, inner_horizontalVector, horizontalIncl,
    euclidVectorL_inr]

/-- It kills the vertical. -/
theorem axisProjection_verticalVector : axisProjection r P (verticalVector k n) = 0 := by
  simp [axisProjection, real_inner_comm (verticalVector k n),
    inner_verticalVector_horizontalVector]

/-- Its slope vanishes. -/
theorem graphSlope_axisProjection :
    graphSlope (verticalVector k n) (axisProjection r P) = 0 := by
  simp [graphSlope, axisProjection_verticalVector]

/-- Its lift is the vector with free coordinate one. -/
theorem graphLift_axisProjection :
    graphLift (verticalVector k n) (horizontalVector r) (axisProjection r P) =
      (planeAxis r P r)⁻¹ •
        euclidVectorL (k + (n + 1)) (horizontalIncl k n (planeAxis r P)) := by
  rw [graphLift, inner_axisProjection_horizontalVector, inner_verticalVector_axisProjection]
  simp [axisProjection, norm_horizontalVector]

/-- **The shears from a tangent plane over a plane to this plane taken horizontally**, run back to
the identity. -/
def flatPath (Q : Plane k (n + 1)) (τ : I) : SheetSpace k n →L[ℝ] SheetSpace k n :=
  graphShear (verticalVector k n) (horizontalVector r) (1 - Q.1) (axisProjection r P) (1 - τ)

/-- They end at the identity. -/
theorem flatPath_one (Q : Plane k (n + 1)) : flatPath r P Q 1 = 1 := by
  simp [flatPath]

variable {r} {P} {Q G : Plane k (n + 1)}

/-- They are shears, when the plane moves the coordinate left free. -/
theorem isShearMap_flatPath (hQ : Q.1 (horizontalVector r) ≠ horizontalVector r)
    (hP : planeAxis r P r ≠ 0) (τ : I) :
    IsShearMap (verticalVector k n) (horizontalVector r) (flatPath r P Q τ) :=
  isShearMap_graphShear norm_verticalVector (inner_verticalVector_horizontalVector r) (by
    rw [inner_graphLift_right (inner_verticalVector_horizontalVector r) (inner_sub_ne_zero hQ),
      inner_graphLift_right (inner_verticalVector_horizontalVector r)
        (by rwa [inner_axisProjection_horizontalVector])]) _

/-- They move continuously. -/
theorem continuous_flatPath {Y : Type*} [TopologicalSpace Y] {q : Y → Plane k (n + 1)}
    {A : Y → (Fin (k + n) → ℝ) →L[ℝ] (Fin (k + n) → ℝ)} (hq : Continuous q) (hA : Continuous A)
    (he : ∀ y, (q y).1 (verticalVector k n) ≠ 0)
    (hf : ∀ y, (q y).1 (horizontalVector r) ≠ horizontalVector r)
    (hA₁ : ∀ y u, A y (A y u) = A y u) (hA₀ : ∀ y, planeAxis r (A y) r ≠ 0) :
    Continuous fun x : Y × I ↦ flatPath r (A x.1) (q x.1) x.2 := by
  have hflat : Continuous fun y ↦ flatProjection (k := k) (n := n) (A y) :=
    continuous_const.clm_comp (continuous_const.clm_comp (hA.clm_comp continuous_const))
  have hR : Continuous fun y ↦ rangeStarProjection (flatProjection (k := k) (n := n) (A y)) :=
    continuous_iff_continuousAt.2 fun y ↦
      (contDiffAt_rangeStarProjection (isIdempotentElem_flatProjection (hA₁ y))).continuousAt.comp
        (f := fun y ↦ flatProjection (A y)) hflat.continuousAt
  have hp : Continuous fun y ↦ axisProjection r (A y) :=
    ((ContinuousLinearMap.smulRightL ℝ (SheetSpace k n) (SheetSpace k n) _).continuous.comp
      ((euclidVectorL (k + (n + 1))).continuous.comp ((horizontalIncl k n).continuous.comp
        ((horizontal k n).continuous.comp ((boxCoords _).continuous.comp
          (hR.clm_apply continuous_const))))))
  have hs : Continuous fun y ↦ graphShift (verticalVector k n) (horizontalVector r) (1 - (q y).1)
      (axisProjection r (A y)) :=
    continuous_iff_continuousAt.2 fun y ↦
      (continuousAt_graphShift (inner_sub_ne_one norm_verticalVector (he y))
        (by simp [axisProjection_verticalVector]) (inner_sub_ne_zero (hf y))
        (by simpa [inner_axisProjection_horizontalVector] using hA₀ y)).comp
          (f := fun y ↦ (1 - (q y).1, axisProjection r (A y)))
          ((continuous_const.sub (continuous_subtype_val.comp hq)).prodMk hp).continuousAt
  exact continuous_const.add
    ((continuous_const.sub (continuous_subtype_val.comp continuous_snd)).smul
      (hs.comp continuous_fst))

/-- **They take the tangent vectors over the plane into it**, horizontally. -/
theorem flatPath_zero_apply
    (he : Q.1 (verticalVector k n) ≠ 0) (hf : Q.1 (horizontalVector r) ≠ horizontalVector r)
    (hover : ∀ t, Q.1 t = 0 → ⟪horizontalVector r, t⟫_ℝ = 0 →
      P (horizontal k n (boxCoords _ t)) = horizontal k n (boxCoords _ t))
    (hidem : ∀ u, P (P u) = P u) {y : SheetSpace k n} (hy : Q.1 y = 0) :
    ⟪verticalVector k n, flatPath r P Q 0 y⟫_ℝ = 0 ∧
      P (horizontal k n (boxCoords _ (flatPath r P Q 0 y))) =
        horizontal k n (boxCoords _ (flatPath r P Q 0 y)) := by
  set e : SheetSpace k n := verticalVector k n with he'
  set f : SheetSpace k n := horizontalVector r with hf'
  have hne : ‖e‖ = 1 := norm_verticalVector
  have hef : ⟪e, f⟫_ℝ = 0 := inner_verticalVector_horizontalVector r
  have hQi : ∀ x, Q.1 (Q.1 x) = Q.1 x := fun x ↦ DFunLike.congr_fun Q.2.1.isIdempotentElem.eq x
  have hslope : ⟪graphSlope e (1 - Q.1), y⟫_ℝ = ⟪e, y⟫_ℝ :=
    inner_graphSlope_of_apply_eq Q.2.1.one_sub.isSelfAdjoint (inner_sub_ne_one hne he)
      (by simp [hy])
  set v : SheetSpace k n := (planeAxis r P r)⁻¹ •
    euclidVectorL (k + (n + 1)) (horizontalIncl k n (planeAxis r P)) with hv'
  have hval : flatPath r P Q 0 y = y + (⟪f, y⟫_ℝ • (v - graphLift e f (1 - Q.1)) -
      ⟪e, y⟫_ℝ • e) := by
    rw [flatPath, graphShear_apply, ← he', ← hf', graphShift_apply, show
      graphSlope e (axisProjection r P) = 0 from graphSlope_axisProjection r P, show
      graphLift e f (axisProjection r P) = v from graphLift_axisProjection r P, zero_sub,
      inner_neg_left, inner_zero_left, zero_mul, add_zero, hslope, neg_smul, ← sub_eq_add_neg,
      Set.Icc.coe_zero, sub_zero, one_smul]
  refine ⟨?_, ?_⟩
  · have hev : ⟪e, v⟫_ℝ = 0 := by
      rw [hv', inner_smul_right, he', real_inner_comm, inner_verticalVector, euclidVectorL_inr]
      simp [horizontalIncl]
    simp [hval, inner_add_right, inner_sub_right, inner_smul_right, hev, inner_graphLift hne, hne]
  · set c := ⟪f, y⟫_ℝ * (⟪f, (1 - Q.1) f⟫_ℝ)⁻¹ with hc
    set t := y - c • (1 - Q.1) f with ht
    have htk : Q.1 t = 0 := by simp [ht, hy, hQi]
    have htf : ⟪f, t⟫_ℝ = 0 := by
      rw [ht, inner_sub_right, inner_smul_right, hc, mul_assoc,
        inv_mul_cancel₀ (inner_sub_ne_zero hf), mul_one, sub_self]
    have hlift : ⟪f, y⟫_ℝ • graphLift e f (1 - Q.1) =
        c • ((1 - Q.1) f - ⟪e, (1 - Q.1) f⟫_ℝ • e) := by
      rw [graphLift, smul_smul, hc]
    have he0 : horizontal k n (boxCoords _ e) = 0 := by
      funext i
      simp [he', verticalVector, horizontal, boxCoords, euclidVectorL_inr, lastUnit,
        Fin.castSucc_ne_last]
    have hf1 : horizontal k n (boxCoords _ v) = (planeAxis r P r)⁻¹ • planeAxis r P := by
      funext i
      simp [hv', horizontal, boxCoords, euclidVectorL_inr, horizontalIncl]
    have hh : horizontal k n (boxCoords _ (flatPath r P Q 0 y)) =
        horizontal k n (boxCoords _ t) + ⟪f, y⟫_ℝ • (planeAxis r P r)⁻¹ • planeAxis r P := by
      rw [hval, smul_sub, hlift]
      simp only [ht, map_add, map_sub, map_smul, he0, hf1, smul_zero, sub_zero]
      abel
    rw [hh, map_add, map_smul, map_smul, hover t htk htf, apply_planeAxis r hidem]

variable (r) in
/-- **The maps from the tangent plane of a source to the tangent planes of a graph**, blended at
the share `a` between the shear of the two and the shift by `ℓ` after the shear to a horizontal
plane, the source having waited for the share `b`. -/
def relabelPath (P : (Fin (k + n) → ℝ) →L[ℝ] (Fin (k + n) → ℝ)) (Q G : Plane k (n + 1))
    (ℓ : StrongDual ℝ (SheetSpace k n)) (a b : ℝ) (t : I) :
    SheetSpace k n →L[ℝ] SheetSpace k n :=
  (1 - a) • shearPath (verticalVector k n) (horizontalVector r) Q G (waitTime b t) +
    a • (1 + ((1 - (t : ℝ)) • ℓ).smulRight (verticalVector k n)).comp
      (flatPath r P Q (waitTime b t))

/-- They end at the identity. -/
theorem relabelPath_one (Q G : Plane k (n + 1)) (ℓ : StrongDual ℝ (SheetSpace k n)) (a b : ℝ) :
    relabelPath r P Q G ℓ a b 1 = 1 := by
  refine ContinuousLinearMap.ext fun v ↦ ?_
  simp [relabelPath, waitTime_one, shearPath_one, flatPath_one, ← add_smul]

/-- **They are injective.** -/
theorem isShearMap_relabelPath (h : IsShearable (verticalVector k n) (horizontalVector r) Q G)
    (hP : planeAxis r P r ≠ 0) {ℓ : StrongDual ℝ (SheetSpace k n)}
    (hℓ : ℓ (verticalVector k n) = 0) (a b : ℝ) (t : I) :
    IsShearMap (verticalVector k n) (horizontalVector r) (relabelPath r P Q G ℓ a b t) :=
  have hfe : ⟪horizontalVector r, verticalVector k n⟫_ℝ = 0 :=
    (real_inner_comm _ _).trans (inner_verticalVector_horizontalVector r)
  (isShearMap_graphShear norm_verticalVector (inner_verticalVector_horizontalVector r)
      (by rw [inner_graphLift_right (inner_verticalVector_horizontalVector r)
          (inner_sub_ne_zero h.axis_source),
        inner_graphLift_right (inner_verticalVector_horizontalVector r)
          (inner_sub_ne_zero h.axis_target)]) _).blend
    ((isShearMap_one_add_smulRight hfe (by simp [hℓ])).comp
      (isShearMap_flatPath h.axis_source hP _)) a

/-- **They move continuously.** -/
theorem continuous_relabelPath {Y : Type*} [TopologicalSpace Y] {p q : Y → Plane k (n + 1)}
    {ℓ : Y → StrongDual ℝ (SheetSpace k n)} {a b : Y → ℝ} (hp : Continuous p) (hq : Continuous q)
    (h : ∀ y, IsShearable (verticalVector k n) (horizontalVector r) (p y) (q y))
    {A : Y → (Fin (k + n) → ℝ) →L[ℝ] (Fin (k + n) → ℝ)} (hA : Continuous A)
    (hA₁ : ∀ y u, A y (A y u) = A y u) (hA₀ : ∀ y, planeAxis r (A y) r ≠ 0)
    (hℓ : Continuous ℓ) (ha : Continuous a) (hb : Continuous b) :
    Continuous fun x : Y × I ↦
      relabelPath r (A x.1) (p x.1) (q x.1) (ℓ x.1) (a x.1) (b x.1) x.2 := by
  have hw : Continuous fun x : Y × I ↦ (x.1, waitTime (b x.1) x.2) :=
    continuous_fst.prodMk (continuous_waitTime.comp
      ((hb.comp continuous_fst).prodMk (continuous_subtype_val.comp continuous_snd)))
  have hshift : Continuous fun x : Y × I ↦
      ((1 - (x.2 : ℝ)) • ℓ x.1).smulRight (verticalVector k n) :=
    ((ContinuousLinearMap.smulRightL ℝ (SheetSpace k n) (SheetSpace k n)).continuous.comp
      ((continuous_const.sub (continuous_subtype_val.comp continuous_snd)).smul
        (hℓ.comp continuous_fst))).clm_apply continuous_const
  exact ((continuous_const.sub (ha.comp continuous_fst)).smul
      ((continuous_shearPath norm_verticalVector hp hq h).comp hw)).add
    ((ha.comp continuous_fst).smul ((continuous_const.add hshift).clm_comp
      ((continuous_flatPath hp hA (fun y ↦ (h y).apply_source) (fun y ↦ (h y).axis_source)
        hA₁ hA₀).comp
        hw)))

/-- At the share zero they are the shears. -/
theorem relabelPath_zero (Q G : Plane k (n + 1)) (ℓ : StrongDual ℝ (SheetSpace k n)) (t : I) :
    relabelPath r P Q G ℓ 0 0 t = shearPath (verticalVector k n) (horizontalVector r) Q G t := by
  refine ContinuousLinearMap.ext fun v ↦ ?_
  simp [relabelPath, Generation.waitTime_of_zero]

/-- At the share one they are the shift after the shear to the horizontal plane. -/
theorem relabelPath_share_one (Q G : Plane k (n + 1)) (ℓ : StrongDual ℝ (SheetSpace k n)) (b : ℝ)
    (t : I) :
    relabelPath r P Q G ℓ 1 b t = (1 + ((1 - (t : ℝ)) • ℓ).smulRight (verticalVector k n)).comp
      (flatPath r P Q (waitTime b t)) := by
  refine ContinuousLinearMap.ext fun v ↦ ?_
  simp [relabelPath]

end TangleGeneral.Higher

end
