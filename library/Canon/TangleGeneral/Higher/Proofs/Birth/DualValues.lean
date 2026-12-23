import Canon.TangleGeneral.Higher.Proofs.Birth.DualStage
import Canon.TangleGeneral.Higher.Proofs.Birth.LabelStage
import Canon.TangleGeneral.Higher.Proofs.Birth.PlaneProjection

/-!
# The values on the way of a move to another framing and product

While the rows and the product of a straight member move, the marks at a source point move along
the segment to those of the end, changed on the tangent plane of the point: there the covectors up
to the axis are the rows of the first clock on the horizontal coordinates and the product is the
split product of that clock.  The projections used are those orthogonal for the marks at both
ends, so marks which already have these values there start and end the segment.  The source with
these values has the planes of the old one and is natural.

## Main definitions

* `TangleGeneral.Higher.DualEnds.valueAt`: the marks on the way at one parameter.
* `TangleGeneral.Higher.DualEnds.valueMap`: **the maps of the values of a source.**

## Main results

* `TangleGeneral.Higher.IsDualEnds.weightedDot_valueAt`, `DualEnds.dotProduct_valueAt`: **on the
  tangent plane these are the product and rows of the clock.**
* `TangleGeneral.Higher.IsDualEnds.valueAt_zero`, `valueAt_one`: the ends.
* `TangleGeneral.Higher.changeValues_valueMap_spatial`: **the changed sources are natural.**
-/

open Matrix Set HigherBord HigherTangle
open TangleGeneral.Continuous (Plane markProj)
open TangleGeneral.Labels (LabelledSimplex pathStart points)
open scoped ContDiff unitInterval

attribute [local instance] RealGrassmannian.topology

noncomputable section

namespace TangleGeneral.Higher

variable {k n i l : ℕ}

/-- A form of the horizontal coordinates on all coordinates. -/
def horizontalForm (G : Matrix (Fin (k + n)) (Fin (k + n)) ℝ) :
    Matrix (Fin (k + (n + 1))) (Fin (k + (n + 1))) ℝ :=
  (LinearMap.toMatrix' (horizontal k n).toLinearMap)ᵀ * G *
    LinearMap.toMatrix' (horizontal k n).toLinearMap

/-- Its values. -/
theorem dotProduct_horizontalForm (G : Matrix (Fin (k + n)) (Fin (k + n)) ℝ)
    (u v : Fin (k + (n + 1)) → ℝ) :
    u ⬝ᵥ horizontalForm G *ᵥ v = horizontal k n u ⬝ᵥ G *ᵥ horizontal k n v := by
  rw [horizontalForm, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec u, vecMul_transpose,
    LinearMap.toMatrix'_mulVec, LinearMap.toMatrix'_mulVec]
  rfl

namespace DualEnds

variable {ι : Type*} [Fintype ι] (D : DualEnds k n i l)
  (R₀ : ι → Matrix (Fin (i + 1)) (Fin (k + n)) ℝ) (a₀ : ι) (τ : (Fin (l + 1) → ℝ) → ℝ)

/-- The first clock as a point of the interval. -/
def clockPoint (u : Fin (l + 1) → ℝ) : I :=
  ⟨rowClock τ u, pieceClock_mem _ _⟩

/-- The covectors on the tangent plane: the rows up to the axis, the others as they are. -/
def rowCovectors (u : Fin (l + 1) → ℝ) (v : Mark k n) (a : Fin (n + 1)) :
    Fin (k + (n + 1)) → ℝ :=
  if h : (a : ℕ) ≤ i then
    (D.fieldsAt τ R₀ a₀).rows u ⟨a, Nat.lt_succ_of_le h⟩ ᵥ*
      LinearMap.toMatrix' (horizontal k n).toLinearMap
  else v.1 a

/-- **The marks on the way at one parameter**, over a source plane. -/
def valueAt (Q : Plane k (n + 1)) (u : Fin (l + 1) → ℝ) (w₀ w₁ : Mark k n) : Mark k n :=
  Mark.blend (splitProjection (tangentMatrix Q) w₀.2.1) (splitProjection (tangentMatrix Q) w₁.2.1)
    (horizontalForm ((D.fieldsAt τ R₀ a₀).splitForm u))
    (D.rowCovectors R₀ a₀ τ u (Mark.segment w₀ w₁ (clockPoint τ u))) w₀ w₁ (clockPoint τ u)

/-- Its weights move straight. -/
theorem weights_valueAt (Q : Plane k (n + 1)) (u : Fin (l + 1) → ℝ) (w₀ w₁ : Mark k n) :
    (D.valueAt R₀ a₀ τ Q u w₀ w₁).2.2 =
      (1 - rowClock τ u) • w₀.2.2 + rowClock τ u • w₁.2.2 :=
  rfl

/-- **On the tangent plane the covectors up to the axis are the rows of the clock.** -/
theorem dotProduct_valueAt (Q : Plane k (n + 1)) (u : Fin (l + 1) → ℝ) (w₀ w₁ : Mark k n)
    {x : Fin (k + (n + 1)) → ℝ} (hx : tangentMatrix Q *ᵥ x = x) {a : Fin (n + 1)}
    (ha : (a : ℕ) ≤ i) :
    (D.valueAt R₀ a₀ τ Q u w₀ w₁).1 a ⬝ᵥ x =
      ((D.fieldsAt τ R₀ a₀).rows u *ᵥ horizontal k n x) ⟨a, Nat.lt_succ_of_le ha⟩ := by
  have hfix := fun q ↦ (splitProjection_mulVec_eq_iff (tangentMatrix_mul_self Q)
    (isSymm_tangentMatrix Q) q x).2 hx
  rw [valueAt, Mark.dotProduct_blend _ _ (hfix _) (hfix _), rowCovectors, dif_pos ha,
    ← dotProduct_mulVec, LinearMap.toMatrix'_mulVec]
  rfl

/-- Beyond the axis they move straight. -/
theorem dotProduct_valueAt_of_lt (Q : Plane k (n + 1)) (u : Fin (l + 1) → ℝ) (w₀ w₁ : Mark k n)
    (x : Fin (k + (n + 1)) → ℝ) {a : Fin (n + 1)} (ha : i < (a : ℕ)) :
    (D.valueAt R₀ a₀ τ Q u w₀ w₁).1 a ⬝ᵥ x =
      (Mark.segment w₀ w₁ (clockPoint τ u)).1 a ⬝ᵥ x := by
  rw [valueAt, Mark.blend, Mark.dotProduct_replaceOn, rowCovectors, dif_neg (Nat.not_le.2 ha),
    ← dotProduct_add, add_sub_cancel]

/-- Equal data at two parameters and equal times there give equal marks. -/
theorem valueAt_congr {m : ℕ} {D' : DualEnds k n i m} {τ' : (Fin (m + 1) → ℝ) → ℝ}
    {u : Fin (l + 1) → ℝ} {u' : Fin (m + 1) → ℝ} (h : D.fixed u = D'.fixed u')
    (hτ : τ u = τ' u') :
    ∀ Q w₀ w₁, D.valueAt R₀ a₀ τ Q u w₀ w₁ = D'.valueAt R₀ a₀ τ' Q u' w₀ w₁ := by
  intro Q w₀ w₁
  have e : ∀ {o : ℕ} (E : DualEnds k n i o) ρ v, E.valueAt R₀ a₀ ρ Q v w₀ w₁ =
      (E.fixed v).valueAt R₀ a₀ (fun _ ↦ ρ v) Q 0 w₀ w₁ := fun _ _ _ ↦ rfl
  rw [e D, e D', h, hτ]

end DualEnds

namespace IsDualEnds

variable {ι : Type*} [Fintype ι] {R₀ : ι → Matrix (Fin (i + 1)) (Fin (k + n)) ℝ} {a₀ : ι}
  {D : DualEnds k n i l} (h : IsDualEnds R₀ a₀ D) {τ : (Fin (l + 1) → ℝ) → ℝ}
  (hτ : ContDiff ℝ ∞ τ) {Q : Plane k (n + 1)} {u : Fin (l + 1) → ℝ} {w₀ w₁ : Mark k n}
include h hτ

/-- Where the vertical is not tangent the form is an inner product on the plane. -/
theorem horizontalForm_pos (hQ : Q.1 (verticalVector k n) ≠ 0) (q : InnerProduct (k + (n + 1)))
    (x : Fin (k + (n + 1)) → ℝ) (hx : splitProjection (tangentMatrix Q) q *ᵥ x = x) (hx₀ : x ≠ 0) :
    0 < x ⬝ᵥ horizontalForm ((D.fieldsAt τ R₀ a₀).splitForm u) *ᵥ x := by
  rw [dotProduct_horizontalForm]
  exact ((h.isDualFields_fieldsAt τ hτ).posDef_splitForm u).dotProduct_mulVec_pos
    (horizontal_ne_zero hQ ((splitProjection_mulVec_eq_iff (tangentMatrix_mul_self Q)
      (isSymm_tangentMatrix Q) q x).1 hx) hx₀)

/-- The form is symmetric. -/
theorem isSymm_horizontalForm (u : Fin (l + 1) → ℝ) :
    (horizontalForm ((D.fieldsAt τ R₀ a₀).splitForm u)).IsSymm := by
  have hG : ((D.fieldsAt τ R₀ a₀).splitForm u)ᵀ = (D.fieldsAt τ R₀ a₀).splitForm u := by
    simpa [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial] using
      ((h.isDualFields_fieldsAt τ hτ).posDef_splitForm u).isHermitian
  rw [Matrix.IsSymm, horizontalForm, transpose_mul, transpose_mul, transpose_transpose, hG,
    Matrix.mul_assoc]

/-- **On the tangent plane the product is the split product of the clock.** -/
theorem weightedDot_valueAt (hQ : Q.1 (verticalVector k n) ≠ 0) {x y : Fin (k + (n + 1)) → ℝ}
    (hx : tangentMatrix Q *ᵥ x = x) (hy : tangentMatrix Q *ᵥ y = y) :
    weightedDot (D.valueAt R₀ a₀ τ Q u w₀ w₁).2.1 x y =
      horizontal k n x ⬝ᵥ (D.fieldsAt τ R₀ a₀).splitForm u *ᵥ horizontal k n y := by
  have hE := tangentMatrix_mul_self Q
  have hs := isSymm_tangentMatrix Q
  rw [DualEnds.valueAt, Mark.weightedDot_blend _ _
    (splitProjection_mul_splitProjection hE hs _ _) (splitProjection_mul_splitProjection hE hs _ _)
    (h.isSymm_horizontalForm hτ u) (h.horizontalForm_pos hτ hQ _)
    ((splitProjection_mulVec_eq_iff hE hs _ x).2 hx)
    ((splitProjection_mulVec_eq_iff hE hs _ x).2 hx)
    ((splitProjection_mulVec_eq_iff hE hs _ y).2 hy)
    ((splitProjection_mulVec_eq_iff hE hs _ y).2 hy), dotProduct_horizontalForm]

omit h hτ in
/-- **Where the clock is zero a mark with these values on the plane starts.** -/
theorem valueAt_zero (hc : DualEnds.rowClock τ u = 0)
    (hℓ : ∀ (a : Fin (n + 1)) (ha : (a : ℕ) ≤ i) x, tangentMatrix Q *ᵥ x = x → w₀.1 a ⬝ᵥ x =
      ((D.fieldsAt τ R₀ a₀).rows u *ᵥ horizontal k n x) ⟨a, Nat.lt_succ_of_le ha⟩)
    (hG : ∀ x y, tangentMatrix Q *ᵥ x = x → tangentMatrix Q *ᵥ y = y → weightedDot w₀.2.1 x y =
      horizontal k n x ⬝ᵥ (D.fieldsAt τ R₀ a₀).splitForm u *ᵥ horizontal k n y) :
    D.valueAt R₀ a₀ τ Q u w₀ w₁ = w₀ := by
  have hE := tangentMatrix_mul_self Q
  have hs := isSymm_tangentMatrix Q
  have hc' : DualEnds.clockPoint τ u = 0 := Subtype.ext hc
  have hfix := fun q x ↦ (splitProjection_mulVec_eq_iff hE hs q x).1
  rw [DualEnds.valueAt, hc']
  refine Mark.blend_zero _ _ (splitProjection_mul_splitProjection hE hs _ _) (fun a x hx ↦ ?_)
    (fun x y hx hy ↦ by rw [hG x y (hfix _ _ hx) (hfix _ _ hy), dotProduct_horizontalForm])
    fun x y hx hy ↦ weightedDot_splitProjection hE hs _ hx hy
  rw [DualEnds.rowCovectors, Mark.segment_zero]
  split_ifs with ha
  · rw [hℓ a ha x (hfix _ _ hx), ← dotProduct_mulVec, LinearMap.toMatrix'_mulVec]
    rfl
  · rfl

omit h hτ in
/-- **Where it is one a mark with these values ends.** -/
theorem valueAt_one (hc : DualEnds.rowClock τ u = 1)
    (hℓ : ∀ (a : Fin (n + 1)) (ha : (a : ℕ) ≤ i) x, tangentMatrix Q *ᵥ x = x → w₁.1 a ⬝ᵥ x =
      ((D.fieldsAt τ R₀ a₀).rows u *ᵥ horizontal k n x) ⟨a, Nat.lt_succ_of_le ha⟩)
    (hG : ∀ x y, tangentMatrix Q *ᵥ x = x → tangentMatrix Q *ᵥ y = y → weightedDot w₁.2.1 x y =
      horizontal k n x ⬝ᵥ (D.fieldsAt τ R₀ a₀).splitForm u *ᵥ horizontal k n y) :
    D.valueAt R₀ a₀ τ Q u w₀ w₁ = w₁ := by
  have hE := tangentMatrix_mul_self Q
  have hs := isSymm_tangentMatrix Q
  have hc' : DualEnds.clockPoint τ u = 1 := Subtype.ext hc
  have hfix := fun q x ↦ (splitProjection_mulVec_eq_iff hE hs q x).1
  rw [DualEnds.valueAt, hc']
  refine Mark.blend_one _ _ (splitProjection_mul_splitProjection hE hs _ _) (fun a x hx ↦ ?_)
    (fun x y hx hy ↦ by rw [hG x y (hfix _ _ hx) (hfix _ _ hy), dotProduct_horizontalForm])
    fun x y hx hy ↦ weightedDot_splitProjection hE hs _ hx hy
  rw [DualEnds.rowCovectors, Mark.segment_one]
  split_ifs with ha
  · rw [hℓ a ha x (hfix _ _ hx), ← dotProduct_mulVec, LinearMap.toMatrix'_mulVec]
    rfl
  · rfl

/-- **The marks on the way move continuously.** -/
theorem continuous_valueAt {Y : Type*} [TopologicalSpace Y] {Qs : Y → Plane k (n + 1)}
    {us : Y → Fin (l + 1) → ℝ} {v₀ v₁ : Y → Mark k n} (hQc : Continuous Qs) (huc : Continuous us)
    (hv₀ : Continuous v₀) (hv₁ : Continuous v₁)
    (hQ : ∀ y, (Qs y).1 (verticalVector k n) ≠ 0) :
    Continuous fun y ↦ D.valueAt R₀ a₀ τ (Qs y) (us y) (v₀ y) (v₁ y) := by
  have hF := h.isDualFields_fieldsAt τ hτ
  have hE : Continuous fun y ↦ tangentMatrix (Qs y) := continuous_tangentMatrix.comp hQc
  have hP : ∀ {v : Y → Mark k n}, Continuous v →
      Continuous fun y ↦ splitProjection (tangentMatrix (Qs y)) (v y).2.1 := fun hv ↦
    continuous_splitProjection hE hv.snd.fst (fun y ↦ tangentMatrix_mul_self _)
      fun y ↦ isSymm_tangentMatrix _
  have hS : Continuous fun y ↦ (D.fieldsAt τ R₀ a₀).splitForm (us y) :=
    continuous_pi fun a ↦ continuous_pi fun b ↦ (hF.contDiff_splitForm a b).continuous.comp huc
  have hc : Continuous fun y ↦ DualEnds.clockPoint τ (us y) :=
    ((((contDiff_pieceClock 0).comp hτ).continuous).comp huc).subtype_mk _
  refine Mark.continuous_blend (hP hv₀) (hP hv₁)
    ((continuous_const.matrix_mul hS).matrix_mul continuous_const) ?_ hv₀ hv₁ hc
    (fun y ↦ splitProjection_mul_splitProjection (tangentMatrix_mul_self _)
      (isSymm_tangentMatrix _) _ _)
    (fun y ↦ splitProjection_mul_splitProjection (tangentMatrix_mul_self _)
      (isSymm_tangentMatrix _) _ _)
    (fun y ↦ h.isSymm_horizontalForm hτ _) fun y ↦ h.horizontalForm_pos hτ (hQ y) _
  refine continuous_pi fun a ↦ ?_
  by_cases ha : (a : ℕ) ≤ i
  · simp only [DualEnds.rowCovectors, dif_pos ha]
    exact Continuous.matrix_vecMul (continuous_pi fun b ↦
      (hF.contDiff_rows _ b).continuous.comp huc) continuous_const
  · simp only [DualEnds.rowCovectors, dif_neg ha]
    exact ((continuous_const.sub (continuous_subtype_val.comp hc)).smul
      ((continuous_apply a).comp hv₀.fst)).add
        ((continuous_subtype_val.comp hc).smul ((continuous_apply a).comp hv₁.fst))

end IsDualEnds

section Source

variable {X : Type} [TopologicalSpace X] {π : C(X, Plane k (n + 1))}
  {kk : Fin (k + (n + 1)) → ℕ}
  {ρ : LabelledSimplex (r := 0) (e := k) (n := n + 1) (pathStart (markProj π (Mark k n))) kk l}
  {o : C(ExtSimplex l, EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + (n + 1))))}
  {ι : Type*} [Fintype ι] {R₀ : ι → Matrix (Fin (i + 1)) (Fin (k + n)) ℝ} {a₀ : ι}

/-- The planes of the source at its points. -/
def sourcePlanes (ho : ∀ s, o s ∈ fibre ρ.M s) : C(ExtSimplex l, Plane k (n + 1)) :=
  (pathStart (markProj π (Mark k n))).comp (ρ.label.comp
    ⟨fun s ↦ ⟨(o s, s), ho s⟩, (o.continuous.prodMk continuous_id).subtype_mk _⟩)

namespace DualEnds

variable (D : DualEnds k n i l) (h : IsDualEnds R₀ a₀ D) (ho : ∀ s, o s ∈ fibre ρ.M s)
  (hv : ∀ s, (sourcePlanes ho s).1 (verticalVector k n) ≠ 0)
  (m₁ : C(ExtSimplex l, Mark k n)) (w : Fin (l + 1) → ℝ)

/-- **The maps of the values of a source** at times of the vertices, to the marks `m₁`. -/
def valueMap : C(ExtSimplex l × Mark k n, Mark k n) :=
  ⟨fun q ↦ D.valueAt R₀ a₀ (StraightFrame.moveTime w) (sourcePlanes ho q.1) q.1.1 q.2 (m₁ q.1),
    h.continuous_valueAt (DualEnds.contDiff_moveTime w)
      ((sourcePlanes ho).continuous.comp continuous_fst)
      (continuous_subtype_val.comp continuous_fst) continuous_snd
      (m₁.continuous.comp continuous_fst) fun q ↦ hv q.1⟩

/-- Its values. -/
theorem valueMap_apply (s : ExtSimplex l) (v : Mark k n) :
    D.valueMap h ho hv m₁ w (s, v) =
      D.valueAt R₀ a₀ (StraightFrame.moveTime w) (sourcePlanes ho s) s.1 v (m₁ s) :=
  rfl

end DualEnds

/-- **The changed sources are natural.** -/
theorem changeValues_valueMap_spatial {m : ℕ} (φ : Fin (m + 1) → Fin (l + 1))
    {D : DualEnds k n i l} (h : IsDualEnds R₀ a₀ D) (ho : ∀ s, o s ∈ fibre ρ.M s)
    (hv : ∀ s, (sourcePlanes ho s).1 (verticalVector k n) ≠ 0) (m₁ : C(ExtSimplex l, Mark k n))
    (w : Fin (l + 1) → ℝ) {D' : DualEnds k n i m} (h' : IsDualEnds R₀ a₀ D')
    {o' : C(ExtSimplex m, EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + (n + 1))))}
    (ho' : ∀ s, o' s ∈ fibre (ρ.spatial φ).M s)
    (hv' : ∀ s, (sourcePlanes ho' s).1 (verticalVector k n) ≠ 0)
    (m₁' : C(ExtSimplex m, Mark k n)) (hoo : ∀ s, o' s = o (ExtSimplex.map φ s))
    (hD : ∀ s : ExtSimplex m, D'.fixed s.1 = D.fixed (ExtSimplex.map φ s).1)
    (hm : ∀ s, m₁' s = m₁ (ExtSimplex.map φ s)) :
    changeValues (D'.valueMap h' ho' hv' m₁' (w ∘ φ)) (ρ.spatial φ) =
      (changeValues (D.valueMap h ho hv m₁ w) ρ).spatial φ := by
  refine changeValues_spatial _ φ ρ _ fun s v ↦ ?_
  have hQ : sourcePlanes ho' s = sourcePlanes ho (ExtSimplex.map φ s) :=
    congrArg (fun q ↦ pathStart (markProj π (Mark k n)) (ρ.label q))
      (Subtype.ext (Prod.ext (hoo s) rfl))
  rw [DualEnds.valueMap_apply, DualEnds.valueMap_apply, hQ, hm]
  exact D'.valueAt_congr R₀ a₀ _ (hD s)
    (congrArg (fun a ↦ 1 - a) (congrFun (acrossScale_pushforward w _) s.1)) _ _ _

end Source

end TangleGeneral.Higher

end
