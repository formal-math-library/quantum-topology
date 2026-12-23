import Canon.TangleGeneral.Higher.Proofs.Birth.NormaliseAgain

/-!
# Scaling the coordinates with their marks

Multiplying each coordinate by a positive factor, the marks changed by the scales, leaves the
recorded vectors of marks as they were and multiplies the Hessians along the axis of a birth by
the factor of the last time.  So it keeps the forms of births, the stars and the new middle, with
no condition on the slopes, and factors natural in data deform the images of a first map, grown
from one by the values at the vertices.

## Main definitions

* `TangleGeneral.Higher.coordinateZoom`: the family with coordinates and marks scaled.
* `TangleGeneral.Higher.CoordinateFactors S`: natural positive factors for data.
* `TangleGeneral.Higher.CoordinateFactors.stage`: the deformation.

## Main results

* `TangleGeneral.Higher.hasMemberAxisData_coordinateZoom`: the data along the axis.
* `TangleGeneral.Higher.coordinateZoom_mem_birthPart`: **the part at the births is kept.**
* `TangleGeneral.Higher.coordinateZoom_mem_inf_newPart`: **so is its new middle.**
* `TangleGeneral.Higher.CoordinateFactors.toSimplex_stage_zero`, `toSimplex_stage_one`: the ends.
-/

open CategoryTheory Opposite Set Matrix HigherBord HigherTangle
open CobordismGeneral (IsOpenCondition)
open TangleGeneral.Generation (AmbientMove positionCoords newPart vertexRamp contDiff_vertexRamp
  vertexRamp_mem vertexRamp_comp vertexRamp_zero vertexRamp_one)
open TangleGeneral.Labels (LabelledSimplex pathStart Labelled)
open TangleGeneral.Local (Sub)
open TangleGeneral.Continuous
open scoped ContDiff

attribute [local instance] RealGrassmannian.topology

noncomputable section

-- The forms are valued in a space of linear maps, as in Mathlib's default.
set_option maxSynthPendingDepth 3

namespace TangleGeneral.Higher

variable {k n l j : ℕ} {p : Fin (n + 1)} {ι : Type*}
  {g : ι → Matrix (Fin (k + n)) (Fin (k + n)) ℝ} {X : Type} [TopologicalSpace X]
  {π : C(X, Plane k (n + 1))} {K : Fin (k + (n + 1)) → ℕ}

section Scale

variable {c : (Fin (l + 1) → ℝ) → Fin (k + (n + 1)) → ℝ} (hc : ContDiff ℝ ∞ c)
  (hpos : ∀ w i, 0 < c w i)

/-- The marks changed by the scales at each parameter. -/
def scaleValue : C((EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + (n + 1))) × ExtSimplex l) × Mark k n,
    Mark k n) :=
  ⟨fun q ↦ q.2.scale (c q.1.2.1),
    (filtrationCondition k n 0).continuous_scale
      (hc.continuous.comp (continuous_subtype_val.comp continuous_fst.snd))
      (fun _ i ↦ (hpos _ i).ne') continuous_snd⟩

variable
  (ρ : LabelledSimplex (r := 0) (e := k) (n := n + 1) (pathStart (markProj π (Mark k n))) K l)

/-- **The family with coordinates multiplied by the factors and marks scaled**, in the intervals
multiplied by them. -/
def coordinateZoom :
    LabelledSimplex (r := 0) (e := k) (n := n + 1) (pathStart (markProj π (Mark k n))) K l :=
  zoomValued (b := fun _ ↦ 0) (a := fun w ↦ (c w)⁻¹) contDiff_const
    (contDiff_pi.2 fun i ↦ (contDiff_pi.1 hc i).inv fun w ↦ (hpos w i).ne')
    (fun w i ↦ inv_pos.2 (hpos w i)) (scaleValue hc hpos) ρ

/-- A change of scales reads the covectors and the product through the diagonal matrix. -/
theorem scale_eq_pushMatrix {D : Matrix (Fin (k + (n + 1))) (Fin (k + (n + 1))) ℝ}
    {a : Fin (k + (n + 1)) → ℝ} (ha : ∀ i, 0 < a i) (hD : D = diagonal a) (μ : Mark k n) :
    (μ.scale a).1 = (μ.pushMatrix D).1 ∧ (μ.scale a).2.1 = μ.2.1.pushMatrix D := by
  subst hD
  have hu : IsUnit (diagonal a) :=
    Matrix.isUnit_diagonal.2 (Pi.isUnit_iff.2 fun i ↦ isUnit_iff_ne_zero.2 (ha i).ne')
  have hinv : (diagonal a)⁻¹ = diagonal fun i ↦ (a i)⁻¹ := by
    refine Matrix.inv_eq_right_inv ?_
    rw [diagonal_mul_diagonal, ← diagonal_one]
    exact congrArg _ (funext fun i ↦ mul_inv_cancel₀ (ha i).ne')
  refine ⟨funext fun r ↦ funext fun i ↦ ?_, Subtype.ext ?_⟩
  · simp [Mark.scale, Mark.pushMatrix, hu, hinv, vecMul_diagonal, div_eq_mul_inv]
  · simp [Mark.scale, InnerProduct.scale, InnerProduct.pushMatrix, hu, hinv, Real.exp_neg,
      Real.exp_log (ha _)]

variable {s : ExtSimplex l} {dom : Set ((Fin (n + 1) → ℝ) × (Fin 1 → ℝ))}
  {φ : (Fin (n + 1) → ℝ) × (Fin 1 → ℝ) → Fin (k + (n + 1)) → ℝ}
  {F : (Fin (n + 1) → ℝ) × (Fin 1 → ℝ) → ℝ} {sh : ℝ × (Fin 1 → ℝ) → Fin (n + 1) → ℝ}
  (h : IsBirthChart (l := 0) p (memberOverPoint ρ.M s) dom φ F sh)
include h

/-- **The data along the axis of the scaled member.** -/
theorem hasMemberAxisData_coordinateZoom
    (hdata : HasMemberAxisData p (IsPairClass g j) (simplexMembers ρ s) dom φ F) :
    let a := fun w ↦ (c w)⁻¹
    have ha : ContDiff ℝ ∞ a :=
      contDiff_pi.2 fun i ↦ (contDiff_pi.1 hc i).inv fun w ↦ (hpos w i).ne'
    let T := zoomCoords p 0 (zoomRatio p (a s.1))
    HasMemberAxisData p (IsPairClass g j) (simplexMembers (coordinateZoom hc hpos ρ) s)
      (zoomDomain (b := fun _ ↦ 0) contDiff_const ha (fun w i ↦ inv_pos.2 (hpos w i)) ρ p 0
        (zoomRatio p (a s.1)) s dom φ)
      (fun q ↦ (zoomMove (b := fun _ ↦ 0) contDiff_const ha
        fun w i ↦ inv_pos.2 (hpos w i)).invTimesAt s (φ (T q)))
      (zoomHeight p 0 0 (a s.1 (Fin.last (k + n))) (zoomRatio p (a s.1)) F) := by
  intro a ha T Y hY z hz
  set o := (ExtSimplex.vertex 0 : ExtSimplex 0).1
  set Φ := zoomMove (b := fun _ ↦ (0 : Fin (k + (n + 1)) → ℝ)) contDiff_const ha
    fun w i ↦ inv_pos.2 (hpos w i)
  obtain ⟨z₀, hz₀, hval⟩ := Φ.exists_value_moveLabelled ρ _ _ _ _ hz
  simp only [AmbientMove.timesAt_invTimesAt] at hz₀
  rw [hval]
  have hdiag : ∀ u : Fin (k + (n + 1)) → ℝ,
      diagonal (c s.1) *ᵥ u = fun i ↦ u i / a s.1 i := fun u ↦ by
    funext i
    simp [a, mulVec_diagonal, mul_comm]
  have hu : IsUnit (diagonal (c s.1)) :=
    Matrix.isUnit_diagonal.2 (Pi.isUnit_iff.2 fun i ↦ isUnit_iff_ne_zero.2 (hpos _ i).ne')
  refine hasAxisDataAt_zoomed (b := fun _ ↦ 0) contDiff_const ha
    (fun w i ↦ inv_pos.2 (hpos w i)) ρ h hY.1 ?_ hu hdiag
    (scale_eq_pushMatrix (hpos s.1) rfl _).1 (scale_eq_pushMatrix (hpos s.1) rfl z₀.1.1.2).2
    one_pos fun i ↦ ?_
  · have hT : T (Pi.single p Y, o) =
        (Pi.single p (0 + zoomRatio p (a s.1) p * Y), o) :=
      Prod.ext (single_add_mul_single _ _ _ Y) rfl
    show HasAxisDataAt p _ _ (sheetVelocity φ (T (Pi.single p Y, o))) _ _
    rw [hT] at hz₀ ⊢
    exact hdata _ (hT ▸ hY.1) z₀ hz₀
  · show Real.exp ((z₀.1.1.2.2.2 i.castSucc - 2 * Real.log (c s.1 i.castSucc)) / 2) / _ = _
    have := hpos s.1 i.castSucc
    rw [sub_div, Real.exp_sub, show 2 * Real.log (c s.1 i.castSucc) / 2 =
      Real.log (c s.1 i.castSucc) by ring, Real.exp_log this]
    simp only [a, Pi.inv_apply]
    field_simp

/-- **The scaled member has the form of a birth near the centred box.** -/
theorem hasBirthFormNear_coordinateZoom (hπ : ∀ x, (π x).toSubmodule = basePlane 0 k (n + 1))
    (hdata : HasMemberAxisData p (IsPairClass g j) (simplexMembers ρ s) dom φ F) :
    HasBirthFormNear p (IsPairClass g j) (simplexMembers (coordinateZoom hc hpos ρ) s) :=
  hasBirthFormNear_of_memberChart hπ
    (isBirthChart_zoomLabelled (x₀ := 0) _ _ _ ρ h (fun _ _ ↦ rfl) _)
    (hasMemberAxisData_coordinateZoom hc hpos ρ h hdata)

end Scale

section Part

variable {B : Sub (markedTangles π (Mark k n))}
  {d : (Fin (k + (n + 1)) → SimplexCategory)ᵒᵖ} {L : SimplexCategoryᵒᵖ}
  {c : (Fin (L.unop.len + 1) → ℝ) → Fin (k + (n + 1)) → ℝ} (hc : ContDiff ℝ ∞ c)
  (hpos : ∀ w i, 0 < c w i) (hπ : ∀ x, (π x).toSubmodule = basePlane 0 k (n + 1))
  (hQ : IsOpenCondition (IsPairClass g j)) (hn : 1 ≤ n)
  (hB : memberwiseSub (HasBirthFormNear p (IsPairClass g j)) (fun g _ h ↦ h.restrict g) ≤ B)
include hπ hQ hn hB

/-- **Scaled families of the part at the births are in it.** -/
theorem coordinateZoom_mem_birthPart (z : ((markedTangles π (Mark k n)).obj d).obj L)
    (hz : z ∈ (birthPart π p (IsPairClass g j) B IsStarMember d).obj L) :
    coordinateZoom hc hpos (z : LabelledSimplex (r := 0) (pathStart (markProj π (Mark k n)))
      (fun i ↦ (d.unop i).len) L.unop.len) ∈
        (birthPart π p (IsPairClass g j) B IsStarMember d).obj L :=
  (zoomValued_mem_birthPart hπ hQ hn hB contDiff_const _ _ _
    (fun τ _ _ _ _ _ hτ hdata ↦ hasBirthFormNear_coordinateZoom hc hpos τ hτ hπ hdata) z hz).1

variable {P : ∀ {K : (Fin (k + (n + 1)) → SimplexCategory)ᵒᵖ} {L : SimplexCategoryᵒᵖ},
    ((markedTangles π (Mark k n)).obj K).obj L → Prop}
  {hP : (newMarking π (filtrationCondition k n ((p : ℕ) + 1))).IsCentreCondition P}
  (h : IsCentredStep (newMarking π (filtrationCondition k n ((p : ℕ) + 1)))
    (oneNewSub π (middleCondition k n ((p : ℕ) + 1)) hP))
  (hBP : ∀ {d L} (z : ((markedTangles π (Mark k n)).obj d).obj L), B.Mem z → P z)
include hBP

/-- **Scaled families of its new middle are in that.** -/
theorem coordinateZoom_mem_inf_newPart
    (hall : B ≤ markedSub (filtrationCondition k n ((p : ℕ) + 2)) π)
    (z : ((birthPart π p (IsPairClass g j) B IsStarMember d ⊓ newPart h.mem_of_simplicial d :
      ((markedTangles π (Mark k n)).obj d).Subcomplex) : SSet).obj L) :
    coordinateZoom hc hpos (z.1 : LabelledSimplex (r := 0) (pathStart (markProj π (Mark k n)))
      (fun i ↦ (d.unop i).len) L.unop.len) ∈
        (birthPart π p (IsPairClass g j) B IsStarMember d ⊓ newPart h.mem_of_simplicial d :
          ((markedTangles π (Mark k n)).obj d).Subcomplex).obj L :=
  zoomValued_mem_inf_newPart hπ hQ hn hB contDiff_const _ _ _
    (fun τ _ _ _ _ _ hτ hdata ↦ hasBirthFormNear_coordinateZoom hc hpos τ hτ hπ hdata) h hBP hall z

end Part

/-- Natural smooth positive factors of the coordinates, one family for each datum. -/
structure CoordinateFactors (k n : ℕ) {Z : SSet} (S : SimplexData Z) where
  /-- The factors. -/
  factor : ∀ {L}, S.Data L → (Fin (L.unop.len + 1) → ℝ) → Fin (k + (n + 1)) → ℝ
  /-- They are smooth. -/
  smooth : ∀ {L} (D : S.Data L), ContDiff ℝ ∞ (factor D)
  /-- They are positive. -/
  pos : ∀ {L} (D : S.Data L) u i, 0 < factor D u i
  /-- They depend over the simplex on the simplices alone. -/
  congr : ∀ {L} {D D' : S.Data L}, S.toSimplex D = S.toSimplex D' →
    ∀ s : ExtSimplex L.unop.len, factor D s.1 = factor D' s.1
  /-- They commute with maps of vertices. -/
  natural : ∀ {L L'} (f : L ⟶ L') (D : S.Data L) (s : ExtSimplex L'.unop.len),
    factor (S.comap f D) s.1 = factor D (ExtSimplex.map f.unop.toOrderHom s).1

/-- Families scaled by factors equal over the simplex are equal. -/
theorem coordinateZoom_congr {c c' : (Fin (l + 1) → ℝ) → Fin (k + (n + 1)) → ℝ}
    (hc : ContDiff ℝ ∞ c) (hpos : ∀ w i, 0 < c w i) (hc' : ContDiff ℝ ∞ c')
    (hpos' : ∀ w i, 0 < c' w i) (e : ∀ s : ExtSimplex l, c s.1 = c' s.1)
    {ρ ρ' : LabelledSimplex (r := 0) (e := k) (n := n + 1) (pathStart (markProj π (Mark k n))) K l}
    (hρ : ρ = ρ') : coordinateZoom hc hpos ρ = coordinateZoom hc' hpos' ρ' := by
  subst hρ
  obtain ⟨e₁, e₂⟩ := zoomMove_congr (b := fun _ ↦ 0) (a := fun w ↦ (c w)⁻¹)
    (b' := fun _ ↦ 0) (a' := fun w ↦ (c' w)⁻¹) contDiff_const
    (contDiff_pi.2 fun i ↦ (contDiff_pi.1 hc i).inv fun w ↦ (hpos w i).ne')
    (fun w i ↦ inv_pos.2 (hpos w i)) contDiff_const
    (contDiff_pi.2 fun i ↦ (contDiff_pi.1 hc' i).inv fun w ↦ (hpos' w i).ne')
    (fun w i ↦ inv_pos.2 (hpos' w i)) (fun _ ↦ rfl) (fun s ↦ congrArg (·⁻¹) (e s))
    (rfl : ρ.I = ρ.I)
  have e₃ : scaleValue hc hpos = scaleValue hc' hpos' :=
    ContinuousMap.ext fun q ↦ congrArg (Mark.scale · q.2) (e q.1.2)
  unfold coordinateZoom zoomValued
  congr 1

/-- **Scaling commutes with maps of vertices.** -/
theorem coordinateZoom_spatial {m : ℕ} (f : Fin (m + 1) → Fin (l + 1))
    {c : (Fin (l + 1) → ℝ) → Fin (k + (n + 1)) → ℝ} (hc : ContDiff ℝ ∞ c)
    (hpos : ∀ w i, 0 < c w i)
    (ρ : LabelledSimplex (r := 0) (e := k) (n := n + 1) (pathStart (markProj π (Mark k n))) K l) :
    (coordinateZoom hc hpos ρ).spatial f =
      coordinateZoom (hc.comp (ExtSimplex.pushforward f).contDiff) (fun _ ↦ hpos _)
        (ρ.spatial f) :=
  LabelledSimplex.ext_label (PBordSimplex.ext rfl rfl) fun _ _ _ ↦ rfl

/-- **Scaling by ones changes nothing.** -/
theorem coordinateZoom_eq_self {c : (Fin (l + 1) → ℝ) → Fin (k + (n + 1)) → ℝ}
    (hc : ContDiff ℝ ∞ c) (hpos : ∀ w i, 0 < c w i) (h : ∀ s : ExtSimplex l, c s.1 = 1)
    (ρ : LabelledSimplex (r := 0) (e := k) (n := n + 1) (pathStart (markProj π (Mark k n))) K l) :
    coordinateZoom hc hpos ρ = ρ := by
  set Φ := zoomMove (b := fun _ ↦ (0 : Fin (k + (n + 1)) → ℝ)) (a := fun w ↦ (c w)⁻¹)
    contDiff_const (contDiff_pi.2 fun i ↦ (contDiff_pi.1 hc i).inv fun w ↦ (hpos w i).ne')
    fun w i ↦ inv_pos.2 (hpos w i)
  have hΦ : ∀ s t v, Φ.toFun s t v = v := fun s t v ↦
    zoomMove_toFun_of_eq _ _ _ rfl (by simp [h s]) t v
  have hv : scaleValue hc hpos = Φ.followValue (markTwistAction k n) :=
    ContinuousMap.ext fun q ↦ by
      show q.2.scale (c q.1.2.1) = (markTwistAction k n).act (Φ.backMaps q.1.2 q.1.1 0) q.2
      rw [Φ.backMaps_of_forall_eq hΦ, TwistAction.act_one, h]
      exact (filtrationCondition k n 0).scale_one q.2
  unfold coordinateZoom zoomValued
  rw [hv]
  refine Φ.moveLabelled_eq_self hΦ ρ _ (funext fun i ↦ ?_) _ _ _
  refine IntSimplex.ext (funext₂ fun r s ↦ ?_) (funext₂ fun r s ↦ ?_)
  · rw [(zoomIntervals_eq _ _ _ ρ.I i r s).1]
    simp [h s]
  · rw [(zoomIntervals_eq _ _ _ ρ.I i r s).2]
    simp [h s]

namespace CoordinateFactors

variable {d : (Fin (k + (n + 1)) → SimplexCategory)ᵒᵖ}
  {Z : ((markedTangles π (Mark k n)).obj d).Subcomplex} {S : SimplexData (Z : SSet)}
  (C : CoordinateFactors k n S) (r : (Z : SSet) ⟶ (markedTangles π (Mark k n)).obj d)
  {L : SimplexCategoryᵒᵖ} (w : Fin (L.unop.len + 1) → ℝ) (D : S.Data L)

/-- The factors at given times, from one. -/
def rampFactor (u : Fin (L.unop.len + 1) → ℝ) (i : Fin (k + (n + 1))) : ℝ :=
  1 + vertexRamp w u * (C.factor D u i - 1)

/-- They are positive. -/
theorem rampFactor_pos (u : Fin (L.unop.len + 1) → ℝ) (i : Fin (k + (n + 1))) :
    0 < C.rampFactor w D u i := by
  obtain ⟨h₀, h₁⟩ := vertexRamp_mem w u
  simp only [rampFactor]
  nlinarith [mul_nonneg h₀ (C.pos D u i).le, C.pos D u i]

/-- They are smooth. -/
theorem contDiff_rampFactor : ContDiff ℝ ∞ (C.rampFactor w D) :=
  contDiff_pi.2 fun i ↦ contDiff_const.add
    ((contDiff_vertexRamp w).mul ((contDiff_pi.1 (C.smooth D) i).sub contDiff_const))

/-- **The image scaled** at given times. -/
def scaled : LabelledSimplex (r := 0) (e := k) (n := n + 1) (pathStart (markProj π (Mark k n)))
    (fun i ↦ (d.unop i).len) L.unop.len :=
  coordinateZoom (C.contDiff_rampFactor w D) (C.rampFactor_pos w D) (r.app L (S.toSimplex D))

variable (hmem : ∀ {L} (w : Fin (L.unop.len + 1) → ℝ) (D : S.Data L), C.scaled r w D ∈ Z.obj L)

/-- **The deformation.** -/
def stage : S.Stage where
  deform w D := S.choose (⟨_, hmem w D⟩ : (Z : SSet).obj _)
  congr := fun w _ _ h ↦ (S.toSimplex_choose _).trans
    ((Subtype.ext (coordinateZoom_congr _ _ _ _
      (fun s ↦ funext fun i ↦ congrArg (fun a ↦ 1 + vertexRamp w s.1 * (a i - 1)) (C.congr h s))
      (congrArg (r.app _) h))).trans (S.toSimplex_choose _).symm)
  natural := fun {_ L'} f w D ↦ (S.toSimplex_choose _).trans
    ((Subtype.ext ((coordinateZoom_congr _ _
      ((C.contDiff_rampFactor w D).comp (ExtSimplex.pushforward f.unop.toOrderHom).contDiff)
      (fun _ ↦ C.rampFactor_pos w D _) (fun s ↦ funext fun i ↦
        congrArg₂ (fun t a ↦ 1 + t * (a i - 1)) (vertexRamp_comp w _ s.1) (C.natural f D s))
      ((congrArg (r.app L') (S.toSimplex_comap f D)).trans
        (ConcreteCategory.congr_hom (r.naturality f) (S.toSimplex D)))).trans
      (coordinateZoom_spatial _ _ _ _).symm)).trans
      (congrArg ((Z : SSet).map f) (S.toSimplex_choose _)).symm)

/-- **Its values are the scaled images.** -/
theorem toSimplex_stage :
    (S.toSimplex ((C.stage r hmem).deform w D)).1 = C.scaled r w D :=
  congrArg Subtype.val (S.toSimplex_choose _)

/-- **It starts at the images.** -/
theorem toSimplex_stage_zero :
    (S.toSimplex ((C.stage r hmem).deform (fun _ ↦ 0) D)).1 = r.app L (S.toSimplex D) :=
  (C.toSimplex_stage r _ D hmem).trans
    (coordinateZoom_eq_self _ _ (fun s ↦ funext fun i ↦ by simp [rampFactor]) _)

/-- **It ends at the images scaled by the factors.** -/
theorem toSimplex_stage_one :
    (S.toSimplex ((C.stage r hmem).deform (fun _ ↦ 1) D)).1 =
      coordinateZoom (C.smooth D) (C.pos D) (r.app L (S.toSimplex D)) :=
  (C.toSimplex_stage r _ D hmem).trans
    (coordinateZoom_congr _ _ _ _ (fun s ↦ funext fun i ↦ by simp [rampFactor]) rfl)

end CoordinateFactors

end TangleGeneral.Higher

end
