import Canon.TangleGeneral.Higher.Proofs.Birth.EndFrames
import Canon.TangleGeneral.Higher.Proofs.Birth.EndGraphData
import Canon.TangleGeneral.Higher.Proofs.Birth.GraphValues
import Canon.TangleGeneral.Higher.Proofs.Birth.GraphValuesKeep
import Canon.TangleGeneral.Higher.Proofs.Birth.StraightStage
import Canon.TangleGeneral.Higher.Proofs.Meets.TopEndBound
import Canon.TangleGeneral.Higher.Proofs.Meets.TopEndMark
import Canon.TangleGeneral.Higher.Proofs.Meets.TopStraightReach
import Canon.TangleGeneral.Higher.Proofs.Pairs.TopSigned

/-!
# The values at the end of a straight move at the top axis

At the time one of a straight move at the top axis the axis is the last vector of the framing,
whatever the product, and every second derivative is allowed.  So graphs with the heights of the
time one on the planes stay in the part at the births and its new middle with any values without
weights whose covectors read the rows.  The signed marks over the frames of a meet, sheared and
carried by the chosen map, read these rows on the plane of the framing of the end.

## Main definitions

* `TangleGeneral.Higher.TopFields.atOne F P`: **the fields at the time one** in a product.

## Main results

* `TangleGeneral.Higher.IsTopFields.atOne`: they are fields of straight frames.
* `TangleGeneral.Higher.GraphChoice.valuedGraph_mem_birthPart_inf_newPart_of_rows`: **values
  reading the rows keep the part and its new middle.**
* `TangleGeneral.Higher.carried_topCovectors_dotProduct`: **the carried marks read the rows.**
-/

open CategoryTheory Opposite Matrix Set HigherBord HigherTangle CobordismGeneral
open CobordismGeneral.Generation (rowDir val_rowDir)
open HigherCat (extSimplexTop)
open TangleGeneral.Generation (chirality newPart)
open TangleGeneral.Continuous
open TangleGeneral.Labels (LabelledSimplex pathStart points Labelled)
open TangleGeneral.Local (Sub)
open scoped ContDiff

attribute [local instance] RealGrassmannian.topology

noncomputable section

-- The model forms are valued in spaces of matrices, as in the file of the path.
set_option maxSynthPendingDepth 3

namespace TangleGeneral.Higher

variable {k n i l : ℕ}

namespace TopFields

/-- **The fields at the time one** in a constant product: the axes are the last vectors of the
framings, the forms the negative squares of the other coordinates and the profiles those at the
end. -/
def atOne (F : TopFields k n i l) (P : Matrix (Fin (k + n)) (Fin (k + n)) ℝ) : TopFields k n i l :=
  { F with
    product := fun _ ↦ P
    axis := fun u ↦ F.framing u *ᵥ Pi.single (Fin.last (i + 1)) 1
    hessian := fun u ↦
      (F.rows u)ᵀ * diagonal (Function.update (fun _ ↦ (-2 : ℝ)) (Fin.last (i + 1)) 0) * F.rows u
    profile := F.model }

end TopFields

namespace IsTopFields

variable {ι : Type*} [Fintype ι] {R₀ : ι → Matrix (Fin (i + 2)) (Fin (k + n)) ℝ}
  {F : TopFields k n i l} (h : IsTopFields R₀ F)
include h

omit h in
/-- The forms at the time one on vectors. -/
private theorem dotProduct_atOne_hessian (P : Matrix (Fin (k + n)) (Fin (k + n)) ℝ)
    (u : Fin (l + 1) → ℝ) (x y : Fin (k + n) → ℝ) :
    x ⬝ᵥ (F.atOne P).hessian u *ᵥ y = -2 * (F.rows u *ᵥ x ⬝ᵥ F.rows u *ᵥ y -
      (F.rows u *ᵥ x) (Fin.last (i + 1)) * (F.rows u *ᵥ y) (Fin.last (i + 1))) := by
  simp only [TopFields.atOne, ← mulVec_mulVec]
  rw [dotProduct_mulVec, vecMul_transpose]
  simp only [dotProduct, mulVec_diagonal]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (Fin.last (i + 1))),
    ← Finset.add_sum_erase _ (fun b ↦ (F.rows u *ᵥ x) b * (F.rows u *ᵥ y) b)
      (Finset.mem_univ (Fin.last (i + 1))), Function.update_self, zero_mul, mul_zero, zero_add,
    add_sub_cancel_left, Finset.mul_sum]
  exact Finset.sum_congr rfl fun b hb ↦ by
    rw [Function.update_of_ne (Finset.mem_erase.1 hb).1]; ring

/-- **They are fields of straight frames**, for slopes whose rows with time start at one. -/
theorem atOne {P : Matrix (Fin (k + n)) (Fin (k + n)) ℝ} (hP : P.PosDef) :
    IsTopFields R₀ (F.atOne P) := by
  have hB : ∀ u z, F.rows u *ᵥ (F.framing u *ᵥ z) = z := fun u z ↦ by
    rw [mulVec_mulVec, h.rows_framing, one_mulVec]
  have hlast : (Pi.single (Fin.last (i + 1)) 1 : Fin (i + 2) → ℝ) ≠ 0 := fun e ↦ by
    simpa using congrFun e (Fin.last (i + 1))
  exact
  { h with
    contDiff_axis := fun a ↦ by
      simp only [TopFields.atOne, mulVec, dotProduct]
      exact ContDiff.sum fun b _ ↦ (h.contDiff_framing a b).mul contDiff_const
    contDiff_hessian := fun a b ↦ by
      simp only [TopFields.atOne, Matrix.mul_apply, transpose_apply, diagonal_apply]
      exact ContDiff.sum fun c _ ↦ (ContDiff.sum fun e _ ↦ (h.contDiff_rows e a).mul
        contDiff_const).mul (h.contDiff_rows c b)
    contDiff_profile := h.contDiff_model
    contDiff_product := fun _ _ ↦ contDiff_const
    posDef := fun _ ↦ hP
    axis_mem := fun u ↦ ⟨_, rfl⟩
    axis_last := fun u ↦ by
      have := hP.dotProduct_mulVec_pos fun e ↦ hlast (h.injective u _ e)
      rwa [star_trivial] at this
    axis_rise := fun u a ↦ by
      have := h.pairing_pos u a _ hlast (Pi.single_eq_of_ne (by simp [Fin.ext_iff]) _)
      rwa [dotProduct_single, mul_one] at this
    symm := fun u ↦ by
      simp [TopFields.atOne, Matrix.transpose_mul, Matrix.mul_assoc]
    kernel := fun u z ↦ by
      rw [dotProduct_atOne_hessian]
      show -2 * (F.rows u *ᵥ (F.framing u *ᵥ z) ⬝ᵥ F.rows u *ᵥ (F.framing u *ᵥ _) -
        (F.rows u *ᵥ (F.framing u *ᵥ z)) _ * (F.rows u *ᵥ (F.framing u *ᵥ _)) _) = 0
      rw [hB, hB]
      simp
    neg := fun u z hz ↦ by
      rw [dotProduct_atOne_hessian]
      show -2 * (F.rows u *ᵥ (F.framing u *ᵥ z) ⬝ᵥ F.rows u *ᵥ (F.framing u *ᵥ z) -
        (F.rows u *ᵥ (F.framing u *ᵥ z)) _ * (F.rows u *ᵥ (F.framing u *ᵥ z)) _) < 0
      rw [hB]
      obtain ⟨b, hb, hzb⟩ : ∃ b, b ≠ Fin.last (i + 1) ∧ z b ≠ 0 := by
        by_contra hall
        push Not at hall
        refine hz (z (Fin.last (i + 1))) ?_
        show F.framing u *ᵥ z = z (Fin.last (i + 1)) • (F.framing u *ᵥ Pi.single _ 1)
        rw [← mulVec_smul]
        refine congrArg _ (funext fun b ↦ ?_)
        rcases eq_or_ne b (Fin.last (i + 1)) with rfl | hb
        · simp
        · simp [hall b hb, hb]
      have : z b * z b ≤ z ⬝ᵥ z - z (Fin.last (i + 1)) * z (Fin.last (i + 1)) := by
        rw [dotProduct, ← Finset.sum_erase_eq_sub (Finset.mem_univ _)]
        exact Finset.single_le_sum (f := fun b ↦ z b * z b) (fun b _ ↦ mul_self_nonneg _)
          (Finset.mem_erase.2 ⟨hb, Finset.mem_univ _⟩)
      linarith [mul_self_pos.2 hzb]
    inflected := fun u ↦ by
      obtain ⟨x₀, -, hm, -⟩ := h.inflected u
      exact ⟨x₀, hm, hm, Iff.rfl⟩ }

end IsTopFields

/-- **Their height at the time one on the plane is that of the fields**, whatever the product. -/
theorem IsTopFields.timedHeight_atOne {ι : Type*} [Fintype ι]
    {R₀ : ι → Matrix (Fin (n + 2)) (Fin (k + (n + 1))) ℝ} {F : TopFields k (n + 1) n l}
    (h : IsTopFields R₀ F) {P : Matrix (Fin (k + (n + 1))) (Fin (k + (n + 1))) ℝ} (hP : P.PosDef)
    (ax : Fin (k + (n + 1))) (s : ExtSimplex l) {y : Fin (k + (n + 1)) → ℝ}
    (hy : F.plane s.1 (y - F.centre s.1) = y - F.centre s.1) :
    ((F.atOne P).frame R₀).timedHeight ax (fun _ ↦ 1) (y, s.1) =
      (F.frame R₀).timedHeight ax (fun _ ↦ 1) (y, s.1) := by
  obtain ⟨z, hz⟩ := h.exists_framing_eq s hy
  rw [(h.atOne hP).timedHeight_frame_one ax s hz.symm, h.timedHeight_frame_one ax s hz.symm]
  rfl

/-- **Being placed sees the heights on the planes alone.** -/
theorem IsPlanePlaced.congr_on_planes {kk : Fin (k + (n + 1)) → ℕ}
    {c c' : (Fin (l + 1) → ℝ) → Fin (k + n) → ℝ}
    {P P' : (Fin (l + 1) → ℝ) → (Fin (k + n) → ℝ) →L[ℝ] (Fin (k + n) → ℝ)}
    {h h' : (Fin (k + n) → ℝ) × (Fin (l + 1) → ℝ) → ℝ} {J : ∀ i, IntSimplex (kk i) l}
    (hJ : IsPlanePlaced c P h J) (hP' : IsPlaneField P') (hh : ContDiff ℝ ∞ h)
    (hh' : ContDiff ℝ ∞ h') (hcc : ∀ s : ExtSimplex l, c' s.1 = c s.1)
    (hPP : ∀ s : ExtSimplex l, P' s.1 = P s.1)
    (hhh : ∀ y (s : ExtSimplex l), P' s.1 (y - c' s.1) = y - c' s.1 → h' (y, s.1) = h (y, s.1)) :
    IsPlanePlaced c' P' h' J := by
  rintro x ⟨hx₁, hx₂, hx₃⟩ a j h₁ h₂ w
  rw [hhh _ _ hx₂] at hx₃
  obtain ⟨u, hu, hw⟩ := hJ x ⟨hx₁, by rw [← hcc, ← hPP]; exact hx₂, hx₃⟩ a j h₁ h₂ w
  refine ⟨u, by rw [hPP]; exact hu, fun r ↦ ?_⟩
  rw [← hw r, graphVector, graphVector]
  set y₀ := horizontal k n x.2.1
  have key : ∀ {f : (Fin (k + n) → ℝ) × (Fin (l + 1) → ℝ) → ℝ}, ContDiff ℝ ∞ f →
      fderiv ℝ (fun v ↦ f (y₀ + P' x.2.2.1 v, x.2.2.1)) 0 =
        ((fderiv ℝ f (y₀, x.2.2.1)).comp (ContinuousLinearMap.inl ℝ _ _)).comp (P' x.2.2.1) :=
    fun {f} hf ↦ by
    have h₀ : HasFDerivAt (fun v ↦ (y₀ + P' x.2.2.1 v, x.2.2.1))
        ((ContinuousLinearMap.inl ℝ _ _).comp (P' x.2.2.1)) 0 :=
      ((P' x.2.2.1).hasFDerivAt.const_add y₀).prodMk (hasFDerivAt_const _ _)
    refine (HasFDerivAt.comp (g := f) 0 ?_ h₀).fderiv
    simpa using (hf.differentiable (by simp) (y₀, x.2.2.1)).hasFDerivAt
  have e : (fun v ↦ h' (y₀ + P' x.2.2.1 v, x.2.2.1)) =
      fun v ↦ h (y₀ + P' x.2.2.1 v, x.2.2.1) := funext fun v ↦ hhh _ _ <| by
    rw [add_sub_right_comm, map_add, hx₂, hP'.idem x.2.2 v]
  have e' := congrArg (· u) ((key hh').symm.trans ((congrArg (fderiv ℝ · 0) e).trans (key hh)))
  simp only [ContinuousLinearMap.comp_apply, hPP x.2.2 ▸ hu] at e'
  simp only [_root_.add_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.comp_apply, e']

/-- In the slopes of a meet at the top axis the rows with time of unchanged coordinates are the
coordinates. -/
theorem topSlopeMatrix_one_mulVec_timed {a : Fin (n + 2)} {r : Fin (k + (n + 1))}
    (ha : n + 1 + 1 ≤ n + 1 + a) (hr : (r : ℕ) = k + (n + 1) + a - (n + 1 + 1))
    (y : Fin (k + (n + 1)) → ℝ) : (topSlopeMatrix 1 *ᵥ y) a = y r := by
  obtain ⟨c, rfl⟩ : ∃ c : Fin (n + 1), c.succ = a :=
    ⟨_, Fin.succ_pred a (fun e ↦ by simp [e] at ha)⟩
  rw [topSlopeMatrix_mulVec_succ, one_mulVec]
  exact congrArg y (Fin.ext (by simp at hr ⊢; omega))

/-- A product pulled back to the horizontal vectors along a lift. -/
private theorem weightedDot_slopeLift_eq {ax : Fin (k + n)} {a : ℝ}
    (G : InnerProduct (k + (n + 1))) {P : Matrix (Fin (k + n)) (Fin (k + n)) ℝ}
    (hP : P = (slopeLift ax a)ᵀ * G.1 * slopeLift ax a) (y y' : Fin (k + n) → ℝ) :
    weightedDot G (slopeLift ax a *ᵥ y) (slopeLift ax a *ᵥ y') = y ⬝ᵥ P *ᵥ y' := by
  rw [hP, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec y, vecMul_transpose]
  rfl

/-- **The data at the time one from a value reading the rows**, in the product it reads on the
lifts: every second derivative is allowed. -/
theorem IsTopFields.exists_hasMemberAxisData_endGraph_of_rows {ι : Type} [Fintype ι]
    {g : ι → Matrix (Fin (k + (n + 1))) (Fin (k + (n + 1))) ℝ} {a₀ : ι} (hone : g a₀ = 1)
    {X : Type} [TopologicalSpace X] {π : C(X, Plane k (n + 2))} {L : SimplexCategoryᵒᵖ}
    {d : (Fin (k + (n + 2)) → SimplexCategory)ᵒᵖ} {kk' : Fin (k + (n + 2)) → ℕ}
    {F : TopFields k (n + 1) n L.unop.len} (h : IsTopFields (fun a ↦ topSlopeMatrix (g a)) F)
    {ax : Fin (k + (n + 1))} (hax : (ax : ℕ) + 1 = k + (n + 1))
    {J : ∀ a, IntSimplex (d.unop a).len L.unop.len}
    (hJ : IsPlanePlaced F.centre F.plane
      ((F.frame fun a ↦ topSlopeMatrix (g a)).timedHeight ax fun _ ↦ 1) J)
    {ρ : LabelledSimplex (r := 0) (e := k) (n := n + 2) (pathStart (markProj π (Mark k (n + 1))))
      kk' L.unop.len}
    (o : C(ExtSimplex L.unop.len, EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + (n + 2)))))
    (ho : ∀ u, o u ∈ fibre ρ.M u)
    (hU : ∀ u : ExtSimplex L.unop.len, IsSourcePlane (F.plane u.1) ax
      (pathStart (markProj π (Mark k (n + 1))) (ρ.label ⟨(o u, u), ho u⟩)))
    {s : ExtSimplex L.unop.len} {a : ℝ}
    (hsrc : ∀ v, (pathStart (markProj π (Mark k (n + 1))) (ρ.label ⟨(o s, s), ho s⟩)).1 v = 0 ↔
      ∃ x, F.plane s.1 x = x ∧ euclidVectorL (k + (n + 2)) (slopeLift ax a *ᵥ x) = v)
    (hwt : (ρ.label ⟨(o s, s), ho s⟩).1.1.2.2.2 = 0)
    (hprod : F.product s.1 =
      (slopeLift ax a)ᵀ * (ρ.label ⟨(o s, s), ho s⟩).1.1.2.2.1.1 * slopeLift ax a)
    (hcov : ∀ x z, horizontal k (n + 1) x = F.framing s.1 *ᵥ z →
      ∀ b, (ρ.label ⟨(o s, s), ho s⟩).1.1.2.1 b ⬝ᵥ x = z b) :
    ∃ dom φ G sh, IsBirthChart (l := 0) (Fin.last (n + 1))
        (memberOverPoint
          (frameGraph h.isStraightFrame_frame hJ (markTwistAction k (n + 1)) ρ o ho hU).M s)
        dom φ G sh ∧
      HasMemberAxisData (Fin.last (n + 1))
        (IsPairClass g ((Fin.last (n + 1) : Fin (n + 2)) : ℕ))
        (simplexMembers (frameGraph h.isStraightFrame_frame hJ (markTwistAction k (n + 1)) ρ o ho
          hU) s) dom φ G := by
  have hR₀ : ∀ (b : Fin (n + 2)) (r : Fin (k + (n + 1))), n + 1 + 1 ≤ n + 1 + b →
      (r : ℕ) = k + (n + 1) + b - (n + 1 + 1) → ∀ y, (topSlopeMatrix (g a₀) *ᵥ y) b = y r :=
    fun b r hb hr y ↦ by rw [hone]; exact topSlopeMatrix_one_mulVec_timed hb hr y
  have hF := h.isStraightFrame_frame
  have hJ' : IsPlanePlaced (F.frame fun a ↦ topSlopeMatrix (g a)).endFrame.centre
      (F.frame fun a ↦ topSlopeMatrix (g a)).endFrame.plane
      ((F.frame fun a ↦ topSlopeMatrix (g a)).endFrame.timedHeight ax fun _ ↦ 0) J :=
    IsPlanePlaced.congr (c := F.centre) (P := F.plane) hJ (hF.contDiff_timedHeight ax _)
      (hF.endFrame.contDiff_timedHeight ax _) (fun _ ↦ rfl)
      (fun _ ↦ rfl) fun y u ↦ StraightFrame.timedHeight_endFrame _ ax y u
  refine hF.exists_hasMemberAxisData_endGraph (g := g)
    (p := Fin.last (n + 1)) (t := fun _ ↦ (0 : Fin (k + (n + 1 + 1)) → ℝ))
    (ℓ := fun u b ↦ F.readRows u.1 b) (by simp) n.succ_pos hax a₀
    (h.readSlopes_lift hR₀ s) hJ hJ' o ho hU hsrc
    (fun y y' _ _ ↦ ?_) (fun b y hy ↦ ?_) hwt fun _ _ c _ ↦ ?_
  · show _ = orthoRead (F.product s.1) y ⬝ᵥ orthoRead (F.product s.1) y'
    exact (weightedDot_slopeLift_eq _ hprod y y').trans
      (orthoRead_dotProduct (h.posDef s.1) y y').symm
  · obtain ⟨z, hz⟩ := h.exists_framing_eq s hy
    rw [hcov _ z ((show horizontal k (n + 1) (slopeLift ax a *ᵥ y) = y by
      rw [slopeLift_mulVec, map_add, map_smul, horizontal_horizontalIncl, horizontal_lastUnit,
        smul_zero, add_zero]).trans hz.symm) b]
    show z b = (F.readRows s.1 *ᵥ orthoRead (F.product s.1) y) b
    rw [h.readRows_mulVec_orthoRead, ← hz, mulVec_mulVec, h.rows_framing, one_mulVec]
  refine hF.mem_boundSet_endFrame_top a₀
    (fun y ↦ (h.readSlopes_lift hR₀ s (Fin.last (n + 1)) ax (by simp)
      (by simp; omega) y).symm) (e := 1) (fun _ ↦ one_pos) (fun b ↦ ?_) (fun b y j hj _ ↦ ?_) c
  · rw [Pi.one_apply, inv_one, one_smul]
    show rowProjection (F.readRows s.1) *ᵥ F.readRows s.1 b = F.readRows s.1 b
    rw [show F.readRows s.1 b = (F.readRows s.1)ᵀ *ᵥ Pi.single b 1 by
      rw [mulVec_single_one]; rfl, rowProjection_mulVec_transpose (h.isUnit_det s.1)]
  · have hj0 : j ≠ 0 := fun e ↦ by simp [e] at hj
    obtain ⟨j', rfl⟩ : ∃ j' : Fin (n + 1), j'.succ = j := ⟨_, Fin.succ_pred j hj0⟩
    rw [Pi.one_apply, one_mul, show rowDir j'.succ = (j' : Fin (n + 1)).castSucc from
      Fin.ext (by simp [val_rowDir]; omega), Fin.snoc_castSucc]
    conv_lhs => rw [show y = orthoRead (F.product s.1) (orthoLift (F.product s.1) y) from
      (orthoRead_orthoLift (h.posDef s.1) y).symm]
    rw [h.readSlopes_apply s.1 b _ hj0]
    show (topSlopeMatrix (g b) *ᵥ orthoLift (F.product s.1) y) j'.succ = _
    rw [topSlopeMatrix_mulVec_succ]
    simp only [Pi.zero_apply, zero_div, Real.exp_zero, one_mul]
    rfl

section Keep

variable {ι : Type} [Fintype ι] {g : ι → Matrix (Fin (k + (n + 1))) (Fin (k + (n + 1))) ℝ}
  {X : Type} [TopologicalSpace X] {π : C(X, Plane k (n + 2))}
  {d : (Fin (k + (n + 2)) → SimplexCategory)ᵒᵖ}
  {Z : ((markedTangles π (Mark k (n + 1))).obj d).Subcomplex} {S : SimplexData (Z : SSet)}
  {ax : Fin (k + (n + 1))} {B : Sub (markedTangles π (Mark k (n + 1)))}
  {P : ∀ {K : (Fin (k + (n + 2)) → SimplexCategory)ᵒᵖ} {L : SimplexCategoryᵒᵖ},
    ((markedTangles π (Mark k (n + 1))).obj K).obj L → Prop}
  {hP : (newMarking π (filtrationCondition k (n + 1)
    (((Fin.last (n + 1) : Fin (n + 2)) : ℕ) + 1))).IsCentreCondition P}
  (hstep : IsCentredStep (newMarking π (filtrationCondition k (n + 1)
      (((Fin.last (n + 1) : Fin (n + 2)) : ℕ) + 1)))
    (oneNewSub π (middleCondition k (n + 1) (((Fin.last (n + 1) : Fin (n + 2)) : ℕ) + 1)) hP))
  {L : SimplexCategoryᵒᵖ} {F : TopFields k (n + 1) n L.unop.len}
  {slope : ExtSimplex L.unop.len → ℝ}

include hstep

/-- **Values without weights which read the rows keep the part at the births and its new middle**,
on graphs with the heights at the time one of fields at the top axis on their planes. -/
theorem GraphChoice.valuedGraph_mem_birthPart_inf_newPart_of_rows (G : GraphChoice S ax)
    (f : ∀ {L : SimplexCategoryᵒᵖ}, (Fin (L.unop.len + 1) → ℝ) → S.Data L →
      C(ExtSimplex L.unop.len × Mark k (n + 1), Mark k (n + 1)))
    (w : Fin (L.unop.len + 1) → ℝ) (D : S.Data L) (haction : G.action = markTwistAction k (n + 1))
    (hshare : G.share (fun _ ↦ 1) D = 0)
    (hπ : ∀ x, (π x).toSubmodule = basePlane 0 k (n + 2))
    (hBP : ∀ {d L} (z : ((markedTangles π (Mark k (n + 1))).obj d).obj L), B.Mem z → P z)
    (hall : B ≤ markedSub
      (filtrationCondition k (n + 1) (((Fin.last (n + 1) : Fin (n + 2)) : ℕ) + 2)) π)
    (hB : memberwiseSub (HasBirthFormNear (Fin.last (n + 1))
      (IsPairClass g ((Fin.last (n + 1) : Fin (n + 2)) : ℕ))) (fun g _ h ↦ h.restrict g) ≤ B)
    (hG : (G.graph (fun _ ↦ 1) D).1 ∈ (birthPart π (Fin.last (n + 1))
        (IsPairClass g ((Fin.last (n + 1) : Fin (n + 2)) : ℕ)) B IsStarMember d ⊓
      newPart hstep.mem_of_simplicial d).obj L)
    (hF : IsTopFields (fun a ↦ topSlopeMatrix (g a)) F) {a₀ : ι} (hone : g a₀ = 1)
    (hax : (ax : ℕ) + 1 = k + (n + 1))
    (hcentre : ∀ s : ExtSimplex L.unop.len, G.centre (fun _ ↦ 1) D s.1 = F.centre s.1)
    (hplanes : ∀ s : ExtSimplex L.unop.len, G.plane (fun _ ↦ 1) D s.1 = F.plane s.1)
    (hheight : ∀ y (s : ExtSimplex L.unop.len),
      F.plane s.1 (y - F.centre s.1) = y - F.centre s.1 → G.height (fun _ ↦ 1) D (y, s.1) =
        (F.frame fun a ↦ topSlopeMatrix (g a)).timedHeight ax (fun _ ↦ 1) (y, s.1))
    (hsrc : ∀ (s : ExtSimplex L.unop.len) v,
      (pathStart (markProj π (Mark k (n + 1)))
        ((G.source (fun _ ↦ 1) D).label ⟨(G.point D s, s), G.point_mem _ D s⟩)).1 v = 0 ↔
      ∃ x, F.plane s.1 x = x ∧ euclidVectorL (k + (n + 2)) (slopeLift ax (slope s) *ᵥ x) = v)
    (hwt : ∀ s : ExtSimplex L.unop.len, (f w D (s,
      ((G.source (fun _ ↦ 1) D).label ⟨(G.point D s, s), G.point_mem _ D s⟩).1.1.2)).2.2 = 0)
    (hcov : ∀ (s : ExtSimplex L.unop.len) x z, horizontal k (n + 1) x = F.framing s.1 *ᵥ z →
      ∀ a, (f w D (s, ((G.source (fun _ ↦ 1) D).label
        ⟨(G.point D s, s), G.point_mem _ D s⟩).1.1.2)).1 a ⬝ᵥ x = z a) :
    G.valuedGraph f w D ∈ (birthPart π (Fin.last (n + 1))
        (IsPairClass g ((Fin.last (n + 1) : Fin (n + 2)) : ℕ)) B IsStarMember d ⊓
      newPart hstep.mem_of_simplicial d).obj L := by
  let R₀ := fun a ↦ topSlopeMatrix (g a)
  let ρ := changeValues (f w D) (G.source (fun _ ↦ 1) D)
  have hU : ∀ s : ExtSimplex L.unop.len, IsSourcePlane (F.plane s.1) ax
      (pathStart (markProj π (Mark k (n + 1)))
        (ρ.label ⟨(G.point D s, s), G.point_mem _ D s⟩)) :=
    fun s ↦ hplanes s ▸ G.isSource (fun _ ↦ 1) D s
  have hform : ∀ s, ∃ dom φ F' sh, IsBirthChart (l := 0) (Fin.last (n + 1))
      (memberOverPoint (G.valuedGraph f w D).toPBordSimplex.M s) dom φ F' sh ∧
      HasMemberAxisData (Fin.last (n + 1)) (IsPairClass g ((Fin.last (n + 1) : Fin (n + 2)) : ℕ))
        (simplexMembers (G.valuedGraph f w D) s) dom φ F' := fun s ↦ by
    let x := (ρ.label ⟨(G.point D s, s), G.point_mem _ D s⟩).1.1.2
    let Λ := slopeLift ax (slope s)
    have hΛh : ∀ y, horizontal k (n + 1) (Λ *ᵥ y) = y := fun y ↦ by
      rw [slopeLift_mulVec, map_add, map_smul, horizontal_horizontalIncl, horizontal_lastUnit,
        smul_zero, add_zero]
    have hQ : (Λᵀ * x.2.1.1 * Λ).PosDef := by
      simpa [conjTranspose_eq_transpose_of_trivial] using x.2.1.2.conjTranspose_mul_mul_same
        (B := Λ) fun y y' e ↦ by
          rw [← hΛh y, ← hΛh y']
          exact congrArg _ e
    have h₁ := hF.atOne hQ
    let F₁ := F.atOne (Λᵀ * x.2.1.1 * Λ)
    have hheight₁ : ∀ y (u : ExtSimplex L.unop.len),
        F.plane u.1 (y - F.centre u.1) = y - F.centre u.1 →
          (F₁.frame R₀).timedHeight ax (fun _ ↦ 1) (y, u.1) = G.height (fun _ ↦ 1) D (y, u.1) :=
      fun y u hy ↦ (hF.timedHeight_atOne hQ ax u hy).trans (hheight y u hy).symm
    have hJ : IsPlanePlaced F₁.centre F₁.plane ((F₁.frame R₀).timedHeight ax fun _ ↦ 1)
        (G.intervals (fun _ ↦ 1) D) :=
      (G.placed _ D).congr_on_planes h₁.isPlaneField (G.contDiff_height _ D)
        (h₁.isStraightFrame_frame.contDiff_timedHeight ax _) (fun u ↦ (hcentre u).symm)
        (fun u ↦ (hplanes u).symm) hheight₁
    have e : G.valuedGraph f w D = frameGraph h₁.isStraightFrame_frame hJ
        (markTwistAction k (n + 1)) ρ (G.point D) (G.point_mem _ D) hU := by
      refine Eq.trans (planeGraphLabelled_congr (ρ := ρ) (hP := G.isPlaneField (fun _ ↦ 1) D)
        (hc := G.contDiff_centre _ D) (hh := G.contDiff_height _ D) (hJ := G.placed _ D)
        (ho := G.point_mem _ D) (hU := fun q ↦ G.isSource (fun _ ↦ 1) D q.1.2)
        (hP' := h₁.isStraightFrame_frame.isPlaneField)
        (hc' := h₁.isStraightFrame_frame.contDiff_centre)
        (hh' := h₁.isStraightFrame_frame.contDiff_timedHeight ax fun _ ↦ 1) (hJ' := hJ)
        (ρ' := ρ) (ho' := G.point_mem _ D) (hU' := fun q ↦ hU q.1.2) (PBordSimplex.ext rfl ?_)
        rfl rfl hshare) ?_
      · exact planeGraphSet_congr hcentre (fun u _ ↦ by rw [hplanes u]; rfl)
          fun y u hy ↦ (hheight₁ y u hy).symm
      · rw [haction]
        rfl
    rw [e]
    exact h₁.exists_hasMemberAxisData_endGraph_of_rows (ρ := ρ) hone hax hJ
      (G.point D) (G.point_mem _ D) hU
      (hsrc s) (hwt s) rfl (hcov s)
  exact mem_birthPart_inf_newPart_of_toPBordSimplex_eq hstep hπ (Nat.succ_pos n) hBP hall
    (ρ₁ := (G.graph (fun _ ↦ 1) D).1) rfl hG hform
    (hB (K := d) (l := L) _ fun s ↦ by
      obtain ⟨dom, φ, F', sh, hch, hd⟩ := hform s
      exact hasBirthFormNear_of_memberChart hπ hch hd)

end Keep

section Signed

/-- The shear of a plane keeps its top covectors: it kills the vector of the line. -/
theorem topCovectors_add_shearOf (b : Bool)
    (D : (Fin (n + 2) → ℝ) →L[ℝ] (Fin (k + (n + 1)) → ℝ)) :
    topCovectors b (D + shearOf (Fin.last (n + 1)) D) = topCovectors b D := by
  have hrows : rowMatrix (D + shearOf (Fin.last (n + 1)) D) = rowMatrix D := by
    ext a j
    simp only [rowMatrix, Matrix.of_apply, _root_.add_apply, map_add, readRows_shearOf,
      add_zero]
  have hline : lineVector (D + shearOf (Fin.last (n + 1)) D) = lineVector D := by
    rw [lineVector, show rowCofactors (D + shearOf (Fin.last (n + 1)) D) = rowCofactors D from
      funext fun j ↦ by simp only [rowCofactors, hrows], _root_.add_apply]
    have e : readRows (Fin.last (n + 1)) (D (rowCofactors D)) = 0 := readRows_lineVector D
    rw [show shearOf (Fin.last (n + 1)) D (rowCofactors D) = 0 by simp [shearOf, e]]
    exact add_zero _
  funext a
  simp only [topCovectors, lineScale, hline]

variable {ι : Type*} {g : ι → Matrix (Fin (k + (n + 1))) (Fin (k + (n + 1))) ℝ}

/-- **The signed marks over the frames of a meet** have the top covectors of their starts. -/
theorem signedMarks_meetInclusion_apply (G : InnerProduct (k + (n + 2))) {L : SimplexCategoryᵒᵖ}
    (z : (withSign (meetFrameSet (Fin.last (n + 1)) g : SSet.{0})).obj L)
    (s : ExtSimplex L.unop.len) :
    (show C(ExtSimplex L.unop.len, Mark k (n + 1)) from
        (signedMarks G (meetInclusion (Fin.last (n + 1)) g)).app L z) s =
      (topCovectors z.2 (startDir (smoothPoint z.1 s).1), G, 0) := by
  refine congrArg (fun c ↦ ((c, G, 0) : Mark k (n + 1)))
    (Eq.trans ?_ (topCovectors_add_shearOf z.2 _))
  refine congrArg (topCovectors z.2) ?_
  set x := (meetInclusion (Fin.last (n + 1)) g).app L z.1
  show frameDir ((shearedFrames (Fin.last (n + 1))).app L x).1 s.1 = _
  unfold frameDir
  rw [toSimplex_val]
  show startDir (smoothPoint ((rowShear (Fin.last (n + 1))).map.app L x) s).1 = _
  rw [(rowShear (Fin.last (n + 1))).startDir_map x s]
  show startDir (smoothPoint x s).1 + ((1 : unitInterval) : ℝ) • shearOf _ _ = _
  rw [Set.Icc.coe_one, one_smul]
  rfl

/-- **The sheared top covectors carried by the map read the rows** on the plane of the framing. -/
theorem carried_topCovectors_dotProduct (b : Bool)
    {D : (Fin (n + 2) → ℝ) →L[ℝ] (Fin (k + (n + 1)) → ℝ)}
    {L : (Fin (rowCount (Fin.last (n + 1))) → ℝ) →L[ℝ] (Fin (n + 2) → ℝ)} {δ : ℝ}
    (hD : Function.Injective D)
    (h1 : ∀ z, z ≠ 0 → 0 < meetPairing (k := k) (Fin.last (n + 1)) 1 D L z) (hδ : 0 < δ)
    (G : InnerProduct (k + (n + 2))) {v : Fin (k + (n + 2)) → ℝ} {z : Fin (n + 2) → ℝ}
    (hv : topEndFraming b D L δ *ᵥ z = horizontal k (n + 1) v) (a : Fin (n + 2)) :
    ((markTwistAction k (n + 1)).act (timesEuclid (horizontalLift (shearedMap D L δ)))
      (shearRowMark (Fin.last (n + 1)) (meetLinear (Fin.last (n + 1)) D L δ)
        (topCovectors b D, G, 0))).1 a ⬝ᵥ v = z a := by
  set A := meetLinear (Fin.last (n + 1)) D L δ
  set S := shearedMap D L δ
  set M := LinearMap.toMatrix' (horizontalLift S).toLinearMap
  have hS : IsUnit S := by
    refine ContinuousLinearMap.isUnit_iff_bijective.2 ?_
    have hu := isUnit_det_shearedMap (p := Fin.last (n + 1)) h1 hδ
    have hM := (isUnit_iff_isUnit_det _).2 hu
    have hb : Function.Bijective (LinearMap.toMatrix' S.toLinearMap).mulVec :=
      ⟨mulVec_injective_iff_isUnit.2 hM, mulVec_surjective_iff_isUnit.2 hM⟩
    convert hb using 1
    exact funext fun y ↦ (LinearMap.toMatrix'_mulVec _ y).symm
  have hM : IsUnit M := by
    have := isUnit_timesMatrix (isUnit_timesEuclid (isUnit_horizontalLift hS))
    rwa [timesMatrix_timesEuclid] at this
  set v' := M⁻¹ *ᵥ v
  have hv' : horizontalLift S v' = v := by
    rw [← ContinuousLinearMap.coe_coe, ← LinearMap.toMatrix'_mulVec, mulVec_mulVec,
      mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).1 hM), one_mulVec]
  set y := horizontal k (n + 1) v' with hy
  have hSy : S y = topEndFraming b D L δ *ᵥ z := by
    rw [hv, ← hv']
    funext q
    exact (horizontalLift_castSucc _ _ q).symm
  obtain ⟨h0, hs⟩ := dualRows_topEndFraming b hD h1 hδ y
  rw [show shearedMap D L δ y = topEndFraming b D L δ *ᵥ z from hSy, mulVec_mulVec,
    dualRows_mul (isUnit_det_topEndRead_mul b hD h1 hδ), one_mulVec] at h0 hs
  simp only [markTwistAction, Mark.pushMatrix, timesMatrix_timesEuclid]
  rw [if_pos (isUnit_timesMatrix (isUnit_timesEuclid (isUnit_horizontalLift hS))),
    ← dotProduct_mulVec]
  show (shearRowMark (Fin.last (n + 1)) A (topCovectors b D, G, 0)).1 a ⬝ᵥ v' = z a
  have hsplit : ∀ (c x : Fin (k + (n + 2)) → ℝ), c (Fin.last (k + (n + 1))) = 0 →
      c ⬝ᵥ x = c ⬝ᵥ horizontalIncl k (n + 1) (horizontal k (n + 1) x) := fun c x hc ↦ by
    refine (Fin.sum_univ_castSucc (n := k + (n + 1)) fun q ↦ c q * x q).trans ?_
    refine Eq.trans ?_ (Fin.sum_univ_castSucc (n := k + (n + 1))
      fun q ↦ c q * horizontalIncl k (n + 1) (horizontal k (n + 1) x) q).symm
    simp [hc, horizontalIncl, horizontal]
  have hrow : ∀ (c : Fin (n + 1)) (x : Fin (k + (n + 2)) → ℝ),
      rowCovectors (k := k) (Fin.last (n + 1)) c.succ ⬝ᵥ x =
        horizontal k (n + 1) x (Fin.natAdd k c) := fun c x ↦ by
    refine Eq.trans (Fintype.sum_eq_single (Fin.natAdd k c).castSucc fun q hq ↦ ?_) ?_
    · rw [rowCovectors, if_neg fun e ↦ hq (Fin.ext (by simp at e ⊢; omega)), zero_mul]
    · rw [rowCovectors, if_pos (by simp; omega), one_mul]
      simp [horizontal]
  cases a using Fin.cases with
  | zero =>
    rw [shearRowMark_of_ne (by simp [Fin.ext_iff]), h0,
      hsplit _ _ (by simp [topCovectors, horizontalIncl]), ← hy]
    simp only [topCovectors, if_pos]
    have hoff : lineVector D ⬝ᵥ offRowPart (Fin.last (n + 1)) y = lineVector D ⬝ᵥ y := by
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      rw [offRowPart_apply]
      split_ifs with hq
      · have e := congrFun (readRows_lineVector D) (rowCoord (Fin.last (n + 1)) q)
        rw [readRows_rowCoord hq, Pi.zero_apply] at e
        rw [e, zero_mul, zero_mul]
      · rfl
    rw [horizontalIncl_dotProduct, horizontal_horizontalIncl, smul_dotProduct, topAxisVector,
      smul_dotProduct, hoff, smul_eq_mul, smul_eq_mul]
    have : (3 : ℝ) * ((n : ℝ) + 2) ≠ 0 := by positivity
    field_simp
  | succ c =>
    have hz : z c.succ = axisShift A y (Fin.natAdd k c) := by
      have hq : rowCount (Fin.last (n + 1)) = n + 1 := by simp [rowCount]
      rw [show c.succ = rowIndex (Fin.last (n + 1)) (Fin.cast hq.symm c) from
        Fin.ext (by simp [rowIndex, rowCount])]
      refine (congrFun hs (Fin.cast hq.symm c)).trans ?_
      show axisShift A y _ = _
      exact congrArg _ (Fin.ext (by simp [slopeRow, rowCount]))
    rw [hz]
    rcases eq_or_ne c.succ (Fin.last (n + 1)) with hc | hc
    · rw [shearRowMark, hc]
      show Function.update (topCovectors (k := k) b D) (Fin.last (n + 1)) _ (Fin.last (n + 1)) ⬝ᵥ
        v' = _
      rw [Function.update_self, ← hc, ← dotProduct_mulVec,
        LinearMap.toMatrix'_mulVec]
      show rowCovectors (k := k) (Fin.last (n + 1)) c.succ ⬝ᵥ _ = _
      refine (hrow c _).trans (congrFun (funext fun q ↦ ?_) _)
      exact horizontalLift_castSucc _ _ q
    · rw [shearRowMark_of_ne hc]
      show rowCovectors (k := k) (Fin.last (n + 1)) c.succ ⬝ᵥ _ = _
      rw [hrow c, ← hy, axisShift_apply_of_ne]
      exact fun e ↦ hc (Fin.ext (by
        have := congrArg Fin.val e
        simp at this ⊢
        omega))

end Signed

end TangleGeneral.Higher

end
