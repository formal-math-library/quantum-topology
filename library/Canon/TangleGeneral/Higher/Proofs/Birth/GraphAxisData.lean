import Canon.TangleGeneral.Higher.Proofs.Birth.BirthFrame
import Canon.TangleGeneral.Higher.Proofs.Birth.MovedKeep
import Canon.TangleGeneral.Higher.Proofs.Birth.ReleaseStage
import Canon.TangleGeneral.Higher.Proofs.Birth.ShearFollowData
import Canon.TangleGeneral.Higher.Proofs.Birth.StarMarks
import Canon.TangleGeneral.Higher.Proofs.Birth.StraightAxisData

/-!
# The data along the axes of labelled graphs of straight frames

At a point of the axis the tangent vectors of the graph of a straight frame are the lifts of the
vectors of the plane along the slope of the profile, as the form kills the axis.  When those of the
source plane are the lifts along one slope, the shear takes these to those, so the mark there reads
the tangent vectors as the mark of the source point reads the lifts.  So the data along the axis
are in the class where the second derivatives are allowed for the covectors and weights of the
source marks.

## Main results

* `TangleGeneral.Higher.IsStraightFrame.graphVector_axisPoint`: the tangent vectors at the axis.
* `TangleGeneral.Higher.timesMatrix_shearPath_slopeLift`: the shear between two lifts.
* `TangleGeneral.Higher.IsStraightFrame.exists_hasMemberAxisData_frameGraph`: **the data along
  the axes of the graphs.**
-/

open Matrix Set HigherBord HigherTangle
open CobordismGeneral (axisRestriction)
open TangleGeneral.Continuous
open TangleGeneral.Labels (LabelledSimplex pathStart points)
open scoped ContDiff InnerProductSpace

attribute [local instance] RealGrassmannian.topology

noncomputable section

-- The forms are valued in spaces of linear maps, as in Mathlib's default.
set_option maxSynthPendingDepth 3

namespace TangleGeneral.Higher

namespace IsStraightFrame

variable {k n i l : ℕ} {ι : Type} [Fintype ι]
  {R : (Fin (l + 1) → ℝ) → ι → Matrix (Fin (i + 1)) (Fin (k + n)) ℝ}
  {F₁ : StraightFrame k n i l} {ax : Fin (k + n)}

/-- **At a point of the axis the tangent vectors of the graph are the lifts along the slope of the
profile.** -/
theorem graphVector_axisPoint (h₁ : IsStraightFrame R F₁) (w : Fin (l + 1) → ℝ) (s : ExtSimplex l)
    (hne : F₁.lift s.1 (straightPathAxis (F₁.rows s.1) (F₁.axis s.1)
      (pieceClock 1 (StraightFrame.moveTime w s.1))) ax ≠ 0) (Y : ℝ) (u : Fin (k + n) → ℝ) :
    graphVector (F₁.timedHeight ax w)
        (horizontal k n (F₁.axisPoint ax (StraightFrame.moveTime w s.1) Y s.1)) s.1 u =
      slopeLift ax (deriv (fun X ↦ F₁.profileAt (StraightFrame.moveTime w s.1) X s.1) Y) *ᵥ u := by
  set τ := StraightFrame.moveTime w s.1
  set v := straightPathAxis (F₁.rows s.1) (F₁.axis s.1) (pieceClock 1 τ)
  set z := F₁.lift s.1 v
  set H := F₁.formAt τ s.1
  set y₀ := F₁.centre s.1 + ((Y - F₁.centre s.1 ax) / z ax) • z
  obtain ⟨-, hal, -⟩ := h₁.straightPath_mem τ s.1
  obtain ⟨x₀, hμ⟩ := h₁.exists_isInflectedProfile τ s.1
  set prof := fun X ↦ F₁.profileAt τ X s.1
  have hHs : ∀ x, v ⬝ᵥ H *ᵥ x = 0 := fun x ↦ by
    rw [dotProduct_mulVec, ← mulVec_transpose, hal.symm, hal.kernel, zero_dotProduct]
  have hy₀ : horizontal k n (F₁.axisPoint ax τ Y s.1) = y₀ := funext fun r ↦ by
    simp [StraightFrame.axisPoint, horizontal, y₀, z, v]
  have hlast : y₀ ax = Y := by
    simp [y₀, div_mul_cancel₀ _ hne]
  have hline : ∀ t : ℝ, F₁.timedHeight ax w (y₀ + t • u, s.1) =
      prof (Y + t * u ax) +
        t ^ 2 * (1 / 2 * (F₁.read s.1 u ⬝ᵥ H *ᵥ F₁.read s.1 u)) := fun t ↦ by
    have hr : F₁.read s.1 (y₀ + t • u - F₁.centre s.1) =
        ((Y - F₁.centre s.1 ax) / z ax) • v + t • F₁.read s.1 u := by
      rw [show y₀ + t • u - F₁.centre s.1 = ((Y - F₁.centre s.1 ax) / z ax) • z + t • u by
        simp only [y₀]; abel, map_add, map_smul, map_smul, h₁.read_lift]
    show prof ((y₀ + t • u) ax) + 1 / 2 * (F₁.read s.1 (y₀ + t • u - F₁.centre s.1) ⬝ᵥ
      H *ᵥ F₁.read s.1 (y₀ + t • u - F₁.centre s.1)) = _
    rw [hr]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hlast, mulVec_add, mulVec_smul,
      show H *ᵥ v = 0 from hal.kernel, smul_zero, zero_add, add_dotProduct, smul_dotProduct,
      dotProduct_smul, hHs, mul_zero]
    ring
  have hd : HasDerivAt (fun t : ℝ ↦ F₁.timedHeight ax w (y₀ + t • u, s.1))
      (deriv prof Y * u ax) 0 := by
    simp only [hline]
    have hp : HasDerivAt prof (deriv prof Y) (Y + 0 * u ax) := by
      rw [zero_mul, add_zero]
      exact (hμ.contDiff.differentiable (by simp) Y).hasDerivAt
    refine ((hp.comp (0 : ℝ) (((hasDerivAt_id (0 : ℝ)).mul_const (u ax)).const_add Y)).add
      ((hasDerivAt_pow 2 (0 : ℝ)).mul_const _)).congr_deriv ?_
    simp
  have hf : HasFDerivAt (F₁.timedHeight ax w)
      (fderiv ℝ (F₁.timedHeight ax w) (y₀, s.1)) (y₀, s.1) :=
    ((h₁.contDiff_timedHeight ax w).differentiable (by simp) _).hasFDerivAt
  have hγ : HasDerivAt (fun t : ℝ ↦ (y₀ + t • u, s.1)) (u, (0 : Fin (l + 1) → ℝ)) 0 := by
    simpa using (((hasDerivAt_id (0 : ℝ)).smul_const u).const_add y₀).prodMk
      (hasDerivAt_const (0 : ℝ) s.1)
  have e : fderiv ℝ (F₁.timedHeight ax w) (y₀, s.1) (u, 0) = deriv prof Y * u ax := by
    have hc := (show HasFDerivAt (F₁.timedHeight ax w) (fderiv ℝ (F₁.timedHeight ax w) (y₀, s.1))
      ((fun t : ℝ ↦ (y₀ + t • u, s.1)) 0) by simpa using hf).comp_hasDerivAt 0 hγ
    exact hc.unique hd
  rw [hy₀, slopeLift_mulVec]
  simp [graphVector, e]

end IsStraightFrame

/-- **The shear between two lifts of a plane takes the one to the other.** -/
theorem timesMatrix_shearPath_slopeLift {k n : ℕ} {ax : Fin (k + n)}
    {P : (Fin (k + n) → ℝ) →L[ℝ] (Fin (k + n) → ℝ)} (hidem : ∀ y, P (P y) = P y)
    (hrank : Module.finrank ℝ (LinearMap.range P.toLinearMap) = n + 1)
    (hax : ∃ x, P x = x ∧ x ax ≠ 0) {P₀ Q : Plane k (n + 1)} {a b : ℝ}
    (hP : ∀ v, P₀.1 v = 0 ↔
      ∃ x, P x = x ∧ euclidVectorL (k + (n + 1)) (slopeLift ax a *ᵥ x) = v)
    (hQ : ∀ v, Q.1 v = 0 ↔
      ∃ x, P x = x ∧ euclidVectorL (k + (n + 1)) (slopeLift ax b *ᵥ x) = v)
    {x : Fin (k + n) → ℝ} (hx : P x = x) :
    timesMatrix (shearPath (verticalVector k n) (horizontalVector ax) P₀ Q 0) *ᵥ
      (slopeLift ax a *ᵥ x) = slopeLift ax b *ᵥ x := by
  let ev : (Fin (n + 1) → ℝ) ≃ₗ[ℝ] LinearMap.range P.toLinearMap :=
    LinearEquiv.ofFinrankEq _ _ (by rw [hrank, Module.finrank_fin_fun])
  let T : (Fin (n + 1) → ℝ) →L[ℝ] (Fin (k + n) → ℝ) :=
    ((Submodule.subtype _).comp ev.toLinearMap).toContinuousLinearMap
  let A : ℝ → (Fin (n + 1) → ℝ) →L[ℝ] (Fin (k + (n + 1)) → ℝ) := fun c ↦
    (LinearMap.toContinuousLinearMap (slopeLift ax c).mulVecLin).comp T
  have hA : ∀ c u, A c u = slopeLift ax c *ᵥ T u := fun _ _ ↦ rfl
  have hT : ∀ u, P (T u) = T u := fun u ↦ by
    obtain ⟨y, hy⟩ : (ev u : Fin (k + n) → ℝ) ∈ LinearMap.range P.toLinearMap := (ev u).2
    show P (ev u : Fin (k + n) → ℝ) = ev u
    rw [← hy]
    exact hidem y
  have hTsurj : ∀ x, P x = x → ∃ u, T u = x := fun x hx ↦
    ⟨ev.symm ⟨x, x, hx⟩, by simp [T]⟩
  have hAh : ∀ c u, horizontal k n (A c u) = T u := fun c u ↦ by
    rw [hA, slopeLift_mulVec]
    funext r
    simp [horizontal, horizontalIncl, lastUnit, Fin.castSucc_ne_last]
  have horth : ∀ (G : Plane k (n + 1)) c, (∀ v, G.1 v = 0 ↔
      ∃ x, P x = x ∧ euclidVectorL (k + (n + 1)) (slopeLift ax c *ᵥ x) = v) →
      G.toSubmoduleᗮ = LinearMap.range ((euclidVectorL (k + (n + 1))).comp (A c)).toLinearMap :=
    fun G c hG ↦ Submodule.ext fun v ↦ by
      rw [mem_orthogonal_toSubmodule_iff, hG]
      refine ⟨fun ⟨x, hx, e⟩ ↦ ?_, fun ⟨u, e⟩ ↦ ⟨T u, hT u, e⟩⟩
      obtain ⟨u, rfl⟩ := hTsurj x hx
      exact ⟨u, e⟩
  have hinj : ∀ c, Function.Injective ((horizontal k n).comp (A c)) := fun c u u' e ↦ by
    have e' : T u = T u' := (hAh c u).symm.trans (e.trans (hAh c u'))
    exact ev.injective (Subtype.ext e')
  have hr : ∃ u, A a u ax.castSucc ≠ 0 := by
    obtain ⟨y, hy, hya⟩ := hax
    obtain ⟨u, rfl⟩ := hTsurj y hy
    exact ⟨u, fun e ↦ hya ((congrFun (hAh a u) ax).symm.trans e)⟩
  have hlastA : ∀ c u, A c u (Fin.last (k + n)) = c * A c u ax.castSucc := fun c u ↦ by
    simp [hA, slopeLift_mulVec, horizontalIncl, lastUnit, Fin.castSucc_ne_last]
  obtain ⟨hmap, -⟩ := timesMatrix_shearPath_mulVec (A := A a) (A' := A b)
    (horth P₀ a hP) (horth Q b hQ) (hinj a) (hinj b) hr
    (fun u ↦ (hAh b u).trans (hAh a u).symm) (hlastA a) (hlastA b)
  obtain ⟨u, rfl⟩ := hTsurj x hx
  exact hmap u

/-- **The shears keep the vertical.** -/
theorem timesMatrix_shearPath_mulVec_lastUnit {k n : ℕ} (ax : Fin (k + n)) (P₀ Q : Plane k (n + 1))
    (τ : unitInterval) :
    timesMatrix (shearPath (verticalVector k n) (horizontalVector ax) P₀ Q τ) *ᵥ lastUnit k n =
      lastUnit k n := by
  have hfe : (⟪horizontalVector ax, verticalVector k n⟫_ℝ : ℝ) = 0 := by
    rw [real_inner_comm, inner_verticalVector_horizontalVector]
  have h : shearPath (verticalVector k n) (horizontalVector ax) P₀ Q τ (verticalVector k n) =
      verticalVector k n := by
    show graphShear _ _ _ _ _ _ = _
    simp [graphShear_apply, graphShift_apply, hfe, inner_sub_left,
      real_inner_comm (verticalVector k n) (graphSlope _ _),
      inner_graphSlope norm_verticalVector]
  funext i
  have := congrArg (fun y : EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + (n + 1))) ↦ y (Sum.inr i)) h
  simp only [apply_eq_timesMatrix_mulVec] at this
  simpa [verticalVector, euclidVectorL] using this

/-- **A shear on the way to the identity takes the lift along one slope between them to that along
the end.** -/
theorem timesMatrix_shearPath_slopeLift_share {k n : ℕ} {ax : Fin (k + n)}
    {P : (Fin (k + n) → ℝ) →L[ℝ] (Fin (k + n) → ℝ)} (hidem : ∀ y, P (P y) = P y)
    (hrank : Module.finrank ℝ (LinearMap.range P.toLinearMap) = n + 1)
    (hax : ∃ x, P x = x ∧ x ax ≠ 0) {P₀ Q : Plane k (n + 1)} {a b : ℝ}
    (hP : ∀ v, P₀.1 v = 0 ↔
      ∃ x, P x = x ∧ euclidVectorL (k + (n + 1)) (slopeLift ax a *ᵥ x) = v)
    (hQ : ∀ v, Q.1 v = 0 ↔
      ∃ x, P x = x ∧ euclidVectorL (k + (n + 1)) (slopeLift ax b *ᵥ x) = v)
    (τ : unitInterval) {x : Fin (k + n) → ℝ} (hx : P x = x) :
    timesMatrix (shearPath (verticalVector k n) (horizontalVector ax) P₀ Q τ) *ᵥ
      (slopeLift ax (a + τ * (b - a)) *ᵥ x) = slopeLift ax b *ᵥ x := by
  have e : slopeLift ax (a + τ * (b - a)) *ᵥ x =
      slopeLift ax a *ᵥ x + (τ * (b - a) * x ax) • lastUnit k n := by
    rw [slopeLift_mulVec, slopeLift_mulVec]
    module
  rw [e, mulVec_add, mulVec_smul, timesMatrix_shearPath_mulVec_lastUnit, timesMatrix_shearPath_eq,
    add_mulVec, smul_mulVec, smul_mulVec, one_mulVec,
    timesMatrix_shearPath_slopeLift hidem hrank hax hP hQ hx, slopeLift_mulVec, slopeLift_mulVec]
  module

variable {k n i l : ℕ} {p : Fin (n + 1)} {ι : Type} [Fintype ι]
  {X : Type} [TopologicalSpace X] {π : C(X, Plane k (n + 1))}
  {kk kk' : Fin (k + (n + 1)) → ℕ}
  {R : (Fin (l + 1) → ℝ) → ι → Matrix (Fin (i + 1)) (Fin (k + n)) ℝ}
  {F F₁ : StraightFrame k n i l} {ax : Fin (k + n)}
  {g : ι → Matrix (Fin (k + n)) (Fin (k + n)) ℝ}
  {ℓ : ExtSimplex l → Fin (n + 1) → Fin (k + n) → ℝ} {t : ExtSimplex l → Fin (k + (n + 1)) → ℝ}
  {w : Fin (l + 1) → ℝ} {J : ∀ a, IntSimplex (kk a) l}
  {ρ : LabelledSimplex (r := 0) (e := k) (n := n + 1) (pathStart (markProj π (Mark k n))) kk' l}

/-- **The readings of the mark of a graph at a point of the axis, at any shares**: those of the
source mark on the lifts along the slope which the share puts between the slope of the source plane
and that of the profile. -/
theorem IsStraightFrame.readings_label_planeGraphLabelled (h₁ : IsStraightFrame R F₁)
    {s : ExtSimplex l}
    (hne : F₁.lift s.1 (straightPathAxis (F₁.rows s.1) (F₁.axis s.1)
      (pieceClock 1 (StraightFrame.moveTime w s.1))) ax ≠ 0)
    (hJ : IsPlanePlaced F₁.centre F₁.plane (F₁.timedHeight ax w) J)
    (sh : C(ExtSimplex l, unitInterval))
    (o : C(ExtSimplex l, EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + (n + 1)))))
    (ho : ∀ u, o u ∈ fibre ρ.M u)
    (hU : ∀ u : ExtSimplex l, IsSourcePlane (F₁.plane u.1) ax
      (pathStart (markProj π (Mark k n)) (ρ.label ⟨(o u, u), ho u⟩)))
    {a : ℝ}
    (hsrc : ∀ v, (pathStart (markProj π (Mark k n)) (ρ.label ⟨(o s, s), ho s⟩)).1 v = 0 ↔
      ∃ x, F₁.plane s.1 x = x ∧ euclidVectorL (k + (n + 1)) (slopeLift ax a *ᵥ x) = v)
    {Y : ℝ} {z : Labels.PathSpace (markProj π (Mark k n))}
    (hz : (simplexMembers (planeGraphLabelled h₁.isPlaneField h₁.contDiff_centre
      (h₁.contDiff_timedHeight ax w) hJ (markTwistAction k n) sh ρ (sectionPoints _ o ho)
        fun q ↦ hU q.1.2) s).label
      ((0 : ℕ → ℝ), F₁.axisPoint ax (StraightFrame.moveTime w s.1) Y s.1) = some z) :
    let b := deriv (fun X ↦ F₁.profileAt (StraightFrame.moveTime w s.1) X s.1) Y
    let c := a + (sh s : ℝ) * (b - a)
    let μ₀ := (ρ.label ⟨(o s, s), ho s⟩).1.1.2
    let vel := fun x ↦ horizontalIncl k n x + (b * x ax) • lastUnit k n
    (F₁.axisPoint ax (StraightFrame.moveTime w s.1) Y s.1, s) ∈ boxFamily J ∧
      z.1.1.2.2.2 = μ₀.2.2 ∧
      (∀ x x', F₁.plane s.1 x = x → F₁.plane s.1 x' = x' →
        weightedDot z.1.1.2.2.1 (vel x) (vel x') =
          weightedDot μ₀.2.1 (slopeLift ax c *ᵥ x) (slopeLift ax c *ᵥ x')) ∧
      ∀ q x, F₁.plane s.1 x = x →
        z.1.1.2.1 q ⬝ᵥ vel x = μ₀.1 q ⬝ᵥ (slopeLift ax c *ᵥ x) := by
  intro b c μ₀ vel
  let τ := StraightFrame.moveTime w s.1
  let σ := planeGraphLabelled h₁.isPlaneField h₁.contDiff_centre (h₁.contDiff_timedHeight ax w) hJ
    (markTwistAction k n) sh ρ (sectionPoints _ o ho) fun q ↦ hU q.1.2
  let e : Canon.Bordism.Ambient (k + (n + 1)) := ((0 : ℕ → ℝ), F₁.axisPoint ax τ Y s.1)
  have he : e ∈ (simplexMembers σ s).base.union := by_contra fun he ↦
    Option.some_ne_none z (hz.symm.trans (Continuous.label_simplexMembers_of_notMem _ he))
  have hmem := ((mem_union_simplexMembers_iff σ).1 he).2
  rw [Continuous.label_simplexMembers_of_mem σ he, Option.some.injEq] at hz
  subst hz
  refine ⟨σ.subset_box _ hmem, ?_⟩
  let q : points σ.M := ⟨(toEuclid (k + (n + 1)) e, s), (mem_union_stableTuple.1 he).2⟩
  let P₀ := pathStart (markProj π (Mark k n)) (ρ.label ⟨(o s, s), ho s⟩)
  let Q := normalPlanes (planeGraphBordism h₁.isPlaneField h₁.contDiff_centre
    (h₁.contDiff_timedHeight ax w) J hJ) q
  let D := timesMatrix (shearPath (verticalVector k n) (horizontalVector ax) P₀ Q (sh s))
  have hD : IsUnit D := isUnit_timesMatrix
    (((hU s).isShearable_planeGraphBordism h₁.isPlaneField h₁.contDiff_centre
      (h₁.contDiff_timedHeight ax w) hJ q).isUnit_shearPath norm_verticalVector
        (inner_verticalVector_horizontalVector _) (sh s))
  have hpt : (horizontal k n fun r ↦ q.1.1 (Sum.inr r)) =
      horizontal k n (F₁.axisPoint ax (StraightFrame.moveTime w s.1) Y s.1) := rfl
  have hQ : ∀ v, Q.1 v = 0 ↔
      ∃ x, F₁.plane s.1 x = x ∧ euclidVectorL (k + (n + 1)) (slopeLift ax b *ᵥ x) = v := fun v ↦ by
    refine (apply_normalPlanes_planeGraphBordism_eq_zero_iff _ _ _ hJ q v).trans ?_
    simp only [hpt, h₁.graphVector_axisPoint w s hne, show q.1.2 = s from rfl, b]
  have hax' : ∃ x, F₁.plane s.1 x = x ∧ x ax ≠ 0 := (hU s).axis_mem
  have hback : ∀ x, F₁.plane s.1 x = x →
      D⁻¹ *ᵥ (horizontalIncl k n x + (b * x ax) • lastUnit k n) = slopeLift ax c *ᵥ x :=
    fun x hx ↦ by
    rw [← slopeLift_mulVec, ← timesMatrix_shearPath_slopeLift_share (h₁.isPlaneField.idem s)
      (h₁.isPlaneField.finrank_range s) hax' hsrc hQ (sh s) hx, mulVec_mulVec,
      nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).1 hD), one_mulVec]
  have hval : (σ.label q).1.1.2 = μ₀.pushMatrix D := rfl
  refine ⟨?_, fun x x' hx hx' ↦ ?_, fun q' x hx ↦ ?_⟩
  · rw [hval]
    rfl
  · rw [hval, Mark.pushMatrix, weightedDot_pushMatrix hD, hback x hx, hback x' hx']
  · rw [hval, Mark.pushMatrix, if_pos hD, ← dotProduct_mulVec, hback x hx]

/-- **The readings of the mark of the graph at a point of the axis**: at the share zero those of the
source mark on the lifts along the slope of the source plane. -/
theorem IsStraightFrame.readings_label_frameGraph (h₁ : IsStraightFrame R F₁) {s : ExtSimplex l}
    (hne : F₁.lift s.1 (straightPathAxis (F₁.rows s.1) (F₁.axis s.1)
      (pieceClock 1 (StraightFrame.moveTime w s.1))) ax ≠ 0)
    (hJ : IsPlanePlaced F₁.centre F₁.plane (F₁.timedHeight ax w) J)
    (o : C(ExtSimplex l, EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + (n + 1)))))
    (ho : ∀ u, o u ∈ fibre ρ.M u)
    (hU : ∀ u : ExtSimplex l, IsSourcePlane (F₁.plane u.1) ax
      (pathStart (markProj π (Mark k n)) (ρ.label ⟨(o u, u), ho u⟩)))
    {a : ℝ}
    (hsrc : ∀ v, (pathStart (markProj π (Mark k n)) (ρ.label ⟨(o s, s), ho s⟩)).1 v = 0 ↔
      ∃ x, F₁.plane s.1 x = x ∧ euclidVectorL (k + (n + 1)) (slopeLift ax a *ᵥ x) = v)
    {Y : ℝ} {z : Labels.PathSpace (markProj π (Mark k n))}
    (hz : (simplexMembers (frameGraph h₁ hJ (markTwistAction k n) ρ o ho hU) s).label
      ((0 : ℕ → ℝ), F₁.axisPoint ax (StraightFrame.moveTime w s.1) Y s.1) = some z) :
    let b := deriv (fun X ↦ F₁.profileAt (StraightFrame.moveTime w s.1) X s.1) Y
    let μ₀ := (ρ.label ⟨(o s, s), ho s⟩).1.1.2
    let vel := fun x ↦ horizontalIncl k n x + (b * x ax) • lastUnit k n
    (F₁.axisPoint ax (StraightFrame.moveTime w s.1) Y s.1, s) ∈ boxFamily J ∧
      z.1.1.2.2.2 = μ₀.2.2 ∧
      (∀ x x', F₁.plane s.1 x = x → F₁.plane s.1 x' = x' →
        weightedDot z.1.1.2.2.1 (vel x) (vel x') =
          weightedDot μ₀.2.1 (slopeLift ax a *ᵥ x) (slopeLift ax a *ᵥ x')) ∧
      ∀ c x, F₁.plane s.1 x = x →
        z.1.1.2.1 c ⬝ᵥ vel x = μ₀.1 c ⬝ᵥ (slopeLift ax a *ᵥ x) := by
  intro b μ₀ vel
  simpa [b, μ₀, vel] using h₁.readings_label_planeGraphLabelled hne hJ 0 o ho hU hsrc hz

/-- **The data along the axes of the graphs**: where the source plane is the lift of the plane
along a slope, on which the source mark reads the coordinates with the covectors and weights, and
the second derivatives at the points of the axis in the box are allowed. -/
theorem IsStraightFrame.exists_hasMemberAxisData_frameGraph
    {R₁ : (Fin (l + 1) → ℝ) → ι → Matrix (Fin (i + 1)) (Fin (k + n)) ℝ} (h : IsStraightFrame R F)
    (h₁ : IsStraightFrame R₁ F₁) (hp : (p : ℕ) = i) (hn : 0 < n) (hax : (ax : ℕ) + 1 = k + n)
    (a₀ : ι) {s : ExtSimplex l}
    (hR : ∀ (a : Fin (i + 1)) (r : Fin (k + n)), i + 1 ≤ n + a → (r : ℕ) = k + n + a - (i + 1) →
      ∀ x, (R₁ s.1 a₀ *ᵥ x) a = F.lift s.1 x r)
    {m : ℝ} (hm : 0 < m) (hplane : F₁.plane s.1 = F.plane s.1) (hread : F₁.read s.1 = F.read s.1)
    (hlift : F₁.lift s.1 = F.lift s.1)
    (hform : F₁.formAt (StraightFrame.moveTime w s.1) s.1 =
      m • F.formAt (StraightFrame.moveTime w s.1) s.1)
    (hJ : IsPlanePlaced F₁.centre F₁.plane (F₁.timedHeight ax w) J)
    (o : C(ExtSimplex l, EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + (n + 1)))))
    (ho : ∀ u, o u ∈ fibre ρ.M u)
    (hU : ∀ u : ExtSimplex l, IsSourcePlane (F₁.plane u.1) ax
      (pathStart (markProj π (Mark k n)) (ρ.label ⟨(o u, u), ho u⟩)))
    {a : ℝ}
    (hsrc : ∀ v, (pathStart (markProj π (Mark k n)) (ρ.label ⟨(o s, s), ho s⟩)).1 v = 0 ↔
      ∃ x, F.plane s.1 x = x ∧ euclidVectorL (k + (n + 1)) (slopeLift ax a *ᵥ x) = v)
    (hprod : ∀ x x', F.plane s.1 x = x → F.plane s.1 x' = x' →
      weightedDot (ρ.label ⟨(o s, s), ho s⟩).1.1.2.2.1 (slopeLift ax a *ᵥ x)
        (slopeLift ax a *ᵥ x') = F.read s.1 x ⬝ᵥ F.read s.1 x')
    (hcov : ∀ b x, F.plane s.1 x = x →
      (ρ.label ⟨(o s, s), ho s⟩).1.1.2.1 b ⬝ᵥ (slopeLift ax a *ᵥ x) = ℓ s b ⬝ᵥ F.read s.1 x)
    (hwt : (ρ.label ⟨(o s, s), ho s⟩).1.1.2.2.2 = t s)
    (hbd : ∀ Y, (F₁.axisPoint ax (StraightFrame.moveTime w s.1) Y s.1, s) ∈ boxFamily J →
      ∀ c ∈ uIcc 0 (deriv (deriv fun X ↦ F₁.profileAt (StraightFrame.moveTime w s.1) X s.1) Y),
        (s, c / m) ∈ F.boundSet ax g ℓ t) :
    ∃ dom φ G sh, IsBirthChart (l := 0) p
        (memberOverPoint (frameGraph h₁ hJ (markTwistAction k n) ρ o ho hU).M s) dom φ G sh ∧
      HasMemberAxisData p (IsPairClass g i)
        (simplexMembers (frameGraph h₁ hJ (markTwistAction k n) ρ o ho hU) s) dom φ G := by
  obtain ⟨dom, φ, G, sh, hchart, hφ, hG, hd⟩ := h.exists_chart_hasAxisDataAt (g := g) (ℓ := ℓ)
    (t := t) hp hn hax a₀ hR w h₁ hm hplane hread hlift hform J
  refine ⟨dom, φ, G, sh, hchart, ?_⟩
  intro Y _ z hz
  rw [hφ] at hz
  have hne : F₁.lift s.1 (straightPathAxis (F₁.rows s.1) (F₁.axis s.1)
      (pieceClock 1 (StraightFrame.moveTime w s.1))) ax ≠ 0 := by
    rw [hlift, ← hR (Fin.last i) ax (by simp; omega) (by simp; omega)]
    exact ((h₁.straightPath_mem _ s.1).1 a₀).2.1.ne'
  obtain ⟨hY, hwz, hdot, hc⟩ :=
    h₁.readings_label_frameGraph hne hJ o ho hU (by rw [hplane]; exact hsrc) hz
  simp only [hplane] at hdot hc
  exact hd Y z.1.1.2 ⟨fun x x' hx hx' ↦ (hdot x x' hx hx').trans (hprod x x' hx hx'),
    fun c x hx ↦ (hc c x hx).trans (hcov c x hx), hwz.trans hwt⟩ (hbd Y hY)

end TangleGeneral.Higher
