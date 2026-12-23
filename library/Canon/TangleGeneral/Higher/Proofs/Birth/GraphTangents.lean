import Canon.TangleGeneral.Higher.Proofs.Birth.FoldFrame
import Canon.TangleGeneral.Higher.Proofs.Birth.GraphAxisData

/-!
# The tangent vectors of charts of graphs over planes

At a point of the axis of a chart of a member of a graph over planes the velocities run through the
lifts of the vectors of the plane along the slope of the height, so these are the tangent vectors
of the graph there.  With labels of source points whose tangent vectors are the lifts along a slope
and which follow the shears fully, the mark there reads these lifts as the mark of the source point
reads those along its slope.

## Main results

* `TangleGeneral.Higher.IsBirthChart.planeGraph_tangent`: **the tangent vectors.**
* `TangleGeneral.Higher.IsBirthChart.readings_planeGraphLabelled`: **the readings of the mark.**
* `TangleGeneral.Higher.HasAxisDataAt.congr_mark`: the data read the mark on the velocities alone.
-/

open Matrix Set Filter Function HigherBord HigherTangle
open CobordismGeneral (axisRestriction)
open CobordismGeneral.Generation (Coord)
open TangleGeneral.Continuous
open TangleGeneral.Labels (LabelledSimplex pathStart points)
open scoped ContDiff Topology

attribute [local instance] RealGrassmannian.topology

noncomputable section

-- The forms are valued in spaces of linear maps, as in Mathlib's default.
set_option maxSynthPendingDepth 3

namespace TangleGeneral.Higher

variable {k n l : ℕ} {p : Fin (n + 1)}

/-- **The data at a point of the axis read the mark on the velocities alone**, with its weights. -/
theorem HasAxisDataAt.congr_mark
    {Q : CobordismGeneral.CriticalData (n + 1) (FramedLabel (k + n) n) → Prop} {μ μ' : Mark k n}
    {V : Coord (n + 1) →L[ℝ] (Fin (k + (n + 1)) → ℝ)} {f : Coord (n + 1) → ℝ} {X : ℝ}
    (h : HasAxisDataAt p Q μ V f X) (hw : μ'.2.2 = μ.2.2)
    (hcov : ∀ a u, μ'.1 a ⬝ᵥ V u = μ.1 a ⬝ᵥ V u)
    (hdot : ∀ u v, weightedDot μ'.2.1 (V u) (V v) = weightedDot μ.2.1 (V u) (V v)) :
    HasAxisDataAt p Q μ' V f X := by
  intro M hM c hc
  have hM' : IsOrthoFrame μ.2.1 (velocityFrame V M) := ⟨hM.eq_zero, fun a b ↦ by
    simpa only [coordVector_velocityFrame, hdot] using hM.weightedDot_eq a b⟩
  have hl : slopeLabels μ' (velocityFrame V M) = slopeLabels μ (velocityFrame V M) :=
    Prod.ext
      (funext fun a ↦ funext fun i ↦ by
        simp only [slopeLabels, readLabels, coordVector_velocityFrame, hcov])
      (funext fun i ↦ by simp only [slopeLabels, normalFrame, hw])
  rw [hl]
  exact h M hM' c hc

variable {kk : Fin (k + (n + 1)) → ℕ}
  {P : (Fin (l + 1) → ℝ) → (Fin (k + n) → ℝ) →L[ℝ] (Fin (k + n) → ℝ)}
  {c : (Fin (l + 1) → ℝ) → Fin (k + n) → ℝ}
  {η : (Fin (k + n) → ℝ) × (Fin (l + 1) → ℝ) → ℝ} {J : ∀ i, IntSimplex (kk i) l}
  (hP : IsPlaneField P) (hc : ContDiff ℝ ∞ c) (hη : ContDiff ℝ ∞ η) {s : ExtSimplex l}
  {dom : Set ((Fin (n + 1) → ℝ) × (Fin 1 → ℝ))}
  {φ : (Fin (n + 1) → ℝ) × (Fin 1 → ℝ) → Fin (k + (n + 1)) → ℝ}
  {F : (Fin (n + 1) → ℝ) × (Fin 1 → ℝ) → ℝ} {sh : ℝ × (Fin 1 → ℝ) → Fin (n + 1) → ℝ}
  (h : IsBirthChart (l := 0) p (memberOverPoint (planeGraphSet c P η J) s) dom φ F sh)
  (hn : 1 ≤ n) {ax : Fin (k + n)} (hax : (ax : ℕ) + 1 = k + n) {X : ℝ}
  (hx : (Pi.single p X, (ExtSimplex.vertex 0 : ExtSimplex 0).1) ∈ dom)
include h hn hax hx hP hη

/-- **The tangent vectors at a point of the axis of a chart** are the lifts of the vectors of the
plane along the slope of the height, all of them velocities. -/
theorem IsBirthChart.planeGraph_tangent :
    let o := (ExtSimplex.vertex 0 : ExtSimplex 0).1
    let b := deriv (axisRestriction (fun x ↦ F (x, o)) p) X
    let E := axisRead p φ X o
    (∀ u, P s.1 (E u) = E u) ∧
      (∀ u, sheetVelocity φ (Pi.single p X, o) u = slopeLift ax b *ᵥ E u) ∧
      ∀ x, P s.1 x = x → (∃ u, E u = x) ∧
        graphVector η (horizontal k n (φ (Pi.single p X, o))) s.1 x = slopeLift ax b *ᵥ x := by
  intro o b E
  set D := fderiv ℝ (fun y ↦ φ (y, o)) (Pi.single p X)
  have hd : HasFDerivAt (fun y ↦ φ (y, o)) D (Pi.single p X) :=
    ((h.contDiffAt_slice hx).differentiableAt (by simp)).hasFDerivAt
  have hev : ∀ᶠ y in 𝓝 (Pi.single p X),
      P s.1 (horizontal k n (φ (y, o)) - c s.1) = horizontal k n (φ (y, o)) - c s.1 ∧
        φ (y, o) (Fin.last (k + n)) = η (horizontal k n (φ (y, o)), s.1) :=
    (h.eventually_mem hx).mono fun y hy ↦
      ((h.mem_iff (φ (y, o)) (ExtSimplex.vertex 0)).2 ⟨y, hy, rfl⟩ :).2
  have hE : HasFDerivAt (fun y ↦ horizontal k n (φ (y, o)) - c s.1) E (Pi.single p X) :=
    ((horizontal k n).hasFDerivAt.comp _ hd).sub_const _
  have hPE : ∀ u, P s.1 (E u) = E u := fun u ↦ DFunLike.congr_fun
    (((P s.1).hasFDerivAt.comp _ hE).unique
      (hE.congr_of_eventuallyEq (hev.mono fun y hy ↦ hy.1))) u
  have hlast : ∀ u, D u (Fin.last (k + n)) =
      fderiv ℝ η (horizontal k n (φ (Pi.single p X, o)), s.1) (E u, 0) := fun u ↦ by
    have h₁ : HasFDerivAt (fun y ↦ φ (y, o) (Fin.last (k + n)))
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (k + (n + 1)) ↦ ℝ)
          (Fin.last (k + n))).comp D) (Pi.single p X) :=
      hasFDerivAt_pi'.1 hd (Fin.last (k + n))
    have hγ : HasFDerivAt (fun y ↦ (horizontal k n (φ (y, o)), s.1)) _ (Pi.single p X) :=
      ((horizontal k n).hasFDerivAt.comp _ hd).prodMk (hasFDerivAt_const s.1 _)
    have h₂ := (hη.differentiable (by simp)
      (horizontal k n (φ (Pi.single p X, o)), s.1)).hasFDerivAt.comp
        (f := fun y ↦ (horizontal k n (φ (y, o)), s.1)) _ hγ
    exact DFunLike.congr_fun
      (h₁.unique (h₂.congr_of_eventuallyEq (hev.mono fun y hy ↦ hy.2))) u
  have hV := fun u ↦ h.sheetVelocity_eq_slopeLift hax hn hx u
  have hgraph : ∀ u, graphVector η (horizontal k n (φ (Pi.single p X, o))) s.1 (E u) =
      slopeLift ax b *ᵥ E u := fun u ↦ by
    have e : D u (Fin.last (k + n)) = b * E u ax := by
      have := congrFun (hV u).2 (Fin.last (k + n))
      rw [h.sheetVelocity_eq_fderiv hx, slopeLift_mulVec] at this
      simpa [horizontalIncl, lastUnit] using this
    rw [slopeLift_mulVec]
    simp [graphVector, ← hlast, e]
  refine ⟨hPE, fun u ↦ (hV u).2, fun x hx' ↦ ?_⟩
  have hle : LinearMap.range E.toLinearMap ≤ LinearMap.range (P s.1).toLinearMap := by
    rintro _ ⟨u, rfl⟩
    exact ⟨_, hPE u⟩
  have heq := Submodule.eq_of_le_of_finrank_eq hle (by
    rw [LinearMap.finrank_range_of_inj (f := E.toLinearMap) (h.injective_axisRead hn hx),
      Module.finrank_fin_fun, hP.finrank_range s])
  obtain ⟨u, rfl⟩ : x ∈ LinearMap.range E.toLinearMap := heq ▸ ⟨x, hx'⟩
  exact ⟨⟨u, rfl⟩, hgraph u⟩

variable {X' : Type} [TopologicalSpace X'] {π : C(X', Plane k (n + 1))}
  {kk' : Fin (k + (n + 1)) → ℕ}
  (hJ : IsPlanePlaced c P η J) (share : C(ExtSimplex l, unitInterval))
  (ρ : LabelledSimplex (r := 0) (e := k) (n := n + 1) (pathStart (markProj π (Mark k n))) kk' l)
  (o : C(ExtSimplex l, EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + (n + 1)))))
  (ho : ∀ t, o t ∈ fibre ρ.M t)
  (hU : ∀ t : ExtSimplex l,
    IsSourcePlane (P t.1) ax (pathStart (markProj π (Mark k n)) (ρ.label ⟨(o t, t), ho t⟩)))

/-- **The readings of the mark of a labelled graph at a point of the axis of a chart**: those of
the source mark on the lifts along the slope of its plane. -/
theorem IsBirthChart.readings_planeGraphLabelled (hshare : share s = 0) {a : ℝ}
    (hsrc : ∀ v, (pathStart (markProj π (Mark k n)) (ρ.label ⟨(o s, s), ho s⟩)).1 v = 0 ↔
      ∃ x, P s.1 x = x ∧ euclidVectorL (k + (n + 1)) (slopeLift ax a *ᵥ x) = v)
    {z : Labels.PathSpace (markProj π (Mark k n))}
    (hz : (simplexMembers (planeGraphLabelled hP hc hη hJ (markTwistAction k n) share ρ
      (sectionPoints _ o ho) fun q ↦ hU q.1.2) s).label
      ((0 : ℕ → ℝ), φ (Pi.single p X, (ExtSimplex.vertex 0 : ExtSimplex 0).1)) = some z) :
    let b := deriv (axisRestriction (fun x ↦ F (x, (ExtSimplex.vertex 0 : ExtSimplex 0).1)) p) X
    let μ₀ := (ρ.label ⟨(o s, s), ho s⟩).1.1.2
    z.1.1.2.2.2 = μ₀.2.2 ∧
      (∀ x x', P s.1 x = x → P s.1 x' = x' →
        weightedDot z.1.1.2.2.1 (slopeLift ax b *ᵥ x) (slopeLift ax b *ᵥ x') =
          weightedDot μ₀.2.1 (slopeLift ax a *ᵥ x) (slopeLift ax a *ᵥ x')) ∧
      ∀ i x, P s.1 x = x → z.1.1.2.1 i ⬝ᵥ (slopeLift ax b *ᵥ x) =
        μ₀.1 i ⬝ᵥ (slopeLift ax a *ᵥ x) := by
  intro b μ₀
  let σ := planeGraphLabelled hP hc hη hJ (markTwistAction k n) share ρ (sectionPoints _ o ho)
    fun q ↦ hU q.1.2
  let e : Canon.Bordism.Ambient (k + (n + 1)) :=
    ((0 : ℕ → ℝ), φ (Pi.single p X, (ExtSimplex.vertex 0 : ExtSimplex 0).1))
  have he : e ∈ (simplexMembers σ s).base.union := by_contra fun he ↦
    Option.some_ne_none z (hz.symm.trans (Continuous.label_simplexMembers_of_notMem _ he))
  rw [Continuous.label_simplexMembers_of_mem σ he, Option.some.injEq] at hz
  subst hz
  let q : points σ.M := ⟨(toEuclid (k + (n + 1)) e, s), (mem_union_stableTuple.1 he).2⟩
  let P₀ := pathStart (markProj π (Mark k n)) (ρ.label ⟨(o s, s), ho s⟩)
  let G := normalPlanes (planeGraphBordism hP hc hη J hJ) q
  let D := timesMatrix (shearPath (verticalVector k n) (horizontalVector ax) P₀ G 0)
  have hD : IsUnit D := isUnit_timesMatrix
    (((hU s).isShearable_planeGraphBordism hP hc hη hJ q).isUnit_shearPath norm_verticalVector
      (inner_verticalVector_horizontalVector _) 0)
  obtain ⟨-, -, hgraph⟩ := h.planeGraph_tangent hP hη hn hax hx
  have hG : ∀ v, G.1 v = 0 ↔
      ∃ x, P s.1 x = x ∧ euclidVectorL (k + (n + 1)) (slopeLift ax b *ᵥ x) = v := fun v ↦ by
    refine (apply_normalPlanes_planeGraphBordism_eq_zero_iff hP hc hη hJ q v).trans ?_
    refine exists_congr fun x ↦ and_congr_right fun hx' ↦ ?_
    rw [show (horizontal k n fun r ↦ q.1.1 (Sum.inr r)) =
        horizontal k n (φ (Pi.single p X, (ExtSimplex.vertex 0 : ExtSimplex 0).1)) from rfl,
      show q.1.2 = s from rfl, (hgraph x hx').2]
  have hback : ∀ x, P s.1 x = x → D⁻¹ *ᵥ (slopeLift ax b *ᵥ x) = slopeLift ax a *ᵥ x :=
    fun x hx' ↦ by
      rw [← timesMatrix_shearPath_slopeLift (hP.idem s) (hP.finrank_range s) (hU s).axis_mem
        hsrc hG hx', mulVec_mulVec, nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).1 hD),
        one_mulVec]
  have hval : (σ.label q).1.1.2 = μ₀.pushMatrix D := by
    show μ₀.pushMatrix (timesMatrix (shearPath _ _ P₀ G (share s))) = _
    rw [hshare]
  refine ⟨?_, fun x x' hx hx' ↦ ?_, fun i x hx' ↦ ?_⟩
  · rw [hval]
    rfl
  · rw [hval, Mark.pushMatrix, weightedDot_pushMatrix hD, hback x hx, hback x' hx']
  · rw [hval, Mark.pushMatrix, if_pos hD, ← dotProduct_mulVec, hback x hx']

end TangleGeneral.Higher

end
