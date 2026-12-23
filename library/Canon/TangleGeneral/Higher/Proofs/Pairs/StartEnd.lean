import Canon.TangleGeneral.Higher.Proofs.Cap.Straight.Lift
import Canon.TangleGeneral.Higher.Proofs.Birth.BoxStarts
import Canon.TangleGeneral.Higher.Proofs.Birth.Param
import Canon.TangleGeneral.Higher.Proofs.Members.MovingMarks
import Canon.TangleGeneral.Higher.Proofs.Pairs.Models

/-!
# The ends which are starts of the long boxes of the models

Over a plane through the axes of the rows the shear of a frame keeps the plane, and the path of
planes of the sheared path waits at it until the middle and then follows the old path twice as
fast.  So the start of the moving long box at parameters with such starting frames is the graph of
the flat height over their planes, with the labels of the waiting paths sheared by the differential
of this height after the orthogonal projection.

## Main definitions

* `TangleGeneral.Higher.lineShear h P t`: the shear of the sheared turns at a point.
* `TangleGeneral.Higher.startIntervals g`: the intervals of the start in a slot.

## Main results

* `TangleGeneral.Higher.range_restartFrame_rowShear`: **the waiting paths of planes.**
* `TangleGeneral.Higher.Member.range_lineAt`: the sheared turns in terms of the planes.
* `TangleGeneral.Higher.Member.eq_movingValue_tangle`: **the tangles of members over graphs.**
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherBord HigherTangle
open TangleGeneral.Labels (baseMap LabelledSimplex)
open TangleGeneral.Continuous
open scoped ContDiff unitInterval

noncomputable section

namespace TangleGeneral.Higher

variable {k n l : ℕ}

section Shear

variable {p : Fin (n + 2)} {D : (Fin (n + 2) → ℝ) →L[ℝ] (Fin (k + (n + 1)) → ℝ)}

/-- On a plane through the axes of the rows the shear stays in it. -/
theorem shearOf_mem_range (hax : HasRowAxes p D) (v : Fin (n + 2) → ℝ) :
    shearOf p D v ∈ LinearMap.range D.toLinearMap := by
  set w := rowLift p D (readRows p (D v))
  have e : shearOf p D v = (∑ r, if IsRow p r then D w r • Pi.single r (1 : ℝ) else 0) - D w := by
    funext i
    rw [Pi.sub_apply, Finset.sum_apply, Finset.sum_eq_single i (fun r _ hr ↦ ?_) (by simp)]
    · simp only [shearOf, offRowPart, w, neg_apply, Pi.neg_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.coe_pi']
      split_ifs <;> simp
    · split_ifs
      · simp [Pi.single_eq_of_ne hr.symm]
      · rfl
  rw [e]
  refine Submodule.sub_mem _ (Submodule.sum_mem _ fun r _ ↦ ?_) ⟨w, rfl⟩
  split_ifs with hr
  · exact Submodule.smul_mem _ _ (hax r hr)
  · exact Submodule.zero_mem _

/-- **The shear keeps a plane through the axes of the rows.** -/
theorem range_add_smul_shearOf (hD : Function.Injective D) (hax : HasRowAxes p D) (u : ℝ) :
    LinearMap.range (D + u • shearOf p D).toLinearMap = LinearMap.range D.toLinearMap := by
  refine Submodule.eq_of_le_of_finrank_eq ?_ ?_
  · rintro _ ⟨v, rfl⟩
    exact Submodule.add_mem _ ⟨v, rfl⟩ (Submodule.smul_mem _ u (shearOf_mem_range hax v))
  · rw [LinearMap.finrank_range_of_inj (f := (D + u • shearOf p D).toLinearMap)
        (injective_add_smul_shearOf hD u),
      LinearMap.finrank_range_of_inj (f := D.toLinearMap) hD]

/-- **The sheared path of a frame through the axes passes through the planes of the waiting
path.** -/
theorem range_restartFrame_rowShear (f : RowFrames k (n + 1) p)
    (hax : HasRowAxes p (startDir f.1)) (t : I) :
    LinearMap.range ((rowShear p).restartFrame ((1, f), t)).toLinearMap =
      LinearMap.range (f.1.1 (StartChange.onwardTime 1 t)).toLinearMap := by
  rw [StartChange.restartFrame_eq]
  split_ifs with h
  · have e : StartChange.onwardTime 1 t = 0 :=
      Set.projIcc_of_le_left _ (div_nonpos_of_nonpos_of_nonneg (by simp at h ⊢; linarith)
        (by norm_num))
    rw [e, ← horizontalIncl_comp_startDir, ContinuousLinearMap.toLinearMap_comp,
      ContinuousLinearMap.toLinearMap_comp, LinearMap.range_comp, LinearMap.range_comp]
    exact congrArg _ (range_add_smul_shearOf
      (injective_of_horizontalIncl (horizontalIncl_comp_startDir f.1 ▸ f.1.2.1 0)) hax _)
  · rfl

end Shear

/-! ### The sheared turns -/

/-- Frames with one image have one orthogonal projection onto it. -/
theorem comp_leftInverse_congr {m N : ℕ} {L L' : (Fin m → ℝ) →L[ℝ] (Fin N → ℝ)}
    (hL : Function.Injective L) (hL' : Function.Injective L')
    (h : LinearMap.range L.toLinearMap = LinearMap.range L'.toLinearMap) :
    L.comp (leftInverse L) = L'.comp (leftInverse L') := by
  refine ContinuousLinearMap.ext fun w ↦ euclidVectorL_injective N ?_
  simp only [ContinuousLinearMap.comp_apply, euclidVectorL_leftInverse hL,
    euclidVectorL_leftInverse hL']
  congr 2
  show LinearMap.range ((euclidVectorL N).toLinearMap.comp L.toLinearMap) =
    LinearMap.range ((euclidVectorL N).toLinearMap.comp L'.toLinearMap)
  rw [LinearMap.range_comp, LinearMap.range_comp, h]

/-- The shear of the sheared turns at a time and a point with the differential `h` of the height,
after a projection `P`. -/
def lineShear (h : (Fin (k + n) → ℝ) →L[ℝ] ℝ)
    (P : (Fin (k + n) → ℝ) →L[ℝ] (Fin (k + n) → ℝ)) (t : I) :
    (Fin (k + (n + 1)) → ℝ) →L[ℝ] (Fin (k + (n + 1)) → ℝ) :=
  ContinuousLinearMap.id ℝ _ +
    ((1 - (t : ℝ)) • h.comp (P.comp (horizontal k n))).smulRight (lastUnit k n)

/-- **The sheared turns are the turns after the shear.** -/
theorem Member.range_lineAt (M : Member k n l) {τ : Fin (n + 1) → ℝ} {s : ExtSimplex l} {t : I}
    {h : (Fin (k + n) → ℝ) →L[ℝ] ℝ} (hslope : M.slope (τ, s.1) = h.comp (M.dir s.1))
    {P : (Fin (k + n) → ℝ) →L[ℝ] (Fin (k + n) → ℝ)} (hP : (M.dir s.1).comp (M.along s.1) = P)
    {G : (Fin (n + 1) → ℝ) →L[ℝ] (Fin (k + (n + 1)) → ℝ)}
    (hG : LinearMap.range (M.turn (s, t)).toLinearMap = LinearMap.range G.toLinearMap) :
    LinearMap.range (M.lineAt (τ, s, t)).toLinearMap =
      LinearMap.range ((lineShear h P t).comp G).toLinearMap := by
  have e : M.lineAt (τ, s, t) = (lineShear h P t).comp (M.turn (s, t)) := by
    refine ContinuousLinearMap.ext fun v ↦ ?_
    simp [Member.lineAt, lineShear, hslope, ← hP]
  rw [e, ContinuousLinearMap.toLinearMap_comp, ContinuousLinearMap.toLinearMap_comp,
    LinearMap.range_comp, LinearMap.range_comp, hG]

/-- **The tangles of members over graphs**: a marked tangle is that of a member with the height
read on the plane as soon as it has the points of the graph over the planes, the marks and the
planes of the turns sheared by the differential after the projection of the member. -/
theorem Member.eq_movingValue_tangle {d : (Fin (k + (n + 1)) → SimplexCategory)ᵒᵖ}
    {L : SimplexCategoryᵒᵖ} (M : Member k n L.unop.len)
    {J : ∀ i, IntSimplex (d.unop i).len L.unop.len} (hplaced : M.sheet.IsPlaced J)
    (γ : C(ExtSimplex L.unop.len, Mark k n))
    {h : (Fin (k + n) → ℝ) × (Fin (L.unop.len + 1) → ℝ) → ℝ} (hh : ContDiff ℝ ∞ h)
    (hheight : ∀ x (s : ExtSimplex L.unop.len), M.height (x, s.1) = h (M.dir s.1 x, s.1))
    {P : ExtSimplex L.unop.len → (Fin (k + n) → ℝ) →L[ℝ] (Fin (k + n) → ℝ)}
    (hP : ∀ s : ExtSimplex L.unop.len, (M.dir s.1).comp (M.along s.1) = P s)
    {U : ExtSimplex L.unop.len → Submodule ℝ (Fin (k + n) → ℝ)}
    (hrange : ∀ s : ExtSimplex L.unop.len, LinearMap.range (M.dir s.1).toLinearMap = U s)
    {G : ExtSimplex L.unop.len → I → (Fin (n + 1) → ℝ) →L[ℝ] (Fin (k + (n + 1)) → ℝ)}
    (hG : ∀ s t,
      LinearMap.range (M.turn (s, t)).toLinearMap = LinearMap.range (G s t).toLinearMap)
    (τ : ((markedTangles (baseMap 0 k (n + 1)) (Mark k n)).obj d).obj L) (hI : τ.I = J)
    (hM : ∀ x : Total 0 (k + (n + 1)) L.unop.len, x ∈ τ.M ↔ x.2 ∈ boxFamily τ.I ∧
      horizontal k n x.2.1 ∈ U x.2.2 ∧
        x.2.1 (Fin.last (k + n)) = h (horizontal k n x.2.1, x.2.2.1))
    (hmark : ∀ q, (τ.label q).1.1.2 = γ q.1.2)
    (hturn : ∀ q (t : I),
      ((τ.label q).1.2 t).toSubmodule = (LinearMap.range ((euclidVectorL (k + (n + 1))).comp
        ((lineShear (fderiv ℝ (fun y ↦ h (y, q.1.2.1))
          (horizontal k n fun i ↦ q.1.1 (Sum.inr i)))
          (P q.1.2) t).comp (G q.1.2 t))).toLinearMap)ᗮ) :
    τ = movingValue γ (((Labels.ofTang 0 k (n + 1)).app d).app L (M.sheet.tangle hplaced)) := by
  have hslope : ∀ (x : Fin (n + 1) → ℝ) (s : ExtSimplex L.unop.len), M.slope (x, s.1) =
      (fderiv ℝ (fun y ↦ h (y, s.1)) (M.dir s.1 x)).comp (M.dir s.1) := fun x s ↦ by
    have hd : HasFDerivAt (fun x ↦ M.height (x, s.1)) (M.slope (x, s.1)) x :=
      (M.smooth_height.differentiable (by simp) _).hasFDerivAt.comp x
        ((hasFDerivAt_id x).prodMk (hasFDerivAt_const s.1 x))
    rw [funext fun x ↦ hheight x s] at hd
    exact hd.unique (((hh.comp (contDiff_id.prodMk contDiff_const)).differentiable (by simp)
      (M.dir s.1 x)).hasFDerivAt.comp x (M.dir s.1).hasFDerivAt)
  refine LabelledSimplex.ext_label (PBordSimplex.ext hI (Set.ext fun x ↦ ?_)) fun q hq hq' ↦ ?_
  · rw [hM]
    refine Iff.trans ?_ (show x ∈ M.sheet.carrier J ↔ _ from Iff.rfl)
    rw [M.sheet.mem_carrier_iff, hI]
    refine and_congr_right fun _ ↦ ?_
    rw [← hrange]
    constructor
    · rintro ⟨⟨w, hw⟩, hlast⟩
      refine ⟨w, funext fun i ↦ ?_⟩
      cases i using Fin.lastCases with
      | last =>
        exact hlast.trans (((M.sheet_path_last _).trans (hheight w x.2.2)).trans
          (congrArg (fun y ↦ h (y, x.2.2.1)) hw)).symm
      | cast i => exact ((M.sheet_path_castSucc _ i).trans (congrFun hw i)).symm
    · rintro ⟨w, hw⟩
      have e : horizontal k n x.2.1 = M.dir x.2.2.1 w := by
        rw [hw]
        exact M.horizontal_point _
      refine ⟨⟨w, e.symm⟩, ?_⟩
      rw [e, hw]
      exact (M.sheet_path_last _).trans (hheight w _)
  · have hex : ∃ w, (fun i ↦ q.1 (Sum.inr i)) = M.sheet.path (w, q.2.1) :=
      ((M.sheet.mem_carrier_iff).1 hq').2
    obtain ⟨w, hw⟩ := hex
    refine Subtype.ext (Prod.ext (Prod.ext rfl (hmark ⟨q, hq⟩)) (ContinuousMap.ext fun t ↦ ?_))
    refine Subtype.ext ((ContinuousLinearMap.IsStarProjection.ext_iff
      ((τ.label ⟨q, hq⟩).1.2 t).2.1 (normalPlaneOf (M.injective_lineAt
        (M.sheet.coord (fun i ↦ q.1 (Sum.inr i), q.2.1), q.2, t))).2.1).2 ?_)
    refine (hturn ⟨q, hq⟩ t).trans (Eq.trans ?_ (toSubmodule_normalPlaneOf _).symm)
    have hc : M.sheet.coord (fun i ↦ q.1 (Sum.inr i), q.2.1) = w := by
      rw [hw, M.sheet.coord_path]
    have hy : horizontal k n (fun i ↦ q.1 (Sum.inr i)) = M.dir q.2.1 w := by
      rw [hw]
      exact M.horizontal_point _
    have e := M.range_lineAt (hslope w q.2) (hP q.2) (hG q.2 t)
    rw [hc]
    simp only [ContinuousLinearMap.toLinearMap_comp, LinearMap.range_comp] at e ⊢
    refine congrArg (fun E : Submodule ℝ (Fin (k + (n + 1)) → ℝ) ↦
      (E.map (euclidVectorL (k + (n + 1))).toLinearMap)ᗮ) ?_
    rw [hy]
    exact e.symm

/-! ### The starts -/

variable {m : ℕ}
  {K : (Fin (k + (m + 2)) → SimplexCategory)ᵒᵖ} {L : SimplexCategoryᵒᵖ}

/-- The intervals of the start in a slot: those of the long box selected by the slot. -/
abbrev startIntervals (g : K.unop ⟶ HigherCat.cellIndex (k + (m + 2)) (k + (m + 2))) :
    ∀ i, IntSimplex (K.unop i).len L.unop.len :=
  fun i ↦ (longIntervals (k + m) L.unop.len i).reindex
    (g i ≫ eqToHom (congrFun (cellIndex_eq_cubeIndex (k + m + 2) :
      HigherCat.cellIndex (k + (m + 2)) (k + (m + 2)) =
        CobordismGeneral.Generation.cubeIndex (k + m + 2)) i)).toOrderHom

/-- Changing the name of the multi-index composes with the identification. -/
theorem eqToHom_app_fst {N : ℕ} {a b : Fin N → SimplexCategory} (e : a = b) {T : SSet.{0}}
    {K : (Fin N → SimplexCategory)ᵒᵖ} {L : SimplexCategoryᵒᵖ}
    (z : ((HigherCat.representable.{0} a ⋙ tensorRight T).obj K).obj L) (i : Fin N) :
    (((Functor.whiskerRight (eqToHom (congrArg HigherCat.representable.{0} e))
      (tensorRight T)).app K).app L z).1.down i = z.1.down i ≫ eqToHom (congrFun e i) := by
  subst e
  exact (Category.comp_id _).symm

end TangleGeneral.Higher

end
