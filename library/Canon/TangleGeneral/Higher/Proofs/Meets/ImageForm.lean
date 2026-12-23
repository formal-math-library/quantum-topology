import Canon.CobordismGeneral.Generation.Proofs.Models.BirthMorse
import Canon.TangleGeneral.Higher.Proofs.Birth.SmoothDataNear
import Canon.TangleGeneral.Higher.Proofs.Meets.ImageMember
import Canon.TangleGeneral.Higher.Proofs.Meets.LabelShift
import Canon.TangleGeneral.Higher.Proofs.Meets.Squeeze
import Canon.TangleGeneral.Higher.Proofs.Birth.SmoothForm

/-!
# The forms of births of linearly moved members

A linear map of the horizontal coordinates under which the rows depend on the rows alone carries
an aligned birth chart to one in other coordinates of the plane and with another shift, and the
data along the axis to the data with the pushed mark, whose slopes are those after the map.

## Main results

* `TangleGeneral.Higher.IsBirthChart.linearImage`: the moved chart.
* `TangleGeneral.Higher.HasAxisDataAt.linearImage`: the moved data.
* `TangleGeneral.Higher.exists_imageCoordinates`: **the coordinates of a moved chart.**
* `TangleGeneral.Higher.IsPairClass.of_shearImage`: the class on moved vectors.
-/

open CategoryTheory Set Filter Function Canon Canon.Bordism HigherBord
open CobordismGeneral (CriticalData IsAxisFunction axisRestriction ofJet frameMap frameMap_apply)
open CobordismGeneral.Generation (Coord axisJet axisJet_hessian axisJet_cubic)
open TangleGeneral.Continuous
open scoped ContDiff

noncomputable section

-- The third derivative is valued in a space of iterated linear maps, as in Mathlib's default.
set_option maxSynthPendingDepth 3

namespace TangleGeneral.Higher

variable {k n l : ℕ} {p : Fin (n + 1)}

section

variable {L : Coord (n + 1) ≃L[ℝ] Coord (n + 1)} (hLp : ∀ u, L u p = u p)
  (hLaxis : L (Pi.single p 1) = Pi.single p 1)

include hLaxis

/-- Coordinates keeping the axis keep its points. -/
theorem symm_single_of_axis (X : ℝ) : L.symm (Pi.single p X) = Pi.single p X := by
  rw [L.symm_apply_eq, CobordismGeneral.single_eq_smul, map_smul, hLaxis]

/-- The restriction to the axis does not change. -/
theorem axisRestriction_comp_symm (f : Coord (n + 1) → ℝ) :
    axisRestriction (fun x ↦ f (L.symm x)) p = axisRestriction f p :=
  funext fun X ↦ congrArg f (symm_single_of_axis hLaxis X)

include hLp

omit hLaxis in
/-- The coordinate of the axis is kept backwards. -/
theorem symm_apply_axis (u : Coord (n + 1)) : L.symm u p = u p := by
  conv_rhs => rw [← L.apply_symm_apply u, hLp]

/-- **Folds along the axis in other coordinates** keeping the axis and the coordinates before and
after it. -/
theorem isAxisFunction_comp_symm {f : Coord (n + 1) → ℝ} (hf : ContDiff ℝ 2 f)
    (h : IsAxisFunction f p)
    (hLlow : ∀ u, (∀ i, p ≤ i → u i = 0) → ∀ i, p ≤ i → L.symm u i = 0)
    (hLhigh : ∀ u, (∀ i, i ≤ p → u i = 0) → ∀ i, i ≤ p → L.symm u i = 0) :
    IsAxisFunction (fun x ↦ f (L.symm x)) p where
  neg x v hv hzero := by
    rw [show (fun x ↦ f (L.symm x)) =
        f ∘ ⇑(L.symm : Coord (n + 1) →L[ℝ] Coord (n + 1)) from rfl,
      CobordismGeneral.Generation.fderiv_fderiv_comp_linear hf]
    exact h.neg _ _ (L.symm.map_eq_zero_iff.not.2 hv) (hLlow v hzero)
  pos x v hv hzero := by
    rw [show (fun x ↦ f (L.symm x)) =
        f ∘ ⇑(L.symm : Coord (n + 1) →L[ℝ] Coord (n + 1)) from rfl,
      CobordismGeneral.Generation.fderiv_fderiv_comp_linear hf]
    exact h.pos _ _ (L.symm.map_eq_zero_iff.not.2 hv) (hLhigh v hzero)
  axis X v hv := by
    rw [show (fun x ↦ f (L.symm x)) = f ∘ L.symm from rfl, L.symm.comp_right_fderiv]
    show fderiv ℝ f (L.symm (Pi.single p X)) (L.symm v) = 0
    rw [symm_single_of_axis hLaxis]
    exact h.axis X _ ((symm_apply_axis hLp v).trans hv)
  third X := by
    rw [axisRestriction_comp_symm hLaxis]
    exact h.third X

/-- **The moved data**: linear maps carrying the inner product of the mark carry the data at a
point of the axis to a condition which follows from the first on labels of moved frames. -/
theorem HasAxisDataAt.linearImage {Q Q' : CriticalData (n + 1) (FramedLabel (k + n) n) → Prop}
    {w w' : Mark k n} {V : Coord (n + 1) →L[ℝ] (Fin (k + (n + 1)) → ℝ)} {f : Coord (n + 1) → ℝ}
    {X : ℝ} (h : HasAxisDataAt p Q w V f X) (hf : ContDiff ℝ 2 f)
    (A : (Fin (k + n) → ℝ) →L[ℝ] (Fin (k + n) → ℝ))
    (hw₂ : ∀ y y', weightedDot w'.2.1 (horizontalLift A y) (horizontalLift A y') =
      weightedDot w.2.1 y y')
    (hQ : ∀ J J' : CriticalData (n + 1) (FramedLabel (k + n) n),
      ∀ fr fr' : Fin (n + 1) → Canon.Bordism.Ambient (n + 1),
        (∀ i, coordVector (k := k) (fr' i) = horizontalLift A (coordVector (fr i))) →
          J.label = slopeLabels w fr → J'.label = slopeLabels w' fr' →
            J'.hessian = J.hessian → J'.cubic = J.cubic → Q J → Q' J') :
    HasAxisDataAt p Q' w'
      ((horizontalLift A).comp (V.comp (L.symm : Coord (n + 1) →L[ℝ] Coord (n + 1))))
      (fun x ↦ f (L.symm x)) X := by
  intro M' hM' c hc
  let B := horizontalLift A
  let V' := B.comp (V.comp (L.symm : Coord (n + 1) →L[ℝ] Coord (n + 1)))
  let M : Fin (n + 1) → Coord (n + 1) := fun i ↦ L.symm (M' i)
  have hcoord : ∀ i, coordVector (velocityFrame V' M' i) = B (V (M i)) := fun i ↦
    coordVector_velocityFrame V' M' i
  have hM : IsOrthoFrame w.2.1 (velocityFrame V M) := by
    refine ⟨fun i j hj ↦ by
      simp only [velocityFrame, prependTimesEquiv_fst, dif_neg hj.not_gt, Pi.zero_apply],
      fun i j ↦ ?_⟩
    have e := hM'.weightedDot_eq i j
    rw [hcoord, hcoord, hw₂] at e
    rwa [coordVector_velocityFrame, coordVector_velocityFrame]
  rw [axisRestriction_comp_symm hLaxis] at hc
  have hframe : ∀ u, frameMap M u = L.symm (frameMap M' u) := fun u ↦ by
    simp [frameMap_apply, M, map_sum, map_smul]
  have hp : ∀ u, frameMap M u p = frameMap M' u p := fun u ↦ by
    rw [hframe, symm_apply_axis hLp]
  refine hQ _ _ (velocityFrame V M) (velocityFrame V' M')
    (fun i ↦ by rw [hcoord, coordVector_velocityFrame]) rfl rfl
    (funext fun u ↦ funext fun v ↦ ?_) (funext fun u ↦ ?_) (h M hM c hc)
  · show (axisJet _ p X _ M' _ c).1 u v = (axisJet f p X _ M _ c).1 u v
    rw [axisJet_hessian, axisJet_hessian,
      show (fun x ↦ f (L.symm x)) =
        f ∘ ⇑(L.symm : Coord (n + 1) →L[ℝ] Coord (n + 1)) from rfl,
      CobordismGeneral.Generation.fderiv_fderiv_comp_linear hf, ContinuousLinearEquiv.coe_coe,
      symm_single_of_axis hLaxis, ← hframe, ← hframe, hp, hp,
      show f ∘ L.symm = fun x ↦ f (L.symm x) from rfl, axisRestriction_comp_symm hLaxis]
  · show (axisJet _ p X _ M' _ c).2.1 u u u = (axisJet f p X _ M _ c).2.1 u u u
    rw [axisJet_cubic, axisJet_cubic, axisRestriction_comp_symm hLaxis, hp]

end

/-- **The moved chart**: a linear map of the horizontal coordinates under which the rows depend on
the rows alone, through `L` and the vector `c`, carries an aligned birth chart. -/
theorem IsBirthChart.linearImage {P : Set (Total 0 (k + (n + 1)) l)}
    {dom : Set (Coord (n + 1) × (Fin (l + 1) → ℝ))}
    {φ : Coord (n + 1) × (Fin (l + 1) → ℝ) → Fin (k + (n + 1)) → ℝ}
    {F : Coord (n + 1) × (Fin (l + 1) → ℝ) → ℝ} {sh : ℝ × (Fin (l + 1) → ℝ) → Coord (n + 1)}
    (h : IsBirthChart p P dom φ F sh) {L : Coord (n + 1) ≃L[ℝ] Coord (n + 1)}
    (hLp : ∀ u, L u p = u p) (hLaxis : L (Pi.single p 1) = Pi.single p 1)
    (hLlow : ∀ u, (∀ i, p ≤ i → u i = 0) → ∀ i, p ≤ i → L.symm u i = 0)
    (hLhigh : ∀ u, (∀ i, i ≤ p → u i = 0) → ∀ i, i ≤ p → L.symm u i = 0)
    {A : (Fin (k + n) → ℝ) →L[ℝ] (Fin (k + n) → ℝ)} (hA : IsUnit A) {c : Coord (n + 1)}
    (hc : c p = 0)
    (hrow : ∀ (y : Fin (k + (n + 1)) → ℝ) (u : Coord (n + 1)),
      (∀ i : Fin (n + 1), ∀ (_ : i ≤ p) (_ : (p : ℕ) + 1 ≤ n + i),
        y ⟨k + n + i - ((p : ℕ) + 1), by omega⟩ = u i) →
      ∀ i : Fin (n + 1), ∀ (_ : i ≤ p) (_ : (p : ℕ) + 1 ≤ n + i),
        horizontalLift A y ⟨k + n + i - ((p : ℕ) + 1), by omega⟩ = L u i + u p * c i) :
    IsBirthChart p {y | ∃ y₀, (y.1, y₀, y.2.2) ∈ P ∧ horizontalLift A y₀ = y.2.1}
      {q | (L.symm q.1, q.2) ∈ dom} (fun q ↦ horizontalLift A (φ (L.symm q.1, q.2)))
      (fun q ↦ F (L.symm q.1, q.2)) (fun z ↦ L (sh z) + z.1 • c) := by
  have hB : Injective (horizontalLift A) :=
    (ContinuousLinearMap.isUnit_iff_bijective.1 (isUnit_horizontalLift hA)).1
  have hK : ContDiff ℝ ∞ fun q : Coord (n + 1) × (Fin (l + 1) → ℝ) ↦ (L.symm q.1, q.2) :=
    (L.symm.contDiff.comp contDiff_fst).prodMk contDiff_snd
  exact
    { isOpen := h.isOpen.preimage hK.continuous
      contDiffOn := (horizontalLift A).contDiff.comp_contDiffOn
        (h.contDiffOn.comp hK.contDiffOn fun _ hq ↦ hq)
      injective_fderiv := fun q hq ↦ by
        have hd : DifferentiableAt ℝ (fun x ↦ φ (x, q.2)) (L.symm q.1) :=
          ((h.contDiffOn.contDiffAt (h.isOpen.mem_nhds hq)).differentiableAt (by simp)).comp
            (f := fun x : Coord (n + 1) ↦ (x, q.2)) _
            (differentiableAt_id.prodMk (differentiableAt_const _))
        rw [show fderiv ℝ (fun x ↦ horizontalLift A (φ (L.symm x, q.2))) q.1 = _ from
          ((horizontalLift A).hasFDerivAt.comp q.1
            (hd.hasFDerivAt.comp q.1 L.symm.hasFDerivAt)).fderiv]
        exact hB.comp ((h.injective_fderiv _ hq).comp L.symm.injective)
      injOn := fun q hq q' hq' e ↦ by
        obtain ⟨e₁, e₂⟩ := Prod.mk.inj e
        obtain ⟨e₃, e₄⟩ := Prod.mk.inj (h.injOn hq hq' (Prod.ext (hB e₁) e₂))
        exact Prod.ext (L.symm.injective e₃) e₄
      mem_iff := fun y s ↦ by
        refine ⟨?_, ?_⟩
        · rintro ⟨y₀, hy₀, rfl⟩
          obtain ⟨x, hx, rfl⟩ := (h.mem_iff y₀ s).1 hy₀
          refine ⟨L x, ?_, ?_⟩
          · show (L.symm (L x), s.1) ∈ dom
            rwa [L.symm_apply_apply]
          · simp
        · rintro ⟨x, hx, rfl⟩
          exact ⟨_, (h.mem_iff _ s).2 ⟨_, hx, rfl⟩, rfl⟩
      contDiff_height := h.contDiff_height.comp hK
      isAxisFunction := fun w ↦ isAxisFunction_comp_symm hLp hLaxis
        ((h.contDiff_height.comp (contDiff_id.prodMk contDiff_const)).of_le
          (WithTop.coe_le_coe.2 le_top)) (h.isAxisFunction w) hLlow hLhigh
      contDiff_shift := (L.contDiff.comp h.contDiff_shift).add
        (contDiff_fst.smul contDiff_const)
      shift_axis := fun z ↦ by simp [hLp, h.shift_axis, hc]
      last_eq := fun q hq ↦ (horizontalLift_last A _).trans (h.last_eq _ hq)
      row_eq := fun q hq i hi hi' ↦ by
        have hx : L.symm q.1 p = q.1 p := symm_apply_axis hLp q.1
        refine (hrow _ (L.symm q.1 + sh (L.symm q.1 p, q.2))
          (fun j hj hj' ↦ h.row_eq _ hq j hj hj') i hi hi').trans ?_
        simp only [map_add, L.apply_symm_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hx,
          h.shift_axis, add_zero]
        ring }

section Rows

variable {k n : ℕ} {p : Fin (n + 2)}

/-- The coordinate read in the direction of a row. -/
theorem rowCoord_slopeRow (a : Fin (rowCount p)) :
    rowCoord p (slopeRow p a : Fin (k + (n + 1))) = rowIndex p a := by
  have := rowCount_eq p
  have := a.isLt
  exact Fin.ext (by simp [slopeRow, rowIndex]; omega)

/-- A lift of the coordinates of the rows. -/
theorem exists_rowLift (p : Fin (n + 2)) :
    ∃ E : Coord (n + 2) →L[ℝ] (Fin (k + (n + 1)) → ℝ),
      ∀ u a, slopeCoords p (E u) a = u (rowIndex p a) := by
  classical
  refine ⟨ContinuousLinearMap.pi fun r ↦
    if IsRow p r then ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + 2) ↦ ℝ)
      (rowCoord p r) else 0, fun u a ↦ ?_⟩
  show (if IsRow p (slopeRow p a : Fin (k + (n + 1))) then ContinuousLinearMap.proj (R := ℝ)
    (φ := fun _ : Fin (n + 2) ↦ ℝ) (rowCoord p (slopeRow p a : Fin (k + (n + 1)))) else 0) u = _
  rw [if_pos (isRow_slopeRow (k := k) a), rowCoord_slopeRow]
  rfl

/-- **The coordinates which follow the rows**: before the axis those with a row are those of the
image of a lift of the coordinates off the axis, the others are kept. -/
theorem exists_imageEquiv {A : (Fin (k + (n + 1)) → ℝ) →L[ℝ] (Fin (k + (n + 1)) → ℝ)}
    (hA : IsUnit A) (hlast : ∀ y, A y (Fin.last (k + n)) = y (Fin.last (k + n)))
    (hrows : ∀ y, slopeCoords p y = 0 → slopeCoords p (A y) = 0)
    {E : Coord (n + 2) →L[ℝ] (Fin (k + (n + 1)) → ℝ)}
    (hE : ∀ u a, slopeCoords p (E u) a = u (rowIndex p a)) :
    ∃ L : Coord (n + 2) ≃L[ℝ] Coord (n + 2), (∀ u i, ¬ (HasRow p i ∧ i < p) → L u i = u i) ∧
      ∀ u i (hi : HasRow p i), i < p →
        L u i = A (E (u - u p • (Pi.single p 1 : Coord (n + 2)))) (coordRow p i hi.1) := by
  classical
  let Z : Coord (n + 2) →L[ℝ] Coord (n + 2) := ContinuousLinearMap.id ℝ _ -
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + 2) ↦ ℝ) p).smulRight
      (Pi.single p 1 : Coord (n + 2))
  let f : Coord (n + 2) →L[ℝ] Coord (n + 2) := ContinuousLinearMap.pi fun i ↦
    if hi : HasRow p i ∧ i < p then (ContinuousLinearMap.proj (R := ℝ)
      (φ := fun _ : Fin (k + (n + 1)) ↦ ℝ) (coordRow p i hi.1.1)).comp (A.comp (E.comp Z))
    else ContinuousLinearMap.proj i
  have hZ : ∀ u, Z u = u - u p • (Pi.single p 1 : Coord (n + 2)) := fun u ↦ rfl
  have hfge : ∀ u i, ¬ (HasRow p i ∧ i < p) → f u i = u i := fun u i hi ↦ by simp [f, hi]
  have hflt : ∀ u i (hi : HasRow p i), i < p → f u i = A (E (Z u)) (coordRow p i hi.1) :=
    fun u i hi hi' ↦ by simp [f, hi, hi']
  have hinj : Injective f := (injective_iff_map_eq_zero _).2 fun u hu ↦ by
    have hge : ∀ i, ¬ (HasRow p i ∧ i < p) → u i = 0 := fun i hi ↦
      (hfge u i hi).symm.trans (congrFun hu i)
    have hAz : slopeCoords p (A (E (Z u))) = 0 := funext fun a ↦ by
      show A (E (Z u)) (slopeRow p a) = 0
      have := rowCount_eq p
      have := a.isLt
      rcases (hasRow_rowIndex p a).1.lt_or_eq with hlt | heq
      · have e := (hflt u _ (hasRow_rowIndex p a) hlt).symm.trans (congrFun hu _)
        rwa [show (coordRow p (rowIndex p a) (hasRow_rowIndex p a).1 : Fin (k + (n + 1))) =
          slopeRow p a from Fin.ext (by simp [slopeRow, rowIndex]; omega)] at e
      · have e : (slopeRow p a : Fin (k + (n + 1))) = Fin.last (k + n) := by
          have := congrArg Fin.val heq
          simp [rowIndex] at this
          exact Fin.ext (by simp [slopeRow]; omega)
        rw [e, hlast, ← e]
        exact (hE (Z u) a).trans (by rw [heq]; simp [hZ])
    let S := LinearMap.ker (slopeCoords (k := k) p).toLinearMap
    let g : S →ₗ[ℝ] S := A.toLinearMap.restrict fun y hy ↦ hrows y hy
    have hA' : Injective A := (ContinuousLinearMap.isUnit_iff_bijective.1 hA).1
    have hg : Injective g := fun a b e ↦ Subtype.ext (hA' (congrArg Subtype.val e))
    obtain ⟨⟨z, hz⟩, hz'⟩ := LinearMap.injective_iff_surjective.1 hg ⟨A (E (Z u)), hAz⟩
    have hzu : slopeCoords p (E (Z u)) = 0 :=
      (congrArg (slopeCoords p) (hA' (congrArg Subtype.val hz'))).symm.trans hz
    funext i
    by_cases hi : HasRow p i ∧ i < p
    · obtain ⟨a, rfl⟩ := exists_rowIndex_eq hi.1
      simpa [hZ, hge p fun e ↦ lt_irrefl p e.2] using (hE (Z u) a).symm.trans (congrFun hzu a)
    · exact hge i hi
  exact ⟨(LinearEquiv.ofBijective f.toLinearMap
    ⟨hinj, LinearMap.injective_iff_surjective.1 hinj⟩).toContinuousLinearEquiv, hfge, hflt⟩

/-- **The coordinates of a moved chart**: an invertible map which keeps the coordinate of the axis
and under which the rows depend on the rows alone gives new coordinates and a multiple of the
axis for the shift. -/
theorem exists_imageCoordinates {A : (Fin (k + (n + 1)) → ℝ) →L[ℝ] (Fin (k + (n + 1)) → ℝ)}
    (hA : IsUnit A) (hlast : ∀ y, A y (Fin.last (k + n)) = y (Fin.last (k + n)))
    (hrows : ∀ y, slopeCoords p y = 0 → slopeCoords p (A y) = 0) :
    ∃ (L : Coord (n + 2) ≃L[ℝ] Coord (n + 2)) (c : Coord (n + 2)), (∀ u, L u p = u p) ∧
      L (Pi.single p 1) = Pi.single p 1 ∧
      (∀ u, (∀ i, p ≤ i → u i = 0) → ∀ i, p ≤ i → L.symm u i = 0) ∧
      (∀ u, (∀ i, i ≤ p → u i = 0) → ∀ i, i ≤ p → L.symm u i = 0) ∧ c p = 0 ∧
      ∀ (y : Fin (k + (n + 1 + 1)) → ℝ) (u : Coord (n + 2)),
        (∀ i : Fin (n + 1 + 1), ∀ (_ : i ≤ p) (_ : (p : ℕ) + 1 ≤ n + 1 + i),
          y ⟨k + (n + 1) + i - ((p : ℕ) + 1), by omega⟩ = u i) →
        ∀ i : Fin (n + 1 + 1), ∀ (_ : i ≤ p) (_ : (p : ℕ) + 1 ≤ n + 1 + i),
          horizontalLift A y ⟨k + (n + 1) + i - ((p : ℕ) + 1), by omega⟩ = L u i + u p * c i := by
  classical
  obtain ⟨E, hE⟩ := exists_rowLift (k := k) p
  obtain ⟨L, hfge, hflt⟩ := exists_imageEquiv hA hlast hrows hE
  have hrow : ∀ y y', slopeCoords p y = slopeCoords p y' →
      slopeCoords p (A y) = slopeCoords p (A y') := fun y y' e ↦
    sub_eq_zero.1 (by rw [← map_sub, ← map_sub]; exact hrows _ (by rw [map_sub, e, sub_self]))
  have hge : ∀ i, p ≤ i → ¬ (HasRow p i ∧ i < p) := fun i hi h ↦ hi.not_gt h.2
  have hslope : ∀ i (hi : HasRow p i) (z : Fin (k + (n + 1)) → ℝ), ∃ a, rowIndex p a = i ∧
      z (coordRow p i hi.1) = slopeCoords p z a := fun i hi z ↦ by
    obtain ⟨a, rfl⟩ := exists_rowIndex_eq hi
    have := rowCount_eq p
    have := a.isLt
    exact ⟨a, rfl, congrArg z (Fin.ext (by simp [slopeRow, rowIndex]; omega))⟩
  let c : Coord (n + 2) := fun i ↦ if hi : HasRow p i ∧ i < p then
    A (E (Pi.single p 1)) (coordRow p i hi.1.1) else 0
  refine ⟨L, c, fun u ↦ hfge u p (hge p le_rfl), ?_, fun u hu i hi ↦ ?_, fun u hu i hi ↦ ?_,
    dif_neg (hge p le_rfl), fun y u hy i hi hi' ↦ ?_⟩
  · funext i
    by_cases hi : HasRow p i ∧ i < p
    · rw [hflt _ _ hi.1 hi.2, show (Pi.single p 1 : Coord (n + 2)) -
        (Pi.single p 1 : Coord (n + 2)) p • (Pi.single p 1 : Coord (n + 2)) = 0 by simp,
        map_zero, map_zero, Pi.single_eq_of_ne hi.2.ne]
      rfl
    · exact hfge _ i hi
  · rw [← hfge (L.symm u) i (hge i hi), L.apply_symm_apply]
    exact hu i hi
  · suffices e : L.symm u = u by rw [e]; exact hu i hi
    rw [L.symm_apply_eq]
    funext j
    by_cases hj : HasRow p j ∧ j < p
    · rw [hflt _ _ hj.1 hj.2, hu j hj.2.le]
      have h0 : slopeCoords p (E (u - u p • (Pi.single p 1 : Coord (n + 2)))) = 0 :=
        funext fun a ↦ by
          rw [hE]
          simp [hu p le_rfl, hu _ (hasRow_rowIndex p a).1]
      obtain ⟨a, -, e⟩ := hslope j hj.1 (A (E (u - u p • (Pi.single p 1 : Coord (n + 2)))))
      exact (e.trans (congrFun (hrows _ h0) a)).symm
    · exact (hfge u j hj).symm
  · have hpos : ∀ i (hi : HasRow p i) {r : ℕ} (hr : r < k + (n + 1 + 1)),
        r = k + (n + 1) + i - ((p : ℕ) + 1) →
          (⟨r, hr⟩ : Fin (k + (n + 1 + 1))) = (coordRow (k := k) p i hi.1).castSucc :=
      fun i hi r hr e ↦ Fin.ext e
    have hyu : slopeCoords p (horizontal k (n + 1) y) = slopeCoords p (E u) := funext fun a ↦ by
      have ha := hasRow_rowIndex p a
      have := rowCount_eq p
      have := a.isLt
      rw [hE, ← hy _ ha.1 ha.2, hpos _ ha _ rfl]
      exact congrArg y (congrArg Fin.castSucc (Fin.ext (by simp [slopeRow, rowIndex]; omega)))
    have hrowi : HasRow p i := ⟨hi, hi'⟩
    rw [hpos i hrowi _ rfl, horizontalLift_castSucc]
    obtain ⟨a, ha, e⟩ := hslope i hrowi (A (horizontal k (n + 1) y))
    rw [e, congrFun (hrow _ _ hyu) a]
    rcases hi.lt_or_eq with hlt | rfl
    · obtain ⟨b, hb, eb⟩ := hslope i hrowi (A (E u))
      obtain rfl : b = a := Fin.ext (by
        have := congrArg Fin.val (hb.trans ha.symm)
        simp [rowIndex] at this
        omega)
      rw [← eb, hflt _ _ hrowi hlt, show c i = _ from dif_pos ⟨hrowi, hlt⟩]
      conv_lhs => rw [show u = (u - u p • (Pi.single p 1 : Coord (n + 2))) +
        u p • (Pi.single p 1 : Coord (n + 2)) from (sub_add_cancel _ _).symm]
      simp
    · rw [hfge _ _ (hge _ le_rfl), show c i = 0 from dif_neg (hge _ le_rfl), mul_zero, add_zero]
      have := congrArg Fin.val ha
      simp [rowIndex] at this
      have := rowCount_eq i
      have e : (slopeRow i a : Fin (k + (n + 1))) = Fin.last (k + n) :=
        Fin.ext (by simp [slopeRow]; omega)
      show A (E u) (slopeRow i a) = u i
      rw [e, hlast, ← e]
      exact (hE u a).trans (congrArg u ha)

variable {ι : Type*} {g g' : ι → Matrix (Fin (k + (n + 1))) (Fin (k + (n + 1))) ℝ}
  {J J' : CriticalData (n + 2) (FramedLabel (k + (n + 1)) (n + 1))}

open Matrix in
/-- **The class of the pairs on moved vectors with a sheared covector**: the matrices after the
map, their rows sheared, give the matrices. -/
theorem IsPairClass.of_shearImage (c : Fin (p : ℕ) → ℝ)
    (hc : ∀ a, ¬ HasRow p (a.castLE p.isLt.le : Fin (n + 2)) → c a = 0)
    (T : Matrix (Fin (k + (n + 1))) (Fin (k + (n + 1))) ℝ)
    (hlast : ∀ i v, (g' i *ᵥ v) (Fin.last (k + n)) = ((g i * T) *ᵥ v) (Fin.last (k + n)))
    (hrow : ∀ i v (a : Fin (p : ℕ)) (ha : HasRow p (a.castLE p.isLt.le : Fin (n + 2))),
      (g' i *ᵥ v) (coordRow p _ ha.1) =
        ((g i * T) *ᵥ v) (coordRow p _ ha.1) + c a * ((g i * T) *ᵥ v) (Fin.last (k + n)))
    (hh : J'.hessian = J.hessian) (hcub : J'.cubic = J.cubic)
    (hvec : ∀ b, J'.label.2 b = T *ᵥ J.label.2 b)
    (hlow : ∀ a : Fin (n + 2), a < p → J'.label.1 a = J.label.1 a)
    (htop : J'.label.1 p = J.label.1 p +
      ∑ a : Fin (p : ℕ), c a • J.label.1 (a.castLE p.isLt.le))
    (h : IsPairClass g' p J) : IsPairClass g p J' := by
  have h' := h.of_shearLabel c (J' := { J' with label := (J'.label.1, J.label.2) }) hc hlast hrow
    hh hcub rfl hlow htop
  refine ⟨CriticalData.IsAllowed.congr
    (J := slopeData 1 { J' with label := (J'.label.1, J.label.2) }) rfl rfl (fun _ _ ↦ rfl) h'.1,
    fun i ↦ ?_⟩
  have e : slopeData (g i) J' =
      slopeData (g i * T) { J' with label := (J'.label.1, J.label.2) } := by
    simp only [slopeData, rowVectors_mul, funext hvec]
  rw [e]
  exact h'.2 i

end Rows

end TangleGeneral.Higher
