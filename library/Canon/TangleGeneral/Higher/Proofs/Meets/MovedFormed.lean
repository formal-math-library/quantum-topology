import Canon.TangleGeneral.Higher.Proofs.Birth.MemberForm
import Canon.TangleGeneral.Higher.Proofs.Meets.ImageForm
import Canon.TangleGeneral.Higher.Proofs.Meets.MeetPath
import Canon.TangleGeneral.Higher.Proofs.Meets.MovingMiddle
import Canon.TangleGeneral.Higher.Proofs.Pairs.BirthStar

/-!
# The moved flat births of a meet are formed

A flat birth below the top axis moved by the squeezed map, with the mark of a moved member, has
the form of a birth in the class of the pairs of finitely many matrices as soon as their slopes
after the map and its shear pair positively near the axes of the rows: its chart is the moved
chart of the aligned flat birth, and its data along the axis are those of the flat birth for the
sheared slopes.  So the values of the moved configurations and long boxes over the parameters of
a meet are formed in the class of the pairs of the matrices of the meet.

## Main results

* `TangleGeneral.Higher.IsPairClass.of_squeezeMark`: the data of the moved frames.
* `TangleGeneral.Higher.Member.IsAligned.hasBirthForm_squeezeImage`: moved aligned members are
  formed in the classes of their moved data, at every axis.
* `TangleGeneral.Higher.Member.IsFlatBirth.hasBirthForm_squeezeImage`: **moved flat births are
  formed.**
* `TangleGeneral.Higher.Member.IsFlatBirth.hasBirthFormNear_linearImage`: their tangles with
  moving marks on the boxes of the pairs.
* `TangleGeneral.Higher.meetPairFamily_mem_birthFormedSub`,
  `meetMovingFamily_mem_birthFormedSub`: **the moved values of a meet are formed.**
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Set Function
open Matrix Canon Canon.Bordism HigherBord
open CobordismGeneral (IsAxisFunction CriticalData)
open CobordismGeneral.Generation (Coord cubeIndex cubePairIndex cubeRegion)
open TangleGeneral.Continuous
open TangleGeneral.Labels (LabelledSimplex pathStart baseMap ofTang)
open TangleGeneral.Generation (pairIntervals chirality edgeTime contDiff_edgeTime)
open TangleGeneral.Values (shape)
open TangleGeneral.Local (Sub)
open HigherTangle (basePlane)
open scoped ContDiff

noncomputable section

-- The third derivative is valued in a space of iterated linear maps, as in Mathlib's default.
set_option maxSynthPendingDepth 3

namespace TangleGeneral.Higher

variable {k m l : ℕ} {p : Fin (m + 2)} {ι : Type*}
  {g : ι → Matrix (Fin (k + (m + 1))) (Fin (k + (m + 1))) ℝ}
  {A : (Fin (k + (m + 1)) → ℝ) →L[ℝ] (Fin (k + (m + 1)) → ℝ)} {δ : ℝ} {v : Mark k (m + 1)}

/-- The squeezed map keeps the span of the coordinates off the rows. -/
theorem slopeCoords_squeezeLinear_eq_zero (h : IsRowPositive p A δ)
    {y : Fin (k + (m + 1)) → ℝ} (hy : slopeCoords p y = 0) :
    slopeCoords p (squeezeLinear p A y) = 0 := by
  have hrow : ∀ r, IsRow p r → y r = 0 := fun r hr ↦ by
    obtain ⟨a, rfl⟩ : ∃ a : Fin (rowCount p), slopeRow p a = r := by
      have := rowCount_eq p
      have := hr.1; have := hr.2; have := r.isLt
      refine ⟨⟨(r : ℕ) + rowCount p - (k + (m + 1)), by omega⟩, Fin.ext ?_⟩
      simp [slopeRow]
      omega
    exact congrFun hy a
  have hA : A y = δ • y := h.apply_of_rows y hrow
  have hU : axisShift A y = y := funext fun r ↦ by
    rcases eq_or_ne r (Fin.last (k + m)) with rfl | hr
    · simp [axisShift, hA, hrow _ (isRow_last p)]
    · exact axisShift_apply_of_ne _ hr
  funext a
  show squeezeLinear p A y (slopeRow p a) = 0
  rw [squeezeLinear_apply, hU, hA, Pi.smul_apply, hrow _ (isRow_slopeRow a), smul_zero, mul_zero]

/-- The transpose of the shear adds to the entry of each other coordinate its multiple of that of
the axis. -/
theorem transpose_axisShift_mulVec (h : IsRowPositive p A δ) (w : Fin (k + (m + 1)) → ℝ)
    (r : Fin (k + (m + 1))) :
    ((LinearMap.toMatrix' (axisShift A).toLinearMap)ᵀ *ᵥ w) r =
      if r = Fin.last (k + m) then w (Fin.last (k + m))
      else w r + axisShift A (Pi.single r 1) (Fin.last (k + m)) * w (Fin.last (k + m)) := by
  simp only [mulVec_transpose, vecMul, dotProduct, LinearMap.toMatrix'_apply,
    ContinuousLinearMap.coe_coe]
  split_ifs with hr
  · subst hr
    refine (Finset.sum_eq_single (Fin.last (k + m) : Fin (k + (m + 1)))
      (fun (i : Fin (k + (m + 1))) _ hi ↦ ?_) (by simp)).trans ?_
    · rw [axisShift_apply_of_ne _ hi, Pi.single_eq_of_ne hi, mul_zero]
    · have hc : (A (Pi.single (Fin.last (k + m)) 1)) (Fin.last (k + m)) ≠ 0 :=
        h.axisEntry_pos.ne'
      simp [axisShift, axisEntry, inv_mul_cancel₀ hc]
  · rw [Fintype.sum_eq_add r (Fin.last (k + m)) hr fun i hi ↦ by
      rw [axisShift_apply_of_ne _ hi.2, Pi.single_eq_of_ne hi.1, mul_zero],
      axisShift_apply_of_ne _ hr, Pi.single_eq_same, mul_one]
    exact congrArg _ (mul_comm _ _)

/-- **The data of moved frames**: the class of the pairs of the slopes after the map and its shear
on the frames gives that of the slopes on the moved frames with the mark of a moved member. -/
theorem IsPairClass.of_squeezeMark (h : IsRowPositive p A δ) (hv : ReadsTimedRows p v)
    (hv₃ : v.2.2 = 0)
    {J J' : CriticalData (m + 2) (FramedLabel (k + (m + 1)) (m + 1))}
    {fr fr' : Fin (m + 2) → Canon.Bordism.Ambient (m + 2)}
    (hfr : ∀ i, coordVector (k := k) (fr' i) =
      horizontalLift (squeezeLinear p A) (coordVector (fr i)))
    (hJ : J.label = slopeLabels v fr) (hJ' : J'.label = slopeLabels (squeezeMark p A v) fr')
    (hh : J'.hessian = J.hessian) (hcub : J'.cubic = J.cubic)
    (hJg : IsPairClass (fun i ↦ shiftedSlope (g i) A) p J) : IsPairClass g p J' := by
  obtain ⟨c, hc₀, hc, htop⟩ := exists_shearRowMark_axis_eq h hv
  refine IsPairClass.of_shearImage c hc₀
    (LinearMap.toMatrix' (A.comp (axisShift A)).toLinearMap)
    (fun i y ↦ ?_) (fun i y a ha ↦ ?_) hh hcub
    (fun b ↦ funext fun r ↦ ?_) (fun a ha ↦ funext fun i ↦ ?_) (funext fun i ↦ ?_) hJg
  · rw [shiftedSlope, ← mulVec_mulVec, transpose_axisShift_mulVec h, if_pos rfl]
  · rw [shiftedSlope, ← mulVec_mulVec, transpose_axisShift_mulVec h, hc a ha, if_neg fun e ↦ ?_]
    have : k + (m + 1) + (a : ℕ) - ((p : ℕ) + 1) = k + m := congrArg Fin.val e
    have := a.isLt
    have : (p : ℕ) + 1 ≤ m + 1 + a := ha.2
    omega
  · rw [hJ, hJ', LinearMap.toMatrix'_mulVec]
    show Real.exp (_ / 2) * coordVector (fr' b) r.castSucc = _
    rw [hfr, horizontalLift_castSucc, exp_squeezeWeights_mul h hv₃]
    simp [slopeLabels, normalFrame, hv₃, horizontal]
  · rw [hJ, hJ']
    show (squeezeMark p A v).1 a ⬝ᵥ coordVector (fr' i) = v.1 a ⬝ᵥ coordVector (fr i)
    rw [hfr, squeezeMark_covector h, shearRowMark_of_ne ha.ne]
  · rw [hJ, hJ']
    show (squeezeMark p A v).1 p ⬝ᵥ coordVector (fr' i) = _
    rw [hfr, squeezeMark_covector h, htop]
    simp [slopeLabels, readLabels, add_dotProduct, sum_dotProduct, smul_dotProduct]

/-- Below the top axis marks reading the rows read the rows with times. -/
theorem readsTimedRows_of_readsRows (hv : ReadsRows p v)
    (hlast : ∀ b, b ≤ p → v.1 b ⬝ᵥ lastUnit k (m + 1) = 0) : ReadsTimedRows p v :=
  ⟨hlast, fun a ha w ↦ hv a ha.1 _
    (show k + (m + 1) + (a : ℕ) - ((p : ℕ) + 1) + p + 1 = _ by have := ha.2; omega) w⟩

namespace Member

variable {M : Member k (m + 1) l} {μ : ℝ × (Fin (l + 1) → ℝ) → ℝ}

/-- **Moved aligned members are formed**: a tangle whose points at a parameter are those of an
aligned member with a fold along the axis, moved by the squeezed map into boxes, with the mark of a
moved member, has the form in any class to which the moved frames carry the data of the member
along the axis inside the boxes. -/
theorem IsAligned.hasBirthForm_squeezeImage (ha : M.IsAligned p) {s : ExtSimplex l}
    (hfold : IsAxisFunction (fun τ ↦ M.height (τ, s.1)) p) (h : IsRowPositive p A δ)
    {kk : Fin (k + (m + 1 + 1)) → ℕ} {I : ∀ i, IntSimplex (kk i) l}
    (σ : LabelledSimplex (r := 0)
      (pathStart (markProj (baseMap 0 k (m + 1 + 1)) (Mark k (m + 1)))) kk l)
    (hσ : ∀ y, ((0 : Fin 0 → ℝ), y, s) ∈ σ.M ↔ (y, s) ∈ boxFamily I ∧
      ∃ τ, horizontalLift (squeezeLinear p A) (M.sheet.path (τ, s.1)) = y)
    (hval : ∀ e z, (simplexMembers σ s).label e = some z → z.1.1.2 = squeezeMark p A v)
    {Q Q' : CriticalData (m + 2) (FramedLabel (k + (m + 1)) (m + 1)) → Prop}
    (hdata : ∀ X ∈ Ioo ((I (Fin.last (k + m)).castSucc).a 0 s)
        ((I (Fin.last (k + m)).castSucc).b (Fin.last _) s),
      ∀ V : Coord (m + 2) →L[ℝ] (Fin (k + (m + 2)) → ℝ),
        (∀ u, V u = horizontalIncl k (m + 1) (M.dir s.1 u) +
          M.slope (Pi.single p X, s.1) u • lastUnit k (m + 1)) →
        HasAxisDataAt p Q v V (fun τ ↦ M.height (τ, s.1)) X)
    (hQ : ∀ J J' : CriticalData (m + 2) (FramedLabel (k + (m + 1)) (m + 1)),
      ∀ fr fr' : Fin (m + 2) → Canon.Bordism.Ambient (m + 2),
        (∀ i, coordVector (k := k) (fr' i) =
          horizontalLift (squeezeLinear p A) (coordVector (fr i))) →
          J.label = slopeLabels v fr → J'.label = slopeLabels (squeezeMark p A v) fr' →
            J'.hessian = J.hessian → J'.cubic = J.cubic → Q J → Q' J') :
    HasBirthForm p Q' (simplexMembers σ s) := by
  have hB : IsUnit (squeezeLinear p A) := squeezePath_one (p := p) A ▸ isUnit_squeezePath h 1
  set B := squeezeLinear p A
  have hBlast : ∀ y, B y (Fin.last (k + m)) = y (Fin.last (k + m)) := squeezeLinear_last h
  obtain ⟨L, c, hLp, hLaxis, hLlow, hLhigh, hc, hrow⟩ := exists_imageCoordinates hB hBlast
    fun _ ↦ slopeCoords_squeezeLinear_eq_zero h
  have hchart := ((Member.isBirthChart_sheet ha hfold).linearImage hLp hLaxis hLlow hLhigh hB
    hc hrow).inter_open (V := {z | (z.1, s) ∈ boxFamily I})
      ((isOpen_boxes I).preimage (continuous_fst.prodMk continuous_const))
  refine hasBirthForm_of_memberChart (σ := σ) (fun _ ↦ toSubmodule_baseGrass) (s := s)
    (show IsBirthChart p (memberOverPoint σ.M s) _ _ _ _ by
      convert hchart using 1
      ext y
      exact (hσ y.2.1).trans ⟨fun ⟨hy, τ, hτ⟩ ↦ ⟨⟨_, ⟨τ, rfl⟩, hτ⟩, hy⟩,
        fun ⟨⟨_, ⟨τ, hτ⟩, e⟩, hy⟩ ↦ ⟨hy, τ, by rw [← e, ← hτ]⟩⟩) fun X hX z hz ↦ ?_
  have hax : L.symm (Pi.single p X) = Pi.single p X := symm_single_of_axis hLaxis X
  set o : Fin 1 → ℝ := (ExtSimplex.vertex 0 : ExtSimplex 0).1
  have hXI : X ∈ Ioo ((I (Fin.last (k + m)).castSucc).a 0 s)
      ((I (Fin.last (k + m)).castSucc).b (Fin.last _) s) := by
    have e : horizontalLift B (M.sheet.path (L.symm (Pi.single p X), s.1))
        (Fin.last (k + m)).castSucc = X := by
      rw [horizontalLift_castSucc, hBlast, hax]
      exact (M.sheet_path_castSucc _ _).trans ((ha.dir_axis s _).trans (Pi.single_eq_same _ _))
    have hq := hX.2 (Fin.last (k + m)).castSucc
    exact ⟨e ▸ hq.1, e ▸ hq.2⟩
  set V₀ : Coord (m + 2) →L[ℝ] (Fin (k + (m + 1 + 1)) → ℝ) :=
    sheetVelocity (fun q : Coord (m + 2) × (Fin 1 → ℝ) ↦ M.sheet.path (q.1, s.1))
      (Pi.single p X, o) with hV₀
  have hd₀ : HasFDerivAt (fun u ↦ M.sheet.path (u, s.1)) V₀ (Pi.single p X) :=
    (((M.sheet.smooth_path.comp (contDiff_fst.prodMk contDiff_const)).differentiable
      (by simp)) _).hasFDerivAt.comp (Pi.single p X : Coord (m + 2))
        (hasFDerivAt_prodMk_left (𝕜 := ℝ) (Pi.single p X : Coord (m + 2)) o)
  have hd := hdata X hXI V₀ fun u ↦ (DFunLike.congr_fun (hd₀.unique
    ((M.sheet.smooth_path.differentiable (by simp) _).hasFDerivAt.comp
      (Pi.single p X : Coord (m + 2)) ((hasFDerivAt_id _).prodMk (hasFDerivAt_const s.1 _))))
        u).trans (M.fderiv_sheet_path _ u s.1)
  have hD := HasAxisDataAt.linearImage (L := L) hLp hLaxis hd
    ((M.smooth_height.comp (contDiff_id.prodMk contDiff_const)).of_le
      (WithTop.coe_le_coe.2 le_top)) B (weightedDot_squeezeMark h) hQ
  have hv' : sheetVelocity (fun q : Coord (m + 2) × (Fin 1 → ℝ) ↦
        horizontalLift B (M.sheet.path (L.symm q.1, s.1))) (Pi.single p X, o) =
      (horizontalLift B).comp (V₀.comp (L.symm : Coord (m + 2) →L[ℝ] Coord (m + 2))) := by
    have h₁ := ((hchart.contDiffOn.contDiffAt (hchart.isOpen.mem_nhds hX)).differentiableAt
      (by simp)).hasFDerivAt.comp (Pi.single p X : Coord (m + 2))
        (hasFDerivAt_prodMk_left (𝕜 := ℝ) (Pi.single p X : Coord (m + 2)) o)
    exact h₁.unique ((horizontalLift B).hasFDerivAt.comp (Pi.single p X : Coord (m + 2))
      ((hax.symm ▸ hd₀).comp (Pi.single p X : Coord (m + 2)) L.symm.hasFDerivAt))
  rw [hv', hval _ z hz]
  exact hD

/-- **The tangle of a moved member is formed near a parameter**, with moving marks, where the
tangles with its points and mark there have the form. -/
theorem hasBirthFormNear_linearImage_of_form {d : (Fin (k + (m + 2)) → SimplexCategory)ᵒᵖ}
    {L : SimplexCategoryᵒᵖ} {M : Member k (m + 1) L.unop.len}
    {P : (Fin (L.unop.len + 1) → ℝ) × ℝ →
      (Fin (k + (m + 1)) → ℝ) →L[ℝ] (Fin (k + (m + 1)) → ℝ)}
    {u : (Fin (L.unop.len + 1) → ℝ) → ℝ} {hI : ∀ y, u y ∈ Icc (0 : ℝ) 1}
    {hPc : ContDiff ℝ ∞ P} {hu : ∀ w, IsUnit (P w)} {h₀ : ∀ y, P (y, 0) = 1}
    {hc : ContDiff ℝ ∞ u} {I : ∀ i, IntSimplex (d.unop i).len L.unop.len}
    (hI' : (M.linearImage P hI hPc hu h₀ hc).sheet.IsPlaced I)
    {Q : CriticalData (m + 2) (FramedLabel (k + (m + 1)) (m + 1)) → Prop}
    (w : C(ExtSimplex L.unop.len, Mark k (m + 1))) (s : ExtSimplex L.unop.len)
    (hP : P (s.1, u s.1) = squeezeLinear p A) (hw : w s = squeezeMark p A v)
    (hform : ∀ σ : LabelledSimplex (r := 0)
        (pathStart (markProj (baseMap 0 k (m + 1 + 1)) (Mark k (m + 1))))
        (fun i ↦ (d.unop i).len) L.unop.len,
      (∀ y, ((0 : Fin 0 → ℝ), y, s) ∈ σ.M ↔ (y, s) ∈ boxFamily I ∧
        ∃ τ, horizontalLift (squeezeLinear p A) (M.sheet.path (τ, s.1)) = y) →
      (∀ e z, (simplexMembers σ s).label e = some z → z.1.1.2 = squeezeMark p A v) →
      HasBirthForm p Q (simplexMembers σ s)) :
    HasBirthFormNear p Q (simplexMembers (movingValue w
      (((ofTang 0 k (m + 2)).app d).app L
        ((M.linearImage P hI hPc hu h₀ hc).sheet.tangle hI'))) s) := by
  let σ : LabelledSimplex (r := 0) (pathStart (markProj (baseMap 0 k (m + 2)) (Mark k (m + 1))))
      (fun i ↦ (d.unop i).len) L.unop.len :=
    movingValue w
      (((ofTang 0 k (m + 2)).app d).app L ((M.linearImage P hI hPc hu h₀ hc).sheet.tangle hI'))
  refine hasBirthFormNear_simplexMembers σ (hform σ (fun y ↦ ?_) fun e z hz ↦ ?_)
  · refine (Sheet.mem_carrier_iff (I := I) _).trans
      (and_congr_right fun _ ↦ exists_congr fun τ ↦ ?_)
    show y = _ ↔ _
    rw [Member.path_linearImage, hP]
    exact eq_comm
  · rw [label_simplexMembers_of_mem σ ((isTangFamily_simplexMembers σ).mem_union hz)] at hz
    rw [← Option.some_injective _ hz]
    exact hw

end Member

/-- The points of a member moved by a map are those of each of its bases moved by it. -/
theorem exists_horizontalLift_path_iff {M M' : Member k (m + 1) l} {s : ExtSimplex l}
    {A₀ : (Fin (m + 2) → ℝ) →L[ℝ] (Fin (m + 2) → ℝ)} (hA₀ : Surjective A₀)
    (hpath : ∀ τ, M.sheet.path (A₀ τ, s.1) = M'.sheet.path (τ, s.1))
    (B : (Fin (k + (m + 1)) → ℝ) →L[ℝ] (Fin (k + (m + 1)) → ℝ))
    (y : Fin (k + (m + 1 + 1)) → ℝ) :
    (∃ τ, horizontalLift B (M.sheet.path (τ, s.1)) = y) ↔
      ∃ τ, horizontalLift B (M'.sheet.path (τ, s.1)) = y :=
  hA₀.exists.trans (exists_congr fun τ ↦ by rw [hpath])

namespace Member.IsFlatBirth

variable {M : Member k (m + 1) l} {μ : ℝ × (Fin (l + 1) → ℝ) → ℝ}

/-- **Moved flat births are formed**: a tangle whose points at a parameter are those of a flat
birth below the top axis moved by the squeezed map into boxes, with the mark of a moved member,
has the form in the class of the pairs of matrices whose slopes after the map and its shear pair
positively near the axes of the rows, in a cone bounding the second derivative of the profile. -/
theorem hasBirthForm_squeezeImage (hM : M.IsFlatBirth p μ) (hμ : ContDiff ℝ ∞ μ)
    (hp : (p : ℕ) ≤ m) {s : ExtSimplex l}
    (h₃ : ∀ X, 0 < iteratedDeriv 3 (fun x ↦ μ (x, s.1)) X) (h : IsRowPositive p A δ)
    {kk : Fin (k + (m + 1 + 1)) → ℕ} {I : ∀ i, IntSimplex (kk i) l}
    (σ : LabelledSimplex (r := 0)
      (pathStart (markProj (baseMap 0 k (m + 1 + 1)) (Mark k (m + 1)))) kk l)
    (hσ : ∀ y, ((0 : Fin 0 → ℝ), y, s) ∈ σ.M ↔ (y, s) ∈ boxFamily I ∧
      ∃ τ, horizontalLift (squeezeLinear p A) (M.sheet.path (τ, s.1)) = y)
    (hv : ReadsRows p v) (hv₂ : v.2.1.1 = 1) (hv₃ : v.2.2 = 0)
    (hlast : ∀ b, b ≤ p → v.1 b ⬝ᵥ lastUnit k (m + 1) = 0)
    (hval : ∀ e z, (simplexMembers σ s).label e = some z → z.1.1.2 = squeezeMark p A v)
    {C : ℝ} (hC : 1 ≤ C)
    (hbd : ∀ X, X ∈ Ioo ((I (Fin.last (k + m)).castSucc).a 0 s)
        ((I (Fin.last (k + m)).castSucc).b (Fin.last _) s) →
      -(2 * C) ≤ deriv (deriv fun t ↦ μ (t, s.1)) X)
    (hg : ∀ i, IsPositiveNearRows p (shiftedSlope (g i) A) C) :
    HasBirthForm p (IsPairClass g p) (simplexMembers σ s) := by
  obtain ⟨M', A₀, hA₀, halign, -, hh, hpath⟩ := hM.exists_aligned hμ s
  have hflat : ∀ τ, M'.height (τ, s.1) = flatHeight p μ (M'.dir s.1 τ, s.1) := fun τ ↦ by
    rw [← Member.height_basis hpath, ← Member.dir_basis hpath]
    exact hM.height_eq _ s
  exact halign.hasBirthForm_squeezeImage (by rw [hh]; exact isAxisFunction_birthHeight hμ s.1 h₃)
    h σ (fun y ↦ (hσ y).trans (and_congr_right fun _ ↦
      exists_horizontalLift_path_iff hA₀ hpath _ y)) hval
    (fun X hX V hV ↦ Member.hasAxisDataAt_flat_of_positive hμ hp halign hh hflat
      (fun y ↦ congrFun hh (y, s.1)) hv hv₂ hv₃ hlast (h₃ X) hC (hbd X hX) hg hV)
    fun _ _ _ _ hfr hJ hJ' hh' hcub' hJg ↦ IsPairClass.of_squeezeMark h
      (readsTimedRows_of_readsRows hv hlast) hv₃ hfr hJ hJ' hh' hcub' hJg

/-- **The tangles of moved flat births of the cubic are formed** on the boxes of the pairs, with
moving marks which are those of moved members. -/
theorem hasBirthFormNear_linearImage {d : (Fin (k + (m + 2)) → SimplexCategory)ᵒᵖ}
    {L : SimplexCategoryᵒᵖ} {M : Member k (m + 1) L.unop.len}
    {T : (Fin (L.unop.len + 1) → ℝ) → ℝ} (hT : ContDiff ℝ ∞ T)
    (hM : M.IsFlatBirth p (pairAxisProfile true T)) (hp : (p : ℕ) ≤ m)
    {P : (Fin (L.unop.len + 1) → ℝ) × ℝ →
      (Fin (k + (m + 1)) → ℝ) →L[ℝ] (Fin (k + (m + 1)) → ℝ)}
    {u : (Fin (L.unop.len + 1) → ℝ) → ℝ} {hI : ∀ y, u y ∈ Icc (0 : ℝ) 1}
    {hPc : ContDiff ℝ ∞ P} {hu : ∀ w, IsUnit (P w)} {h₀ : ∀ y, P (y, 0) = 1}
    {hc : ContDiff ℝ ∞ u} {I : ∀ i, IntSimplex (d.unop i).len L.unop.len}
    (hI' : (M.linearImage P hI hPc hu h₀ hc).sheet.IsPlaced I)
    (hJ : IsPairPlaced (j := k + m) I (pairAxisProfile true T))
    (hv : ReadsRows p v) (hv₂ : v.2.1.1 = 1) (hv₃ : v.2.2 = 0)
    (hlast : ∀ b, b ≤ p → v.1 b ⬝ᵥ lastUnit k (m + 1) = 0)
    (w : C(ExtSimplex L.unop.len, Mark k (m + 1))) (s : ExtSimplex L.unop.len)
    (h : IsRowPositive p A δ) (hP : P (s.1, u s.1) = squeezeLinear p A)
    (hw : w s = squeezeMark p A v)
    (hg : ∀ i, IsPositiveNearRows p (shiftedSlope (g i) A) meetConeBound) :
    HasBirthFormNear p (IsPairClass g p) (simplexMembers (movingValue w
      (((ofTang 0 k (m + 2)).app d).app L
        ((M.linearImage P hI hPc hu h₀ hc).sheet.tangle hI'))) s) := by
  refine Member.hasBirthFormNear_linearImage_of_form hI' w s hP hw fun σ hσ hval ↦
    hM.hasBirthForm_squeezeImage (contDiff_pairAxisProfile true hT) hp (fun X ↦ ?_) h (I := I) σ
      hσ hv hv₂ hv₃ hlast hval (C := meetConeBound) (by norm_num [meetConeBound])
      (fun X hX ↦ ?_) hg
  · rw [(deriv_pairAxisProfile true T s.1 X).2.2]
    norm_num [chirality]
  · rw [(deriv_pairAxisProfile true T s.1 X).2.1]
    have := (hJ.within_last 0 0 s).1.1
    norm_num [chirality, meetConeBound]
    linarith [hX.1]

end Member.IsFlatBirth

/-! ### The values over the parameters of a meet -/

section Meet

variable [Finite ι] (hp : (p : ℕ) ≤ m) (hone : ∃ a, g a = 1) (hv : ReadsRows p v)
  (hv₂ : v.2.1.1 = 1) (hv₃ : v.2.2 = 0)
  (hlast : ∀ b, b ≤ p → v.1 b ⬝ᵥ lastUnit k (m + 1) = 0)
  (B : Sub (markedTangles (baseMap 0 k (m + 2)) (Mark k (m + 1))))

include hp hv hv₂ hv₃ hlast

/-- **The values of the moved configurations are formed.** -/
theorem meetPairFamily_mem_birthFormedSub {K : (Fin (k + (m + 2)) → SimplexCategory)ᵒᵖ}
    {L : SimplexCategoryᵒᵖ}
    (z : (((shape (cubeRegion (k + m))).toDiagram ⋙
      tensorRight (meetFrameSet p g : SSet.{0})).obj K).obj L)
    (hB : B.Mem (((movingMark ((meetPairFamily p hone).toTang pairIntervals_spatial
      (isPlacedOver_meetPairFamily hone)) (meetMarks hone v)).app K).app L z)) :
    (birthFormedSub (baseMap 0 k (m + 2)) p (IsPairClass g p) B).Mem
      (((movingMark ((meetPairFamily p hone).toTang pairIntervals_spatial
        (isPlacedOver_meetPairFamily hone)) (meetMarks hone v)).app K).app L z) := by
  refine ⟨fun s ↦ ?_, hB⟩
  have hD := (smoothPoint z.2 s).2
  exact (isFlatBirth_pairFamily (meetInclusion p g) true z.2).hasBirthFormNear_linearImage
    (A := meetMap p hone (startDir (smoothPoint z.2 s).1))
    (P := fun q ↦ squeezePath p (meetValue hone z.2 q.1) q.2) (u := fun _ ↦ 1)
    (hI := fun _ ↦ ⟨zero_le_one, le_rfl⟩) (hPc := contDiff_squeezePath
      (contDiff_meetValue hone z.2) (exists_isRowPositive_meetValue hone z.2))
    (hu := fun w ↦ isUnit_squeezePath
      (exists_isRowPositive_meetValue hone z.2 w.1).choose_spec w.2)
    (h₀ := fun _ ↦ squeezePath_zero _) (hc := contDiff_const)
    (T := fun _ ↦ 0) contDiff_const hp (isPlacedOver_meetPairFamily hone z.1 z.2)
    (isPairPlaced_pairIntervals z.1.1.unop z.1.2) hv hv₂ hv₃ hlast _ s
    (exists_isRowPositive_meetMap hone hD).choose_spec
    ((squeezePath_one _).trans (congrArg _ (meetValue_eq hone z.2 s)))
    (meetMarks_apply hone z.2 v s) (meetMap_spec hone hD).2.2

/-- **The values of the moved long boxes are formed.** -/
theorem meetMovingFamily_mem_birthFormedSub {K : (Fin (k + (m + 2)) → SimplexCategory)ᵒᵖ}
    {L : SimplexCategoryᵒᵖ}
    (z : ((HigherCat.representable.{0} (cubeIndex (k + m + 2)) ⋙
      tensorRight ((meetFrameSet p g : SSet.{0}) ⊗ Δ[1])).obj K).obj L)
    (hB : B.Mem (((movingMark ((meetMovingFamily p hone).toTang
      (fun f i ↦ longIntervals_spatial f i) (isPlacedOver_meetMovingFamily hone))
        (fst _ _ ≫ meetMarks hone v)).app K).app L z)) :
    (birthFormedSub (baseMap 0 k (m + 2)) p (IsPairClass g p) B).Mem
      (((movingMark ((meetMovingFamily p hone).toTang
        (fun f i ↦ longIntervals_spatial f i) (isPlacedOver_meetMovingFamily hone))
          (fst _ _ ≫ meetMarks hone v)).app K).app L z) := by
  refine ⟨fun s ↦ ?_, hB⟩
  have hD := (smoothPoint z.2.1 s).2
  exact (isFlatBirth_movingFamily (meetInclusion p g) true z.2).hasBirthFormNear_linearImage
    (A := meetMap p hone (startDir (smoothPoint z.2.1 s).1))
    (P := fun q ↦ squeezePath p (meetValue hone z.2.1 q.1) q.2) (u := fun _ ↦ 1)
    (hI := fun _ ↦ ⟨zero_le_one, le_rfl⟩) (hPc := contDiff_squeezePath
      (contDiff_meetValue hone z.2.1) (exists_isRowPositive_meetValue hone z.2.1))
    (hu := fun w ↦ isUnit_squeezePath
      (exists_isRowPositive_meetValue hone z.2.1 w.1).choose_spec w.2)
    (h₀ := fun _ ↦ squeezePath_zero _) (hc := contDiff_const)
    (T := edgeTime L.unop (SSet.stdSimplex.objEquiv z.2.2)) (contDiff_edgeTime _ _) hp
    (isPlacedOver_meetMovingFamily hone z.1 z.2)
    (isPairPlaced_longIntervals z.1.down true fun _ ↦
      ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩)
    hv hv₂ hv₃ hlast _ s (exists_isRowPositive_meetMap hone hD).choose_spec
    ((squeezePath_one _).trans (congrArg _ (meetValue_eq hone z.2.1 s)))
    (meetMarks_apply hone z.2.1 v s) (meetMap_spec hone hD).2.2

end Meet

end TangleGeneral.Higher
