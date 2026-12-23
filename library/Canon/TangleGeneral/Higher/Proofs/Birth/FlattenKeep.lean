import Canon.TangleGeneral.Higher.Proofs.Birth.FlattenSqueezed
import Canon.TangleGeneral.Higher.Proofs.Birth.MovedKeep
import Canon.TangleGeneral.Higher.Proofs.Birth.ScaledData
import Canon.TangleGeneral.Higher.Proofs.Birth.ShiftedHeight
import Canon.TangleGeneral.Higher.Proofs.Birth.StarKeep

/-!
# Flattening keeps the forms of births and the stars

Over the squeezed span the profile of a star fold is that of a chart of each member, so the
flattened member has the chart with the magnified height and the moved profile.  Its data along the
axis are those before with the second derivative along the axis divided by one more than the
magnification, which with room is between zero and that of the profile: they stay in the class of
births of finitely many slope classes.  The moved profile takes each level inside an interval once,
rising, so stars stay stars.

## Main results

* `TangleGeneral.Higher.IsBirthChart.constantParameter`: a chart of a member read at its parameter.
* `TangleGeneral.Higher.isBirthChart_flattenSqueezed`: the chart of a flattened member.
* `TangleGeneral.Higher.hasBirthForm_flattenSqueezed`, `hasBirthFormNear_flattenSqueezed`: the
  forms are kept.
* `TangleGeneral.Higher.mem_foldPoints_flattenSqueezed_iff`, `foldValue_flattenSqueezed`: the fold
  moves to the moved profile.
* `TangleGeneral.Higher.isStarMember_flattenSqueezed`: stars stay stars.
-/

open Set Function HigherBord HigherTangle
open CobordismGeneral (axisRestriction)
open TangleGeneral.Generation (AmbientMove)
open TangleGeneral.Generation.OpenCurve (simplexPoint_val)
open TangleGeneral.Labels (LabelledSimplex pathStart)
open TangleGeneral.Continuous (Plane markProj simplexMembers)
open scoped ContDiff Matrix Topology

attribute [local instance] RealGrassmannian.topology

noncomputable section

-- The third derivative is valued in a space of iterated linear maps, as in Mathlib's default.
set_option maxSynthPendingDepth 3

namespace TangleGeneral.Higher

variable {k n l j : ℕ} {p : Fin (n + 1)}

/-- **A chart of a member may be read at its parameter alone.** -/
theorem IsBirthChart.constantParameter {M : Set (Total 0 (k + (n + 1)) 0)}
    {dom : Set ((Fin (n + 1) → ℝ) × (Fin 1 → ℝ))}
    {φ : (Fin (n + 1) → ℝ) × (Fin 1 → ℝ) → Fin (k + (n + 1)) → ℝ}
    {F : (Fin (n + 1) → ℝ) × (Fin 1 → ℝ) → ℝ} {sh : ℝ × (Fin 1 → ℝ) → Fin (n + 1) → ℝ}
    (h : IsBirthChart (l := 0) p M dom φ F sh) (o : ExtSimplex 0) :
    IsBirthChart (l := 0) p M ((fun q ↦ (q.1, o.1)) ⁻¹' dom) (fun q ↦ φ (q.1, o.1))
      (fun q ↦ F (q.1, o.1)) (fun z ↦ sh (z.1, o.1)) := by
  have hL : ContDiff ℝ ∞ fun q : (Fin (n + 1) → ℝ) × (Fin 1 → ℝ) ↦ (q.1, o.1) :=
    contDiff_fst.prodMk contDiff_const
  exact
    { isOpen := h.isOpen.preimage hL.continuous
      contDiffOn := h.contDiffOn.comp hL.contDiffOn (mapsTo_preimage _ _)
      injective_fderiv := fun q hq ↦ h.injective_fderiv _ hq
      injOn := fun q hq q' hq' he ↦ by
        obtain ⟨hφ, hw⟩ := Prod.mk.inj he
        exact Prod.ext (Prod.mk.inj (h.injOn hq hq' (Prod.ext hφ rfl))).1 hw
      mem_iff := fun y s ↦ by
        obtain rfl : s = o := Subsingleton.elim _ _
        exact h.mem_iff y s
      contDiff_height := h.contDiff_height.comp hL
      isAxisFunction := fun _ ↦ h.isAxisFunction o.1
      contDiff_shift := h.contDiff_shift.comp (contDiff_fst.prodMk contDiff_const)
      shift_axis := fun _ ↦ h.shift_axis _
      last_eq := fun q hq ↦ h.last_eq _ hq
      row_eq := fun q hq i hi hi' ↦ h.row_eq _ hq i hi hi' }

variable {X : Type} [TopologicalSpace X] {π : C(X, Plane k (n + 1))} {ι : Type*}
  {g : ι → Matrix (Fin (k + n)) (Fin (k + n)) ℝ} {K : Fin (k + (n + 1)) → ℕ}
  (σ : LabelledSimplex (r := 0) (e := k) (n := n + 1) (pathStart (markProj π (Mark k n))) K l)
  (C : FoldStar σ.toPBordSimplex) (hn : 0 < n) (hc : HasMemberCharts σ.toPBordSimplex p)
  {Λ : (Fin (l + 1) → ℝ) → ℝ} (hΛ : ContDiff ℝ ∞ Λ) (h0 : ∀ w, 0 ≤ Λ w)
  {e : ℝ × (Fin (l + 1) → ℝ) → ℝ} (hR : IsShiftRoom C e Λ)

/-- The inverse of the flattening at a parameter magnifies the last time about the profile less
the shift. -/
theorem invTimesAt_squeezedMove (s : ExtSimplex l) (y : Fin (k + (n + 1)) → ℝ) :
    (squeezedMove σ C hn hΛ h0 hR).invTimesAt s y =
      update y (Fin.last (k + n)) (y (Fin.last (k + n)) + Λ s.1 * (y (Fin.last (k + n)) -
        (C.toProfile.profile (y (axisDir k n), s) - e (y (axisDir k n), s.1)))) := by
  simp [AmbientMove.invTimesAt, flattenAmbient, AmbientMove.ofCoordinates, flattenMove,
    stageProfile, stageFactor, FoldStar.shiftedLevel, profileFunction, simplexPoint_val,
    Real.smoothTransition.one]

/-- At the fold it reaches the moved profile. -/
theorem invTimesAt_squeezedMove_of_eq (s : ExtSimplex l) {y : Fin (k + (n + 1)) → ℝ}
    (hy : y (Fin.last (k + n)) = C.toProfile.profile (y (axisDir k n), s)) :
    (squeezedMove σ C hn hΛ h0 hR).invTimesAt s y =
      update y (Fin.last (k + n)) (C.shiftedProfile e (Λ s.1) s (y (axisDir k n))) := by
  rw [invTimesAt_squeezedMove, hy, FoldStar.shiftedProfile]
  congr 1
  ring

/-- The height of a chart magnified at a parameter with the moved profile, read at the parameter
alone. -/
def flattenedHeight (p : Fin (n + 1)) (a : ℝ) (μ : ℝ → ℝ)
    (F : (Fin (n + 1) → ℝ) × (Fin 1 → ℝ) → ℝ) (q : (Fin (n + 1) → ℝ) × (Fin 1 → ℝ)) : ℝ :=
  shiftedHeight (fun x ↦ F (x, (ExtSimplex.vertex 0 : ExtSimplex 0).1)) p a μ q.1

include hn in
/-- A point of the axis of a chart whose flattened point is in the squeezed boxes is in the span,
and the height there is the profile. -/
theorem eq_profile_of_mem_movedDomain (s : ExtSimplex l)
    {dom : Set ((Fin (n + 1) → ℝ) × (Fin 1 → ℝ))}
    {φ : (Fin (n + 1) → ℝ) × (Fin 1 → ℝ) → Fin (k + (n + 1)) → ℝ}
    {F : (Fin (n + 1) → ℝ) × (Fin 1 → ℝ) → ℝ} {sh : ℝ × (Fin 1 → ℝ) → Fin (n + 1) → ℝ}
    (h : IsBirthChart (l := 0) p (memberOverPoint σ.M s) dom φ F sh)
    {q : (Fin (n + 1) → ℝ) × (Fin 1 → ℝ)}
    (hq : q ∈ movedDomain (squeezedMove σ C hn hΛ h0 hR) (squeezedEnd σ C) s dom φ) :
    q.1 p ∈ Ioo ((squeezedEnd σ C (axisDir k n)).a 0 s)
        ((squeezedEnd σ C (axisDir k n)).b (Fin.last _) s) ∧
      q.1 p ∈ foldSet σ.toPBordSimplex s ∧
      C.toProfile.profile (q.1 p, s) =
        F (Pi.single p (q.1 p), (ExtSimplex.vertex 0 : ExtSimplex 0).1) := by
  have haxq : φ q (axisDir k n) = q.1 p :=
    (congrArg (φ q) (Fin.ext (by simp [axisDir]; omega))).trans
      ((show IsBirthChart (l := 0) p (memberOverPoint σ.M s ∩ {y | y.2.1 ∈ univ}) dom φ F sh by
        simpa using h).axis_row hn hq.1)
  have hX : q.1 p ∈ Ioo ((squeezedEnd σ C (axisDir k n)).a 0 s)
      ((squeezedEnd σ C (axisDir k n)).b (Fin.last _) s) := by
    have := mem_Ioo.2 (hq.2 (axisDir k n))
    simp only [invTimesAt_squeezedMove, update_of_ne (axisDir_ne_last hn)] at this
    rwa [haxq] at this
  obtain ⟨x', hx', rfl, hX', hfold⟩ := C.onFold s (q.1 p)
    (foldSet_of_mem_squeezed C.toProfile C.isSmooth hn (Ioo_subset_Icc_self hX)).1
  obtain ⟨z', y', s'⟩ := x'
  obtain rfl := Subsingleton.elim z' 0
  have hy' : y' ∈ foldPoints σ.toPBordSimplex (q.1 p, s') := ⟨hx', hfold, hX'⟩
  obtain ⟨hy, e'⟩ := (mem_foldPoints_iff hn h (X := q.1 p) (y := y')).1 hy'
  refine ⟨hX, ⟨y', hy'⟩, ?_⟩
  have hv : y' (Fin.last (k + n)) = C.toProfile.profile (q.1 p, s') := by
    rw [← hX']
    exact (C.isFold _ hx' hfold).2
  exact hv.symm.trans (by rw [← e']; exact h.last_eq _ hy)

include hn in
/-- **The flattened member has the chart with the magnified height and the moved profile.** -/
theorem isBirthChart_flattenSqueezed (s : ExtSimplex l)
    {dom₀ : Set ((Fin (n + 1) → ℝ) × (Fin 1 → ℝ))}
    {φ₀ : (Fin (n + 1) → ℝ) × (Fin 1 → ℝ) → Fin (k + (n + 1)) → ℝ}
    {F₀ : (Fin (n + 1) → ℝ) × (Fin 1 → ℝ) → ℝ} {sh : ℝ × (Fin 1 → ℝ) → Fin (n + 1) → ℝ}
    (hch : IsBirthChart (l := 0) p (memberOverPoint σ.M s) dom₀ φ₀ F₀ sh) :
    IsBirthChart (l := 0) p
      (memberOverPoint (flattenSqueezed σ C hn hc hΛ h0 hR (markTwistAction k n)).M s)
      (movedDomain (squeezedMove σ C hn hΛ h0 hR) (squeezedEnd σ C) s
        ((fun q ↦ (q.1, (ExtSimplex.vertex 0 : ExtSimplex 0).1)) ⁻¹' dom₀)
        fun q ↦ φ₀ (q.1, (ExtSimplex.vertex 0 : ExtSimplex 0).1))
      (fun q ↦ (squeezedMove σ C hn hΛ h0 hR).invTimesAt s
        (φ₀ (q.1, (ExtSimplex.vertex 0 : ExtSimplex 0).1)))
      (flattenedHeight p (Λ s.1) (C.shiftedProfile e (Λ s.1) s) F₀)
      (fun z ↦ sh (z.1, (ExtSimplex.vertex 0 : ExtSimplex 0).1)) := by
  set o := (ExtSimplex.vertex 0 : ExtSimplex 0)
  have h₁ := hch.constantParameter o
  set dom := (fun q : (Fin (n + 1) → ℝ) × (Fin 1 → ℝ) ↦ (q.1, o.1)) ⁻¹' dom₀
  set φ := fun q : (Fin (n + 1) → ℝ) × (Fin 1 → ℝ) ↦ φ₀ (q.1, o.1)
  set F := fun q : (Fin (n + 1) → ℝ) × (Fin 1 → ℝ) ↦ F₀ (q.1, o.1)
  set Φ := squeezedMove σ C hn hΛ h0 hR
  have h : IsBirthChart (l := 0) p
      (memberOverPoint σ.M s ∩ {y | y.2.1 ∈ (univ : Set (Fin (k + (n + 1)) → ℝ))}) dom φ F
      (fun z ↦ sh (z.1, o.1)) := by simpa using h₁
  let μ := C.shiftedProfile e (Λ s.1) s
  let F' : (Fin (n + 1) → ℝ) × (Fin 1 → ℝ) → ℝ :=
    fun q ↦ shiftedHeight (fun x ↦ F (x, q.2)) p (Λ s.1) μ q.1
  have haxq : ∀ q ∈ dom, φ q (axisDir k n) = q.1 p := fun q hq ↦
    (congrArg (φ q) (Fin.ext (by simp [axisDir]; omega))).trans (h.axis_row hn hq)
  have hkey : ∀ q ∈ movedDomain Φ (squeezedEnd σ C) s dom φ,
      Φ.invTimesAt s (φ q) (Fin.last (k + n)) = F' q := by
    intro q hq
    obtain ⟨-, -, hval⟩ := eq_profile_of_mem_movedDomain σ C hn hΛ h0 hR s h₁ hq
    simp only [Φ, invTimesAt_squeezedMove, update_self, haxq q hq.1, h.last_eq q hq.1, F', μ,
      shiftedHeight, TangleGeneral.Higher.flatten, FoldStar.shiftedProfile, hval, axisRestriction,
      F, o]
    ring
  have hrow : ∀ q ∈ movedDomain Φ (squeezedEnd σ C) s dom φ,
      ∀ i : Fin (n + 1), ∀ (_ : i ≤ p) (_ : (p : ℕ) + 1 ≤ n + i),
        Φ.invTimesAt s (φ q) ⟨k + n + i - ((p : ℕ) + 1), by omega⟩ =
          q.1 i + sh (q.1 p, o.1) i := fun q hq i hi hi' ↦ by
    rw [invTimesAt_squeezedMove, update_of_ne fun e ↦ ?_]
    · exact h.row_eq q hq.1 i hi hi'
    have := congrArg Fin.val e
    simp only [Fin.val_last] at this
    omega
  have hC2 : ∀ w, ContDiff ℝ 2 fun x ↦ F (x, w) := fun w ↦
    (h.contDiff_height.comp (contDiff_id.prodMk contDiff_const)).of_le
      (WithTop.coe_le_coe.2 le_top)
  have hμ := hR.contDiff_shiftedProfile (Λ s.1) s
  exact isBirthChart_moveLabelled Φ σ (squeezedEnd σ C)
    (pullback_squeezedMove_mem σ C hn hΛ h0 hR) (isCutInto_squeezedMove σ C hn hc hΛ h0 hR) h
    (fun _ _ _ ↦ mem_univ _) (F' := F') (contDiff_shiftedHeight h.contDiff_height hμ)
    (fun w ↦ isAxisFunction_shiftedHeight (hC2 w) (hμ.of_le (WithTop.coe_le_coe.2 le_top))
      (h.isAxisFunction w) (h0 s.1) (hR.third s _ ⟨h0 _, le_rfl⟩))
    h.contDiff_shift h.shift_axis hkey hrow

include hn hc in
/-- **The marks on the axis of a flattened member** are those of the member, pushed by a matrix
which takes its velocities there to the flattened ones and keeps all coordinates but the last. -/
theorem exists_pushed_label_flattenSqueezed (s : ExtSimplex l)
    {dom₀ : Set ((Fin (n + 1) → ℝ) × (Fin 1 → ℝ))}
    {φ₀ : (Fin (n + 1) → ℝ) × (Fin 1 → ℝ) → Fin (k + (n + 1)) → ℝ}
    {F₀ : (Fin (n + 1) → ℝ) × (Fin 1 → ℝ) → ℝ} {sh : ℝ × (Fin 1 → ℝ) → Fin (n + 1) → ℝ}
    (hch : IsBirthChart (l := 0) p (memberOverPoint σ.M s) dom₀ φ₀ F₀ sh) {Y : ℝ}
    (hY : ((Pi.single p Y : Fin (n + 1) → ℝ), (ExtSimplex.vertex 0 : ExtSimplex 0).1) ∈ dom₀) {z}
    (hz : (simplexMembers (flattenSqueezed σ C hn hc hΛ h0 hR (markTwistAction k n)) s).label
      ((0 : ℕ → ℝ), (squeezedMove σ C hn hΛ h0 hR).invTimesAt s
        (φ₀ (Pi.single p Y, (ExtSimplex.vertex 0 : ExtSimplex 0).1))) = some z) :
    ∃ z₀ B, (simplexMembers σ s).label
        ((0 : ℕ → ℝ), φ₀ (Pi.single p Y, (ExtSimplex.vertex 0 : ExtSimplex 0).1)) = some z₀ ∧
      z.1.1.2 = z₀.1.1.2.pushMatrix B ∧ IsUnit B ∧
      (∀ u i, i ≠ Fin.last (k + n) → (B *ᵥ u) i = u i) ∧
      ∀ u, sheetVelocity (fun q : (Fin (n + 1) → ℝ) × (Fin 1 → ℝ) ↦
          (squeezedMove σ C hn hΛ h0 hR).invTimesAt s
            (φ₀ (q.1, (ExtSimplex.vertex 0 : ExtSimplex 0).1)))
          (Pi.single p Y, (ExtSimplex.vertex 0 : ExtSimplex 0).1) u =
        B *ᵥ sheetVelocity φ₀ (Pi.single p Y, (ExtSimplex.vertex 0 : ExtSimplex 0).1) u := by
  set o := (ExtSimplex.vertex 0 : ExtSimplex 0)
  have h := hch.constantParameter o
  set dom := (fun q : (Fin (n + 1) → ℝ) × (Fin 1 → ℝ) ↦ (q.1, o.1)) ⁻¹' dom₀
  set φ := fun q : (Fin (n + 1) → ℝ) × (Fin 1 → ℝ) ↦ φ₀ (q.1, o.1)
  set Φ := squeezedMove σ C hn hΛ h0 hR
  obtain ⟨z₀, hz₀, hmark⟩ := Φ.exists_label_moveLabelled σ (squeezedEnd σ C)
    (pullback_squeezedMove_mem σ C hn hΛ h0 hR) (isCutInto_squeezedMove σ C hn hc hΛ h0 hR) hz
  simp only [Φ.timesAt_invTimesAt] at hz₀
  have hvel : sheetVelocity (fun q ↦ Φ.invTimesAt s (φ q)) (Pi.single p Y, o.1) =
      (fderiv ℝ (Φ.invTimesAt s) (φ (Pi.single p Y, o.1))).comp
        (sheetVelocity φ (Pi.single p Y, o.1)) := by
    rw [sheetVelocity, sheetVelocity, ← ContinuousLinearMap.comp_assoc]
    congr 1
    exact (((Φ.contDiff_invTimesAt s).differentiable (by simp) _).hasFDerivAt.comp _
      ((h.contDiffOn.contDiffAt (h.isOpen.mem_nhds hY)).differentiableAt
        (by simp)).hasFDerivAt).fderiv
  have hvel₀ : sheetVelocity φ (Pi.single p Y, o.1) =
      sheetVelocity φ₀ (Pi.single p Y, o.1) := by
    ext u : 1
    simp only [sheetVelocity, ContinuousLinearMap.comp_apply]
    have hd := ((hch.contDiffOn.contDiffAt (hch.isOpen.mem_nhds hY)).differentiableAt
      (by simp)).hasFDerivAt.comp (Pi.single p Y, o.1)
      (f := fun q : (Fin (n + 1) → ℝ) × (Fin 1 → ℝ) ↦ (q.1, o.1))
      ((hasFDerivAt_fst).prodMk (hasFDerivAt_const o.1 _))
    rw [show φ = φ₀ ∘ fun q ↦ (q.1, o.1) from rfl, hd.fderiv]
    rfl
  refine ⟨z₀, _, hz₀, hmark, isUnit_timesMatrix (Φ.isUnit_backMaps_zero _ _), fun u i hi ↦ ?_,
    fun u ↦ ?_⟩
  · rw [Φ.timesMatrix_backMaps_mulVec]
    have hd := (ContinuousLinearMap.proj (R := ℝ)
      (φ := fun _ : Fin (k + (n + 1)) ↦ ℝ) i).hasFDerivAt.comp _
      ((Φ.contDiff_invTimesAt s).differentiable (by simp)
        (Φ.timesAt s (Φ.invTimesAt s (φ (Pi.single p Y, o.1))))).hasFDerivAt
    exact DFunLike.congr_fun (hd.unique ((ContinuousLinearMap.proj (R := ℝ)
      (φ := fun _ : Fin (k + (n + 1)) ↦ ℝ) i).hasFDerivAt.congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun y ↦ by
          simp [Φ, invTimesAt_squeezedMove, hi]))) u
  · rw [Φ.timesMatrix_backMaps_mulVec, Φ.timesAt_invTimesAt, hvel, ← hvel₀]
    rfl

include hn hc in
/-- **Flattening keeps the forms of births**, in the whole boxes. -/
theorem hasBirthForm_flattenSqueezed (hπ : ∀ x, (π x).toSubmodule = basePlane 0 k (n + 1))
    (s : ExtSimplex l)
    (hform : ∃ dom φ F sh, IsBirthChart (l := 0) p (memberOverPoint σ.M s) dom φ F sh ∧
      HasMemberAxisData p (IsPairClass g j) (simplexMembers σ s) dom φ F) :
    HasBirthForm p (IsPairClass g j)
      (simplexMembers (flattenSqueezed σ C hn hc hΛ h0 hR (markTwistAction k n)) s) := by
  obtain ⟨dom₀, φ₀, F₀, sh₀, hch₀, hdata₀⟩ := hform
  set o := (ExtSimplex.vertex 0 : ExtSimplex 0)
  have h := hch₀.constantParameter o
  set dom := (fun q : (Fin (n + 1) → ℝ) × (Fin 1 → ℝ) ↦ (q.1, o.1)) ⁻¹' dom₀
  set φ := fun q : (Fin (n + 1) → ℝ) × (Fin 1 → ℝ) ↦ φ₀ (q.1, o.1)
  set F := fun q : (Fin (n + 1) → ℝ) × (Fin 1 → ℝ) ↦ F₀ (q.1, o.1)
  set Φ := squeezedMove σ C hn hΛ h0 hR
  set a := Λ s.1
  let μ := C.shiftedProfile e a s
  let F' := flattenedHeight p a μ F₀
  have hμ := hR.contDiff_shiftedProfile a s
  have hC2 : ContDiff ℝ 2 fun x ↦ F (x, o.1) :=
    (h.contDiff_height.comp (contDiff_id.prodMk contDiff_const)).of_le
      (WithTop.coe_le_coe.2 le_top)
  have hnew := isBirthChart_flattenSqueezed σ C hn hc hΛ h0 hR s hch₀
  refine hasBirthForm_of_memberChart hπ hnew fun Y hY z hz ↦ ?_
  obtain ⟨z₀, B, hz₀, hmark, hB, hkeep, hV⟩ :=
    exists_pushed_label_flattenSqueezed σ C hn hc hΛ h0 hR s hch₀ hY.1 hz
  obtain ⟨hspan, hfs, -⟩ := eq_profile_of_mem_movedDomain σ C hn hΛ h0 hR s h hY
  simp only [Pi.single_eq_same] at hspan hfs
  -- the second derivative of the moved profile
  have h₂ : deriv (deriv μ) Y ∈
      uIcc 0 ((1 + a) * deriv (deriv (axisRestriction (fun x ↦ F (x, o.1)) p)) Y) := by
    have heq : (fun Z ↦ C.toProfile.profile (Z, s)) =ᶠ[𝓝 Y]
        axisRestriction (fun x ↦ F (x, o.1)) p :=
      (C.foldValue_eventuallyEq hn hc hfs).symm.trans (foldValue_eventuallyEq h hfs hn)
    rw [← heq.deriv.deriv_eq]
    exact hR.second s a ⟨h0 _, le_rfl⟩ Y hspan
  rw [hmark]
  refine HasAxisDataAt.of_scaled_le (a := a) (hdata₀ Y hY.1 z₀ hz₀) (h0 s.1) h₂ hB hkeep hV
    (fun u v ↦ ?_) ?_ (div_pos (hR.third s _ ⟨h0 _, le_rfl⟩ Y) ((h.isAxisFunction o.1).third Y)) ?_
  · rw [show (fun x ↦ F' (x, o.1)) = shiftedHeight (fun x ↦ F (x, o.1)) p a μ from rfl,
      hessian_shiftedHeight hC2 (hμ.of_le (WithTop.coe_le_coe.2 le_top)), Pi.single_eq_same]
  · rw [show (fun x ↦ F' (x, o.1)) = shiftedHeight (fun x ↦ F (x, o.1)) p a μ from rfl,
      axisRestriction_shiftedHeight]
  · rw [show (fun x ↦ F' (x, o.1)) = shiftedHeight (fun x ↦ F (x, o.1)) p a μ from rfl,
      axisRestriction_shiftedHeight]
    exact (div_mul_cancel₀ _ ((h.isAxisFunction o.1).third Y).ne').symm

include hn hc in
/-- So it keeps the forms near the centred boxes. -/
theorem hasBirthFormNear_flattenSqueezed (hπ : ∀ x, (π x).toSubmodule = basePlane 0 k (n + 1))
    (s : ExtSimplex l)
    (hform : ∃ dom φ F sh, IsBirthChart (l := 0) p (memberOverPoint σ.M s) dom φ F sh ∧
      HasMemberAxisData p (IsPairClass g j) (simplexMembers σ s) dom φ F) :
    HasBirthFormNear p (IsPairClass g j)
      (simplexMembers (flattenSqueezed σ C hn hc hΛ h0 hR (markTwistAction k n)) s) :=
  hasBirthFormNear_of_hasBirthForm _ s
    (hasBirthForm_flattenSqueezed σ C hn hc hΛ h0 hR hπ s hform)

include hn hc in
/-- The flattened members have charts. -/
theorem hasMemberCharts_flattenSqueezed :
    HasMemberCharts
      (flattenSqueezed σ C hn hc hΛ h0 hR (markTwistAction k n)).toPBordSimplex p :=
  fun s ↦ by
    obtain ⟨_, _, _, _, hch⟩ := hc s
    exact ⟨_, _, _, _, isBirthChart_flattenSqueezed σ C hn hc hΛ h0 hR s hch⟩

include hn hc in
/-- **The fold of a flattened member** is the moved fold in the squeezed boxes. -/
theorem mem_foldPoints_flattenSqueezed_iff {s : ExtSimplex l} {Y : ℝ}
    {y : Fin (k + (n + 1)) → ℝ} :
    y ∈ foldPoints (flattenSqueezed σ C hn hc hΛ h0 hR (markTwistAction k n)).toPBordSimplex
        (Y, s) ↔
      ∃ y₀ ∈ foldPoints σ.toPBordSimplex (Y, s),
        y = update y₀ (Fin.last (k + n)) (C.shiftedProfile e (Λ s.1) s Y) ∧
          (y, s) ∈ boxFamily (squeezedEnd σ C) := by
  obtain ⟨dom, φ, F, sh, hch⟩ := hc s
  set o := (ExtSimplex.vertex 0 : ExtSimplex 0)
  have hnew := isBirthChart_flattenSqueezed σ C hn hc hΛ h0 hR s hch
  have hmove : ∀ y, y ∈ foldPoints σ.toPBordSimplex (Y, s) →
      (squeezedMove σ C hn hΛ h0 hR).invTimesAt s y =
        update y (Fin.last (k + n)) (C.shiftedProfile e (Λ s.1) s Y) := fun y hy ↦ by
    have hX : y (axisDir k n) = Y := hy.2.2
    have hμ : y (Fin.last (k + n)) = C.toProfile.profile (y (axisDir k n), s) :=
      (C.isFold _ hy.1 hy.2.1).2
    rw [invTimesAt_squeezedMove_of_eq σ C hn hΛ h0 hR s hμ, hX]
  constructor
  · intro hy
    obtain ⟨hdom, he⟩ := (mem_foldPoints_iff hn hnew).1 hy
    have hy₀ : φ (Pi.single p Y, o.1) ∈ foldPoints σ.toPBordSimplex (Y, s) :=
      (mem_foldPoints_iff hn hch).2 ⟨hdom.1, rfl⟩
    refine ⟨_, hy₀, he.symm.trans (hmove _ hy₀), ?_⟩
    rw [← he]
    exact hdom.2
  · rintro ⟨y₀, hy₀, rfl, hb⟩
    obtain ⟨hdom, rfl⟩ := (mem_foldPoints_iff hn hch).1 hy₀
    refine (mem_foldPoints_iff hn hnew).2 ⟨⟨hdom, ?_⟩, hmove _ hy₀⟩
    show ((squeezedMove σ C hn hΛ h0 hR).invTimesAt s (φ (Pi.single p Y, o.1)), s) ∈
      boxFamily (squeezedEnd σ C)
    rw [hmove _ hy₀]
    exact hb

include hn hc in
/-- **The fold of a flattened family lies in the squeezed span**, and its values are the moved
profile. -/
theorem foldValue_flattenSqueezed {s : ExtSimplex l} {Y : ℝ}
    (hY : Y ∈ foldSet
      (flattenSqueezed σ C hn hc hΛ h0 hR (markTwistAction k n)).toPBordSimplex s) :
    Y ∈ Ioo ((squeezedEnd σ C (axisDir k n)).a 0 s)
        ((squeezedEnd σ C (axisDir k n)).b (Fin.last _) s) ∧
      Y ∈ foldSet σ.toPBordSimplex s ∧
      foldValue (flattenSqueezed σ C hn hc hΛ h0 hR (markTwistAction k n)).toPBordSimplex (Y, s) =
        C.shiftedProfile e (Λ s.1) s Y := by
  obtain ⟨y, hy⟩ := hY
  obtain ⟨y₀, hy₀, rfl, hb⟩ := (mem_foldPoints_flattenSqueezed_iff σ C hn hc hΛ h0 hR).1 hy
  refine ⟨?_, ⟨y₀, hy₀⟩, ?_⟩
  · have hX : y₀ (axisDir k n) = Y := hy₀.2.2
    have := mem_Ioo.2 (hb (axisDir k n))
    simpa [update_of_ne (axisDir_ne_last hn), hX] using this
  · rw [(hasMemberCharts_flattenSqueezed σ C hn hc hΛ h0 hR).foldValue_eq_last hn hy]
    simp

include hn hc in
/-- **Over the squeezed span a level inside its interval is one of the flattened fold.** -/
theorem mem_foldSet_flattenSqueezed {s : ExtSimplex l} {Y : ℝ}
    (hY : Y ∈ Ioo ((squeezedEnd σ C (axisDir k n)).a 0 s)
      ((squeezedEnd σ C (axisDir k n)).b (Fin.last _) s))
    (hv : C.shiftedProfile e (Λ s.1) s Y ∈ Ioo ((squeezedEnd σ C (Fin.last (k + n))).a 0 s)
      ((squeezedEnd σ C (Fin.last (k + n))).b (Fin.last _) s)) :
    Y ∈ foldSet (flattenSqueezed σ C hn hc hΛ h0 hR (markTwistAction k n)).toPBordSimplex s := by
  obtain ⟨y₀, hy₀⟩ : Y ∈ foldSet σ.toPBordSimplex s := C.mem_foldSet_iff_profile.2
    (foldSet_of_mem_squeezed C.toProfile C.isSmooth hn (Ioo_subset_Icc_self hY)).1
  have hX : y₀ (axisDir k n) = Y := hy₀.2.2
  refine ⟨_, (mem_foldPoints_flattenSqueezed_iff σ C hn hc hΛ h0 hR).2
    ⟨y₀, hy₀, rfl, fun i ↦ ?_⟩⟩
  by_cases e₁ : i = Fin.last (k + n)
  · subst e₁
    simpa using hv
  by_cases e₀ : i = axisDir k n
  · subst e₀
    simpa [update_of_ne e₁, hX] using hY
  simp only [squeezedEnd, update_of_ne e₁, foldIntervals_of_ne _ _ _ e₀ e₁]
  exact σ.subset_box _ hy₀.1 i

include hn hc in
/-- **A flattened star is a star.** -/
theorem isStarMember_flattenSqueezed (s : ExtSimplex l) :
    IsStarMember
      (simplexMembers (flattenSqueezed σ C hn hc hΛ h0 hR (markTwistAction k n)) s) := by
  set τ := flattenSqueezed σ C hn hc hΛ h0 hR (markTwistAction k n)
  have hcτ : HasMemberCharts τ.toPBordSimplex p :=
    hasMemberCharts_flattenSqueezed σ C hn hc hΛ h0 hR
  refine (isStarMember_simplexMembers_iff τ τ.toPBordSimplex
    (inter_eq_left.2 fun x hx ↦ τ.subset_box x hx).symm (fun _ _ _ ↦ le_rfl) (fun _ _ _ ↦ le_rfl)
    (fun _ _ ↦ rfl) hn hcτ s).2 ?_
  intro j v hv
  change v ∈ Ioo ((squeezedEnd σ C (Fin.last (k + n))).a j s)
    ((squeezedEnd σ C (Fin.last (k + n))).b j s) at hv
  obtain ⟨Z, hZ, eZ, hrise, huniq⟩ := hR.exists_level s _ ⟨h0 _, le_rfl⟩ j v hv
  have hwin : v ∈ Ioo ((squeezedEnd σ C (Fin.last (k + n))).a 0 s)
      ((squeezedEnd σ C (Fin.last (k + n))).b (Fin.last _) s) :=
    ⟨((squeezedEnd σ C (Fin.last (k + n))).a_mono 0 j (Fin.zero_le j) s).trans_lt hv.1,
      hv.2.trans_le ((squeezedEnd σ C (Fin.last (k + n))).b_mono j _ (Fin.le_last j) s)⟩
  have hZτ : Z ∈ foldSet τ.toPBordSimplex s :=
    mem_foldSet_flattenSqueezed σ C hn hc hΛ h0 hR hZ (eZ.symm ▸ hwin)
  refine ⟨⟨Z, ⟨hZτ, (foldValue_flattenSqueezed σ C hn hc hΛ h0 hR hZτ).2.2.trans eZ⟩,
    fun W ⟨hW, eW⟩ ↦ ?_⟩, fun W hW eW ↦ ?_⟩
  · obtain ⟨hWs, -, hWv⟩ := foldValue_flattenSqueezed σ C hn hc hΛ h0 hR hW
    exact huniq W hWs (hWv.symm.trans eW)
  · obtain ⟨hWs, -, hWv⟩ := foldValue_flattenSqueezed σ C hn hc hΛ h0 hR hW
    have hev : (fun Y ↦ foldValue τ.toPBordSimplex (Y, s)) =ᶠ[𝓝 W]
        C.shiftedProfile e (Λ s.1) s :=
      (((hcτ.isOpen_foldSet hn).preimage (Continuous.prodMk_left s)).eventually_mem
        (show W ∈ (fun Y ↦ (Y, s)) ⁻¹' {z | z.1 ∈ foldSet τ.toPBordSimplex z.2} from
          hW)).mono fun Y hY ↦ (foldValue_flattenSqueezed σ C hn hc hΛ h0 hR hY).2.2
    rw [hev.deriv_eq, huniq W hWs (hWv.symm.trans eW)]
    exact hrise

end TangleGeneral.Higher
