import Canon.CobordismGeneral.FramedFunctions.Proofs.Straight.ChangedJet
import Canon.CobordismGeneral.Generation.Proofs.Forms.AxisCurve
import Canon.TangleGeneral.Higher.Proofs.Members.Marks
import Canon.TangleGeneral.Higher.Proofs.Morse.BirthData
import Canon.TangleGeneral.Higher.Proofs.Morse.BirthPoints
import Canon.TangleGeneral.Higher.Proofs.Morse.Inertia

/-!
# The data of birth members in the charts of their frames

In a chart of a birth member a critical point of the height lies on the axis over a critical point
of the profile.  Read along the plane, its Hessian is the second derivative of the profile on the
axis and twice the signed squares, and where this derivative vanishes its cubic term on the axis is
the third one.  So with covectors reading the coordinates up to the axis it is, in every frame, a
Morse point of the index above where the profile is concave, of the index below where it is
convex, and a birth where it inflects upwards.

## Main results

* `TangleGeneral.Higher.Member.exists_axis_criticalData_birth`: the data.
* `TangleGeneral.Higher.Member.hessian_neg_of_axis`, `hessian_nonneg_of_axis`: the signs.
* `TangleGeneral.Higher.Member.classes_of_axis`, `classes_criticalData_birth`: their classes.
-/

open Set Filter Canon.Bordism HigherBord CobordismGeneral
open scoped ContDiff Topology Matrix

noncomputable section

namespace TangleGeneral.Higher.Member

variable {k n l : ℕ} {M : Member k n l} {p : Fin (n + 1)} {μ : ℝ × (Fin (l + 1) → ℝ) → ℝ}
  {S : Set (Canon.Bordism.Ambient (n + 1))} {x : Canon.Bordism.Ambient (n + 1)}
  {f : Fin (n + 1) → Canon.Bordism.Ambient (n + 1)}
  {c : (Fin (n + 1) → ℝ) → Canon.Bordism.Ambient (n + 1)}

/-- **The coordinates of the plane along a chart of a member**: the positions of the chart are the
points of the member at them, so their differential is a linear equivalence. -/
theorem exists_planeCoordinates (s : ExtSimplex l)
    (hS : ∀ y ∈ S, ∃ τ, coordVector (k := k) y = M.point (τ, s.1)) {w : Mark k n}
    (hf : IsOrthoFrame w.2.1 f) (hc : IsFrameChart S x f c) :
    ∃ (T : (Fin (n + 1) → ℝ) → Fin (n + 1) → ℝ) (L : (Fin (n + 1) → ℝ) ≃L[ℝ] (Fin (n + 1) → ℝ)),
      ContDiffAt ℝ 3 T 0 ∧ HasFDerivAt T (L : (Fin (n + 1) → ℝ) →L[ℝ] Fin (n + 1) → ℝ) 0 ∧
      (∀ᶠ ξ in 𝓝 0, coordVector (k := k) (c ξ) = M.point (T ξ, s.1)) ∧
      ∀ u, ∑ i, u i • coordVector (k := k) (f i) =
        horizontalIncl k n (M.dir s.1 (L u)) + M.slope (T 0, s.1) (L u) • lastUnit k n := by
  set D := ∑ i, (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + 1) ↦ ℝ) i).smulRight
    (coordVector (k := k) (f i)) with hD
  let y : (Fin (n + 1) → ℝ) → Fin (k + (n + 1)) → ℝ := fun ξ ↦ coordVector (k := k) (c ξ)
  let A : (Fin (k + (n + 1)) → ℝ) →L[ℝ] (Fin (n + 1) → ℝ) :=
    (M.along s.1).comp (horizontal k n)
  let T : (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ) := fun ξ ↦ A (y ξ)
  have hy : HasFDerivAt y D 0 := hasFDerivAt_coordVector hc
  have hT : HasFDerivAt T (A.comp D) 0 := A.hasFDerivAt.comp 0 hy
  have hT3 : ContDiffAt ℝ 3 T 0 :=
    (A.contDiff.contDiffAt.comp 0 (contDiffAt_coordVector hc)).of_le (WithTop.coe_le_coe.2 le_top)
  have hyM : ∀ᶠ ξ in 𝓝 0, y ξ = M.point (T ξ, s.1) := hc.eventually_mem.mono fun ξ hξ ↦ by
    obtain ⟨τ, hτ⟩ := hS _ hξ
    show y ξ = M.point (M.along s.1 (horizontal k n (y ξ)), s.1)
    rw [show y ξ = _ from hτ, M.along_point]
  -- the differential of the positions is that of the points of the member
  have hDu : ∀ u, D u = horizontalIncl k n (M.dir s.1 (A (D u))) +
      M.slope (T 0, s.1) (A (D u)) • lastUnit k n := fun u ↦ by
    have hp : HasFDerivAt (fun ξ ↦ M.point (T ξ, s.1))
        ((fderiv ℝ M.point (T 0, s.1)).comp ((A.comp D).prod 0)) 0 :=
      HasFDerivAt.comp (g := M.point) 0
        ((M.smooth_point.differentiable (by simp) _).hasFDerivAt :
          HasFDerivAt M.point (fderiv ℝ M.point (T 0, s.1)) (T 0, s.1))
        (hT.prodMk (hasFDerivAt_const s.1 0))
    refine (DFunLike.congr_fun ((hy.congr_of_eventuallyEq
      (hyM.mono fun _ h ↦ h.symm)).unique hp) u).trans ?_
    simpa using DFunLike.congr_fun (M.fderiv_point_inl (T 0, s.1)) (A (D u))
  have hinj : Function.Injective (A.comp D).toLinearMap := by
    refine (injective_iff_map_eq_zero _).2 fun u hu ↦ eq_zero_of_coordVector hf ?_
    have h := hDu u
    rw [show A (D u) = 0 from hu] at h
    simpa [hD] using h
  let L := LinearEquiv.ofBijective _ ⟨hinj, LinearMap.injective_iff_surjective.1 hinj⟩
  refine ⟨T, L.toContinuousLinearEquiv, hT3, ?_, hyM, fun u ↦ ?_⟩
  · exact hT.congr_fderiv (ContinuousLinearMap.ext fun _ ↦ rfl)
  · refine Eq.trans ?_ (hDu u)
    simp [hD]

/-- **The third derivative of the height along a curve** through a flat critical point on the
axis, along the axis there, is that of the profile times the cube of the velocity. -/
theorem iteratedDeriv_birthHeight_comp (hμ : ContDiff ℝ ∞ μ) (s : Fin (l + 1) → ℝ) {X : ℝ}
    (hd : deriv (fun t ↦ μ (t, s)) X = 0) (h2 : deriv (deriv fun t ↦ μ (t, s)) X = 0)
    {T : ℝ → Fin (n + 1) → ℝ} (hT : ContDiffAt ℝ 3 T 0) (h0 : T 0 = Pi.single p X)
    {v : Fin (n + 1) → ℝ} (hv : deriv T 0 = v) (hax : ∀ i, i ≠ p → v i = 0) :
    iteratedDeriv 3 (fun r ↦ birthHeight p μ (T r, s)) 0 =
      v p ^ 3 * iteratedDeriv 3 (fun t ↦ μ (t, s)) X := by
  let g : (Fin (n + 1) → ℝ) → ℝ := fun τ ↦ birthHeight p μ (τ, s)
  have hg : ContDiff ℝ ∞ g := (contDiff_birthHeight hμ).comp (contDiff_id.prodMk contDiff_const)
  have hg3 : ContDiff ℝ 3 g := hg.of_le (WithTop.coe_le_coe.2 le_top)
  have hg₁ : fderiv ℝ g (T 0) = 0 := by
    have h : HasFDerivAt g ((fderiv ℝ (birthHeight p μ) (T 0, s)).comp
        (ContinuousLinearMap.inl ℝ _ _)) (T 0) :=
      ((contDiff_birthHeight hμ).differentiable (by simp) _).hasFDerivAt.comp (T 0)
        ((hasFDerivAt_id (T 0)).prodMk (hasFDerivAt_const s (T 0)))
    rw [h.fderiv]
    exact ContinuousLinearMap.ext fun w ↦
      (fderiv_birthHeight_eq_zero_iff hμ (T 0) s).2 ⟨by simp [h0], by simpa [h0] using hd⟩ w
  have hker : fderiv ℝ (fderiv ℝ g) (T 0) v = 0 := ContinuousLinearMap.ext fun w ↦ by
    have h := fderiv_fderiv_birthHeight (p := p) hμ (T 0) v w s
    rw [fderiv_clm_apply ((hg.fderiv_right (m := 1) (WithTop.coe_le_coe.2 le_top)).differentiable
      (by simp) _) (differentiableAt_const w)] at h
    simp only [fderiv_fun_const, Pi.zero_apply, ContinuousLinearMap.comp_zero, zero_add,
      ContinuousLinearMap.flip_apply] at h
    rw [h, h0, Pi.single_eq_same, h2, mul_zero, zero_add, zero_apply]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rcases eq_or_ne i p with rfl | hi
    · simp [axisSign_self]
    · simp [hax i hi]
  have hline : HasDerivAt (fun r : ℝ ↦ T 0 + r • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add (T 0)
  have h₁ := CobordismGeneral.Sites.iteratedDeriv_three_comp_curve (f := g) (c := T) (r := 0)
    hg3.contDiffAt hT hv hg₁ hker
  have h₂ := CobordismGeneral.Sites.iteratedDeriv_three_comp_curve (f := g)
    (c := fun r : ℝ ↦ T 0 + r • v) (r := 0) hg3.contDiffAt
    (contDiff_const.add (contDiff_id.smul contDiff_const)).contDiffAt hline.deriv
    (by simpa using hg₁) (by simpa using hker)
  simp only [zero_smul, add_zero] at h₂
  refine h₁.trans (h₂.symm.trans ?_)
  rw [← iteratedDeriv_birthHeight hμ X v s, ← h0]
  rfl

/-- **The data of a birth member at a critical point in a chart**, in the coordinates of the
plane: those of the profile and of the signed squares. -/
theorem exists_axis_criticalData_birth (hμ : ContDiff ℝ ∞ μ) (hheight : M.height = birthHeight p μ)
    (s : ExtSimplex l) (hS : ∀ y ∈ S, ∃ τ, coordVector (k := k) y = M.point (τ, s.1))
    {w : Mark k n} (hf : IsOrthoFrame w.2.1 f) (hc : IsFrameChart S x f c)
    (hcrit : fderiv ℝ (fun ξ ↦ (c ξ).2 (Fin.last n)) 0 = 0) (a : Fin (n + 1) → Fin (n + 1) → ℝ) :
    ∃ (X : ℝ) (L : (Fin (n + 1) → ℝ) ≃ₗ[ℝ] (Fin (n + 1) → ℝ)),
      coordVector (k := k) x = M.point (Pi.single p X, s.1) ∧
      deriv (fun t ↦ μ (t, s.1)) X = 0 ∧
      (∀ u, ∑ i, u i • coordVector (k := k) (f i) = horizontalIncl k n (M.dir s.1 (L u))) ∧
      (∀ u v, (criticalData c a).hessian u v =
        L u p * L v p * deriv (deriv fun t ↦ μ (t, s.1)) X +
          ∑ i, 2 * axisSign p i * L u i * L v i) ∧
      (deriv (deriv fun t ↦ μ (t, s.1)) X = 0 → ∀ u, (∀ i, i ≠ p → L u i = 0) →
        (criticalData c a).cubic u = L u p ^ 3 * iteratedDeriv 3 (fun t ↦ μ (t, s.1)) X) := by
  obtain ⟨T, L, hT3, hT, hyM, hDu⟩ := exists_planeCoordinates s hS hf hc
  let g : (Fin (n + 1) → ℝ) → ℝ := fun τ ↦ birthHeight p μ (τ, s.1)
  have hg : ContDiff ℝ ∞ g := (contDiff_birthHeight hμ).comp (contDiff_id.prodMk contDiff_const)
  have hg3 : ContDiff ℝ 3 g := hg.of_le (WithTop.coe_le_coe.2 le_top)
  have hheight' : (fun ξ ↦ (c ξ).2 (Fin.last n)) =ᶠ[𝓝 0] g ∘ T := hyM.mono fun ξ hξ ↦ by
    show (c ξ).2 (Fin.last n) = _
    rw [← coordVector_natAdd (k := k) (c ξ) (Fin.last n)]
    rw [show Fin.natAdd k (Fin.last n) = Fin.last (k + n) from Fin.ext rfl, hξ,
      show M.point (T ξ, s.1) (Fin.last (k + n)) = M.height (T ξ, s.1) from M.sheet_path_last _,
      hheight]
    rfl
  have hg₁ : fderiv ℝ g (T 0) = 0 := by
    refine ContinuousLinearMap.ext fun v ↦ ?_
    obtain ⟨u, rfl⟩ := L.surjective v
    have h := DFunLike.congr_fun hcrit u
    rw [hheight'.fderiv_eq, fderiv_comp 0 (hg.differentiable (by simp) _) hT.differentiableAt,
      hT.fderiv] at h
    exact h
  have hcrit' : ∀ v, fderiv ℝ (birthHeight p μ) (T 0, s.1) (v, 0) = 0 := fun v ↦ by
    have h : HasFDerivAt g ((fderiv ℝ (birthHeight p μ) (T 0, s.1)).comp
        (ContinuousLinearMap.inl ℝ _ _)) (T 0) :=
      ((contDiff_birthHeight hμ).differentiable (by simp) _).hasFDerivAt.comp (T 0)
        ((hasFDerivAt_id (T 0)).prodMk (hasFDerivAt_const s.1 (T 0)))
    simpa using DFunLike.congr_fun (h.fderiv.symm.trans hg₁) v
  obtain ⟨hax, hd⟩ := (fderiv_birthHeight_eq_zero_iff hμ (T 0) s.1).1 hcrit'
  have hslope : M.slope (T 0, s.1) = 0 :=
    (M.slope_eq_zero_iff_axis hμ hheight _ _).2 ⟨hax, hd⟩
  have hg₂ : ∀ v v', fderiv ℝ (fderiv ℝ g) (T 0) v v' =
      v p * v' p * deriv (deriv fun t ↦ μ (t, s.1)) (T 0 p) +
        ∑ i, 2 * axisSign p i * v i * v' i := fun v v' ↦ by
    rw [← fderiv_fderiv_birthHeight hμ (T 0) v v' s.1, fderiv_clm_apply
      ((hg.fderiv_right (m := 1) (WithTop.coe_le_coe.2 le_top)).differentiable (by simp) _)
      (differentiableAt_const v')]
    simp [g]
  refine ⟨T 0 p, L.toLinearEquiv, ?_, hd, fun u ↦ ?_, fun u v ↦ ?_, fun h2 u hu ↦ ?_⟩
  · rw [← hax, ← hc.apply_zero]
    exact hyM.self_of_nhds
  · refine (hDu u).trans ?_
    rw [hslope, zero_apply, zero_smul, add_zero]
    rfl
  · show fderiv ℝ (fun ξ ↦ fderiv ℝ (fun η ↦ (c η).2 (Fin.last n)) ξ v) 0 u = _
    have hev : (fun ξ ↦ fderiv ℝ (fun η ↦ (c η).2 (Fin.last n)) ξ v) =ᶠ[𝓝 0]
        fun ξ ↦ fderiv ℝ (g ∘ T) ξ v :=
      hheight'.fderiv.mono fun ξ h ↦ congrArg (fun F : (Fin (n + 1) → ℝ) →L[ℝ] ℝ ↦ F v) h
    rw [hev.fderiv_eq, fderiv_clm_apply ((((hg3.contDiffAt.comp 0 hT3).fderiv_right (m := 1)
        (by norm_num))).differentiableAt (by simp)) (differentiableAt_const v)]
    simp only [fderiv_fun_const, Pi.zero_apply, ContinuousLinearMap.comp_zero, zero_add,
      ContinuousLinearMap.flip_apply]
    rw [FramedFunctions.fderiv_fderiv_comp (hg3.contDiffAt.of_le (by norm_num))
      (hT3.of_le (by norm_num)), hT.fderiv, hg₁, hg₂]
    simp
  · show iteratedDeriv 3 (fun r : ℝ ↦ (c (r • u)).2 (Fin.last n)) 0 = _
    have htend : Tendsto (fun r : ℝ ↦ r • u) (𝓝 0) (𝓝 0) :=
      (continuous_id.smul continuous_const).tendsto' 0 0 (zero_smul ℝ u)
    have hev : (fun r : ℝ ↦ (c (r • u)).2 (Fin.last n)) =ᶠ[𝓝 0] fun r ↦ g (T (r • u)) :=
      htend.eventually hheight'
    rw [hev.iteratedDeriv_eq 3]
    have hline : HasDerivAt (fun r : ℝ ↦ r • u) u 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).smul_const u
    exact iteratedDeriv_birthHeight_comp (T := fun r ↦ T (r • u)) hμ s.1 hd h2
      (ContDiffAt.comp (g := T) (f := fun r : ℝ ↦ r • u) 0 (by simpa using hT3)
        (contDiff_id.smul contDiff_const).contDiffAt) (by simpa using hax)
      (hT.comp_hasDerivAt_of_eq 0 hline (by simp)).deriv hu

section Axis

variable {J : CriticalData (n + 1)} (L : (Fin (n + 1) → ℝ) ≃ₗ[ℝ] (Fin (n + 1) → ℝ)) {m : ℝ}
  (hH : ∀ u v, J.hessian u v = L u p * L v p * m + ∑ i, 2 * axisSign p i * L u i * L v i)

include hH

/-- A Hessian read along an axis on the pairs of equal vectors. -/
theorem hessian_self_of_axis (u : Fin (n + 1) → ℝ) :
    J.hessian u u = m * L u p ^ 2 + ∑ i, 2 * axisSign p i * L u i ^ 2 := by
  rw [hH]
  exact congrArg₂ _ (by ring) (Finset.sum_congr rfl fun i _ ↦ by ring)

/-- Up to the axis it is negative, where it is so on the axis or the axis is not moved. -/
theorem hessian_neg_of_axis {u : Fin (n + 1) → ℝ} (hu : ∀ b, p < b → L u b = 0) (hu0 : u ≠ 0)
    (hor : m < 0 ∨ L u p = 0) : J.hessian u u < 0 := by
  obtain ⟨b, hb⟩ := Function.ne_iff.1 ((map_ne_zero_iff L L.injective).2 hu0)
  have hle : ∀ i, 2 * axisSign p i * L u i ^ 2 ≤ if i < p then -(L u i ^ 2) else 0 := fun i ↦ by
    rcases lt_trichotomy i p with h | rfl | h
    · simp [axisSign, h]
      nlinarith [sq_nonneg (L u i)]
    · simp [axisSign_self]
    · simp [hu i h, h.not_gt]
  rw [hessian_self_of_axis L hH]
  have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hle i
  by_cases hp : L u p = 0
  · have hbp : b < p := by
      rcases lt_trichotomy b p with h | rfl | h
      · exact h
      · exact absurd hp hb
      · exact absurd (hu b h) hb
    have : ∑ i, (if i < p then -(L u i ^ 2) else (0 : ℝ)) < 0 :=
      Finset.sum_neg' (fun i _ ↦ by split_ifs <;> simp [sq_nonneg])
        ⟨b, Finset.mem_univ b, by simpa [hbp] using sq_pos_of_ne_zero hb⟩
    rw [hp]
    linarith
  · have : ∑ i, (if i < p then -(L u i ^ 2) else (0 : ℝ)) ≤ 0 :=
      Finset.sum_nonpos fun i _ ↦ by split_ifs <;> simp [sq_nonneg]
    have := mul_neg_of_neg_of_pos (hor.resolve_right hp) (sq_pos_of_ne_zero hp)
    linarith

/-- From the axis on it is not negative, where it is not so on the axis, and positive on the
vectors which are not zero where it is so on the axis or the axis is not moved. -/
theorem hessian_nonneg_of_axis {u : Fin (n + 1) → ℝ} (hu : ∀ b, b < p → L u b = 0)
    (hmp : 0 ≤ m * L u p ^ 2) :
    0 ≤ J.hessian u u ∧ (u ≠ 0 → (0 < m ∨ L u p = 0) → 0 < J.hessian u u) := by
  have hterm : ∀ i, 0 ≤ 2 * axisSign p i * L u i ^ 2 := fun i ↦ by
    rcases lt_trichotomy i p with h | rfl | h
    · simp [hu i h]
    · simp [axisSign_self]
    · simp [axisSign, h.not_gt, h.ne', sq_nonneg]
  have hsum := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) ↦ hterm i
  refine ⟨by rw [hessian_self_of_axis L hH]; linarith, fun hu0 hor ↦ ?_⟩
  obtain ⟨b, hb⟩ := Function.ne_iff.1 ((map_ne_zero_iff L L.injective).2 hu0)
  rw [hessian_self_of_axis L hH]
  by_cases hp : L u p = 0
  · have hbp : p < b := by
      rcases lt_trichotomy b p with h | rfl | h
      · exact absurd (hu b h) hb
      · exact absurd hp hb
      · exact h
    have : 0 < ∑ i, 2 * axisSign p i * L u i ^ 2 :=
      Finset.sum_pos' (fun i _ ↦ hterm i) ⟨b, Finset.mem_univ b, by
        simp [axisSign, hbp.not_gt, hbp.ne', sq_pos_of_ne_zero hb]⟩
    linarith
  · have := mul_pos (hor.resolve_right hp) (sq_pos_of_ne_zero hp)
    linarith

end Axis

/-- **The classes of data read along an axis**: in some coordinates the Hessian is a square of
the axis with the signed squares, and labels read the coordinates up to the axis. -/
theorem classes_of_axis {J : CriticalData (n + 1)} (hJ : J.IsRegular)
    (L : (Fin (n + 1) → ℝ) ≃ₗ[ℝ] (Fin (n + 1) → ℝ)) {m t : ℝ}
    (hH : ∀ u v, J.hessian u v = L u p * L v p * m + ∑ i, 2 * axisSign p i * L u i * L v i)
    (hC : m = 0 → ∀ u, (∀ i, i ≠ p → L u i = 0) → J.cubic u = L u p ^ 3 * t)
    (hlabel : ∀ a, a ≤ p → ∀ u, J.label a ⬝ᵥ u = L u a) :
    (m < 0 → J.IsMorse ((p : ℕ) + 1)) ∧ (0 < m → J.IsMorse p) ∧
      (m = 0 → 0 < t → J.IsBirth p) := by
  classical
  have hzero : ∀ {i : ℕ} (h : i ≤ n + 1), i ≤ (p : ℕ) + 1 → ∀ u, labelValues J h u = 0 →
      ∀ b : Fin (n + 1), (b : ℕ) < i → L u b = 0 := fun h hi u hu b hb ↦ by
    rw [← hlabel b (Fin.le_def.2 (by omega)) u]
    exact congrFun hu ⟨b, hb⟩
  -- the coordinates below an index
  let emb : ∀ i : ℕ, (Fin i → ℝ) →ₗ[ℝ] Fin (n + 1) → ℝ := fun i ↦
    L.symm.toLinearMap ∘ₗ LinearMap.pi fun b : Fin (n + 1) ↦
      if hb : (b : ℕ) < i then LinearMap.proj ⟨b, hb⟩ else 0
  have hemb : ∀ i x (b : Fin (n + 1)), i ≤ (b : ℕ) → L (emb i x) b = 0 := fun i x b hb ↦ by
    simp [emb, Nat.not_lt.2 hb]
  have hemb0 : ∀ i, i ≤ n + 1 → ∀ x, x ≠ 0 → emb i x ≠ 0 := fun i hi x hx e ↦ hx <| funext
    fun b ↦ by
      have := congrFun (congrArg L e) ⟨b, b.2.trans_le hi⟩
      simpa [emb] using this
  have hfold : ∀ u, labelValues J p.isLt.le u = 0 → ∀ b, b < p → L u b = 0 := fun u hu b hb ↦
    hzero _ (Nat.le_succ _) u hu b hb
  have hp₁ : ∀ u, labelValues J p.isLt u = 0 → ∀ b, b ≤ p → L u b = 0 := fun u hu b hb ↦
    hzero _ le_rfl u hu b (Nat.lt_succ_of_le hb)
  refine ⟨fun hneg ↦ ?_, fun hpos ↦ ?_, fun h0 h3 ↦ ?_⟩
  · refine isMorse_of_labels hJ p.isLt (f := emb _) (fun y hy ↦
      hessian_neg_of_axis L hH (fun b hb ↦ hemb _ y b (Fin.lt_def.1 hb)) (hemb0 _ p.isLt y hy)
        (Or.inl hneg))
      fun u hu hu0 ↦ ?_
    have hup := hp₁ u hu p le_rfl
    exact (hessian_nonneg_of_axis L hH (fun b hb ↦ hp₁ u hu b hb.le) (by rw [hup]; simp)).2 hu0
      (Or.inr hup)
  · exact isMorse_of_labels hJ p.isLt.le (f := emb _) (fun y hy ↦
      hessian_neg_of_axis L hH (fun b hb ↦ hemb _ y b (Fin.lt_def.1 hb).le) (hemb0 _ p.isLt.le y hy)
        (Or.inr (hemb _ y p le_rfl)))
      fun u hu hu0 ↦ (hessian_nonneg_of_axis L hH (hfold u hu) (by positivity)).2 hu0 (Or.inl hpos)
  · have he : L (L.symm (Pi.single p 1)) = Pi.single p 1 := L.apply_symm_apply _
    refine isBirth_of_labels hJ p.isLt (f := emb _) (e := L.symm (Pi.single p 1)) (fun y hy ↦
      hessian_neg_of_axis L hH (fun b hb ↦ hemb _ y b (Fin.lt_def.1 hb).le) (hemb0 _ p.isLt.le y hy)
        (Or.inr (hemb _ y p le_rfl)))
      (fun u hu ↦ (hessian_nonneg_of_axis L hH (hfold u hu) (by rw [h0]; simp)).1)
      (fun u hu hu0 ↦ ?_)
      (fun v ↦ ?_) (fun b ↦ ?_) ?_ ?_
    · exact (hessian_nonneg_of_axis L hH (fun b hb ↦ hp₁ u hu b hb.le) (by rw [h0]; simp)).2 hu0
        (Or.inr (hp₁ u hu p le_rfl))
    · rw [hH, h0, mul_zero, zero_add, he]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rcases eq_or_ne i p with rfl | hi
      · simp [axisSign_self]
      · simp [Pi.single_eq_of_ne hi]
    · have hb : (b.castLE p.isLt.le : Fin (n + 1)) < p := b.2
      rw [hlabel _ hb.le, he, Pi.single_eq_of_ne hb.ne]
    · show J.label p ⬝ᵥ _ = 1
      rw [hlabel p le_rfl, he, Pi.single_eq_same]
    · rw [hC h0 _ fun i hi ↦ by rw [he, Pi.single_eq_of_ne hi], he, Pi.single_eq_same]
      simpa using h3


/-- **The classes of the data of a birth member**: with covectors reading the coordinates up to
the axis, by the second derivative of the profile and, where it vanishes, the third. -/
theorem classes_criticalData_birth (hμ : ContDiff ℝ ∞ μ) (hheight : M.height = birthHeight p μ)
    (s : ExtSimplex l) (hS : ∀ y ∈ S, ∃ τ, coordVector (k := k) y = M.point (τ, s.1))
    {w : Mark k n} (hw : ∀ a, a ≤ p → ∀ τ, w.1 a ⬝ᵥ horizontalIncl k n (M.dir s.1 τ) = τ a)
    (hf : IsOrthoFrame w.2.1 f) (hc : IsFrameChart S x f c)
    (hcrit : fderiv ℝ (fun ξ ↦ (c ξ).2 (Fin.last n)) 0 = 0) :
    ∃ X, coordVector (k := k) x = M.point (Pi.single p X, s.1) ∧
      deriv (fun t ↦ μ (t, s.1)) X = 0 ∧
      (deriv (deriv fun t ↦ μ (t, s.1)) X < 0 →
        (criticalData c (readLabels w f)).IsMorse ((p : ℕ) + 1)) ∧
      (0 < deriv (deriv fun t ↦ μ (t, s.1)) X → (criticalData c (readLabels w f)).IsMorse p) ∧
      (deriv (deriv fun t ↦ μ (t, s.1)) X = 0 → 0 < iteratedDeriv 3 (fun t ↦ μ (t, s.1)) X →
        (criticalData c (readLabels w f)).IsBirth p) := by
  obtain ⟨X, L, hx, hd, hD, hH, hC⟩ :=
    exists_axis_criticalData_birth hμ hheight s hS hf hc hcrit (readLabels w f)
  refine ⟨X, hx, hd, classes_of_axis (Generation.isRegular_criticalData hc.contDiffAt_snd _) L hH
    hC fun b hb u ↦ ?_⟩
  rw [← hw b hb (L u), ← hD, dotProduct_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by
    simp [criticalData, readLabels, dotProduct_smul, mul_comm]

end TangleGeneral.Higher.Member
