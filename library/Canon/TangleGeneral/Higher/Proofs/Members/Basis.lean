import Canon.Lemmas.Matrix.DetPosConnected
import Canon.TangleGeneral.Higher.Proofs.Members.Frame
import Canon.TangleGeneral.Higher.Proofs.Morse.BirthMember

/-!
# Members in another basis of a plane

When at one parameter the member is another one read in another basis of its plane, the
differentials and the horizontal points correspond.  Placement asks about one parameter at a time,
so a member is placed when at every parameter it is a placed member in some basis.

## Main results

* `TangleGeneral.Higher.Member.slope_basis`: the differential of the height in another basis.
* `TangleGeneral.Higher.Member.isPlaced_sheet_of_bases`: placement from one parameter at a time.
* `TangleGeneral.Higher.Member.exists_basis`: members in a basis of positive determinant exist.
-/

open HigherBord Function
open scoped ContDiff

noncomputable section

namespace TangleGeneral.Higher.Member

variable {k n l : ℕ} {M M' : Member k n l} {A : (Fin (n + 1) → ℝ) →L[ℝ] (Fin (n + 1) → ℝ)}
  {s : ExtSimplex l} (h : ∀ τ, M.sheet.path (A τ, s.1) = M'.sheet.path (τ, s.1))

include h

/-- The differentials of the sheets correspond. -/
theorem fderiv_sheet_path_basis (τ v : Fin (n + 1) → ℝ) :
    fderiv ℝ M.sheet.path (A τ, s.1) (A v, 0) = fderiv ℝ M'.sheet.path (τ, s.1) (v, 0) := by
  have h₁ : HasFDerivAt (fun τ ↦ M.sheet.path (A τ, s.1))
      ((fderiv ℝ M.sheet.path (A τ, s.1)).comp (A.prod 0)) τ :=
    (M.sheet.smooth_path.differentiable (by simp) _).hasFDerivAt.comp τ
      (A.hasFDerivAt.prodMk (hasFDerivAt_const s.1 τ))
  have h₂ : HasFDerivAt (fun τ ↦ M'.sheet.path (τ, s.1))
      ((fderiv ℝ M'.sheet.path (τ, s.1)).comp
        ((ContinuousLinearMap.id ℝ (Fin (n + 1) → ℝ)).prod 0)) τ :=
    (M'.sheet.smooth_path.differentiable (by simp) _).hasFDerivAt.comp τ
      ((hasFDerivAt_id τ).prodMk (hasFDerivAt_const s.1 τ))
  exact DFunLike.congr_fun ((funext h ▸ h₁).unique h₂) v

/-- The horizontal coordinates correspond. -/
theorem dir_basis (τ : Fin (n + 1) → ℝ) : M.dir s.1 (A τ) = M'.dir s.1 τ :=
  funext fun i ↦ by
    rw [← M.sheet_path_castSucc (A τ, s.1) i, h, M'.sheet_path_castSucc]

/-- The heights correspond. -/
theorem height_basis (τ : Fin (n + 1) → ℝ) : M.height (A τ, s.1) = M'.height (τ, s.1) := by
  rw [← M.sheet_path_last, h, M'.sheet_path_last]

/-- **The differentials of the heights correspond.** -/
theorem slope_basis (τ v : Fin (n + 1) → ℝ) :
    M.slope (A τ, s.1) (A v) = M'.slope (τ, s.1) v := by
  have e := congrFun (fderiv_sheet_path_basis h τ v) (Fin.last (k + n))
  simpa [fderiv_sheet_path, horizontalIncl, lastUnit] using e

/-- The horizontal points correspond when the basis is one of the whole plane. -/
theorem slope_basis_eq_zero_iff (hA : Surjective A) (τ : Fin (n + 1) → ℝ) :
    M.slope (A τ, s.1) = 0 ↔ M'.slope (τ, s.1) = 0 := by
  refine ⟨fun e ↦ ContinuousLinearMap.ext fun v ↦ ?_, fun e ↦ ContinuousLinearMap.ext fun w ↦ ?_⟩
  · rw [← slope_basis h, e]
    rfl
  · obtain ⟨v, rfl⟩ := hA w
    rw [slope_basis h, e]
    rfl

omit h in
/-- **A member is placed when at every parameter it is a placed member in some basis.** -/
theorem isPlaced_sheet_of_bases {kk : Fin (k + (n + 1)) → ℕ} {I : ∀ i, IntSimplex (kk i) l}
    (hM : ∀ s : ExtSimplex l, ∃ (M' : Member k n l) (A : (Fin (n + 1) → ℝ) →L[ℝ]
      (Fin (n + 1) → ℝ)), Surjective A ∧ (∀ τ, M.sheet.path (A τ, s.1) = M'.sheet.path (τ, s.1)) ∧
        M'.sheet.IsPlaced I) :
    M.sheet.IsPlaced I := by
  intro τ s hbox i j h₁ h₂ w
  obtain ⟨M', A, hA, h, hM'⟩ := hM s
  obtain ⟨τ, rfl⟩ := hA τ
  rw [h] at hbox h₁ h₂
  obtain ⟨v, hv⟩ := hM' τ s hbox i j h₁ h₂ w
  exact ⟨A v, (funext fun r : {r : Fin (k + (n + 1)) // i ≤ r} ↦
    congrFun (fderiv_sheet_path_basis h τ v) r.1).trans hv⟩

omit h in
/-- **At a parameter a member is read in every basis of positive determinant**, with the constant
plane there and any height which corresponds at that parameter. -/
theorem exists_basis (M : Member k n l) (s : ExtSimplex l)
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (hA : 0 < A.det)
    (height : (Fin (n + 1) → ℝ) × (Fin (l + 1) → ℝ) → ℝ) (hheight : ContDiff ℝ ∞ height)
    (hh : ∀ τ, M.height (A.toLin' τ, s.1) = height (τ, s.1)) :
    ∃ M' : Member k n l, M'.height = height ∧
      (∀ σ τ, M'.dir σ τ = M.dir s.1 (A.toLin' τ)) ∧
      ∀ τ, M.sheet.path (A.toLin' τ, s.1) = M'.sheet.path (τ, s.1) := by
  obtain ⟨γ, hγ⟩ := Matrix.joinedIn_detPos_one (A := A) hA
  let L : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ →ₗ[ℝ]
      (Fin (n + 1) → ℝ) →L[ℝ] (Fin (n + 1) → ℝ) :=
    LinearMap.toContinuousLinearMap.toLinearMap.comp Matrix.toLin'.toLinearMap
  let turn : C(ExtSimplex l × unitInterval,
      (Fin (n + 1) → ℝ) →L[ℝ] (Fin (k + (n + 1)) → ℝ)) :=
    ⟨fun q ↦ (M.turn (s, q.2)).comp (L (γ q.2)),
      (M.continuous_turn.comp (continuous_const.prodMk continuous_snd)).clm_comp
        (L.continuous_of_finiteDimensional.comp (γ.continuous.comp continuous_snd))⟩
  have hinj : ∀ q, Function.Injective (turn q) := fun q ↦
    (M.injective_turn _).comp (Matrix.mulVec_injective_iff_isUnit.2
      ((Matrix.isUnit_iff_isUnit_det _).2 (ne_of_gt (hγ q.2)).isUnit))
  refine ⟨ofFrame (fun _ ↦ (M.dir s.1).comp (L A)) contDiff_const height hheight turn hinj
    (fun q ↦ ?_) (fun q ↦ ?_), rfl, fun _ _ ↦ rfl, fun τ ↦ ?_⟩
  · show (M.turn (s, 0)).comp (L (γ 0)) = _
    rw [M.turn_zero, γ.source]
    rfl
  · show (M.turn (s, 1)).comp (L (γ 1)) = _
    rw [M.turn_one, γ.target]
    ext v
    simp [L]
  · show horizontalIncl k n (M.dir s.1 (A.toLin' τ)) +
        M.height (A.toLin' τ, s.1) • lastUnit k n =
      horizontalIncl k n (M.dir s.1 (A.toLin' τ)) + height (τ, s.1) • lastUnit k n
    rw [hh]

end TangleGeneral.Higher.Member
