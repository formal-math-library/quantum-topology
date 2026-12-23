import Canon.TangleGeneral.Higher.Proofs.Birth.MovedTangle

/-!
# Cuts of families pulled back along triangular isotopies

When the coordinates from the `i`th on of a pulled back point depend only on those of the point,
and determine them, points cut submersively from the `i`th coordinate on come back as such points.

## Main results

* `TangleGeneral.Generation.AmbientMove.isSubmersiveOnAt_cutProj_pullback`: the cuts come back.
-/

open Set HigherBord
open scoped ContDiff

noncomputable section

namespace TangleGeneral.Generation.AmbientMove

variable {n d l : ℕ} {K : Fin d → ℕ} (φ : AmbientMove 0 d l)

/-- A projection constant along a line through the values of a map kills its differential there. -/
theorem proj_fderiv_eq_zero_of_line {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup G] [NormedSpace ℝ G] (p : E →ₗ[ℝ] G) {f : E → E}
    {z e : E} (hf : DifferentiableAt ℝ f z) (h : ∀ t : ℝ, p (f (z + t • e)) = p (f z)) :
    p (fderiv ℝ f z e) = 0 := by
  let P : E →L[ℝ] G := p.toContinuousLinearMap
  have hl : HasLineDerivAt ℝ (fun w ↦ P (f w)) (P.comp (fderiv ℝ f z) e) z e :=
    (P.hasFDerivAt.comp z hf.hasFDerivAt).hasLineDerivAt e
  exact hl.unique ((hasDerivAt_const (0 : ℝ) (P (f z))).congr_of_eventuallyEq
    (Filter.Eventually.of_forall h))

/-- **A triangular isotopy keeps cuts**: with the coordinates from the `i`th on of moved and
unmoved points determining each other, submersivity to them comes back. -/
theorem isSubmersiveOnAt_cutProj_pullback (ρ : PBordSimplex 0 n d K l) {i : Fin d}
    (hφ : ∀ x x' : Total 0 d l, x.2.2 = x'.2.2 → ((∀ j, i ≤ j → x.2.1 j = x'.2.1 j) ↔
      ∀ j, i ≤ j → (φ.pullback x).2.1 j = (φ.pullback x').2.1 j)) {x : Total 0 d l}
    (h : IsSubmersiveOnAt (n + l) (Total.toAmbient '' ρ.M) (cutProj 0 d l i)
      (Submodule.prod ⊤ (simplexDirection l)) (φ.pullback x).toAmbient) :
    IsSubmersiveOnAt (n + l) (Total.toAmbient '' (φ.pullback ⁻¹' ρ.M)) (cutProj 0 d l i)
      (Submodule.prod ⊤ (simplexDirection l)) x.toAmbient := by
  obtain ⟨Ψ, Φ, hΨ, hΦ, hΨΦ, hΦΨ, hsimp, hval, himg⟩ := φ.exists_ambient
  have hline : ∀ (y : Total 0 d l) {e : Ambient 0 d l}, cutProj 0 d l i e = 0 → ∀ t : ℝ,
      y.toAmbient + t • e = Total.toAmbient (y.1 + t • e.1, y.2.1 + t • e.2.1, y.2.2) := by
    intro y e he t
    have he' : e.2.2 = 0 := congrArg Prod.snd he
    simp [Total.toAmbient, Prod.ext_iff, he']
  have hsuffix : ∀ (y : Total 0 d l) {e : Ambient 0 d l}, cutProj 0 d l i e = 0 → ∀ (t : ℝ) j,
      i ≤ j → (y.2.1 + t • e.2.1) j = y.2.1 j := by
    intro y e he t j hj
    have h0 : e.2.1 j = 0 := congrFun (congrArg Prod.fst he) ⟨j, hj⟩
    simp [h0]
  have hcut : ∀ y y' : Total 0 d l, y.2.2 = y'.2.2 → (∀ j, i ≤ j → y.2.1 j = y'.2.1 j) →
      cutProj 0 d l i y.toAmbient = cutProj 0 d l i y'.toAmbient :=
    fun y y' hs hj ↦ Prod.ext (funext fun j ↦ hj j.1 j.2) (congrArg Subtype.val hs)
  have hkΨ : ∀ e, cutProj 0 d l i e = 0 → cutProj 0 d l i (fderiv ℝ Ψ x.toAmbient e) = 0 := by
    intro e he
    refine proj_fderiv_eq_zero_of_line _ (hΨ.differentiable (by simp) _) fun t ↦ ?_
    rw [hline x he t, hval, hval]
    exact hcut _ _ rfl ((hφ (x.1 + t • e.1, x.2.1 + t • e.2.1, x.2.2) x rfl).1
      (hsuffix x he t))
  have hkΦ : ∀ e, cutProj 0 d l i e = 0 →
      cutProj 0 d l i (fderiv ℝ Φ (φ.pullback x).toAmbient e) = 0 := by
    intro e he
    refine proj_fderiv_eq_zero_of_line _ (hΦ.differentiable (by simp) _) fun t ↦ ?_
    let y : Total 0 d l :=
      ((φ.pullback x).1 + t • e.1, (φ.pullback x).2.1 + t • e.2.1, (φ.pullback x).2.2)
    let z := φ.invFun y.2.2 1 ((positionCoords 0 d).symm (y.1, y.2.1))
    let x' : Total 0 d l := ((positionCoords 0 d z).1, (positionCoords 0 d z).2, y.2.2)
    have hx' : φ.pullback x' = y := by
      simp [pullback, x', z, φ.right_inv]
    rw [hline (φ.pullback x) he t, ← hval x, hΦΨ,
      show ((φ.pullback x).1 + t • e.1, (φ.pullback x).2.1 + t • e.2.1, (φ.pullback x).2.2) =
        φ.pullback x' from hx'.symm, ← hval x', hΦΨ]
    refine hcut _ _ rfl ((hφ x' x rfl).2 ?_)
    rw [hx']
    exact hsuffix (φ.pullback x) he t
  have hd : ∀ v, fderiv ℝ Ψ x.toAmbient (fderiv ℝ Φ (Ψ x.toAmbient) v) = v := fun v ↦ by
    have h := fderiv_comp (Ψ x.toAmbient) ((hΨ.differentiable (by simp)) _)
      ((hΦ.differentiable (by simp)) (Ψ x.toAmbient))
    rw [hΦΨ, show Ψ ∘ Φ = id from funext hΨΦ, fderiv_id] at h
    exact (DFunLike.congr_fun h v).symm
  have hd' : ∀ v, fderiv ℝ Φ (Ψ x.toAmbient) (fderiv ℝ Ψ x.toAmbient v) = v := fun v ↦ by
    have h := fderiv_comp x.toAmbient ((hΦ.differentiable (by simp)) _)
      ((hΨ.differentiable (by simp)) x.toAmbient)
    rw [show Φ ∘ Ψ = id from funext hΦΨ, fderiv_id] at h
    exact (DFunLike.congr_fun h v).symm
  have hp : ∀ v, (fderiv ℝ Ψ x.toAmbient v).2.2 = v.2.2 := fun v ↦ by
    let π : HigherBord.Ambient 0 d l →L[ℝ] (Fin (l + 1) → ℝ) :=
      (ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)
    have h : HasFDerivAt (π ∘ Ψ) (π.comp (fderiv ℝ Ψ x.toAmbient)) x.toAmbient :=
      π.hasFDerivAt.comp x.toAmbient (hΨ.differentiable (by simp) _).hasFDerivAt
    rw [show π ∘ Ψ = π from funext hsimp] at h
    exact DFunLike.congr_fun (h.unique π.hasFDerivAt) v
  rw [himg]
  rw [← hval] at h
  obtain ⟨hxM, c, F, hc, ⟨hF, hs, W, hW, hxW, hMW⟩, hmaps, hT⟩ := h
  have hfd : fderiv ℝ (F ∘ Ψ) x.toAmbient =
      (fderiv ℝ F (Ψ x.toAmbient)).comp (fderiv ℝ Ψ x.toAmbient) :=
    fderiv_comp x.toAmbient (hF.differentiable (by simp)).differentiableAt
      (hΨ.differentiable (by simp)).differentiableAt
  refine ⟨hxM, c, F ∘ Ψ, hc, ⟨hF.comp hΨ, ?_, Ψ ⁻¹' W, hW.preimage hΨ.continuous, hxW, ?_⟩,
    fun e he ↦ ?_, fun w hw ↦ ?_⟩
  · rw [hfd]
    intro y
    obtain ⟨e, he⟩ := hs y
    exact ⟨_, by rw [ContinuousLinearMap.comp_apply, hd, he]⟩
  · rw [← Set.preimage_inter, hMW]
    rfl
  · have h' := (hmaps _ (by rwa [hfd] at he)).2
    exact ⟨trivial, show e.2.2 ∈ simplexDirection l from hp e ▸ h'⟩
  · have hw₂ : w.2 ∈ simplexDirection l := hw.2
    classical
    let e₀ : Ambient 0 d l :=
      (0, fun j ↦ if hj : i ≤ j then w.1 ⟨j, hj⟩ else 0, w.2)
    have he₀ : cutProj 0 d l i e₀ = w :=
      Prod.ext (funext fun j ↦ dif_pos j.2) rfl
    obtain ⟨f, hf, hpf⟩ := hT (cutProj 0 d l i (fderiv ℝ Ψ x.toAmbient e₀))
      ⟨trivial, show (fderiv ℝ Ψ x.toAmbient e₀).2.2 ∈ simplexDirection l from
        (hp e₀).symm ▸ hw₂⟩
    refine ⟨fderiv ℝ Φ (Ψ x.toAmbient) f, by rw [hfd, ContinuousLinearMap.comp_apply, hd, hf], ?_⟩
    have h0 := hkΦ (f - fderiv ℝ Ψ x.toAmbient e₀) (by rw [map_sub, hpf, sub_self])
    rwa [← hval, map_sub, hd', map_sub, he₀, sub_eq_zero] at h0

end TangleGeneral.Generation.AmbientMove
