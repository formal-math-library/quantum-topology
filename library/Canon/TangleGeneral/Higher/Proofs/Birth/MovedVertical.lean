import Canon.Lemmas.Bordism.Higher.TangentPreimage
import Canon.TangleGeneral.Generation.Proofs.TurnCells.AmbientMove

/-!
# Vertical vectors of families pulled back along isotopies

An isotopy of the positions is a diffeomorphism of the ambient space over the simplex.  So each
vertical vector of a family at a pulled back point is the image of one of the family pulled back,
by the differential of the map of the positions at the parameter.

## Main results

* `TangleGeneral.Generation.AmbientMove.exists_mem_verticalSpace_pullback`: vectors come back.
-/

open Set HigherBord
open scoped ContDiff

noncomputable section

namespace TangleGeneral.Generation.AmbientMove

variable {n d l : ℕ} {K : Fin d → ℕ} (φ : AmbientMove 0 d l)

/-- **Vertical vectors come back** along the differential of the moved positions. -/
theorem exists_mem_verticalSpace_pullback (ρ : PBordSimplex 0 n d K l) {x : Total 0 d l}
    (hx : φ.pullback x ∈ ρ.M) {G : (Fin d → ℝ) → Fin d → ℝ} (hG : DifferentiableAt ℝ G x.2.1)
    (hGφ : ∀ y, (φ.pullback (x.1, y, x.2.2)).2.1 = G y)
    {u : (Fin 0 → ℝ) × (Fin d → ℝ)} (hu : u ∈ verticalSpace ρ.M (φ.pullback x)) :
    ∃ v ∈ verticalSpace (φ.pullback ⁻¹' ρ.M) x, fderiv ℝ G x.2.1 v.2 = u.2 := by
  obtain ⟨Ψ, Φ, hΨ, hΦ, hΨΦ, hΦΨ, hsimp, hval, himg⟩ := φ.exists_ambient
  have hd : ∀ v, fderiv ℝ Ψ x.toAmbient (fderiv ℝ Φ (Ψ x.toAmbient) v) = v := fun v ↦ by
    have h := fderiv_comp (Ψ x.toAmbient) ((hΨ.differentiable (by simp)) _)
      ((hΦ.differentiable (by simp)) (Ψ x.toAmbient))
    rw [hΦΨ, show Ψ ∘ Φ = id from funext hΨΦ, fderiv_id] at h
    exact (DFunLike.congr_fun h v).symm
  have hp : ∀ v, (fderiv ℝ Ψ x.toAmbient v).2.2 = v.2.2 := fun v ↦ by
    let π : HigherBord.Ambient 0 d l →L[ℝ] (Fin (l + 1) → ℝ) :=
      (ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)
    have h : HasFDerivAt (π ∘ Ψ) (π.comp (fderiv ℝ Ψ x.toAmbient)) x.toAmbient :=
      π.hasFDerivAt.comp x.toAmbient (hΨ.differentiable (by simp) _).hasFDerivAt
    rw [show π ∘ Ψ = π from funext hsimp] at h
    exact DFunLike.congr_fun (h.unique π.hasFDerivAt) v
  obtain ⟨e, he⟩ : ∃ e, fderiv ℝ Ψ x.toAmbient e = (u.1, u.2, 0) := ⟨_, hd _⟩
  have he0 : e.2.2 = 0 := by rw [← hp e, he]
  have hee : ((e.1, e.2.1, (0 : Fin (l + 1) → ℝ)) : HigherBord.Ambient 0 d l) = e := by
    rw [← he0]
  have hmem : Ψ x.toAmbient ∈ Total.toAmbient '' ρ.M := by
    rw [hval]
    exact mem_image_of_mem _ hx
  obtain ⟨-, c, F, -, hF, -⟩ := ρ.submersion _ hx
  rw [← hval] at hF
  have htr : LinearMap.range (fderiv ℝ Ψ x.toAmbient :
      HigherBord.Ambient 0 d l →ₗ[ℝ] HigherBord.Ambient 0 d l) ⊔
        tangentSpace (Total.toAmbient '' ρ.M) (Ψ x.toAmbient) = ⊤ :=
    eq_top_iff.2 fun y _ ↦ Submodule.mem_sup_left ⟨_, hd y⟩
  refine ⟨(e.1, e.2.1), ?_, ?_⟩
  · rw [verticalSpace, Submodule.mem_comap, himg,
      tangentSpace_preimage_of_transverse hΨ hmem hF htr, Submodule.mem_comap, hval]
    show fderiv ℝ Ψ x.toAmbient (e.1, e.2.1, 0) ∈ _
    rw [hee, he]
    exact hu
  · let π : HigherBord.Ambient 0 d l →L[ℝ] (Fin d → ℝ) :=
      (ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)
    have hl : HasLineDerivAt ℝ (π ∘ Ψ) u.2 x.toAmbient e := by
      have h := (π.hasFDerivAt.comp x.toAmbient
        (hΨ.differentiable (by simp) x.toAmbient).hasFDerivAt).hasLineDerivAt e
      simpa [π, he] using h
    have hline : HasLineDerivAt ℝ G (fderiv ℝ G x.2.1 e.2.1) x.2.1 e.2.1 :=
      hG.hasFDerivAt.hasLineDerivAt _
    refine HasDerivAt.unique hline
      (HasDerivAt.congr_of_eventuallyEq hl (Filter.Eventually.of_forall fun t ↦ ?_))
    show G (x.2.1 + t • e.2.1) = (Ψ (x.toAmbient + t • e)).2.1
    have h1 : x.toAmbient + t • e = Total.toAmbient (x.1, x.2.1 + t • e.2.1, x.2.2) := by
      refine Prod.ext (Subsingleton.elim _ _) (Prod.ext rfl ?_)
      simp [Total.toAmbient, he0]
    rw [h1, hval, ← hGφ]
    rfl

end TangleGeneral.Generation.AmbientMove
