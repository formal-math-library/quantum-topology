import Canon.PlanarAlgebra.AnnularTL.LowestWeight
import Canon.PlanarAlgebra.AnnularTL.Witnesses.Coloured
import Canon.Lemmas.PlanarAlgebra.Annular.Representation.InvariantOfRep

/-!
# A positive lowest weight module of weight two

A unit vector on which the rotation acts by a scalar, with nothing below it, gives a positive form
on the lowest weight module; the three-coloured vector of weight two is one.
-/

namespace AnnularTL.Witnesses

/-- A unit vector that the rotation multiplies by `ω`, with nothing below it, gives a positive
form on the lowest weight module. -/
theorem carriesPositiveForm_of_vector {δ : ℝ} (V : ShadedRep.{0} δ) {k : ℕ+} {ω : ℂ}
    (ξ : V.space (.marked k)) (hξ : ‖ξ‖ = 1)
    (hlow : ∀ z : ShadedObj, z.size < 2 * (k : ℕ) → Subsingleton (V.space z))
    (hω : V.map (ShadedDiagram.rho k) ξ = ω • ξ) :
    (Invariant.rotation k ω).CarriesPositiveForm δ := by
  let Φ : ∀ x, (ShadedDiagram (.marked k) x →₀ ℂ) →ₗ[ℂ] V.space x :=
    fun x => Finsupp.linearCombination ℂ fun D => V.map D ξ
  have hker : ∀ x, (Invariant.rotation k ω).relations x ≤ LinearMap.ker (Φ x) := by
    intro x
    refine Submodule.span_le.2 ?_
    rintro v (⟨D, D', h, rfl⟩ | ⟨D, h, rfl⟩ | ⟨D, D', h, rfl⟩)
    · exact HilbertRep.linearCombination_sub_eq_zero
        (congrArg (fun T : V.space _ →L[ℂ] V.space x => T ξ)
          (V.map_eq_of_looselyEquivalent D D' h).symm)
    · refine HilbertRep.linearCombination_single_eq_zero (b := .marked k) (ξ := ξ) ?_
      rw [V.map_eq_zero_of_throughCount_ne (x := .marked k) hlow D h.ne,
        ContinuousLinearMap.zero_apply]
    · refine HilbertRep.linearCombination_sub_smul_single (b := .marked k) (ξ := ξ) ?_
      rw [← V.map_comp_map h.symm (Diagram.comp_rotation D.1 2).2,
        ContinuousLinearMap.comp_apply, hω, map_smul]
  let Ψ : ∀ x, (Invariant.rotation k ω).LowestWeightModule x →ₗ[ℂ] V.space x :=
    fun x => ((Invariant.rotation k ω).relations x).liftQ (Φ x) (hker x)
  have hΨ : ∀ {x} (D : ShadedDiagram (Invariant.rotation k ω).base x),
      Ψ x ((Invariant.rotation k ω).classOf D) = V.map D ξ := fun {x} D => by
    show ((Invariant.rotation k ω).relations x).liftQ (Φ x) (hker x)
      (Submodule.Quotient.mk (Finsupp.single D 1)) = V.map D ξ
    exact (Submodule.liftQ_apply _ _ _).trans
      ((Finsupp.linearCombination_single ℂ (1 : ℂ) D).trans (one_smul ℂ _))
  refine ⟨fun x => ((innerₛₗ ℂ).comp (Ψ x)).compl₂ (Ψ x), ?_, fun x v => ?_, ?_⟩
  · intro x y T D D' TD T'D' hTD hT'D'
    simp only [LinearMap.compl₂_apply, LinearMap.comp_apply, innerₛₗ_apply_apply, hΨ]
    have h₁ : V.map T (V.map D ξ) = (δ : ℂ) ^ T.1.circles D.1 • V.map TD ξ := by
      have h' : V.map T (V.map D ξ) =
          (δ : ℂ) ^ T.1.circles D.1 • V.map ⟨T.1.comp D.1, T.2.comp D.2⟩ ξ :=
        DFunLike.congr_fun (V.map_comp T D (T.2.comp D.2)) ξ
      rwa [show (⟨T.1.comp D.1, T.2.comp D.2⟩ : ShadedDiagram _ y) = TD from
        Subtype.ext hTD.symm] at h'
    have h₂ : V.map (⟨T.1.adjoint, T.2.adjoint⟩ : ShadedDiagram y x) (V.map D' ξ) =
        (δ : ℂ) ^ T.1.adjoint.circles D'.1 • V.map T'D' ξ := by
      have h' : V.map (⟨T.1.adjoint, T.2.adjoint⟩ : ShadedDiagram y x) (V.map D' ξ) =
          (δ : ℂ) ^ T.1.adjoint.circles D'.1 •
            V.map ⟨T.1.adjoint.comp D'.1, T.2.adjoint.comp D'.2⟩ ξ :=
        DFunLike.congr_fun (V.map_comp _ D' (T.2.adjoint.comp D'.2)) ξ
      rwa [show (⟨T.1.adjoint.comp D'.1, T.2.adjoint.comp D'.2⟩ : ShadedDiagram _ x) = T'D' from
        Subtype.ext hT'D'.symm] at h'
    have h := V.inner_map T T.2.adjoint (V.map D ξ) (V.map D' ξ)
    rw [h₁, h₂, inner_smul_left, inner_smul_right, map_pow, Complex.conj_ofReal] at h
    exact h
  · simp only [LinearMap.compl₂_apply, LinearMap.comp_apply, innerₛₗ_apply_apply]
    exact ⟨inner_self_nonneg (𝕜 := ℂ), inner_self_im (𝕜 := ℂ) _⟩
  · simp only [LinearMap.compl₂_apply, LinearMap.comp_apply, innerₛₗ_apply_apply, hΨ]
    show inner ℂ (V.map ⟨Diagram.id _, Diagram.isShaded_id _⟩ ξ)
      (V.map ⟨Diagram.id _, Diagram.isShaded_id _⟩ ξ) = (1 : ℂ)
    rw [V.map_id]
    simp [inner_self_eq_norm_sq_to_K, hξ]

/-- The invariant `(2, -1)` carries a positive form at loop value three. -/
theorem carriesPositiveForm_two_neg_one :
    (Invariant.rotation 2 (-1)).CarriesPositiveForm ((3 : ℕ) : ℝ) := by
  let v : signTwoRep.space (.marked 2) := ⟨signVector, signVector_mem⟩
  have hv : v ≠ 0 := fun h => signVector_ne_zero (congrArg Subtype.val h)
  refine carriesPositiveForm_of_vector signTwoRep (((‖v‖⁻¹ : ℝ) : ℂ) • v) ?_
    hasLowestWeight_signTwoRep.2 ?_
  · rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
      inv_mul_cancel₀ (norm_ne_zero_iff.2 hv)]
  · rw [map_smul, map_rho_signTwoRep, smul_comm]

end AnnularTL.Witnesses
