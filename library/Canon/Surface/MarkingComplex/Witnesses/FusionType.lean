/-
The type of the standard four-holed sphere.
-/
import Canon.Surface.LegoGraph.Witnesses.FusionMove
import Canon.Lemmas.Skein.DiscHolesType
import Canon.Lemmas.Surface.InteriorType
import Canon.Lemmas.Surface.DiscType

/-!
# The type of the standard four-holed sphere

The open disc with three round holes on which the standard fusion takes place has type
`(0, 0, 4)`, so it is a place of moves in the complex of markings.
-/

open scoped Manifold
open Metric Set

noncomputable section

namespace Surface.FusionWitness

/-- The open four-holed sphere has type `(0, 0, 4)`. -/
theorem isOfType_sphere4Interior :
    IsOfType (lift '' sphere4.inner : Set Sphere4) 0 0 4 := by
  have hc : Skein.IsHoleConfiguration (![-(1 / 2), 0, 1 / 2] : Fin 3 → ℂ)
      (fun _ => (1 / 8 : ℝ)) := by
    refine ⟨fun i => ⟨by norm_num, closedBall_subset_ball' ?_⟩, fun i j hij => ?_⟩
    · fin_cases i <;> norm_num [dist_eq_norm]
    · refine closedBall_disjoint_closedBall ?_
      fin_cases i <;> fin_cases j <;> first
        | exact absurd rfl hij
        | norm_num [dist_eq_norm]
  have himg : Homeomorph.mulLeft₀ (4 : ℂ) (by norm_num) ''
      Skein.discWithHoles (![-(1 / 2), 0, 1 / 2] : Fin 3 → ℂ) (fun _ => (1 / 8 : ℝ)) =
        sphere4.carrier := by
    ext z
    obtain ⟨w, rfl⟩ := (Homeomorph.mulLeft₀ (4 : ℂ) (by norm_num)).surjective z
    rw [(Homeomorph.mulLeft₀ (4 : ℂ) (by norm_num)).injective.mem_set_image, carrier_eq]
    have h2 : ∀ a : ℂ, dist (4 * w) (4 * a) = 4 * dist w a := fun a => by
      rw [dist_eq_norm, dist_eq_norm, ← mul_sub, norm_mul, Complex.norm_ofNat]
    have h3 := h2 (-(1 / 2))
    have h4 := h2 (1 / 2)
    have h5 := h2 0
    norm_num at h3 h4 h5
    rw [Homeomorph.coe_mulLeft₀]
    norm_num at h3 h4 h5 ⊢
    simp [Skein.discWithHoles, Planar.holedDisc, Planar.fourHoles, Fin.forall_fin_succ]
    rw [h3, h4]
    norm_num
    grind
  refine (((Skein.isOfType_discWithHoles hc).of_homeomorph
    (((Homeomorph.mulLeft₀ (4 : ℂ) (by norm_num)).image _).trans
      (Homeomorph.setCongr himg))).interior (𝓡∂ 2) finrank_euclideanSpace_fin).of_homeomorph
        (Homeomorph.setCongr ?_)
  rw [lift_image sphere4.inner_subset_carrier, ← ModelWithCorners.compl_boundary,
    boundary_eq]
  ext p
  simp

end Surface.FusionWitness
