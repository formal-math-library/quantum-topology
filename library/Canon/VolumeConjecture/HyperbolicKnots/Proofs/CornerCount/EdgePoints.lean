import Canon.VolumeConjecture.HyperbolicKnots.Proofs.CornerCount.CuspCoordinate
import Canon.VolumeConjecture.HyperbolicKnots.Proofs.RepresentationVolume.FaceGluing
import Mathlib.Algebra.Group.Action.Option

/-!
# Points on the edges of glued ideal tetrahedra

Let the triangles of ideal tetrahedra be glued in pairs by the group of an oriented hyperbolic
manifold of finite volume.  Then the edges carry points of hyperbolic space that the gluing
respects, unless an element of the group other than the identity fixes both ends of an edge.  This
does not happen if one end is a parabolic fixed point.

## Main results

* `KashaevVolumeConjecture.CornerCount.exists_edgePoints`
* `KashaevVolumeConjecture.CornerCount.exists_edgePoints_of_axis`: octahedra cut along an axis.
-/

noncomputable section

open Hyperbolic Hyperbolic.CompleteStructure
open scoped MatrixGroups OnePoint

namespace KashaevVolumeConjecture.CornerCount

variable {X : Type*} [TopologicalSpace X] {S : CompleteStructure X}

/-- **Points on the edges that the gluing respects.** -/
theorem exists_edgePoints (hΓ : S.IsOriented) {ι : Type*} {pair : ι × Fin 4 → ι × Fin 4}
    {x : ι → Fin 4 → OnePoint ℂ} :
    letI := infinityAction hΓ
    (∀ f, ∃ γ : S.Γ,
      (∀ j, γ • x f.1 (f.2.succAbove j) = x (pair f).1 ((pair f).2.succAbove j)) ∧
      (γ = 1 ∨ ∀ i j, i < j → ∀ δ : S.Γ, δ • x f.1 (f.2.succAbove i) = x f.1 (f.2.succAbove i) →
        δ • x f.1 (f.2.succAbove j) = x f.1 (f.2.succAbove j) → δ = 1)) →
    ∃ y : ι → Fin 4 → Fin 4 → UpperHalfSpace, ∀ f, ∃ γ : S.Γ, GluesFace γ x y f (pair f) := by
  let _ := infinityAction hΓ
  intro hglue
  let o : UpperHalfSpace := UpperHalfSpace.mk 0 1 one_pos
  obtain ⟨η, hη, hη'⟩ := EquivariantChain.exists_equivariant_section (G := S.Γ)
    (X := OnePoint ℂ × OnePoint ℂ) (Y := Option UpperHalfSpace)
    (fun p y => (∀ γ : S.Γ, γ • p = p → γ = 1) → y ≠ none)
    (fun γ p y h hp => by
      have h1 := h fun δ hδ => by
        have h2 := hp (γ * δ * γ⁻¹) (by rw [mul_smul, inv_smul_smul, mul_smul, hδ])
        rwa [mul_inv_eq_one, mul_eq_left] at h2
      obtain ⟨z, rfl⟩ := Option.ne_none_iff_exists'.1 h1
      simp)
    (fun p => by
      by_cases hp : ∀ γ : S.Γ, γ • p = p → γ = 1
      · exact ⟨some o, fun _ => by simp, fun γ hγ => by rw [hp γ hγ, one_smul]⟩
      · exact ⟨none, fun h => (hp h).elim, fun γ _ => rfl⟩)
  refine ⟨fun t i j => (η (x t i, x t j)).getD o, fun f => ?_⟩
  obtain ⟨γ, hγ, hf⟩ := hglue f
  refine ⟨γ, hγ, fun i j hij => ?_⟩
  have h1 := hη γ (x f.1 (f.2.succAbove i), x f.1 (f.2.succAbove j))
  rw [Prod.smul_mk, hγ, hγ] at h1
  rcases hf with rfl | hf
  · rw [one_smul] at h1
    simp only [h1, one_smul]
  · obtain ⟨z, hz⟩ := Option.ne_none_iff_exists'.1 (hη' (x f.1 (f.2.succAbove i),
      x f.1 (f.2.succAbove j)) fun δ hδ => hf i j hij δ (congrArg Prod.fst hδ)
        (congrArg Prod.snd hδ))
    simp only [h1, hz, Option.smul_some, Option.getD_some]

variable {k : ℕ} {m l : Fin k → S.Γ} {g : Fin k → SL(2, ℂ)} {a b : Fin k → ℂ}

/-- **Points on the edges of tetrahedra round axes**: the triangles at an axis are glued by the
identity, and the vertices off the axis are parabolic fixed points different from the others. -/
theorem exists_edgePoints_of_axis (hΓ : S.IsOriented) (h : S.IsCuspCoordinates m l g a b)
    {ι : Type*} {pair : ι × Fin 4 → ι × Fin 4} {x : ι → Fin 4 → OnePoint ℂ}
    (hx : ∀ t i j, i < j → 2 ≤ j → IsParabolicFixedPoint S.Γ (x t j) ∧ x t i ≠ x t j) :
    letI := infinityAction hΓ
    (∀ f, ∃ γ : S.Γ, (2 ≤ f.2 → γ = 1) ∧
      ∀ j, γ • x f.1 (f.2.succAbove j) = x (pair f).1 ((pair f).2.succAbove j)) →
    ∃ y : ι → Fin 4 → Fin 4 → UpperHalfSpace, ∀ f, ∃ γ : S.Γ, GluesFace γ x y f (pair f) := by
  let _ := infinityAction hΓ
  intro hglue
  refine exists_edgePoints hΓ fun f => ?_
  obtain ⟨γ, hγ1, hγ⟩ := hglue f
  refine ⟨γ, hγ, (le_or_gt 2 f.2).imp hγ1 fun hf i j hij δ hi hj => ?_⟩
  have h2 : ∀ (u : Fin 4) (i j : Fin 3), u < 2 → i < j → 2 ≤ u.succAbove j := by decide
  obtain ⟨hpar, hne⟩ := hx f.1 _ _ (f.2.strictMono_succAbove hij) (h2 _ i j hf hij)
  exact eq_one_of_smul_eq hΓ h hpar hne hj hi

end KashaevVolumeConjecture.CornerCount

end
