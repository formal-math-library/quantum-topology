/-
The Seifert fibration of a manifold put together from a circle bundle and solid tori.
-/
import Canon.Lemmas.Links3.Seifert.PresentationTubes

/-!
# The fibration of a Seifert manifold by the orbits of its circle action

## Main definitions

* `Published3.SeifertPresentation.fibration P hβ`: the Seifert fibration whose fibres are the
  orbits of the circle action.
-/

open scoped Manifold

namespace Published3.SeifertPresentation

open Manifold3

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) 1 M] {o : Manifold.Orientation (𝓡 3) M} {n : ℕ} {α β : Fin (n + 2) → ℤ}

/-- The **Seifert fibration** of a manifold with a presentation over the sphere in which no `β_i`
is `0`: its fibres are the orbits of the circle action, that is the circles of the circle bundle
and, in the `i`-th solid torus, the core, a fibre of multiplicity `|β_i|`, and the curves that wind
around it.

See more: clay-rolfsen-ordered-groups p.74 ; afw-3-manifold-groups p.24
Convention: over the sphere, with integers `β_i ≠ 0` of either sign as multiplicities. -/
noncomputable def fibration (P : SeifertPresentation o α β) (hβ : ∀ i, β i ≠ 0) :
    SeifertFibration M where
  isOrientableManifold := (P.exists_fibres_eq_orbitRel hβ).choose.isOrientableManifold
  fibres :=
    letI := P.circleAction
    MulAction.orbitRel Circle M
  isCircle := by
    obtain ⟨S, hS⟩ := P.exists_fibres_eq_orbitRel hβ
    exact hS ▸ S.isCircle
  exists_fibredSolidTorus := by
    obtain ⟨S, hS⟩ := P.exists_fibres_eq_orbitRel hβ
    exact hS ▸ S.exists_fibredSolidTorus

end Published3.SeifertPresentation
