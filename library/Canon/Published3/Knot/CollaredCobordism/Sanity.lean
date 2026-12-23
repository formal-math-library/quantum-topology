/-
Tests of collared link cobordisms.
-/
import Canon.Published3.Knot.CollaredCobordism
import Canon.Knot.CobordismCylinder
import Canon.Knot.Cobordism.Sanity
import Canon.Lemmas.Links3.Knot.SurfaceOfCobordism
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Tests of `Published3.IsCollared`

* The surface of every link cobordism in the sense of `Knot.LinkCobordism` is collared.
* Examples: the product of a link with the interval, the birth of a circle.
* Non-examples: the product over the round unknot, moved sideways just above the lower end or just
  below the upper end.
-/

namespace Published3

namespace IsCollaredSanity

open scoped Manifold ContDiff

variable {n n₀ n₁ : ℕ}
  {L₀ : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n₀}
  {L₁ : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n₁}

/-- Property. The surface of every link cobordism in the sense of `Knot.LinkCobordism` is
collared. -/
theorem isCollared_of_linkCobordism (C : Knot.LinkCobordism L₀ L₁)
    (S : Knot.SurfaceInFourSpace L₀ L₁) (h : S.surface = C.surface) : IsCollared S := by
  obtain ⟨ε, hε, hb⟩ := C.bottom'
  obtain ⟨δ, hδ, ht⟩ := C.top'
  have h1 : min (min (ε / 2) (δ / 2)) 1 ≤ ε / 2 := (min_le_left _ _).trans (min_le_left _ _)
  have h2 : min (min (ε / 2) (δ / 2)) 1 ≤ δ / 2 := (min_le_left _ _).trans (min_le_right _ _)
  have h3 : min (min (ε / 2) (δ / 2)) 1 ≤ 1 := min_le_right _ _
  refine ⟨min (min (ε / 2) (δ / 2)) 1, by positivity, fun t ht' x => ?_, fun t ht' x => ?_⟩
  · rw [h, ← (hb t (by linarith [ht'.2])).1 x]
    exact ⟨fun hx => hx.1, fun hx => ⟨hx, ht'.1, by linarith [ht'.2]⟩⟩
  · rw [h, ← (ht t (by linarith [ht'.1])).1 x]
    exact ⟨fun hx => hx.1, fun hx => ⟨hx, by linarith [ht'.1], ht'.2⟩⟩

/-- Example. The product of a link with the interval is collared. -/
theorem exists_product
    (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n) :
    ∃ S : Knot.SurfaceInFourSpace L L, S.surface = L.carrier ×ˢ Set.Icc (0 : ℝ) 1 ∧ IsCollared S := by
  obtain ⟨S, hS, -⟩ := SurfaceOfCobordism.exists_surface (Knot.LinkCobordism.cylinder L)
  exact ⟨S, hS, isCollared_of_linkCobordism _ S hS⟩

/-- Example. The birth of a circle, a disc that ends in the round unknot at the height `1` and has
no point below the height `1 / 2`, is collared. -/
theorem exists_birth :
    ∃ S : Knot.SurfaceInFourSpace (Knot.unlink 0) Knot.unknot,
      (∀ x t, t < 1 / 2 → (x, t) ∉ S.surface) ∧ (0, (1 / 2 : ℝ)) ∈ S.surface ∧ IsCollared S := by
  obtain ⟨C, h1, h2, -⟩ := Knot.exists_birth
  obtain ⟨S, hS, -⟩ := SurfaceOfCobordism.exists_surface C
  exact ⟨S, fun x t ht => hS ▸ h1 x t ht, hS ▸ (h2 0).2 rfl, isCollared_of_linkCobordism _ S hS⟩

/-- Non-example. The product over the round unknot, moved by `β t • e` at the height `t`, is not
collared if `β` is not zero at heights arbitrarily close to `0`. -/
theorem not_isCollared_of_bottom (S : Knot.SurfaceInFourSpace Knot.unknot Knot.unknot) (β : ℝ → ℝ)
    (e : EuclideanSpace ℝ (Fin 3)) (he : e ≠ 0)
    (hS : ∀ x t, (x + β t • e, t) ∈ S.surface ↔ x ∈ Knot.unknot.carrier ∧ 0 ≤ t ∧ t ≤ 1)
    (hβ : ∀ ε > 0, ∃ t, 0 ≤ t ∧ t ≤ ε ∧ t ≤ 1 ∧ β t ≠ 0) : ¬ IsCollared S := by
  rintro ⟨ε, hε, hb, -⟩
  obtain ⟨t, h0, hε, h1, ht⟩ := hβ ε hε
  obtain ⟨x, hx, hx'⟩ := Knot.unknot.exists_add_notMem_carrier (e := β t • e) (smul_ne_zero ht he)
  exact hx' ((hb t ⟨h0, hε⟩ _).1 ((hS x t).2 ⟨hx, h0, h1⟩))

/-- Non-example. The product over the round unknot, moved by `β t • e` at the height `t`, is not
collared if `β` is not zero at heights arbitrarily close to `1`. -/
theorem not_isCollared_of_top (S : Knot.SurfaceInFourSpace Knot.unknot Knot.unknot) (β : ℝ → ℝ)
    (e : EuclideanSpace ℝ (Fin 3)) (he : e ≠ 0)
    (hS : ∀ x t, (x + β t • e, t) ∈ S.surface ↔ x ∈ Knot.unknot.carrier ∧ 0 ≤ t ∧ t ≤ 1)
    (hβ : ∀ ε > 0, ∃ t, t ≤ 1 ∧ 1 - ε ≤ t ∧ 0 ≤ t ∧ β t ≠ 0) : ¬ IsCollared S := by
  rintro ⟨ε, hε, -, hb⟩
  obtain ⟨t, h1, hε, h0, ht⟩ := hβ ε hε
  obtain ⟨x, hx, hx'⟩ := Knot.unknot.exists_add_notMem_carrier (e := β t • e) (smul_ne_zero ht he)
  exact hx' ((hb t ⟨hε, h1⟩ _).1 ((hS x t).2 ⟨hx, h0, h1⟩))

/-- Non-example. There is a link cobordism from the round unknot to itself that is not collared. -/
theorem exists_not_isCollared :
    ∃ S : Knot.SurfaceInFourSpace Knot.unknot Knot.unknot, ¬ IsCollared S := by
  obtain ⟨e, he⟩ := exists_ne (0 : EuclideanSpace ℝ (Fin 3))
  obtain ⟨S, hS⟩ := SurfaceOfCobordism.exists_surface_moved (Knot.LinkCobordism.cylinder Knot.unknot)
    (fun t => t * (1 - t)) (by fun_prop) (by simp) (by simp) e
  refine ⟨S, not_isCollared_of_bottom S _ e he hS fun ε hε => ⟨min ε (1 / 2), by positivity,
    min_le_left _ _, (min_le_right _ _).trans (by norm_num), ?_⟩⟩
  have h1 : min ε (1 / 2) ≤ 1 / 2 := min_le_right _ _
  have h2 : 0 < min ε (1 / 2) := by positivity
  exact (mul_pos h2 (by linarith)).ne'

end IsCollaredSanity

end Published3
