import Canon.Other.Proofs.Lemmas.TQFT.BHMV.FusionCount
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.SpineEuler

/-!
# The number of colourings of a spine

The even admissible colourings of a spine of a handlebody are as many as the multiplicities of
the vacuum in rows of petals add up to: in genus one the colours of a circle, otherwise by the
count for connected trivalent graphs.

## Main results

* `Canon.EmbeddedTrivalentGraph.card_evenColourings_of_retract`
-/

noncomputable section

open Finset
open scoped Manifold
open Canon.TL (petalMultiplicity)

namespace Canon.EmbeddedTrivalentGraph

open EvenFusion

/-- A spine has as many even colourings as the vacuum multiplicities of rows of petals add up
to. -/
theorem card_evenColourings_of_retract {g m : ℕ} (hg : 1 ≤ g) (hm : 1 ≤ m)
    (Γ : EmbeddedTrivalentGraph ↥(standardHandlebodyUnion [g]))
    (hΓ : IsDeformationRetract Γ.carrier) :
    Nat.card {σ : Fin Γ.numEdges → ℕ // Γ.IsEvenAdmissibleColouring (2 * m + 1) σ} =
      ∑ a : Fin g → Fin m, petalMultiplicity (2 * m - 1) (fun j => (a j : ℕ)) 0 := by
  rcases Nat.lt_or_ge g 2 with h | h
  · obtain rfl : g = 1 := by omega
    obtain ⟨hV, hE⟩ := Γ.numVertices_eq_zero_and_numEdges_eq_one hΓ
    have hq := Complex.isPrimitiveRoot_exp (2 * m + 1) (by omega)
    have hN : ((2 * m + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    have hsum :
        (∑ a : Fin 1 → Fin m, petalMultiplicity (2 * m - 1) (fun j => (a j : ℕ)) 0) = m := by
      refine Nat.cast_injective (R := ℂ) ?_
      have hsum := sum_petalMultiplicity (g := 1) (γ := 0) hq hN (by omega)
      rw [Nat.cast_sum, hsum, mul_sum]
      refine (sum_congr rfl fun l hl => ?_).trans (by simp : ∑ _l ∈ range m, (1 : ℂ) = m)
      have h0 := kernel_zero_ne hq (mem_range.1 hl)
      field_simp
    rw [hsum]
    let e₀ : Fin Γ.numEdges := ⟨0, by omega⟩
    have he : ∀ e, e = e₀ := fun e => Fin.ext (by simp only [e₀]; omega)
    let f : {σ : Fin Γ.numEdges → ℕ // Γ.IsEvenAdmissibleColouring (2 * m + 1) σ} ≃ Fin m :=
      { toFun := fun σ => ⟨σ.1 e₀ / 2, by have := (σ.2.2.1 e₀).2; omega⟩
        invFun := fun k => ⟨fun _ => 2 * k, ⟨by omega, odd_two_mul_add_one m⟩,
          fun _ => ⟨even_two_mul _, show 2 * (k : ℕ) ≤ 2 * m + 1 - 2 by have := k.2; omega⟩,
          fun v => absurd v.2 (by omega)⟩
        left_inv := fun σ => Subtype.ext (funext fun e => by
          obtain ⟨l, hl⟩ := (σ.2.2.1 e₀).1
          show 2 * (σ.1 e₀ / 2) = σ.1 e
          rw [he e]
          omega)
        right_inv := fun k => Fin.ext (by simp) }
    rw [Nat.card_congr f, Nat.card_fin]
  · exact Γ.card_evenColourings_eq_sum_petalMultiplicity hm h (Γ.ends_ne_none_of_two_le hΓ h)
      (Γ.isVertexConnected_of_retract hΓ) (by have := Γ.numVertices_add_two hΓ h; omega) (by
        have := Γ.numEdges_add_one hΓ h
        have := Γ.numVertices_add_two hΓ h
        omega)

end Canon.EmbeddedTrivalentGraph

end
