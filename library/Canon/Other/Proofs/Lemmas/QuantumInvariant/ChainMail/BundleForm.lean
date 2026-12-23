import Canon.Other.Proofs.Lemmas.Knot.Tangle.CrossingForm
import Canon.Other.Proofs.Lemmas.QuantumInvariant.ChainMail.Bundles

/-!
# The linking form of words on bundles

A meridian adds twice its coordinate times the flux through its bundle; sorting whole bundles
depends only on their fluxes and adds nothing when these vanish.

## Main results

* `Canon.ChainMail.wordForm_meridian`
* `Canon.ChainMail.wordForm_sortBundles_eq_zero`
-/

noncomputable section

namespace Canon

namespace ChainMail

open SlicedTangle

universe u w

variable {κ : Type u}

/-- A meridian adds twice its coordinate times the flux through its bundle. -/
theorem wordForm_meridian (z : κ → ℝ) (s : List (TangleEnd κ)) (δ : κ) :
    wordForm z (meridian (Coupon := NoCoupon κ) s δ).slices = 2 * z δ * flux z s := by
  have hg : ∀ g : Generator κ (NoCoupon κ), (ofGenerator g).slices = [⟨[], g, []⟩] := fun _ => rfl
  rw [meridian, slices_comp, slices_comp, slices_comp, slices_copy, slices_copy,
    slices_whiskerLeft, slices_whiskerLeft, slices_whiskerRight, slices_whiskerRight, hg, hg]
  simp only [wordForm_append, wordForm_map_whisker, wordForm_braidWord]
  simp [Slice.crossingForm]
  ring

variable {β : Type w} [DecidableEq β] (ends : β → List (TangleEnd κ))

omit [DecidableEq β] in
private theorem flux_flatMap (z : κ → ℝ) : ∀ A : List β,
    flux z (A.flatMap ends) = (A.map fun x => flux z (ends x)).sum
  | [] => rfl
  | x :: A => by simp [flux_flatMap z A]

/-- The form of sorting a row of bundles depends only on the fluxes through the bundles. -/
theorem wordForm_sortBundles_congr {z z' : κ → ℝ} (hz : ∀ x, flux z (ends x) = flux z' (ends x)) :
    ∀ (L L' : List β) (h : L.Perm L'),
      wordForm z (sortBundles (Coupon := NoCoupon κ) ends L L' h).slices =
        wordForm z' (sortBundles (Coupon := NoCoupon κ) ends L L' h).slices
  | L, [], h => by simp [sortBundles]
  | L, x :: L', h => by
    simp [sortBundles, wordForm_braidWord, flux_flatMap, hz,
      wordForm_sortBundles_congr hz _ L' (perm_take_append_drop h)]

/-- Sorting bundles through which nothing flows adds nothing to the form. -/
theorem wordForm_sortBundles_eq_zero {z : κ → ℝ} (hz : ∀ x, flux z (ends x) = 0) :
    ∀ (L L' : List β) (h : L.Perm L'),
      wordForm z (sortBundles (Coupon := NoCoupon κ) ends L L' h).slices = 0
  | L, [], h => by simp [sortBundles]
  | L, x :: L', h => by
    simp [sortBundles, wordForm_braidWord, hz,
      wordForm_sortBundles_eq_zero hz _ L' (perm_take_append_drop h)]

end ChainMail

end Canon
