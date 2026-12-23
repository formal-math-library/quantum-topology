import Canon.CobordismLow.DimensionTwo.Proofs.Assembly.CapPairs
import Canon.Other.Proofs.Lemmas.HigherCategory.Fibration.Trivial

/-!
# The pairs of the dimension below

A step on the caps of a solid takes the halves of a boundary sphere as pairs of a band and a
universal cap one dimension down.  When evaluation is a weak equivalence on such pairs over the
sphere of that dimension and the band reads into it by a weak equivalence, the halves are these
pairs as soon as evaluation is one on the halves, by two out of three.

## Main results

* `TangleGeneral.isWeakEquivalence_componentsLift_of_capPairs`: **halves are pairs.**
-/

open CategoryTheory Simplicial Opposite Limits HomotopicalAlgebra
open SSet.modelCategoryQuillen
open CobordismLow.Local (capPairs)
open Canon (componentsLift)

noncomputable section

namespace TangleGeneral

section Halves

variable {N MV MW B S K : SSet.{0}} [SSet.KanComplex N] [SSet.KanComplex MW] [SSet.KanComplex S]
  {π : B ⟶ S} [Fibration π] {U : Set (SSet.π₀ B)}

/-- **Halves are pairs of a band and a universal cap.**  Let evaluation be a weak equivalence on
the pairs of `N` with a cap in `U`, let the band `MW` read into `N` by a weak equivalence with
homotopic boundaries, and let evaluation on the halves be a weak equivalence which is, up to
homotopy, that of their bands.  Then halves with caps in `U` are all pairs of a band and such a
cap, up to weak equivalence. -/
theorem isWeakEquivalence_componentsLift_of_capPairs {g : N ⟶ S} {ev : N ⟶ K}
    (h : Canon.IsWeakEquivalence ((capPairs g π U).ι ≫ pullback.fst _ _ ≫ ev))
    {a : MW ⟶ N} (ha : Canon.IsWeakEquivalence a) {g' : MW ⟶ S}
    (hg : Canon.IsHomotopic g' (a ≫ g)) (ρ : MV ⟶ pullback g' π)
    (hmem : ∀ z, SSet.π₀.mk (ρ.app (op ⦋0⦌) z) ∈ SSet.mapπ₀ (pullback.snd g' π) ⁻¹' U)
    {evV : MV ⟶ K} (hevV : Canon.IsWeakEquivalence evV)
    (hev : Canon.IsHomotopic evV (ρ ≫ pullback.fst _ _ ≫ a ≫ ev)) :
    Canon.IsWeakEquivalence (componentsLift (SSet.mapπ₀ (pullback.snd g' π) ⁻¹' U) ρ hmem) := by
  refine (Canon.IsWeakEquivalence.comp_iff_left
    (CobordismLow.Local.isWeakEquivalence_components_pullback_of_isHomotopic hg π U
      (CobordismLow.Local.isWeakEquivalence_components_pullback_of_map ha g π U h))).1 ?_
  rw [Canon.componentsLift_ι_assoc]
  exact hevV.congr_isHomotopic hev

end Halves

end TangleGeneral

end
