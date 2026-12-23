import Canon.TangleGeneral.Pointed.Proofs.Fibrewise

/-!
# Boundary values of caps from one point in each component of the band

The base of a step asks that universal caps over the band of boundary spheres map by a trivial
fibration to the values at the points of the band.  It is enough to know this over one point of
each component of the band, such as a pole of the lower half of each sphere, where the value of a
universal cap is that of the lower half.

## Main results

* `TangleGeneral.rlp_of_fibre_in_components`
-/

open CategoryTheory Simplicial Opposite Limits HomotopicalAlgebra HigherCat
open SSet.modelCategoryQuillen

noncomputable section

namespace TangleGeneral

/-- **A fibration over a base is trivial** when, over one point of each component of the base, it
is a weak equivalence of fibres. -/
theorem rlp_of_fibre_in_components {S W V : SSet.{0}} [SSet.KanComplex S] {π : W ⟶ S} {ε : V ⟶ S}
    [Fibration π] [Fibration ε] {e : W ⟶ V} [Fibration e] (he : e ≫ ε = π)
    (h : ∀ s : S _⦋0⦌, ∃ a : S _⦋0⦌, SSet.π₀.mk a = SSet.π₀.mk s ∧ Canon.IsWeakEquivalence
      (pullback.map π (SSet.const (X := Δ[0]) a) ε (SSet.const (X := Δ[0]) a) e (𝟙 _) (𝟙 _)
        (by simp [he]) (by simp))) :
    (MorphismProperty.monomorphisms SSet.{0}).rlp e := by
  have : SSet.KanComplex V := isFibrant_of_fibration ε
  refine ((HigherCat.Bridge.isWeakEquivalence_iff e).2 (Pointed.isWeakEquivalence_of_hoFibres he
    {a | Canon.IsWeakEquivalence (pullback.map π (SSet.const (X := Δ[0]) a) ε
      (SSet.const (X := Δ[0]) a) e (𝟙 _) (𝟙 _) (by simp [he]) (by simp))}
    (fun s ↦ (h s).imp fun a ha ↦ ⟨ha.2, ha.1⟩) fun a ha ↦
      (Pointed.isWeakEquivalence_fibreMap_iff he _).2
        ((HigherCat.Bridge.isWeakEquivalence_iff _).1 ha))).rlp_of_fibration

end TangleGeneral
