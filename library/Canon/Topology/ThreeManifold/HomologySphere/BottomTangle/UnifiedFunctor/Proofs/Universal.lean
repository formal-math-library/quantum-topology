/-
Habiro's functor exists in its universal form.
-/
import Canon.Lemmas.ComplementaryLemmas.ScalarLinearisation.Category
import Canon.Topology.ThreeManifold.HomologySphere.BottomTangle.Proofs.Multiplicative
import Canon.Topology.ThreeManifold.HomologySphere.BottomTangle.UnifiedFunctor

/-!
# The universal functor on bottom tangles

The morphisms of the category of bottom tangles in homology handlebodies have linear combinations
over the Habiro ring.  When a homology ball next to a morphism is replaced by its unified invariant,
they form a braided linear category, and the inclusion of the morphisms is a functor as Habiro asks
for.

## Main results

* `ComplementaryLemmas.exists_unifiedFunctor`
-/

open CategoryTheory MonoidalCategory FiniteTypeFoundations

noncomputable section

namespace ComplementaryLemmas

open ScalarLinearisation

/-- **Habiro's functor exists** with values in the linear combinations of bottom tangles, in which
homology balls are replaced by their unified invariants. -/
theorem exists_unifiedFunctor : ∃ χ : End (𝟙_ HomologyBottomTangleCat) →* HabiroRingB,
    Nonempty (SurfaceCobordismCategory.UnifiedFunctor (Linearisation χ)) := by
  obtain ⟨J, hJ, h1, hmul, -⟩ := exists_ballInvariant
  let χ : End (𝟙_ HomologyBottomTangleCat) →* HabiroRingB :=
    { toFun := fun φ => J ⟨φ.unop.hom, φ.unop.property⟩
      map_one' := h1
      map_mul' := fun φ ψ => (hmul ⟨ψ.unop.hom, ψ.unop.property⟩
        ⟨φ.unop.hom, φ.unop.property⟩).trans (mul_comm _ _) }
  exact ⟨χ, ⟨{
    toBraidedFunctor := Linearisation.inclusion χ
    bijective_smul_id := Linearisation.bijective_smul_id χ
    map_homMk := fun {M} hM {N} hN {K} hK => by
      rw [(hJ M hM N hN K).1 hK]
      exact Linearisation.inclusion_map_unit χ (HomologyBottomTangleCat.homMk M hM) }⟩⟩

end ComplementaryLemmas

end
