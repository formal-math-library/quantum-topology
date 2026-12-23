import Canon.StrandChord.Associator

/-!
# The twisting of an associator

An invertible element `F` of the completed algebra of chord diagrams on two strands turns an
associator `Φ` into the element `(id ⊗ F⁻¹) * Δ₂ (F⁻¹) * Φ * Δ₁ F * (F ⊗ id)` of the completed
algebra on three strands, the twisting of `Φ` by `F`.
-/

namespace StrandChord

open CompletedChordAlgebra

variable (R : Type*) [CommRing R]

/-- The twisting `Φ̃ = (id ⊗ F⁻¹) * Δ₂ (F⁻¹) * Φ * Δ₁ F * (F ⊗ id)` of an associator `Φ`, an
element of the completed algebra of chord diagrams on three vertical strands, by an invertible
element `F` of the completed algebra on two strands. The product is the stacking of diagrams,
the five factors in the order written; `id ⊗ G` is `G` placed on the strands `2` and `3` with a
strand without end points added as the strand `1`, `G ⊗ id` is `G` on the strands `1` and `2`
with such a strand added as the strand `3`, and `Δ₁`, `Δ₂` double the first and the second
strand. The sources take `Φ` an associator and `F` group-like, symmetric and equal to `1` after
either of its strands is deleted, and then `Φ̃` is again an associator; the formula is used for
every `Φ` and every invertible `F`, over any commutative ring of coefficients.

See more: cdm-vassiliev-book p.313
See more: cdm-vassiliev-book p.314

Convention: the strands are numbered from 0, so the source's `Δ₂` and `Δ₁` are `double R 1` and `double R 0`, and `id ⊗ G`, `G ⊗ id` are `addStrand R 0 G`, `addStrand R 2 G`. -/
noncomputable def associatorTwisting (F : (CompletedChordAlgebra R (Fin 2))ˣ)
    (Φ : CompletedChordAlgebra R (Fin 3)) : CompletedChordAlgebra R (Fin 3) :=
  addStrand R 0 F⁻¹.val * double R 1 F⁻¹.val * Φ * double R 0 F.val * addStrand R 2 F.val

end StrandChord
