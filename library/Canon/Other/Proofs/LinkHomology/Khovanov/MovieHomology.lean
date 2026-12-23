import Canon.Other.Proofs.LinkHomology.Khovanov.ChainMap
import Canon.Other.Proofs.LinkHomology.Khovanov.Movie

/-!
# The map on Khovanov homology of a representation of a cobordism

A representation of a cobordism from `L₀` to `L₁` begins and ends at diagrams of the two links.
Read on any chosen pair of diagrams of these links, it gives maps of bigraded Khovanov homology
that shift the quantum degree by the Euler characteristic of the cobordism.
-/

noncomputable section

namespace Canon.LinkCobordism.Representation

open LinkHomology

variable (R : Type*) [CommRing R] {L₀ L₁ : Link} {S : LinkCobordism L₀ L₁}

/-- `θ` is the map `θ_J` on Khovanov homology of the representation `J` of the cobordism `S`, read
on the diagrams `D₀` and `D₁` drawn on the two ends: with `φ` a composite of the chain maps of the
movie, it takes the class in `H^{i,j}(D₀)` of a cocycle `v` to the class in `H^{i,j+χ(S)}(D₁)` of
`φ v`.


-/
def IsHomologyMap (J : S.Representation) {D₀ D₁ : LinkDiagram} (V₀ : D₀.Drawing L₀)
    (V₁ : D₁.Drawing L₁)
    (θ : ∀ i j, khovanovHomology R D₀ i j →ₗ[R]
      khovanovHomology R D₁ i (j + eulerCharacteristic S.carrier)) : Prop :=
  ∃ (e₀ : D₀.Relabelling J.first) (e₁ : D₁.Relabelling J.last)
    (φ : (KhovanovGenerator J.first.toUnorientedDiagram → R) →ₗ[R]
      (KhovanovGenerator J.last.toUnorientedDiagram → R)),
    V₀.IsMatched J.firstDrawing e₀.crossing e₀.circle ∧
      V₁.IsMatched J.lastDrawing e₁.crossing e₁.circle ∧ J.movie.IsMovieMap R φ ∧
      ∀ (i j : ℤ) (v : khovanovCycles R D₀ i j),
        ∃ w : khovanovCycles R D₁ i (j + eulerCharacteristic S.carrier),
          relabelChains R e₁ w.1 = φ (relabelChains R e₀ v.1) ∧
            θ i j (Submodule.Quotient.mk v) = Submodule.Quotient.mk w

end Canon.LinkCobordism.Representation

end
