/-
The coordinate change of a re-indexing of the edges of an ideal triangulation.
-/
import Canon.Lemmas.Skein.HiattFlip
import Canon.Lemmas.Surface.IdealTriangulation
import Canon.Skein.ChekhovFock.Fraction

/-!
# The coordinate change of a re-indexing

The coordinate changes of Chekhov, Fock and Hiatt compare the fraction algebras of the ideal
triangulations of one surface.  When two triangulations have the same edges and differ only in the
way in which the edges are indexed, the coordinate change matches the generators of the same edge.

## Main definitions

* `Published3.reindexingChange ω T σ`: the coordinate change between the ideal triangulation `T` and
  the same triangulation with its edges re-indexed by the permutation `σ`.
-/

namespace Published3

/-- The *coordinate change of a re-indexing*. Let `T` be an ideal triangulation with finitely many
edges, let `σ` be a permutation of their indices, and let `T'` be the same triangulation re-indexed
by `σ`: the edge of `T'` with the index `i` is the edge of `T` with the index `σ i`. The coordinate
change is the isomorphism from the square root fraction algebra of `T'` onto that of `T` that sends
the generator of the edge `i` of `T'` to the generator of the edge `σ i` of `T`. The square root
fraction algebras hold only the balanced monomials in the generators; the one with exponents `k`
goes to the one with exponents `k ∘ σ⁻¹`.

See more: hiatt-quantum-traces p.6 ; bonahon-wong-quantum-traces p.9 ; hiatt-quantum-traces p.14
Convention: the isomorphism goes from the algebra of the re-indexed triangulation `T' = σ T` to that of `T`, as `Φ_{λλ'}` does. -/
noncomputable def reindexingChange {S F E : Type*} [TopologicalSpace S] [Fintype F] [Finite E]
    {R : Type*} [CommRing R] [IsDomain R] (ω : Rˣ) (T : Surface.IdealTriangulation S F E)
    (σ : Equiv.Perm E) :
    Skein.ChekhovFock.balancedFraction ω (T.relabel σ.symm).side ≃ₐ[R]
      Skein.ChekhovFock.balancedFraction ω T.side :=
  Skein.ChekhovFock.reindexEquiv T.side (T.relabel σ.symm).side σ.symm (Equiv.refl F) (fun _ => 0)
    (fun _ _ => by simp) ω

end Published3
