import Canon.Skein.ChekhovFock.HiattFlip
import Canon.Surface.IdealTriangulation.Moves

/-!
# Hiatt's coordinate changes between ideal triangulations

Two ideal triangulations of a surface are joined by a finite sequence of diagonal exchanges and
re-indexings of the edges.  Hiatt's coordinate change between the square root fraction algebras
of two ideal triangulations is the composition, along such a sequence, of the coordinate changes
of its steps.  This file says when an isomorphism between the square root fraction algebras of
two ideal triangulations of the same surface is such a composition.

## Main definitions

* `Skein.IsHiattChange ω T T' θ`: the isomorphism `θ`, from the square root fraction algebra of
  `T'` onto that of `T`, is a composition of coordinate changes of diagonal exchanges and of
  re-indexings along a sequence of ideal triangulations leading from `T` to `T'`.
-/

namespace Skein

/-- The isomorphism `θ` from the square root fraction algebra of the ideal triangulation `T'`
onto that of the ideal triangulation `T` of the same surface is a *coordinate change of Hiatt*:
it is obtained by composing the coordinate changes of the steps of a finite sequence of ideal
triangulations leading from `T` to `T'`, in which each triangulation is obtained from the
previous one by a diagonal exchange or by an isotopy and a re-indexing.

See more: hiatt-quantum-traces p.14
See more: bonahon-wong-quantum-traces p.9
See more: hiatt-quantum-traces p.6
Convention: the isomorphism goes from the algebra of the second triangulation to that of the first; all triangulations of a sequence use the same index sets; in a re-indexing, faces may be re-indexed and their sides numbered from another side, keeping the cyclic order, so mirror images are excluded.

* For a diagonal exchange the coordinate change is the isomorphism singled out by
  `ChekhovFock.IsHiattFlip`.
* Let `T'` be `T` re-indexed, up to isotopy: an isotopy of the surface carries every edge `e`
  of `T` onto the edge `σ e` of `T'`, and the face `τ f` of `T'` has for sides, in the same
  cyclic order, the edges corresponding to the sides of the face `f` of `T`.  Then the
  coordinate change sends the monomial of `T'` with a balanced exponent `k` to the monomial of
  `T` with exponent `k ∘ σ`, so that the generator of the edge `σ e` goes to that of `e`.
* If `θ` is a coordinate change from `T'` to `T` and `θ'` one from `T''` to `T'`, then the
  composition of `θ'` followed by `θ` is a coordinate change from `T''` to `T`. -/
inductive IsHiattChange {S : Type*} [TopologicalSpace S] {F E : Type*} [Fintype F]
    [DecidableEq F] [DecidableEq E] {R : Type*} [CommRing R] [IsDomain R] (ω : Rˣ) :
    (T T' : Surface.IdealTriangulation S F E) →
      (ChekhovFock.balancedFraction ω T'.side ≃ₐ[R] ChekhovFock.balancedFraction ω T.side) → Prop
  | exchange (T T' : Surface.IdealTriangulation S F E) (f₁ : F) (k₁ : Fin 3) (f₂ : F)
      (k₂ : Fin 3)
      (θ : ChekhovFock.balancedFraction ω T'.side ≃ₐ[R] ChekhovFock.balancedFraction ω T.side) :
      T.IsDiagonalExchange T' f₁ k₁ f₂ k₂ →
      ChekhovFock.IsHiattFlip ω T.side T'.side f₁ k₁ f₂ k₂ θ → IsHiattChange ω T T' θ
  | reindex (T T' : Surface.IdealTriangulation S F E) (σ : E ≃ E) (τ : F ≃ F) (r : F → Fin 3)
      (θ : ChekhovFock.balancedFraction ω T'.side ≃ₐ[R] ChekhovFock.balancedFraction ω T.side) :
      T.IsIsotopic T' σ →
      (∀ f k, T'.side (τ f) (k + r f) = σ (T.side f k)) →
      (∀ k ∈ Surface.balancedExponents T'.side,
        ∀ x : ChekhovFock.balancedFraction ω T'.side,
          (x : QuantumTorus.FractionField R ω (Surface.edgeForm T'.side)) =
              QuantumTorus.toFractionField ω (Surface.edgeForm T'.side)
                (ChekhovFock.monomial ω T'.side k) →
            (θ x : QuantumTorus.FractionField R ω (Surface.edgeForm T.side)) =
              QuantumTorus.toFractionField ω (Surface.edgeForm T.side)
                (ChekhovFock.monomial ω T.side (k ∘ σ))) →
      IsHiattChange ω T T' θ
  | trans (T T' T'' : Surface.IdealTriangulation S F E)
      (θ : ChekhovFock.balancedFraction ω T'.side ≃ₐ[R] ChekhovFock.balancedFraction ω T.side)
      (θ' : ChekhovFock.balancedFraction ω T''.side ≃ₐ[R]
        ChekhovFock.balancedFraction ω T'.side) :
      IsHiattChange ω T T' θ → IsHiattChange ω T' T'' θ' → IsHiattChange ω T T'' (θ'.trans θ)

end Skein
