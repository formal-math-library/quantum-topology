import Canon.Published2.SuturedManifold.Decorated
import Canon.Sutured.Basic.Sanity

/-!
# Tests for decorated sutured manifolds

A sutured manifold with `n` sutures has `2ⁿ` decorations, and one without sutures has one. The ball
with one suture is decorated in two ways: without `u`-sutures it is a pre-ball, with its suture as
a `u`-suture it is a pre-spherical product.
-/

namespace Published2.SuturedManifold.Test

open scoped Manifold ContDiff
open Set Sutured.Test

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}

theorem card_decorations (γ : Sutured.SuturedManifold o) :
    Nat.card {δ : DecoratedSuturedManifold o // δ.toSuturedManifold = γ} = 2 ^ γ.numAnnuli := by
  let f : Set (Fin γ.numAnnuli) → {δ : DecoratedSuturedManifold o // δ.toSuturedManifold = γ} :=
    fun s => ⟨⟨γ, s⟩, rfl⟩
  have hf : Function.Bijective f := by
    constructor
    · intro s t h
      simpa [f] using h
    · rintro ⟨⟨γ', s⟩, rfl⟩
      exact ⟨s, rfl⟩
  rw [← Nat.card_congr (Equiv.ofBijective f hf), Nat.card_eq_fintype_card, Fintype.card_set,
    Fintype.card_fin]

/-- The ball with one suture and the suture distinguished. -/
noncomputable def decoratedBall : DecoratedSuturedManifold (Manifold.ClosedBall.orientation 3) where
  toSuturedManifold := ballSutured
  uSutures := univ

/-- The ball with one suture and no suture distinguished. -/
noncomputable def plainBall : DecoratedSuturedManifold (Manifold.ClosedBall.orientation 3) where
  toSuturedManifold := ballSutured
  uSutures := ∅

/-- Some sutured manifold with sutures has a decoration with all and one with none of its sutures as
`u`-sutures. -/
theorem exists_decorations :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : ChartedSpace (EuclideanHalfSpace 3) X)
      (_ : IsManifold (𝓡∂ 3) ∞ X) (_ : CompactSpace X) (_ : T2Space X)
      (o : Manifold.Orientation (𝓡∂ 3) X) (δ δ' : DecoratedSuturedManifold o),
      δ.toSuturedManifold = δ'.toSuturedManifold ∧ 0 < δ.numAnnuli ∧ δ.uSutures = univ ∧
        δ'.uSutures = ∅ :=
  ⟨_, _, _, inferInstance, inferInstance, inferInstance, _, decoratedBall, plainBall, rfl,
    Nat.one_pos, rfl, rfl⟩

end Published2.SuturedManifold.Test
