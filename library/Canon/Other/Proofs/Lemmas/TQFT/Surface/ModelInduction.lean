import Canon.Other.Proofs.Lemmas.Manifold.FlatDisc
import Canon.Other.Proofs.Lemmas.TQFT.Surface.Generation
import Canon.Other.Proofs.Lemmas.TQFT.Surface.LevelEnds
import Canon.Other.Proofs.Lemmas.TQFT.Surface.MorseWord
import Canon.Other.Proofs.TQFT.Disc
import Canon.Other.Proofs.TQFT.Pants

/-!
# Models generate the bordism category of one-manifolds

Given that a bordism with one critical point is one of the four models beside cylinders, every
morphism of `Bord 1` is built from diffeomorphisms and the four models, and every elementary bordism
has a piece operator.

## Main definitions

* `IsModelHom φ`: `φ` is a model beside cylinders over circles, up to diffeomorphisms of the ends.

## Main results

* `hom_induction_models`: induction over composites and tensor products of the generators;
* `hasElementaryOperators`: elementary bordisms have piece operators.
-/

open Set Filter Function Topology CategoryTheory MonoidalCategory
open scoped Manifold ContDiff

noncomputable section

namespace Canon.TQFT

universe u

/-- The bordisms which with cylinders and diffeomorphisms make all others: the pair of pants in
its two directions and the disc in its two directions. -/
inductive IsModelBordism : ∀ {M N : ClosedOrientedManifold 1}, Bordism M N → Prop
  | pantsMul : IsModelBordism pantsMul
  | pantsComul : IsModelBordism pantsComul
  | discTo : IsModelBordism discTo
  | discFrom : IsModelBordism discFrom

/-- A morphism is a model beside cylinders over circles, up to diffeomorphisms of the ends. -/
def IsModelHom {X Y : Bord 1} (φ : X ⟶ Y) : Prop :=
  ∃ (M N : ClosedOrientedManifold 1) (K : Bordism M N), IsModelBordism K ∧
    ∃ r σ₀ hσ₀ σ₁ hσ₁, φ = Bord.ofDiffeomorph (Y := circlePower r ⊗ ⟨M⟩) σ₀ hσ₀ ≫
      (circlePower r ◁ Bord.homMk (X := ⟨M⟩) (Y := ⟨N⟩) K) ≫
        Bord.ofDiffeomorph (X := circlePower r ⊗ ⟨N⟩) σ₁ hσ₁

variable (hmodel : ∀ {X Y : ClosedOrientedManifold 1} {W : Bordism X Y} {f : W.carrier → ℝ}
  {z : W.carrier}, IsStandardMorse W f → {w | IsCriticalPoint (collarModel 1) f w} = {z} →
    IsModelHom (Bord.homMk (X := ⟨X⟩) (Y := ⟨Y⟩) W))

include hmodel in
/-- A property of morphisms of `Bord 1` that is closed under composition and tensor products and
holds for diffeomorphisms and the four models holds for all morphisms. -/
theorem hom_induction_models {motive : ∀ {X Y : Bord 1}, (X ⟶ Y) → Prop}
    (comp : ∀ {X Y Z : Bord 1} (φ : X ⟶ Y) (ψ : Y ⟶ Z), motive φ → motive ψ → motive (φ ≫ ψ))
    (tensor : ∀ {X Y X' Y' : Bord 1} (φ : X ⟶ Y) (ψ : X' ⟶ Y'),
      motive φ → motive ψ → motive (φ ⊗ₘ ψ))
    (ofDiffeomorph : ∀ {X Y : Bord 1} (σ : X.manifold.carrier ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ Y.manifold.carrier)
      (hσ), motive (Bord.ofDiffeomorph σ hσ))
    (pantsMul : motive (Bord.homMk (X := ⟨_⟩) (Y := ⟨_⟩) pantsMul))
    (pantsComul : motive (Bord.homMk (X := ⟨_⟩) (Y := ⟨_⟩) pantsComul))
    (discTo : motive (Bord.homMk (X := ⟨_⟩) (Y := ⟨_⟩) discTo))
    (discFrom : motive (Bord.homMk (X := ⟨_⟩) (Y := ⟨_⟩) discFrom))
    {X Y : Bord 1} (φ : X ⟶ Y) : motive φ := by
  refine hom_induction (fun {X Y} W f hf hs ↦ ?_) (fun φ ψ ↦ comp φ ψ) φ
  rcases hs.eq_empty_or_singleton with h | ⟨z, h⟩
  · obtain ⟨σ, hσ, e⟩ :=
      exists_ofDiffeomorph_of_noCriticalPoint hf fun z hz ↦ (h ▸ hz : z ∈ (∅ : Set W.carrier))
    exact e ▸ ofDiffeomorph σ hσ
  obtain ⟨M, N, K, hK, r, σ₀, hσ₀, σ₁, hσ₁, e⟩ := hmodel hf h
  rw [show Bord.homMk W = _ from e, show circlePower r ◁ Bord.homMk (X := ⟨M⟩) (Y := ⟨N⟩) K =
    Bord.ofDiffeomorph (Diffeomorph.refl (𝓡 1) _ ∞) (isOrientationPreserving_id _) ⊗ₘ
      Bord.homMk K from rfl]
  refine comp _ _ (ofDiffeomorph _ _)
      (comp _ _ (tensor _ _ (ofDiffeomorph _ _) ?_) (ofDiffeomorph _ _))
  cases hK <;> assumption

variable {k : Type u} [CommRing k] (C : CommFrobeniusAlgebra k)

include hmodel in
/-- A bordism with a standard Morse function with at most one critical point has a piece
operator, and a critical point changes the number of circles. -/
theorem hasElementaryOperators : HasElementaryOperators C := by
  intro A B W g hg hs
  rcases hs.eq_empty_or_singleton with h | ⟨z, h⟩
  · obtain ⟨σ, hσ, e⟩ :=
      exists_ofDiffeomorph_of_noCriticalPoint hg fun z hz ↦ (h ▸ hz : z ∈ (∅ : Set W.carrier))
    obtain ⟨U, hU⟩ :=
      exists_actsByPiece_of_homMk_eq_ofDiffeomorph C (X := ⟨A⟩) (Y := ⟨B⟩) W e
    exact ⟨⟨U, _, .inl hU⟩, fun hne ↦ absurd h hne.ne_empty⟩
  obtain ⟨M, N, K, hK, r, σ₀, hσ₀, σ₁, hσ₁, e⟩ := hmodel hg h
  have : ConnectedSpace pantsMul.carrier := Manifold.PantsDomain.connectedSpace_surface
  have : ConnectedSpace pantsComul.carrier := Manifold.PantsDomain.connectedSpace_surface
  have : ConnectedSpace discTo.carrier := UnknotTube.connectedSpace_collaredDisc
  have : ConnectedSpace discFrom.carrier := UnknotTube.connectedSpace_collaredDisc
  have key : ∀ {p q : ℕ} {U}, ActsByPiece C (continuous_inEnd W) (continuous_outEnd W)
      (componentCount (circlePower r).manifold.carrier) p q (0 : _ →ₗ[k] _) U → p ≠ q →
      componentCount A.carrier ≠ componentCount B.carrier := fun {p q U} hU hpq hc ↦ hpq <| by
    have := hU.2.1.symm.trans (hc.trans hU.2.2.1)
    omega
  cases hK
  · have hs' := componentCount_circle_disjointUnion_circle
    obtain ⟨U, hU⟩ := exists_actsByPiece_of_homMk_eq C (X := ⟨A⟩) (Y := ⟨B⟩) W pantsMul e hs'
      componentCount_circle (by omega) (mulPower C)
    obtain ⟨U', hU'⟩ := exists_actsByPiece_of_homMk_eq C (X := ⟨A⟩) (Y := ⟨B⟩) W pantsMul e hs'
      componentCount_circle (by omega) 0
    exact ⟨⟨U, _, .inr (.inr (.inr (.inl hU)))⟩, fun _ ↦ key hU' (by omega)⟩
  · have hs' := componentCount_circle_disjointUnion_circle
    obtain ⟨U, hU⟩ := exists_actsByPiece_of_homMk_eq C (X := ⟨A⟩) (Y := ⟨B⟩) W pantsComul e
      componentCount_circle hs' (by omega) (comulPower C)
    obtain ⟨U', hU'⟩ := exists_actsByPiece_of_homMk_eq C (X := ⟨A⟩) (Y := ⟨B⟩) W pantsComul e
      componentCount_circle hs' (by omega) 0
    exact ⟨⟨U, _, .inr (.inr (.inr (.inr hU)))⟩, fun _ ↦ key hU' (by omega)⟩
  · obtain ⟨U, hU⟩ := exists_actsByPiece_of_homMk_eq C (X := ⟨A⟩) (Y := ⟨B⟩) W discTo e
      componentCount_circle componentCount_empty (by omega) (counitPower C)
    obtain ⟨U', hU'⟩ := exists_actsByPiece_of_homMk_eq C (X := ⟨A⟩) (Y := ⟨B⟩) W discTo e
      componentCount_circle componentCount_empty (by omega) 0
    exact ⟨⟨U, _, .inr (.inr (.inl hU))⟩, fun _ ↦ key hU' (by omega)⟩
  · obtain ⟨U, hU⟩ := exists_actsByPiece_of_homMk_eq C (X := ⟨A⟩) (Y := ⟨B⟩) W discFrom e
      componentCount_empty componentCount_circle (by omega) (unitPower C)
    obtain ⟨U', hU'⟩ := exists_actsByPiece_of_homMk_eq C (X := ⟨A⟩) (Y := ⟨B⟩) W discFrom e
      componentCount_empty componentCount_circle (by omega) 0
    exact ⟨⟨U, _, .inr (.inl hU)⟩, fun _ ↦ key hU' (by omega)⟩

end Canon.TQFT
