/-
Maps and disjoint unions of triangulated surfaces, read through the shears along the circles.
-/
import Canon.TuraevViro.ExtendedTheory.Proofs.Vectors.Carried
import Canon.TuraevViro.ExtendedTheory.Proofs.Vectors.ShearCopy
import Canon.TuraevViro.ExtendedTheory.Proofs.Vectors.ShearEmbedding

/-!
# Shears of carried surfaces and of disjoint unions

A map that carries one triangulated surface to another one carries the sheared surface to the
sheared one, and the sheared surface of a disjoint union is the disjoint union of the sheared
surfaces.

## Main results

* `ShortProofs.TuraevViroExtended.Vectors.IsCarried.sheared`: maps.
* `ShortProofs.TuraevViroExtended.Vectors.isSumSurface_sheared`: disjoint unions.
-/

open Function Set AbstractSimplicialComplex BordismB TuraevViro TuraevViro.Surfaces
open ShortProofs.TuraevViro (IsSumSurface)
open scoped Manifold ContDiff

noncomputable section

namespace ShortProofs.TuraevViroExtended.Vectors

variable {N N' : BordismB.ClosedOrientedManifold 1}
  {S : BordismB (BordismB.ClosedOrientedManifold.empty 1) N}
  {S' : BordismB (BordismB.ClosedOrientedManifold.empty 1) N'} {ι ι' : Type} {p : ι → N.carrier}
  {p' : ι' → N'.carrier} {T : SurfaceTriangulation false S p} {U : SurfaceTriangulation false S' p'}
  {Φ : Set (ℝ × N.carrier) → {F : ℝ → ℝ → ℝ // IsNarrow F}}
  {Φ' : Set (ℝ × N'.carrier) → {F : ℝ → ℝ → ℝ // IsNarrow F}}

/-- **A map carries the sheared surfaces.** -/
theorem IsCarried.sheared {e : S.carrier → S'.carrier} {σ : ι ≃ ι'} {τ : Vertex T ≃ Vertex U}
    (R : IsCarried T U e σ τ) {ν : N.carrier → N'.carrier} (hν : Surjective ν)
    (hc : ∀ y, e (S.outCollar (⟨0, le_rfl⟩, y)) = S'.outCollar (⟨0, le_rfl⟩, ν y))
    (hΦ : ∀ A, Φ' (Prod.map id ν '' A) = Φ A) :
    IsCarried (sheared Φ T) (Vectors.sheared Φ' U) e σ τ where
  relabelling := isRelabelling_copy R.relabelling _ _
  faces_iff := R.faces_iff
  point y y' h := by
    have hE := isCircleEmbedding_of_carried hc τ R.faces_iff R.point R.side_iff
    refine R.point (circleShear Φ T y) (circleShear Φ' U y') fun v => ?_
    rw [hE.circleShear_eq τ.injective (fun a b h =>
      (onCircles_carried_iff hc R.faces_iff R.point hν {a, b}).1
        (by rwa [Finset.image_insert, Finset.image_singleton])) hΦ y y' (funext fun w => ?_)]
    · exact τ.injective.extend_apply _ _ v
    · obtain ⟨v, rfl⟩ := τ.surjective w
      rw [τ.injective.extend_apply]
      exact h v
  side_iff j d hd := R.side_iff j d (walk_copyClosure _ T.closure j ▸ hd)

variable {N₁ N₂ : BordismB.ClosedOrientedManifold 1}
  {S₁ : BordismB (BordismB.ClosedOrientedManifold.empty 1) N₁}
  {S₂ : BordismB (BordismB.ClosedOrientedManifold.empty 1) N₂} {ι₁ ι₂ : Type}
  {p₁ : ι₁ → N₁.carrier} {p₂ : ι₂ → N₂.carrier} {T₁ : SurfaceTriangulation false S₁ p₁}
  {T₂ : SurfaceTriangulation false S₂ p₂}
  {q : (S₁.carrier ⊕ S₂.carrier) ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ S.carrier} {i₁ : Vertex T₁ → Vertex T}
  {i₂ : Vertex T₂ → Vertex T} {j₁ : ι₁ → ι} {j₂ : ι₂ → ι}
  {Φ₁ : Set (ℝ × N₁.carrier) → {F : ℝ → ℝ → ℝ // IsNarrow F}}
  {Φ₂ : Set (ℝ × N₂.carrier) → {F : ℝ → ℝ → ℝ // IsNarrow F}}
  {ν₁ : N₁.carrier → N.carrier} {ν₂ : N₂.carrier → N.carrier}

/-- **The sheared surface of a disjoint union.** -/
theorem isSumSurface_sheared (R : IsSumSurface T T₁ T₂ q i₁ i₂ j₁ j₂)
    (h₁ : ∀ y, q (Sum.inl (S₁.outCollar (⟨0, le_rfl⟩, y))) = S.outCollar (⟨0, le_rfl⟩, ν₁ y))
    (h₂ : ∀ y, q (Sum.inr (S₂.outCollar (⟨0, le_rfl⟩, y))) = S.outCollar (⟨0, le_rfl⟩, ν₂ y))
    (hν : Surjective (Sum.elim ν₁ ν₂)) (hΦ₁ : ∀ A, Φ (Prod.map id ν₁ '' A) = Φ₁ A)
    (hΦ₂ : ∀ A, Φ (Prod.map id ν₂ '' A) = Φ₂ A) :
    IsSumSurface (sheared Φ T) (sheared Φ₁ T₁) (sheared Φ₂ T₂) q i₁ i₂ j₁ j₂ where
  triangulation := {
    strictMono_left := R.triangulation.strictMono_left
    strictMono_right := R.triangulation.strictMono_right
    ne := R.triangulation.ne
    cover := R.triangulation.cover
    faces_iff := R.triangulation.faces_iff
    point_left := (isCircleEmbedding_left R h₁).toHomeomorph_sheared
      R.triangulation.strictMono_left.injective (fun a b h => R.onCircles_of_left h₁ h₂ hν
        (Finset.insert_nonempty a {b}) (by rwa [Finset.image_insert, Finset.image_singleton])) hΦ₁
      (E := q ∘ Sum.inl) R.triangulation.point_left
    point_right := (isCircleEmbedding_right R h₂).toHomeomorph_sheared
      R.triangulation.strictMono_right.injective (fun a b h => R.onCircles_of_right h₁ h₂ hν
        (Finset.insert_nonempty a {b}) (by rwa [Finset.image_insert, Finset.image_singleton])) hΦ₂
      (E := q ∘ Sum.inr) R.triangulation.point_right }
  closure := isDisjointUnion_copy R.closure _ _ _

end ShortProofs.TuraevViroExtended.Vectors
