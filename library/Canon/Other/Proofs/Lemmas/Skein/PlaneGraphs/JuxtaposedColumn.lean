import Canon.Other.Proofs.Lemmas.Skein.SkeinDiagram.Arrangement
import Canon.Other.Proofs.QuantumInvariant.RibbonGraph.Juxtaposition

/-!
# The vertical lines over two juxtaposed objects

The lines over a juxtaposition are the lines over the two objects squeezed onto the halves, so two
families of maps that squeeze at a parameter arrange the two objects there as their juxtaposition.

## Main results

* `Canon.SkeinObject.column_juxtapose`.
-/

noncomputable section

open CategoryTheory Set Filter
open scoped Manifold ContDiff
open Canon.Skein

namespace Canon.SkeinObject

universe u v

variable {V : Type u} [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V]
  {Q : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q]
  {M M' : Q → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}

/-- The lines over a juxtaposition are the squeezed lines over the two objects. -/
theorem column_juxtapose (X Y : SkeinObject V (𝓡 2) (EuclideanSpace ℝ (Fin 2)))
    (hM : IsImmersionFamily (I := 𝓡 2) M) (hM' : IsImmersionFamily (I := 𝓡 2) M') {q : Q}
    (h0 : M q = squeezePlane false) (h1 : M' q = squeezePlane true) (J : Set ℝ) :
    (X.juxtapose Y).column (CouponColour V) J =
      ((X.column (CouponColour V) J).map (heightMap M fun _ => q)).union
        ((Y.column (CouponColour V) J).map (heightMap M' fun _ => q)) := by
  rw [(isMovedTo_pushforward (M q) (hM.injective q) (hM.immersion q) X).column_map hM
      fun _ _ => Eventually.of_forall fun _ => rfl,
    (isMovedTo_pushforward (M' q) (hM'.injective q) (hM'.immersion q) Y).column_map hM'
      fun _ _ => Eventually.of_forall fun _ => rfl]
  have hl : ∀ i : Fin X.size, (X.juxtapose Y).point (Fin.castAdd Y.size i) =
      tangentMap (𝓡 2) (𝓡 2) (M q) (X.point i) ∧
      (X.juxtapose Y).colour (Fin.castAdd Y.size i) = X.colour i ∧
      (X.juxtapose Y).upward (Fin.castAdd Y.size i) = X.upward i := fun i => by
    rw [h0]
    exact ⟨Fin.append_left (fun k => halfPoint false (X.point k))
      (fun k => halfPoint true (Y.point k)) i, Fin.append_left X.colour Y.colour i,
      Fin.append_left X.upward Y.upward i⟩
  have hr : ∀ i : Fin Y.size, (X.juxtapose Y).point (Fin.natAdd X.size i) =
      tangentMap (𝓡 2) (𝓡 2) (M' q) (Y.point i) ∧
      (X.juxtapose Y).colour (Fin.natAdd X.size i) = Y.colour i ∧
      (X.juxtapose Y).upward (Fin.natAdd X.size i) = Y.upward i := fun i => by
    rw [h1]
    exact ⟨Fin.append_right (fun k => halfPoint false (X.point k))
      (fun k => halfPoint true (Y.point k)) i, Fin.append_right X.colour Y.colour i,
      Fin.append_right X.upward Y.upward i⟩
  refine Prod.ext (Set.ext fun d => ⟨?_, ?_⟩) (union_empty _).symm
  · rintro ⟨i, h, hh, r, hr0, rfl⟩
    refine Fin.addCases (m := X.size) (n := Y.size) (fun i => ?_) (fun i => ?_) i
    · exact .inl ⟨i, h, hh, r, hr0, by rw [(hl i).1, (hl i).2.1, (hl i).2.2]; rfl⟩
    · exact .inr ⟨i, h, hh, r, hr0, by rw [(hr i).1, (hr i).2.1, (hr i).2.2]; rfl⟩
  · rintro (⟨i, h, hh, r, hr0, rfl⟩ | ⟨i, h, hh, r, hr0, rfl⟩)
    · exact ⟨Fin.castAdd Y.size i, h, hh, r, hr0, by rw [(hl i).1, (hl i).2.1, (hl i).2.2]; rfl⟩
    · exact ⟨Fin.natAdd X.size i, h, hh, r, hr0, by rw [(hr i).1, (hr i).2.1, (hr i).2.2]; rfl⟩

end Canon.SkeinObject

end
