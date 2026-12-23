/-
Crossing numbers of curves are bounded by displacements over the walls of one of them.
-/
import Canon.Surface.ConjugacyProblem.Proofs.Lengths.Crossings
import Canon.Surface.ConjugacyProblem.Proofs.MinimalLifts
import Canon.Surface.ConjugacyProblem.Proofs.Segment.Walls

/-!
# Crossing numbers against displacements

For a simple closed curve `d` which is not null-homotopic, and any curve `c` in minimal position
with it, the crossings of the two are no more than the walls over `d` between any point and its
translate by the deck transformation of a lift of `c`.

## Main results

* `NormalSurfaces.Conjugacy.exists_wallFamily_crossings_le`: the walls and the bound.
-/

noncomputable section

open Set Function Filter Surface Topology Canon
open scoped Manifold ContDiff Topology

namespace NormalSurfaces.Conjugacy

variable {F : Type} [TopologicalSpace F] [T2Space F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  [IsManifold (𝓡 2) ∞ F]

omit [T2Space F] [IsManifold (𝓡 2) ∞ F] in
/-- Two curves have as many common points as there are times of a period of one on the other. -/
theorem encard_times_eq (c : SimpleClosedCurve (𝓡 2) F) (A : Set F) :
    (Ico (0 : ℝ) 1 ∩ c.toFun ⁻¹' A).encard = (c.range ∩ A).encard := by
  have hi : InjOn c.toFun (Ico (0 : ℝ) 1) := by
    have := c.injOn_Ico 0
    rwa [zero_add] at this
  rw [← (hi.mono inter_subset_left).encard_image, image_inter_preimage,
    show c.toFun '' Ico 0 1 = c.range from ?_]
  refine (image_subset_range _ _).antisymm ?_
  rintro _ ⟨t, rfl⟩
  refine ⟨Int.fract t, ⟨Int.fract_nonneg t, Int.fract_lt_one t⟩, ?_⟩
  rw [Int.fract, show t - (⌊t⌋ : ℝ) = t - ⌊t⌋ * 1 by ring, c.periodic.sub_int_mul_eq]

variable [ConnectedSpace F] {E : Type} [TopologicalSpace E] [SimplyConnectedSpace E]
  [LocallyPathConnectedSpace E] {p : E → F}

/-- **Crossing numbers against displacements.**  The walls over a curve bound its crossings with
every curve in minimal position by the displacement of any point off it. -/
theorem exists_wallFamily_crossings_le (o : ManifoldOrientation (𝓡 2) F)
    (d : SimpleClosedCurve (𝓡 2) F) (hd : ∀ z, ¬ LoopHomotopic d.toFun fun _ => z)
    (hp : IsCoveringMap p) (hps : Surjective p) :
    ∃ W : TwoSidedFamily Unit F E, W.proj = p ∧ (∀ i, W.set i = d.range) ∧
      ∀ c : SimpleClosedCurve (𝓡 2) F, d.IsTransverse c → c.IsMinimalWith d →
        ∀ (γ : C(ℝ, E)) (g : deckTransformations p), (∀ t, p (γ t) = c t) →
          (∀ t, γ (t + 1) = g • γ t) → ∀ q, p q ∉ d.range →
            (c.range ∩ d.range).ncard ≤ (sepWalls W q (g.1 q)).ncard := by
  obtain ⟨W, rfl, hset, hflip⟩ := exists_wallFamily o d hp
  refine ⟨W, rfl, hset, fun c ht hm γ g hγ hg q hq => ?_⟩
  have honce : ∀ (D : W.Wall) s t, γ s ∈ D.1.2 → γ t ∈ D.1.2 → s = t := fun D s t hs htD => by
    refine eq_of_mem_component o ht hd hm hp hps hγ hg ?_ ?_
    · rw [← hγ, ← hset D.1.1]
      exact D.proj_mem hs
    · rwa [← hset D.1.1, ← D.eq_connectedComponentIn hs]
  have h := encard_times_le_sepWalls (F := W) hg honce
    (fun D a t b htD hat htb => hflip ht hγ hat htb htD fun s _ hs => honce D s t hs htD)
    (q := q)
    (by rwa [show (⋃ i, W.set i) = d.range from (iUnion_congr hset).trans (iUnion_const _)])
    ()
  rw [hset, show (fun s => W.proj (γ s)) = c.toFun from funext hγ, encard_times_eq,
    ← (finite_inter_range o ht.symm).cast_ncard_eq] at h
  exact_mod_cast h

end NormalSurfaces.Conjugacy

end
