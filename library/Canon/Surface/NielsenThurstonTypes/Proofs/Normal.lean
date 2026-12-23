/-
Normal representatives of mapping classes of punctured surfaces.
-/
import Canon.Lemmas.Surface.FatGraph.Valence
import Canon.Surface.NielsenThurstonTypes.Proofs.Spine

/-!
# Normal representatives on punctured surfaces

* `Surface.FatGraph.Represents.exists_normal_of_isPuncturedSurface`: on a punctured surface of
  negative Euler characteristic every class with a representative has one without unmarked
  vertices of valence one or two which grows no faster and has no more darts.
-/

noncomputable section

open scoped Manifold

namespace Surface

namespace FatGraph

variable {G : FatGraph} {S Sbar : Type} [TopologicalSpace S] [TopologicalSpace Sbar]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) 1 S]
  {o : Manifold.Orientation (𝓡 2) S} {f : HomeoMod o (∅ : Set S)} {ι : S → Sbar} {g n : ℕ}

/-- Normal representatives on a punctured surface of negative Euler characteristic. -/
theorem Represents.exists_normal_of_isPuncturedSurface {k : FatMap G G} (hk : Represents k f)
    (hS : IsPuncturedSurface ι g n) (hχ : 2 < 2 * g + n) :
    ∃ (G' : FatGraph) (k' : FatMap G' G'), Represents k' f ∧ G'.IsNormal ∧
      k'.growth ≤ k.growth ∧ Nat.card G'.Dart ≤ Nat.card G.Dart := by
  have := hS.connectedSpace
  refine hk.exists_normal fun H hH => hH.elim fun θ =>
    ⟨not_isContractible_univ hS hχ θ, fun ⟨hm, hcard⟩ => ?_⟩
  have : IsEmpty {d // d ∈ H.marked} := ⟨fun d => by simpa [hm] using d.2⟩
  have : Nat.card H.blowUp.Dart = 2 := by
    rw [show H.blowUp.Dart = (H.Dart ⊕ ({d // d ∈ H.marked} × Bool)) from rfl, Nat.card_sum]
    simpa [Nat.card_eq_fintype_card] using hcard
  exact (hS.isEmpty_homeomorph_of_card_eq_two hχ H.blowUp this).false θ

end FatGraph

end Surface

end
