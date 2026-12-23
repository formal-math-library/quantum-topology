/-
Classes represented by fat maps with words of length one are periodic.
-/
import Canon.Lemmas.Surface.FatGraph.UnitRepresentative
import Canon.Surface.NielsenThurstonTypes
import Canon.Surface.NielsenThurstonTypes.Proofs.Baer
import Canon.Surface.Punctured

/-!
# Periodic classes from unit representatives

A class represented by a fat map with words of length one which reaches every dart contains, up
to homotopy, a homeomorphism of finite order; by Baer's theorem that homeomorphism is in the
class, so the class is periodic.

## Main results

* `Surface.FatGraph.Represents.isPeriodicClass_of_unit`: periodicity.
* `Surface.FatGraph.Represents.isPeriodicClass_of_isIrreducible`: the same for irreducible maps.
-/

open scoped Manifold

namespace Surface

namespace FatGraph

variable {G : FatGraph} {S Sbar : Type} [TopologicalSpace S]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) 1 S] [TopologicalSpace Sbar]
  {o : Manifold.Orientation (𝓡 2) S} {ι : S → Sbar} {g n : ℕ} {φ : FatMap G G}
  {f : HomeoMod o (∅ : Set S)}

/-- A class represented by a map with unit words which reaches every dart is periodic. -/
theorem Represents.isPeriodicClass_of_unit (hS : IsPuncturedSurface ι g n)
    (hgn : 2 < 2 * g + n) (hφ : Represents φ f) (h1 : ∀ d, (φ.word d).length = 1)
    (hsurj : ∀ e, ∃ d, e ∈ φ.word d) : IsPeriodicClass f := by
  obtain ⟨η, ψ, rfl, ⟨m, hm, hpow⟩, hom⟩ := hφ.exists_homotopic_of_unit h1 hsurj
  obtain ⟨hψ, hcl⟩ := exists_mem_homeoGroup_mk_eq_of_homotopic hS hgn hom
  exact ⟨⟨ψ, hψ⟩, hcl, m, hm, Subtype.ext (by rw [SubgroupClass.coe_pow]; exact hpow)⟩

/-- An irreducible map with unit words represents a periodic class. -/
theorem Represents.isPeriodicClass_of_isIrreducible (hS : IsPuncturedSurface ι g n)
    (hgn : 2 < 2 * g + n) (hφ : Represents φ f) (h1 : ∀ d, (φ.word d).length = 1)
    (hirr : φ.IsIrreducible) : IsPeriodicClass f :=
  hφ.isPeriodicClass_of_unit hS hgn h1 (φ.forall_exists_mem_word hirr)

end FatGraph

end Surface
