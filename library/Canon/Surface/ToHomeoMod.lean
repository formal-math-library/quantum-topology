import Canon.Lemmas.Surface.PointPush.IsotopyOrientation

/-!
# From mapping classes of diffeomorphisms to mapping classes of homeomorphisms

An orientation-preserving diffeomorphism is an orientation-preserving homeomorphism and a smooth
isotopy is an isotopy, so that forgetting smoothness is a homomorphism of mapping class groups.

## Main definitions

* `Surface.Mod.toHomeoMod o P`: the homomorphism from `Surface.Mod o P` to `Surface.HomeoMod o P`.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Surface

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  (o : Manifold.Orientation I S) (P : Set S)

/-- The homomorphism that **forgets smoothness**: the mapping class of a diffeomorphism goes to
the mapping class of the same map as a homeomorphism.

See more: koberda-santharoubane-quotients-surface-groups-homology p.4
Convention: stated for every oriented manifold of finite dimension and every set of marked points; that it is bijective for compact surfaces is a theorem and no part of the definition. -/
def Mod.toHomeoMod : Mod o P →* HomeoMod o P :=
  QuotientGroup.map (smoothIsotopicToOne o P) (Homeomorph.isotopicToOne (homeoGroup o P))
    (Subgroup.inclusion (diffeoGroup_le_homeoGroup P)) fun _ hf =>
      Homeomorph.mem_isotopicToOne.2 <| by
        obtain ⟨F, h0, h1, hF⟩ :=
          Homeomorph.isotopicThrough_iff.1 (SmoothIsotopicThrough.isotopicThrough hf)
        exact Homeomorph.isotopicThrough_iff.2 ⟨F, h0, h1, fun t => (hF t).imp fun _ hk =>
          ⟨diffeoGroup_le_homeoGroup P hk.1, hk.2⟩⟩

end Surface
