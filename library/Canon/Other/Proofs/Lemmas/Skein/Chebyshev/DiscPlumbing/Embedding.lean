import Canon.Other.Proofs.Lemmas.Skein.Chebyshev.CoreTransport
import Canon.Other.Proofs.Lemmas.Skein.Chebyshev.DiscPlumbing.Squeeze

/-!
# Embeddings of the thickened twice-punctured disc from maps near its core

A map given near the core of the thickened twice-punctured disc into an oriented manifold,
injective on the core and orientation preserving at its points, yields an orientation preserving
embedding of the whole thickened disc that carries every framed link in the core to its image
under the given map, up to isotopy and also beside a link kept away from it.
-/

noncomputable section

open scoped Manifold ContDiff Topology
open Set Function

namespace Canon.Skein.DiscPlumbing

open TwicePuncturedDisc

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {o : ManifoldOrientation I M}

/-- **Transport by a self crossing.** Let `Φ₀` be smooth near the core, injective on it,
orientation preserving at its points and map it into the open set `N`. Then there is an
orientation preserving embedding `Φ` of the thickened twice-punctured disc into `N` such that, for
every link `L` in the core and every link `C` outside `N`, the link `Φ(L) ∪ C` is isotopic to any
link with the framed points of `Φ₀(L)` and of `C`. -/
theorem exists_embedding_of_core {Φ₀ : twicePuncturedDisc × openUnitInterval → M}
    {O : Set (twicePuncturedDisc × openUnitInterval)} (hO : IsOpen O) (hKO : core ⊆ O)
    (hsmooth : ContMDiffOn discModel I ∞ Φ₀ O) (hinj : InjOn Φ₀ core)
    (hpos : ∀ x ∈ core, PreservesOrientationAt (thickeningOrientation orientation) o Φ₀ x)
    {N : Set M} (hN : IsOpen N) (hKN : MapsTo Φ₀ core N) :
    ∃ (Φ : twicePuncturedDisc × openUnitInterval → M) (hΦ : ContMDiff discModel I ∞ Φ)
      (hΦinj : Injective Φ)
      (hΦo : IsOrientationPreserving (thickeningOrientation orientation) o Φ),
      range Φ ⊆ N ∧
      ∀ L : FramedLink discModel (twicePuncturedDisc × openUnitInterval), L.image ⊆ core →
        ∀ (C L' : FramedLink I M)
          (hd : Disjoint (L.map hΦ hΦinj hΦo.injective_mfderiv).image C.image),
          Disjoint C.image N → L'.support = tangentMap discModel I Φ₀ '' L.support ∪ C.support →
          ((L.map hΦ hΦinj hΦo.injective_mfderiv).union C hd).IsIsotopic L' :=
  exists_embedding_of_squeeze isCompact_core (fun _ hW hKW => exists_squeeze hW hKW)
    hO hKO hsmooth hinj hpos hN hKN

end Canon.Skein.DiscPlumbing

end
