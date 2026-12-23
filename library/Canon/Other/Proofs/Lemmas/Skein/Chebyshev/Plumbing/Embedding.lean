import Canon.Other.Proofs.Lemmas.Skein.Chebyshev.CoreTransport
import Canon.Other.Proofs.Lemmas.Skein.Chebyshev.Plumbing.Squeeze

/-!
# Embeddings of the thickened punctured torus from plumbings

A map given near a plumbing core into an oriented manifold, injective on the core and orientation
preserving at its points, yields an orientation preserving embedding of the whole thickened
punctured torus: first squeeze, then apply the map. The embedding carries every framed link in the
core to a link joined to its image under the given map by a family keeping the numbering.
-/

noncomputable section

open scoped Manifold ContDiff Topology
open Set Function

namespace Canon.Skein.Plumbing

open Torus

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {o : ManifoldOrientation I M}

/-- **Transport by a plumbing.** Let `Φ₀` be smooth near a core, injective on it, orientation
preserving at its points and map it into the open set `N`. Then there is an orientation
preserving embedding `Φ` of the thickened punctured torus into `N` such that, for every link `L`
in the core, a smooth family of links in `N` with the numbering of `L` runs from `Φ₀(L)` to
`Φ(L)`. -/
theorem exists_embedding_of_core {Φ₀ : punctured × openUnitInterval → M}
    {O : Set (punctured × openUnitInterval)} {c b : ℝ} (hc : -1 < c) (hb : b < 1 / 2)
    (hO : IsOpen O) (hKO : core c b ⊆ O) (hsmooth : ContMDiffOn torusModel I ∞ Φ₀ O)
    (hinj : InjOn Φ₀ (core c b))
    (hpos : ∀ x ∈ core c b,
      PreservesOrientationAt (thickeningOrientation puncturedOrientation) o Φ₀ x)
    {N : Set M} (hN : IsOpen N) (hKN : MapsTo Φ₀ (core c b) N) :
    ∃ (Φ : punctured × openUnitInterval → M) (hΦ : ContMDiff torusModel I ∞ Φ)
      (hΦinj : Injective Φ)
      (hΦo : IsOrientationPreserving (thickeningOrientation puncturedOrientation) o Φ),
      range Φ ⊆ N ∧
      ∀ L : FramedLink torusModel (punctured × openUnitInterval), L.image ⊆ core c b →
        ∃ Ψ : Fin L.numComponents → ℝ × ℝ → TangentBundle I M,
          FramedLink.IsSmoothFamily Ψ ∧ (∀ i p, (Ψ i p).proj ∈ N) ∧
          (∀ i t, Ψ i (0, t) = tangentMap torusModel I Φ₀ (L.band i t)) ∧
          ∀ i t, Ψ i (1, t) = (L.map hΦ hΦinj hΦo.injective_mfderiv).band i t :=
  exists_embedding_family_of_squeeze (isCompact_core hc hb)
    (fun _ hW hKW =>
      let ⟨S, hS, hS0, hSinj, hSo, hS1, hSK⟩ := exists_squeeze hW fun _ hx => hKW (Or.inl hx)
      ⟨S, hS, hS0, hSinj, hSo, hS1, hSK c b⟩)
    hO hKO hsmooth hinj hpos hN hKN

end Canon.Skein.Plumbing

end
