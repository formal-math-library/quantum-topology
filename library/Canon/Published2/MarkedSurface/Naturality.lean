/-
Integer laminations carried along isomorphisms, and skein algebras carried along embeddings.
-/
import Canon.Lemmas.Links2.MarkedSurface.EmbeddingIsotopy
import Canon.Lemmas.MarkedSurface.Naturality
import Canon.Lemmas.Skein.MullerTransport.BraceletClass
import Canon.MarkedSurface.IntegerLaminations

/-!
# Naturality of integer laminations and of the skein algebra

An isomorphism from the marked surface `(S, M)` to the marked surface `(T, N)` is a homeomorphism
`h : S ≃ₜ T` with `h '' M = N`.  It moves every curve on `S` to its image on `T`, and in this way
it acts on integer laminations.  The skein algebra at `q = 1` is natural for all embeddings of
surfaces.

## Main definitions

* `Published2.MarkedSurface.laminationMap h hMN`: the image of an integer lamination.
* `Published2.MarkedSurface.skeinMap hT hh hMN hin`: the homomorphism of skein algebras that an
  embedding of marked surfaces induces.
-/

open scoped Manifold ContDiff

namespace Published2.MarkedSurface

open MvPolynomial _root_.MarkedSurface

variable {S T : Type*} [TopologicalSpace S] [TopologicalSpace T] {M : Set S} {N : Set T}

/-- The **image of an integer lamination** `μ` of the marked surface `(S, M)` under an isomorphism
`h` onto the marked surface `(T, N)`: every curve `C` of `μ` is replaced by the curve `h '' C`,
which keeps the weight of `C`.

See more: thurston-positive-basis-skein p.5
See more: thurston-positive-basis-skein p.1
Convention: an isomorphism of marked surfaces is a homeomorphism that maps the marked points onto the marked points; the laminations are collections of curves, not isotopy classes. -/
noncomputable def laminationMap (h : S ≃ₜ T) (hMN : h '' M = N) (μ : integerLaminations M) :
    integerLaminations N :=
  ⟨Finsupp.mapDomain (fun C => h '' C) μ.1, by
    rw [← hMN]
    have := IsIntegerLamination.image μ.2 h
    rwa [Finsupp.equivMapDomain_eq_mapDomain] at this⟩

/-- The homomorphism of skein algebras that sends the class of every curve diagram `K` to the class
of the curve diagram `φ K`, for a map `φ` of curve diagrams that respects the relations. -/
noncomputable def diagramHom (φ : Diagram M → Diagram N)
    (hφ : ∀ f ∈ skeinRelators M, rename φ f ∈ Ideal.span (skeinRelators N)) :
    SkeinAlgebra M →ₐ[ℤ] SkeinAlgebra N :=
  (Ideal.quotientMap (I := Ideal.span (skeinRelators M)) (Ideal.span (skeinRelators N))
    (rename φ).toRingHom (Ideal.span_le.2 hφ)).toIntAlgHom

/-- The **homomorphism of skein algebras induced by an embedding** `h` of the compact marked surface
`(S, M)` in the marked surface `(T, N)`: the homomorphism of algebras `Sk(S, M) → Sk(T, N)` that
sends the class of every curve diagram `K` to the class of the curve diagram `h '' K`.

See more: bullock-przytycki-multiplicative p.2
See more: thurston-positive-basis-skein p.1
See more: thurston-positive-basis-skein p.4
Convention: the skein algebra is the one of marked surfaces at `q = 1`, over the integers, and `S` is compact, as in the second source; under an embedding of marked surfaces the marked points of `S` are the points that go to marked points of `T`, and the image covers a neighbourhood of these. -/
noncomputable def skeinMap [T2Space S] [CompactSpace S] [T2Space T] [SecondCountableTopology T]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [ChartedSpace H T] [IsManifold I ∞ T] (hT : IsMarkedSurface I T N)
    {h : S → T} (hh : Topology.IsEmbedding h) (hMN : h ⁻¹' N = M)
    (hin : h '' M ⊆ interior (Set.range h)) : SkeinAlgebra M →ₐ[ℤ] SkeinAlgebra N :=
  diagramHom
    (fun K => ⟨h '' K, isCurveDiagram_image ⟨hh, hMN, hin⟩
      (isOpen_image_source I hT.finrank_eq_two hh) K.2⟩)
    fun _ => rename_mem_span_skeinRelators ⟨hh, hMN, hin⟩
      (isOpen_image_source I hT.finrank_eq_two hh)
      (hMN ▸ hT.finite.preimage hh.injective.injOn)

end Published2.MarkedSurface
