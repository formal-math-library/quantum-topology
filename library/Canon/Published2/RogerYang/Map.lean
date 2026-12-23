/-
The maps of skein modules of arcs and links induced by embeddings of punctured surfaces.
-/
import Canon.Published2.RogerYang.LinkImage

/-!
# Functoriality of the skein module of arcs and links

Let `f : S → S'` be an embedding of surfaces, such as a diffeomorphism, and let `V` be the set of
punctures of `S'`.  The punctures of `S` are the points that `f` sends to `V`.  Taking images of
generalized framed links respects isotopy and, if `f` preserves orientations, the relations of the
skein module of arcs and links of Roger and Yang, where the variable of a puncture of `S` is that of
its image.

## Main definitions

* `Published2.RogerYang.mapClass`: the induced map of isotopy classes.
* `Published2.RogerYang.mapSkein`: the induced linear map of skein modules.
-/

open scoped Manifold ContDiff
open Function

noncomputable section

namespace Published2.RogerYang

open Skein.RogerYang

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] [T2Space S] {S' : Type*} [TopologicalSpace S']
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S'] [IsManifold (𝓡 2) ∞ S'] [T2Space S'] {V : Set S'}
  {f : S → S'}

/-- The map of isotopy classes of generalized framed links **induced by an embedding** `f : S → S'`
of surfaces: the class of a link goes to the class of its image.

See more: standard textbooks
Convention: as for `mapLink`. -/
def mapClass (hf : IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ f) (hinj : Injective f) :
    LinkClass (f ⁻¹' V) → LinkClass V :=
  Quot.map (mapLink hf hinj) fun _ _ h => h.of_image hf hinj rfl rfl

variable {o : Manifold.Orientation (𝓡 2) S} {o' : Manifold.Orientation (𝓡 2) S'}

/-- The linear map of skein modules of arcs and links **induced by an embedding** `f : S → S'` of
oriented surfaces that preserves the orientations: the class of a generalized framed link goes to
the class of its image.  The variable of a puncture of `S` is the variable `u` of its image.

See more: standard textbooks
Convention: as for `mapLink`. -/
def mapSkein (hf : IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ f) (hinj : Injective f)
    (ho : o.Preserves o' f) (R : Type*) [CommRing R] (s : Rˣ) (u : V → Rˣ) :
    SkeinModule o R s (fun v : f ⁻¹' V => u ⟨f v, v.2⟩) →ₗ[R] SkeinModule o' R s u :=
  Submodule.mapQ _ _ (Finsupp.lmapDomain R R (mapClass hf hinj)) <| Submodule.span_le.2 <| by
    rintro _ (((⟨Lp, LA, LB, h, rfl⟩ | ⟨v, Lp, Ll, Lr, h, rfl⟩) | ⟨L, L', h, rfl⟩) |
      ⟨v, L, L', h, rfl⟩)
    · refine Submodule.subset_span (Or.inl (Or.inl (Or.inl ⟨mapLink hf hinj Lp, mapLink hf hinj LA,
        mapLink hf hinj LB, h.of_image hf hinj ho rfl rfl rfl, ?_⟩)))
      simp only [map_sub, map_smul, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
      rfl
    · refine Submodule.subset_span (Or.inl (Or.inl (Or.inr ⟨⟨f v, v.2⟩, mapLink hf hinj Lp,
        mapLink hf hinj Ll, mapLink hf hinj Lr, h.of_image hf hinj ho rfl rfl rfl, ?_⟩)))
      simp only [map_sub, map_smul, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
      rfl
    · refine Submodule.subset_span (Or.inl (Or.inr ⟨mapLink hf hinj L, mapLink hf hinj L',
        h.of_image hf hinj ho rfl rfl, ?_⟩))
      simp only [map_add, map_smul, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
      rfl
    · refine Submodule.subset_span (Or.inr ⟨⟨f v, v.2⟩, mapLink hf hinj L, mapLink hf hinj L',
        h.of_image hf hinj ho rfl rfl, ?_⟩)
      simp only [map_sub, map_smul, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
      rfl

end Published2.RogerYang
