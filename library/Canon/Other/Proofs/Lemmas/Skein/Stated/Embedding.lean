import Canon.Other.Proofs.Lemmas.Manifold.Boundary.Inverse
import Canon.Other.Proofs.Lemmas.Manifold.Orientation.Local
import Canon.Other.Proofs.Lemmas.Skein.StatedComponents.Algebra
import Canon.Other.Proofs.Lemmas.Skein.Stated.SkeinMap

/-!
# Stated skein algebras along open embeddings

An orientation preserving smooth open embedding of surfaces under which two boundary points with
images on one edge lie on one edge carries tangles to tangles and stated skein relations to stated
skein relations. It induces a homomorphism of stated skein algebras.

## Main results

* `Canon.Skein.StatedSkeinAlgebra.exists_embeddingHom`: the homomorphism, which takes a tangle to
  every tangle with the image framed points and signed ends.
-/

noncomputable section

open Set Function TopologicalSpace
open scoped Manifold ContDiff Topology

namespace Canon.Skein

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F]
  {F' : Type*} [TopologicalSpace F'] [ChartedSpace (EuclideanHalfSpace 2) F']
  [IsManifold (𝓡∂ 2) ∞ F']
  {o : ManifoldOrientation (𝓡∂ 2) F} {o' : ManifoldOrientation (𝓡∂ 2) F'} {f : F → F'}

/-- An orientation preserving open embedding is a diffeomorphism onto its range. -/
lemma exists_diffeomorph_range (hf : Topology.IsOpenEmbedding f)
    (hs : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ f) (ho : IsOrientationPreserving o o' f) :
    ∃ ψ : F ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ (⟨range f, hf.isOpen_range⟩ : Opens F'),
      (∀ x, (ψ x : F') = f x) ∧
        IsOrientationPreserving o (o'.restrict ⟨range f, hf.isOpen_range⟩) ψ := by
  set U : Opens F' := ⟨range f, hf.isOpen_range⟩
  let e : F ≃ₜ U := hf.isEmbedding.toHomeomorph
  have hval : Subtype.val ∘ e = f := rfl
  have he : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ e := (ContMDiff.subtypeVal_comp_iff U _).1 (hval ▸ hs)
  have hor : IsOrientationPreserving o (o'.restrict U) e := fun x =>
    PreservesOrientationAt.of_comp_left
      (o'.isOrientationPreserving_restrict U (e x)) (hval ▸ ho x :)
      ((contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp))
      (he.mdifferentiableAt (by simp))
  have hbij : ∀ x, Bijective (mfderiv (𝓡∂ 2) (𝓡∂ 2) e x) := fun x =>
    PreservesOrientation.bijective (E := EuclideanSpace ℝ (Fin 2))
      (F := EuclideanSpace ℝ (Fin 2)) (hor x)
  exact ⟨⟨e.toEquiv, he, contMDiff_symm_of_bijective_mfderiv e he hbij⟩, fun _ => rfl, hor⟩

omit [IsManifold (𝓡∂ 2) ∞ F] [IsManifold (𝓡∂ 2) ∞ F'] in
/-- The tangent map of a map factoring through a diffeomorphism onto an open part. -/
lemma tangentMap_prodMap_eq_opensFramed {U : Opens F'} (ψ : F ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ U)
    (hψ : ∀ x, (ψ x : F') = f x) (q : FramedPoint F) :
    tangentMap thickeningModel thickeningModel (Prod.map f id) q =
      opensFramed U (framedMap ψ q) := by
  have hp : (Prod.map Subtype.val id ∘ thickMap ψ : F × ℝ → F' × ℝ) = Prod.map f id :=
    funext fun z => Prod.ext (hψ z.1) rfl
  rw [← hp, tangentMap_comp_at q
    (((contMDiff_subtype_val (n := ∞)).prodMap
      (contMDiff_id (I := 𝓘(ℝ, ℝ)))).mdifferentiableAt (by simp))
    ((contMDiff_thickMap ψ).mdifferentiableAt (by simp)), tangentMap_opensThick]
  rfl

namespace StatedSkeinAlgebra

variable {R : Type*} [CommRing R] [T2Space F'] (u : Rˣ)

/-- An orientation preserving open embedding that reflects boundary edges induces a homomorphism
of stated skein algebras. It takes a tangle to every tangle with the image framed points and
signed ends. -/
theorem exists_embeddingHom (hf : Topology.IsOpenEmbedding f)
    (hs : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ f) (ho : IsOrientationPreserving o o' f)
    (he : ∀ x y, SameBoundaryEdge (f x) (f y) → SameBoundaryEdge x y) :
    ∃ g : StatedSkeinAlgebra o u →ₐ[R] StatedSkeinAlgebra o' u,
      ∀ (α : StatedTangle F) (β : StatedTangle F'),
        β.support = tangentMap thickeningModel thickeningModel (Prod.map f id) '' α.support →
        β.statedEnds = (fun q : (F × ℝ) × ℤˣ => ((f q.1.1, q.1.2), q.2)) '' α.statedEnds →
        g (mk o u α) = mk o' u β := by
  obtain ⟨ψ, hψ, hor⟩ := exists_diffeomorph_range hf hs ho
  have hU : IsEdgeReflecting ⟨range f, hf.isOpen_range⟩ := fun x y h => by
    obtain ⟨a, rfl⟩ := ψ.surjective x
    obtain ⟨b, rfl⟩ := ψ.surjective y
    exact (he a b (hψ a ▸ hψ b ▸ h :)).map ψ
  obtain ⟨j, hj⟩ := exists_pushOpensHom o' u (R := R) hU
  refine ⟨j.comp (mapHom hor u), fun α β hβ hβ' => ?_⟩
  rw [AlgHom.comp_apply, mapHom_mk, hj]
  have hends : ((α.map ψ).pushOpens hU).statedEnds = β.statedEnds := by
    rw [StatedTangle.statedEnds_pushOpens hU, StatedTangle.statedEnds_map, image_image, hβ']
    exact image_congr fun q _ => Prod.ext (Prod.ext (hψ q.1.1) rfl) rfl
  refine mk_eq_of_isIsotopic (StatedTangle.isIsotopic_of_support_eq ?_ fun p q e => ?_)
  · rw [Tangle.support_pushOpens hU, StatedTangle.support_map, image_image, hβ]
    exact image_congr fun q _ => (tangentMap_prodMap_eq_opensFramed ψ hψ q).symm
  · obtain ⟨q', hq'⟩ : ((((α.map ψ).pushOpens hU).endPoint p).proj,
        ((α.map ψ).pushOpens hU).state p) ∈ β.statedEnds := hends ▸ ⟨p, rfl⟩
    obtain rfl : q' = q := β.endPoint_injective ((congrArg Prod.fst hq').trans e)
    exact congrArg Prod.snd hq'

end StatedSkeinAlgebra

end Canon.Skein

end
