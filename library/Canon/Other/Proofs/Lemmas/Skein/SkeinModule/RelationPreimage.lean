import Canon.Other.Proofs.Lemmas.Manifold.Orientation.Local
import Canon.Other.Proofs.Lemmas.Skein.IntervalBundle.InteriorTriples
import Canon.Other.Proofs.Lemmas.Skein.SkeinModule.OpenPiece
import Canon.Other.Proofs.Lemmas.Manifold.InjectiveLocalDiffeomorph

/-!
# Skein relations moved by partial embeddings

A skein relation happens in a ball. An injective map that is a local diffeomorphism preserving
orientations on the ball carries it forward, and a ball in the range of an injective local
diffeomorphism carries it back.
-/

noncomputable section

open Set Function Module
open scoped Manifold ContDiff Topology

namespace Canon.Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N]
  [ChartedSpace H' N] [IsManifold J ∞ N] {f : M → N} {φ : EuclideanSpace ℝ (Fin 3) → M}
  {S : Set (EuclideanSpace ℝ (Fin 3))}

omit [IsManifold I ∞ M] [IsManifold J ∞ N] in
/-- A local piece is moved by a map that is differentiable along it. -/
theorem localPiece_comp_map (hφ : ContMDiff (𝓡 3) I ∞ φ)
    (hf : ∀ p, MDifferentiableAt I J f (φ p)) :
    localPiece (I := J) (f ∘ φ) S = tangentMap I J f '' localPiece φ S := by
  rw [localPiece, localPiece, image_image]
  exact image_congr fun p _ => tangentMap_comp_at _ (hf p) (hφ.mdifferentiableAt (by simp))

/-- Agreement with a local model is preserved by an injective map that is differentiable along
the ball, also when framed points that miss the image of the ball are added. -/
theorem AgreesWith.map_union_at {K : Set (TangentBundle I M)} {L : FramedLink I M}
    (h : AgreesWith φ K S L) (hφ : ContMDiff (𝓡 3) I ∞ φ)
    (hf : ∀ p, MDifferentiableAt I J f (φ p)) (hinj : Injective f) {C : Set (TangentBundle J N)}
    (hC : Disjoint (Bundle.TotalSpace.proj '' C) (f '' range φ)) {L' : FramedLink J N}
    (hL' : L'.support = tangentMap I J f '' L.support ∪ C) :
    AgreesWith (f ∘ φ) (tangentMap I J f '' K ∪ C) S L' := by
  refine ⟨?_, ?_⟩
  · rw [image_union, image_image, disjoint_union_left, image_comp f φ]
    refine ⟨?_, hC.mono_right (image_mono (image_subset_range _ _))⟩
    rw [show (fun x => (tangentMap I J f x).proj) = f ∘ Bundle.TotalSpace.proj from rfl,
      image_comp, disjoint_image_iff hinj]
    exact h.1
  · rw [hL', h.2, localPiece_comp_map hφ hf, image_union, union_right_comm]

/-- The framed points that an injective immersion sends into a link agreeing with a local model
in its range agree with that model. -/
theorem AgreesWith.preimage {K : Set (TangentBundle J N)} {L : FramedLink I M}
    {L' : FramedLink J N} (h : AgreesWith (f ∘ φ) K S L') (hφ : ContMDiff (𝓡 3) I ∞ φ)
    (hf : ContMDiff I J ∞ f) (hinj : Injective f) (himm : ∀ x, Injective (mfderiv I J f x))
    (hL : L.support = tangentMap I J f ⁻¹' L'.support) :
    AgreesWith φ (tangentMap I J f ⁻¹' K) S L := by
  refine ⟨disjoint_left.2 ?_, ?_⟩
  · rintro _ ⟨q, hq, rfl⟩ ⟨p, hp, e⟩
    exact h.1.notMem_of_mem_left ⟨_, hq, rfl⟩ ⟨p, hp, congrArg f e⟩
  · rw [hL, h.2, preimage_union, localPiece_comp_map hφ fun _ => hf.mdifferentiableAt (by simp),
      preimage_image_eq _ (injective_tangentMap hinj himm)]

/-- A link that agrees with a local model has the same framed points over a set that misses the
ball as the fixed part. -/
theorem AgreesWith.preimage_of_disjoint {φ : EuclideanSpace ℝ (Fin 3) → N}
    {K : Set (TangentBundle J N)} {L : FramedLink I M} {L' : FramedLink J N}
    (h : AgreesWith φ K S L') (hd : Disjoint (range f) (range φ))
    (hL : L.support = tangentMap I J f ⁻¹' L'.support) :
    L.support = tangentMap I J f ⁻¹' K := by
  rw [hL, h.2, preimage_union, union_eq_left]
  rintro q ⟨p, -, e⟩
  exact (hd.notMem_of_mem_left ⟨q.proj, rfl⟩ ⟨p, congrArg Bundle.TotalSpace.proj e⟩).elim

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] {o : ManifoldOrientation I M}
  {o' : ManifoldOrientation J N}

/-- A positive embedding of space followed by a map that is injective and, on its range, a local
diffeomorphism preserving orientations is a positive embedding. -/
theorem IsPositiveEmbedding.comp_at (hφ : IsPositiveEmbedding o φ) (hinj : Injective f)
    (hf : ∀ p, IsLocalDiffeomorphAt I J ∞ f (φ p))
    (ho : ∀ p, PreservesOrientationAt o o' f (φ p)) : IsPositiveEmbedding o' (f ∘ φ) := by
  obtain ⟨hemb, hsmooth, h, hpos⟩ := hφ
  have hg : ContMDiff (𝓡 3) J ∞ (f ∘ φ) := fun p => (hf p).contMDiffAt.comp p (hsmooth p)
  obtain ⟨h', -⟩ := ho 0
  refine ⟨.of_continuous_injective_isOpenMap hg.continuous (hinj.comp hemb.injective)
    (IsOpenMap.of_nhds_le fun p => ?_), hg, h'.trans h, fun p => ?_⟩
  · obtain ⟨Φ, hΦ, hfΦ⟩ := hf p
    rw [← Filter.map_map, hemb.map_nhds_eq p,
      Filter.map_congr (hfΦ.eventuallyEq_of_mem (Φ.open_source.mem_nhds hΦ)), comp_apply, hfΦ hΦ]
    exact (Φ.toOpenPartialHomeomorph.map_nhds_eq hΦ).ge
  · obtain ⟨_, hA⟩ := ho p
    have hd : differential (𝓡 3) J (f ∘ φ) p =
        (differential I J f (φ p)).comp (differential (𝓡 3) I φ p) :=
      mfderiv_comp p ((hf p).mdifferentiableAt (by simp)) (hsmooth.mdifferentiableAt (by simp))
    rw [hd]
    exact (hA _).1 (hpos p)

/-- A positive embedding into the range of an orientation preserving injective local
diffeomorphism lifts to one into the source. -/
theorem IsPositiveEmbedding.exists_lift [Nonempty M] {φ : EuclideanSpace ℝ (Fin 3) → N}
    (hφ : IsPositiveEmbedding o' φ) (hf : IsLocalDiffeomorph I J ∞ f) (hinj : Injective f)
    (ho : IsOrientationPreserving o o' f) (hr : range φ ⊆ range f) :
    ∃ ψ : EuclideanSpace ℝ (Fin 3) → M, IsPositiveEmbedding o ψ ∧ f ∘ ψ = φ := by
  let Φ := hf.toPartialDiffeomorphOfInjective hinj
  have hs : ContMDiff (𝓡 3) I ∞ fun p => Φ.invFun (φ p) :=
    Φ.contMDiffOn_invFun.comp_contMDiff hφ.2.1 fun p => hr ⟨p, rfl⟩
  have he : f ∘ (fun p => Φ.invFun (φ p)) = φ := funext fun p => invFun_eq (hr ⟨p, rfl⟩)
  exact ⟨_, IsPositiveEmbedding.of_comp (he.symm ▸ hφ) hs hf.contMDiff hinj ho, he⟩

end Canon.Skein

end
