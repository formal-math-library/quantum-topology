import Canon.Other.Proofs.Skein.SkeinModule.Lift
import Canon.Other.Proofs.Lemmas.Manifold.Open.Immersion

/-!
# Maps of skein modules induced by embeddings

An injective smooth orientation preserving map of manifolds induces a linear map of Kauffman
bracket skein modules. More generally it may be combined with a fixed link outside its range,
and two such maps with disjoint ranges combine into a bilinear map.
-/

noncomputable section

open Module
open scoped Manifold ContDiff

namespace Canon

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  [IsManifold J ∞ N]
  {o : ManifoldOrientation I M} {o' : ManifoldOrientation J N} {f : M → N}

lemma IsOrientationPreserving.injective_mfderiv (ho : IsOrientationPreserving o o' f) (x : M) :
    Function.Injective (mfderiv I J f x) :=
  (ho x).bijective.injective

namespace Skein

/-- A map that is smooth, injective and orientation preserving along the range of a positive
embedding of space carries it to a positive embedding of space. -/
lemma IsPositiveEmbedding.comp_of_forall {φ : EuclideanSpace ℝ (Fin 3) → M}
    (hφ : IsPositiveEmbedding o φ) (hf : ∀ p, ContMDiffAt I J ∞ f (φ p))
    (hinj : Set.InjOn f (Set.range φ))
    (ho : ∀ p, PreservesOrientation (differential I J f (φ p)).toLinearMap (o.orient (φ p))
      (o'.orient (f (φ p)))) : IsPositiveEmbedding o' (f ∘ φ) := by
  obtain ⟨hemb, hsmooth, h, hpos⟩ := hφ
  have hg : ContMDiff (𝓡 3) J ∞ (f ∘ φ) := fun p => (hf p).comp p (hsmooth p)
  have hframe : ∀ p, ∃ h' : finrank ℝ E' = 3, IsPositiveFrame (o'.orient (f (φ p)))
      fun i => differential (𝓡 3) J (f ∘ φ) p (EuclideanSpace.single (Fin.cast h' i) (1 : ℝ)) := by
    intro p
    obtain ⟨h', hA⟩ := ho p
    have hd : differential (𝓡 3) J (f ∘ φ) p =
        (differential I J f (φ p)).comp (differential (𝓡 3) I φ p) :=
      mfderiv_comp p ((hf p).mdifferentiableAt (by simp)) (hsmooth.mdifferentiableAt (by simp))
    refine ⟨h'.trans h, ?_⟩
    rw [hd]
    exact (hA _).1 (hpos p)
  obtain ⟨h', -⟩ := hframe 0
  refine ⟨.of_continuous_injective_isOpenMap hg.continuous
    (fun p q e => hemb.injective (hinj (Set.mem_range_self p) (Set.mem_range_self q) e))
    (isOpenMap_of_bijective_mfderiv (hg.of_le (by simp)) fun p => ?_), hg, h', fun p => ?_⟩
  · obtain ⟨_, g, hg₀, -, hgv⟩ := hframe p
    have hli : LinearIndependent ℝ fun i : Fin (finrank ℝ E') =>
        differential (𝓡 3) J (f ∘ φ) p (EuclideanSpace.single (Fin.cast h' i) (1 : ℝ)) := by
      by_contra hn
      exact (g.map_linearDependent _ hn ▸ hgv).false
    set D : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] E' :=
      (differential (𝓡 3) J (f ∘ φ) p).toLinearMap
    have hsurj : Function.Surjective D := by
      rw [← LinearMap.range_eq_top, eq_top_iff, ← hli.span_eq_top_of_card_eq_finrank' (by simp),
        Submodule.span_le, Set.range_subset_iff]
      exact fun i => ⟨_, rfl⟩
    exact ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := D)
      (by rw [finrank_euclideanSpace_fin, h'])).2 hsurj, hsurj⟩
  · exact (hframe p).2

/-- An orientation preserving injective smooth map sends positive embeddings of space to positive
embeddings of space. -/
lemma IsPositiveEmbedding.comp {φ : EuclideanSpace ℝ (Fin 3) → M} (hφ : IsPositiveEmbedding o φ)
    (hf : ContMDiff I J ∞ f) (hinj : Function.Injective f)
    (ho : IsOrientationPreserving o o' f) : IsPositiveEmbedding o' (f ∘ φ) :=
  hφ.comp_of_forall (fun _ => hf.contMDiffAt) hinj.injOn fun _ => ho _

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] in
/-- Agreement with a local model is preserved by maps, also when a set of framed points outside
the range is added. -/
lemma AgreesWith.map_union {φ : EuclideanSpace ℝ (Fin 3) → M}
    {K : Set (TangentBundle I M)} {S : Set (EuclideanSpace ℝ (Fin 3))} {L : FramedLink I M}
    (h : AgreesWith φ K S L) (hφ : ContMDiff (𝓡 3) I ∞ φ) (hf : ContMDiff I J ∞ f)
    (hinj : Function.Injective f) {C : Set (TangentBundle J N)}
    (hC : Disjoint (Bundle.TotalSpace.proj '' C) (Set.range f)) {L' : FramedLink J N}
    (hL' : L'.support = tangentMap I J f '' L.support ∪ C) :
    AgreesWith (f ∘ φ) (tangentMap I J f '' K ∪ C) S L' := by
  refine ⟨?_, ?_⟩
  · rw [Set.image_union, Set.image_image, Set.disjoint_union_left, Set.image_comp f φ]
    refine ⟨?_, hC.mono_right (Set.image_subset_range _ _)⟩
    rw [show (fun x => (tangentMap I J f x).proj) = f ∘ Bundle.TotalSpace.proj from rfl,
      Set.image_comp, Set.disjoint_image_iff hinj]
    exact h.1
  · have hc : localPiece (I := J) (f ∘ φ) S = tangentMap I J f '' localPiece φ S := by
      rw [localPiece, localPiece, Set.image_image,
        tangentMap_comp (hf.mdifferentiable (by simp)) (hφ.mdifferentiable (by simp))]
      rfl
    rw [hL', h.2, hc, Set.image_union, Set.union_right_comm]

/-- Maps, with a link outside the range added, preserve Kauffman triples. -/
lemma IsKauffmanTriple.map_union {L LA LB : FramedLink I M} (h : IsKauffmanTriple o L LA LB)
    (hf : ContMDiff I J ∞ f) (hinj : Function.Injective f)
    (ho : IsOrientationPreserving o o' f) {C : Set (TangentBundle J N)}
    (hC : Disjoint (Bundle.TotalSpace.proj '' C) (Set.range f)) {L' LA' LB' : FramedLink J N}
    (hL : L'.support = tangentMap I J f '' L.support ∪ C)
    (hLA : LA'.support = tangentMap I J f '' LA.support ∪ C)
    (hLB : LB'.support = tangentMap I J f '' LB.support ∪ C) :
    IsKauffmanTriple o' L' LA' LB' := by
  obtain ⟨φ, K, hφ, h, hA, hB⟩ := h
  exact ⟨f ∘ φ, _, hφ.comp hf hinj ho, h.map_union hφ.2.1 hf hinj hC hL,
    hA.map_union hφ.2.1 hf hinj hC hLA, hB.map_union hφ.2.1 hf hinj hC hLB⟩

/-- Maps, with a link outside the range added, preserve extensions by a trivial circle. -/
lemma IsTrivialCircleExtension.map_union {L L₁ : FramedLink I M}
    (h : IsTrivialCircleExtension o L L₁) (hf : ContMDiff I J ∞ f) (hinj : Function.Injective f)
    (ho : IsOrientationPreserving o o' f) {C : Set (TangentBundle J N)}
    (hC : Disjoint (Bundle.TotalSpace.proj '' C) (Set.range f)) {L' L₁' : FramedLink J N}
    (hL : L'.support = tangentMap I J f '' L.support ∪ C)
    (hL₁ : L₁'.support = tangentMap I J f '' L₁.support ∪ C) :
    IsTrivialCircleExtension o' L' L₁' := by
  obtain ⟨φ, hφ, h⟩ := h
  exact ⟨f ∘ φ, hφ.comp hf hinj ho, hL ▸ h.map_union hφ.2.1 hf hinj hC hL₁⟩

end Skein

namespace SkeinModule

variable {R : Type*} [CommRing R] {A : Rˣ}

variable (R A) in
/-- The linear map of skein modules that sends a link `L` to its image under an orientation
preserving embedding `f` together with a fixed link `K` outside the range of `f`. -/
def unionMap (hf : ContMDiff I J ∞ f) (hinj : Function.Injective f)
    (ho : IsOrientationPreserving o o' f) (K : FramedLink J N)
    (hK : Disjoint K.image (Set.range f)) : SkeinModule o R A →ₗ[R] SkeinModule o' R A :=
  lift (fun L => mk o' R A ((L.map hf hinj ho.injective_mfderiv).union K
      (L.disjoint_image_map hf hinj ho.injective_mfderiv hK)))
    (fun L L' h =>
      mk_eq_mk_of_isIsotopic (.rel _ _ (h.map_union hf hinj ho.injective_mfderiv K hK)))
    (fun L LA LB h => mk_kauffmanTriple (h.map_union hf hinj ho hK
      (by rw [FramedLink.support_union, FramedLink.support_map])
      (by rw [FramedLink.support_union, FramedLink.support_map])
      (by rw [FramedLink.support_union, FramedLink.support_map])))
    fun L L' h => mk_trivialCircleExtension (h.map_union hf hinj ho hK
      (by rw [FramedLink.support_union, FramedLink.support_map])
      (by rw [FramedLink.support_union, FramedLink.support_map]))

lemma unionMap_mk (hf : ContMDiff I J ∞ f) (hinj : Function.Injective f)
    (ho : IsOrientationPreserving o o' f) (K : FramedLink J N)
    (hK : Disjoint K.image (Set.range f)) (L : FramedLink I M) :
    unionMap R A hf hinj ho K hK (mk o R A L) =
      mk o' R A ((L.map hf hinj ho.injective_mfderiv).union K
        (L.disjoint_image_map hf hinj ho.injective_mfderiv hK)) :=
  lift_mk ..

variable (R A) in
/-- The linear map of skein modules induced by an orientation preserving embedding: it sends a
link to its image.

-/
def map (hf : ContMDiff I J ∞ f) (hinj : Function.Injective f)
    (ho : IsOrientationPreserving o o' f) : SkeinModule o R A →ₗ[R] SkeinModule o' R A :=
  lift (fun L => mk o' R A (L.map hf hinj ho.injective_mfderiv))
    (fun L L' h => mk_eq_mk_of_isIsotopic
      (FramedLink.IsIsotopic.map (.rel _ _ h) hf hinj ho.injective_mfderiv))
    (fun L LA LB h => mk_kauffmanTriple (h.map_union hf hinj ho (C := ∅) (by simp)
      (by rw [FramedLink.support_map, Set.union_empty])
      (by rw [FramedLink.support_map, Set.union_empty])
      (by rw [FramedLink.support_map, Set.union_empty])))
    fun L L' h => mk_trivialCircleExtension (h.map_union hf hinj ho (C := ∅) (by simp)
      (by rw [FramedLink.support_map, Set.union_empty])
      (by rw [FramedLink.support_map, Set.union_empty]))

lemma map_mk (hf : ContMDiff I J ∞ f) (hinj : Function.Injective f)
    (ho : IsOrientationPreserving o o' f) (L : FramedLink I M) :
    map R A hf hinj ho (mk o R A L) = mk o' R A (L.map hf hinj ho.injective_mfderiv) :=
  lift_mk ..

variable {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂]
  {H₂ : Type*} [TopologicalSpace H₂]
  {I₂ : ModelWithCorners ℝ E₂ H₂} {M₂ : Type*} [TopologicalSpace M₂] [ChartedSpace H₂ M₂]
  [IsManifold I₂ ∞ M₂] {o₂ : ManifoldOrientation I₂ M₂} {g : M₂ → N}

lemma unionMap_comm (hf : ContMDiff I J ∞ f) (hinj : Function.Injective f)
    (ho : IsOrientationPreserving o o' f) (hg : ContMDiff I₂ J ∞ g)
    (hginj : Function.Injective g) (hgo : IsOrientationPreserving o₂ o' g)
    (hfg : Disjoint (Set.range f) (Set.range g)) (L : FramedLink I M) (L₂ : FramedLink I₂ M₂) :
    unionMap R A hg hginj hgo (L.map hf hinj ho.injective_mfderiv)
        (hfg.mono_left (by rw [FramedLink.image_map]; exact Set.image_subset_range _ _))
        (mk o₂ R A L₂) =
      unionMap R A hf hinj ho (L₂.map hg hginj hgo.injective_mfderiv)
        (hfg.symm.mono_left (by rw [FramedLink.image_map]; exact Set.image_subset_range _ _))
        (mk o R A L) := by
  rw [unionMap_mk, unionMap_mk]
  exact mk_eq_mk_of_isIsotopic (.rel _ _ (FramedLink.union_comm_isotopyStep _ _ _))

variable (R A) in
/-- The bilinear map of skein modules that sends a pair of links to the union of their images
under orientation preserving embeddings with disjoint ranges. -/
def union₂ (hf : ContMDiff I J ∞ f) (hinj : Function.Injective f)
    (ho : IsOrientationPreserving o o' f) (hg : ContMDiff I₂ J ∞ g)
    (hginj : Function.Injective g) (hgo : IsOrientationPreserving o₂ o' g)
    (hfg : Disjoint (Set.range f) (Set.range g)) :
    SkeinModule o R A →ₗ[R] SkeinModule o₂ R A →ₗ[R] SkeinModule o' R A :=
  lift (fun L => unionMap R A hg hginj hgo (L.map hf hinj ho.injective_mfderiv)
      (hfg.mono_left (by rw [FramedLink.image_map]; exact Set.image_subset_range _ _)))
    (fun L L' h => hom_ext fun L₂ => by
      rw [unionMap_comm hf hinj ho hg hginj hgo hfg, unionMap_comm hf hinj ho hg hginj hgo hfg,
        mk_eq_mk_of_isIsotopic (.rel _ _ h)])
    (fun L LA LB h => hom_ext fun L₂ => by
      simp only [LinearMap.add_apply, LinearMap.smul_apply,
        unionMap_comm hf hinj ho hg hginj hgo hfg]
      rw [mk_kauffmanTriple h, map_add, map_smul, map_smul])
    fun L L' h => hom_ext fun L₂ => by
      simp only [LinearMap.smul_apply, unionMap_comm hf hinj ho hg hginj hgo hfg]
      rw [mk_trivialCircleExtension h, map_smul]

lemma union₂_mk (hf : ContMDiff I J ∞ f) (hinj : Function.Injective f)
    (ho : IsOrientationPreserving o o' f) (hg : ContMDiff I₂ J ∞ g)
    (hginj : Function.Injective g) (hgo : IsOrientationPreserving o₂ o' g)
    (hfg : Disjoint (Set.range f) (Set.range g)) (L : FramedLink I M) (L₂ : FramedLink I₂ M₂) :
    union₂ R A hf hinj ho hg hginj hgo hfg (mk o R A L) (mk o₂ R A L₂) =
      mk o' R A ((L.map hf hinj ho.injective_mfderiv).union
        (L₂.map hg hginj hgo.injective_mfderiv)
        (L.disjoint_image_map hf hinj ho.injective_mfderiv (hfg.symm.mono_left
          (by rw [FramedLink.image_map]; exact Set.image_subset_range _ _)))) := by
  rw [union₂, lift_mk, unionMap_comm hf hinj ho hg hginj hgo hfg, unionMap_mk]

end SkeinModule

end Canon
