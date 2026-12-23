import Canon.Other.Proofs.Skein.SkeinModule.Map

/-!
# Skein relations in a piece of a manifold

Let `f` be an injective immersion. Framed points whose images form a framed link form a framed
link themselves, and a local model in the range of `f` is a local model in the source. So skein
relations between links in an open piece can be checked in the ambient manifold.
-/

noncomputable section

open Module
open scoped Manifold ContDiff

namespace Canon

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  [IsManifold J ∞ N] {f : M → N}

omit [IsManifold I ∞ M] [IsManifold J ∞ N] in
/-- The tangent map of an injective immersion is injective. -/
lemma injective_tangentMap (hinj : Function.Injective f)
    (himm : ∀ x, Function.Injective (mfderiv I J f x)) :
    Function.Injective (tangentMap I J f) := by
  rintro ⟨x, v⟩ ⟨y, w⟩ h
  obtain rfl : x = y := hinj (congrArg (fun p => p.proj) h)
  exact congrArg _ (himm x (eq_of_heq (Bundle.TotalSpace.mk.inj h).2))

/-- Smooth families of framed points that an injective immersion sends to a framed link band are
a framed link band. -/
lemma IsFramedLinkBand.of_map {n : ℕ} {band : Fin n → ℝ → TangentBundle I M}
    (hs : ∀ i, ContMDiff 𝓘(ℝ) I.tangent ∞ (band i)) (hf : ContMDiff I J ∞ f)
    (hinj : Function.Injective f) (himm : ∀ x, Function.Injective (mfderiv I J f x))
    (h : IsFramedLinkBand fun i t => tangentMap I J f (band i t)) : IsFramedLinkBand band := by
  refine ⟨hs, fun i t => injective_tangentMap hinj himm (h.periodic i t),
    fun i j s t hst => h.injective i j s t (congrArg f hst), fun i t => ?_⟩
  set γ : ℝ → M := fun u => (band i u).proj
  have hd : MDifferentiableAt 𝓘(ℝ) I γ t :=
    ((Bundle.contMDiff_proj (IB := I) (TangentSpace I : M → Type _)).comp
      (hs i)).mdifferentiableAt (by simp)
  have hv : curveVelocity J (f ∘ γ) t = mfderiv I J f (γ t) (curveVelocity I γ t) := by
    rw [curveVelocity, mfderiv_comp t (hf.mdifferentiableAt (by simp)) hd]
    rfl
  have hi : LinearIndependent ℝ (M := TangentSpace J (f (γ t)))
      ![curveVelocity J (f ∘ γ) t, mfderiv I J f (γ t) (band i t).2] := h.independent i t
  rw [hv] at hi
  refine LinearIndependent.of_comp (mfderiv I J f (γ t)).toLinearMap ?_
  convert hi using 1
  funext j
  fin_cases j <;> rfl

namespace Skein

/-- A local model of the image of a link, in coordinates that factor through an injective
immersion, is a local model of the link. -/
lemma AgreesWith.of_map {φ : EuclideanSpace ℝ (Fin 3) → M} {K : Set (TangentBundle J N)}
    {S : Set (EuclideanSpace ℝ (Fin 3))} {L : FramedLink I M} {L' : FramedLink J N}
    (h : AgreesWith (f ∘ φ) K S L') (hφ : ContMDiff (𝓡 3) I ∞ φ) (hf : ContMDiff I J ∞ f)
    (hinj : Function.Injective f) (himm : ∀ x, Function.Injective (mfderiv I J f x))
    (hL : L'.support = tangentMap I J f '' L.support) :
    AgreesWith φ (tangentMap I J f ⁻¹' K) S L := by
  have hc : localPiece (I := J) (f ∘ φ) S = tangentMap I J f '' localPiece φ S := by
    rw [localPiece, localPiece, Set.image_image,
      tangentMap_comp (hf.mdifferentiable (by simp)) (hφ.mdifferentiable (by simp))]
    rfl
  refine ⟨Set.disjoint_left.2 ?_, ?_⟩
  · rintro _ ⟨q, hq, rfl⟩ ⟨p, hp, e⟩
    exact h.1.notMem_of_mem_left ⟨_, hq, rfl⟩ ⟨p, hp, congrArg f e⟩
  · have he := injective_tangentMap hinj himm
    rw [← Set.preimage_image_eq L.support he, ← hL, h.2, hc, Set.preimage_union,
      Set.preimage_image_eq _ he]

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] {o : ManifoldOrientation I M}
  {o' : ManifoldOrientation J N}

/-- Coordinates in the source of an orientation preserving injective map are positive when their
composite with it is. -/
lemma IsPositiveEmbedding.of_comp {φ : EuclideanSpace ℝ (Fin 3) → M}
    (h : IsPositiveEmbedding o' (f ∘ φ)) (hφ : ContMDiff (𝓡 3) I ∞ φ) (hf : ContMDiff I J ∞ f)
    (hinj : Function.Injective f) (ho : IsOrientationPreserving o o' f) :
    IsPositiveEmbedding o φ := by
  obtain ⟨hemb, -, h', hpos⟩ := h
  refine ⟨.of_continuous_injective_isOpenMap hφ.continuous hemb.injective.of_comp fun U hU => ?_,
    hφ, (ho (φ 0)).choose.symm.trans h', fun p => ?_⟩
  · rw [← Set.preimage_image_eq (φ '' U) hinj, Set.image_image]
    exact (hemb.isOpenMap U hU).preimage hf.continuous
  · obtain ⟨e, hA⟩ := ho (φ p)
    refine (hA _).2 ?_
    have hd : differential (𝓡 3) J (f ∘ φ) p =
        (differential I J f (φ p)).comp (differential (𝓡 3) I φ p) :=
      mfderiv_comp p (hf.mdifferentiableAt (by simp)) (hφ.mdifferentiableAt (by simp))
    have hp := hpos p
    rw [hd] at hp
    exact hp

end Skein

end Canon

end
