import Canon.Other.Proofs.Skein.SkeinModule.Map

/-!
# Pairing a union of embedded links with a link outside

Let `g` and `h` be embeddings of `M₁` and `M₂` in `M` with disjoint ranges and `f` an embedding of
`M` in `N`. Adding a link outside the range of `f` to the image of `g L₁ ⊔ h L₂` is the same as
adding a larger link outside the range of `f ∘ g` to the image of `L₁`.
-/

noncomputable section

open scoped Manifold ContDiff

namespace Canon

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  [IsManifold J ∞ N]
  {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
  {H₁ : Type*} [TopologicalSpace H₁]
  {I₁ : ModelWithCorners ℝ E₁ H₁} {M₁ : Type*} [TopologicalSpace M₁] [ChartedSpace H₁ M₁]
  [IsManifold I₁ ∞ M₁]
  {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
  {H₂ : Type*} [TopologicalSpace H₂]
  {I₂ : ModelWithCorners ℝ E₂ H₂} {M₂ : Type*} [TopologicalSpace M₂] [ChartedSpace H₂ M₂]
  [IsManifold I₂ ∞ M₂]
  {f : M → N} {g : M₁ → M} {h : M₂ → M}

omit [TopologicalSpace M₁] in
lemma FramedLink.disjoint_map_union_range (hh : ContMDiff I₂ I ∞ h)
    (hhinj : Function.Injective h) (hhimm : ∀ x, Function.Injective (mfderiv I₂ I h x))
    (hf : ContMDiff I J ∞ f) (hinj : Function.Injective f)
    (himm : ∀ x, Function.Injective (mfderiv I J f x))
    {K : FramedLink J N} (hK : Disjoint K.image (Set.range f))
    (hgh : Disjoint (Set.range g) (Set.range h)) (L₂ : FramedLink I₂ M₂) :
    Disjoint (((L₂.map hh hhinj hhimm).map hf hinj himm).union K
      (FramedLink.disjoint_image_map _ hf hinj himm hK)).image (Set.range (f ∘ g)) := by
  rw [FramedLink.image_union, FramedLink.image_map, FramedLink.image_map,
    Set.disjoint_union_left]
  refine ⟨?_, hK.mono_right (Set.range_comp_subset_range _ _)⟩
  rw [Set.range_comp]
  exact ((Set.disjoint_image_iff hinj).2 hgh.symm).mono_left
    (Set.image_mono (Set.image_subset_range _ _))

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] [FiniteDimensional ℝ E₁]
  {o : ManifoldOrientation I M} {o' : ManifoldOrientation J N}
  {o₁ : ManifoldOrientation I₁ M₁}
  {R : Type*} [CommRing R] {A : Rˣ}

/-- The image of `g L₁ ⊔ h L₂` beside `K` is the image of `L₁` along `f ∘ g` beside the union of
the image of `h L₂` with `K`. -/
lemma SkeinModule.unionMap_mk_union (hf : ContMDiff I J ∞ f) (hinj : Function.Injective f)
    (ho : IsOrientationPreserving o o' f)
    (hg : ContMDiff I₁ I ∞ g) (hginj : Function.Injective g)
    (hgo : IsOrientationPreserving o₁ o g)
    (hh : ContMDiff I₂ I ∞ h) (hhinj : Function.Injective h)
    (hhimm : ∀ x, Function.Injective (mfderiv I₂ I h x))
    (hgh : Disjoint (Set.range g) (Set.range h))
    (K : FramedLink J N) (hK : Disjoint K.image (Set.range f))
    (L₁ : FramedLink I₁ M₁) (L₂ : FramedLink I₂ M₂)
    (hd : Disjoint (L₁.map hg hginj hgo.injective_mfderiv).image (L₂.map hh hhinj hhimm).image) :
    unionMap R A hf hinj ho K hK
        (mk o R A ((L₁.map hg hginj hgo.injective_mfderiv).union (L₂.map hh hhinj hhimm) hd)) =
      unionMap R A (hf.comp hg) (hinj.comp hginj)
        (ho.comp hgo (hf.mdifferentiable (by simp)) (hg.mdifferentiable (by simp)))
        (((L₂.map hh hhinj hhimm).map hf hinj ho.injective_mfderiv).union K
          (FramedLink.disjoint_image_map _ _ _ _ hK))
        (FramedLink.disjoint_map_union_range hh hhinj hhimm hf hinj ho.injective_mfderiv hK hgh L₂)
        (mk o₁ R A L₁) := by
  rw [unionMap_mk, unionMap_mk]
  refine mk_eq_mk_of_isIsotopic (.rel _ _ (.of_band_eq (finCongr (Nat.add_assoc _ _ _))
    (fun _ => false) fun i t => ?_))
  suffices key : ∀ i : Fin (L₁.numComponents + L₂.numComponents + K.numComponents),
      Fin.append (fun j t => tangentMap I₁ J (f ∘ g) (L₁.band j t))
      (Fin.append (fun j t => tangentMap I J f (tangentMap I₂ I h (L₂.band j t))) K.band)
      (Fin.cast (Nat.add_assoc _ _ _) i) t =
    Fin.append (fun j t => tangentMap I J f
      (Fin.append (fun j t => tangentMap I₁ I g (L₁.band j t))
        (fun j t => tangentMap I₂ I h (L₂.band j t)) j t))
      K.band i t from key i
  rw [tangentMap_comp (hf.mdifferentiable (by simp)) (hg.mdifferentiable (by simp))]
  intro i
  induction i using Fin.addCases with
  | left j =>
    induction j using Fin.addCases with
    | left k =>
      rw [Fin.append_left, Fin.append_left]
      erw [show Fin.cast (Nat.add_assoc _ _ _) (Fin.castAdd K.numComponents
        (Fin.castAdd L₂.numComponents k)) = Fin.castAdd _ k from Fin.ext rfl, Fin.append_left]
      rfl
    | right k =>
      rw [Fin.append_left, Fin.append_right]
      erw [show Fin.cast (Nat.add_assoc _ _ _) (Fin.castAdd K.numComponents
        (Fin.natAdd L₁.numComponents k)) = Fin.natAdd _ (Fin.castAdd _ k) from Fin.ext rfl,
        Fin.append_right, Fin.append_left]
  | right k =>
    rw [Fin.append_right]
    erw [show Fin.cast (Nat.add_assoc _ _ _)
      (Fin.natAdd (L₁.numComponents + L₂.numComponents) k) = Fin.natAdd _ (Fin.natAdd _ k) from
      Fin.ext (Nat.add_assoc _ _ _), Fin.append_right, Fin.append_right]

end Canon
