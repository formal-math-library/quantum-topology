import Canon.Other.Proofs.Lemmas.TQFT.Collar.Action
import Canon.Other.Proofs.Skein.SkeinAlgebra.Map

/-!
# Skeins acting by zero through a collar, by pairings in space

A skein of a surface `F`, pushed into a closed surface `G` that bounds standard handlebodies, acts
on their state space through a collar. It acts by zero exactly when it pairs to zero, along the
upper half of the collar, with every link of space made of a link of the handlebodies below the
collar and a link outside them.

## Main results

* `Canon.IsBoundaryCollar.operator_eq_zero_iff`: the criterion;
* `Canon.IsBoundaryCollar.operator_eq_zero_of_forall_pairing`: a skein that pairs to zero with
  all outside links along every embedding in space acts by zero.
-/

noncomputable section

open Set
open scoped Manifold ContDiff

namespace Canon

section Pairing

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]
  {E' H' N : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [TopologicalSpace N] [ChartedSpace H' N]
  [IsManifold J ∞ N]
  {E'' H'' P : Type*} [NormedAddCommGroup E''] [NormedSpace ℝ E''] [FiniteDimensional ℝ E'']
  [TopologicalSpace H''] {J' : ModelWithCorners ℝ E'' H''} [TopologicalSpace P]
  [ChartedSpace H'' P] [IsManifold J' ∞ P]
  {o : ManifoldOrientation I M} {o' : ManifoldOrientation J N} {o'' : ManifoldOrientation J' P}
  {R : Type*} [CommRing R] {A : Rˣ} {g : M → N} {f : N → P}

omit [TopologicalSpace M] [FiniteDimensional ℝ E'] [FiniteDimensional ℝ E''] in
/-- A link beside the image of a union stays outside the range of the composite. -/
lemma FramedLink.disjoint_union_map_range_comp {K : FramedLink J N}
    (hK : Disjoint K.image (range g)) (hf : ContMDiff J J' ∞ f) (hfinj : Function.Injective f)
    (hfimm : ∀ x, Function.Injective (mfderiv J J' f x)) {K' : FramedLink J' P}
    (hK' : Disjoint K'.image (range f)) :
    Disjoint ((K.map hf hfinj hfimm).union K'
      (K.disjoint_image_map hf hfinj hfimm hK')).image (range (f ∘ g)) := by
  rw [FramedLink.image_union, disjoint_union_left, FramedLink.image_map, range_comp]
  exact ⟨(Set.disjoint_image_iff hfinj).2 hK, hK'.mono_right (image_subset_range _ _)⟩

/-- Pairing twice, with a link of the middle manifold and then with one outside it, is pairing
once with their union. -/
lemma SkeinModule.unionMap_unionMap (hf : ContMDiff J J' ∞ f) (hfinj : Function.Injective f)
    (hfo : IsOrientationPreserving o' o'' f) (hg : ContMDiff I J ∞ g)
    (hginj : Function.Injective g) (hgo : IsOrientationPreserving o o' g) (K : FramedLink J N)
    (hK : Disjoint K.image (range g)) (K' : FramedLink J' P)
    (hK' : Disjoint K'.image (range f)) (x : SkeinModule o R A) :
    unionMap R A hf hfinj hfo K' hK' (unionMap R A hg hginj hgo K hK x) =
      unionMap R A (hf.comp hg) (hfinj.comp hginj)
        (hfo.comp hgo (hf.mdifferentiable (by simp)) (hg.mdifferentiable (by simp)))
        ((K.map hf hfinj hfo.injective_mfderiv).union K'
          (K.disjoint_image_map hf hfinj hfo.injective_mfderiv hK'))
        (FramedLink.disjoint_union_map_range_comp hK hf hfinj hfo.injective_mfderiv hK') x := by
  refine LinearMap.congr_fun (f := (unionMap R A hf hfinj hfo K' hK').comp
    (unionMap R A hg hginj hgo K hK)) (hom_ext fun L => ?_) x
  rw [LinearMap.comp_apply, unionMap_mk, unionMap_mk, unionMap_mk]
  refine mk_eq_mk_of_isIsotopic ?_
  have hLK : Disjoint ((L.map hg hginj hgo.injective_mfderiv).map hf hfinj
      hfo.injective_mfderiv).image (K.map hf hfinj hfo.injective_mfderiv).image := by
    rw [FramedLink.image_map, FramedLink.image_map (f := f), Set.disjoint_image_iff hfinj]
    exact L.disjoint_image_map hg hginj hgo.injective_mfderiv hK
  have hLK' := (L.map hg hginj hgo.injective_mfderiv).disjoint_image_map hf hfinj
    hfo.injective_mfderiv hK'
  have hKK' := K.disjoint_image_map hf hfinj hfo.injective_mfderiv hK'
  refine Eq.mpr (congrArg₂ FramedLink.IsIsotopic
    (FramedLink.union_congr (FramedLink.map_union_eq _ _ _ hf hfinj hfo.injective_mfderiv hLK)
      rfl _ ?_) (FramedLink.union_congr (L.map_map).symm rfl _ ?_))
    (FramedLink.union_assoc _ _ K' hLK ?_ hKK' ?_)
  all_goals simp only [FramedLink.image_union, disjoint_union_left, disjoint_union_right]
  all_goals first | exact ⟨hLK', hKK'⟩ | exact ⟨hLK, hLK'⟩

end Pairing

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H' G] [IsManifold J ∞ G]
  {o : ManifoldOrientation I F} {o' : ManifoldOrientation J G} {genera : List ℕ}
  {R : Type*} [CommRing R] {A : Rˣ} {e : F → G}
  {c : G × openUnitInterval → standardHandlebodyUnion genera}

namespace IsBoundaryCollar

/-- Half of the height of a collar. -/
def halfHeight : openUnitInterval := ⟨1 / 2, by norm_num, by norm_num⟩

omit [TopologicalSpace F] in
/-- The upper half of a thickening lies above half height. -/
lemma halfHeight_lt_raise (p : F × openUnitInterval) : halfHeight < (Skein.raise p).2 := by
  show (1 / 2 : ℝ) < (1 + p.2) / 2
  linarith [p.2.2.1]

variable (hc : IsBoundaryCollar (Skein.thickeningOrientation o')
  (standardHandlebodyOrientation genera) c)
  (he : ContMDiff I J ∞ e) (hei : Function.Injective e)
  (heo : IsOrientationPreserving o o' e)

/-- The upper half of the thickening of `F`, embedded in the handlebodies through a collar of `G`
and an embedding `e` of `F` in `G`. -/
abbrev upperEmbedding (c : G × openUnitInterval → standardHandlebodyUnion genera) (e : F → G) :
    F × openUnitInterval → standardHandlebodyUnion genera :=
  c ∘ Prod.map e id ∘ Skein.raise

include hc he in
omit [FiniteDimensional ℝ E] [IsManifold I ∞ F] in
/-- The upper embedding is smooth. -/
lemma contMDiff_upperEmbedding : ContMDiff (I.prod 𝓘(ℝ)) (𝓡 3) ∞ (upperEmbedding c e) :=
  hc.contMDiff.comp ((Skein.contMDiff_thicken he).comp Skein.contMDiff_raise)

include hc hei in
omit [FiniteDimensional ℝ E] [TopologicalSpace F] in
/-- The upper embedding is injective. -/
lemma injective_upperEmbedding : Function.Injective (upperEmbedding c e) :=
  hc.injective.comp ((hei.prodMap Function.injective_id).comp Skein.raise_injective)

include hc he heo in
/-- The upper embedding keeps orientations. -/
lemma isOrientationPreserving_upperEmbedding :
    IsOrientationPreserving (Skein.thickeningOrientation o)
      (standardHandlebodyOrientation genera) (upperEmbedding c e) :=
  hc.isOrientationPreserving.comp
    ((Skein.isOrientationPreserving_thicken he heo).comp (Skein.isOrientationPreserving_raise o)
      ((Skein.contMDiff_thicken he).mdifferentiable (by simp))
      (Skein.contMDiff_raise.mdifferentiable (by simp)))
    (hc.contMDiff.mdifferentiable (by simp))
    (((Skein.contMDiff_thicken he).comp Skein.contMDiff_raise).mdifferentiable (by simp))

omit [TopologicalSpace F] [TopologicalSpace G] in
/-- A link below half height misses the upper embedding. -/
lemma disjoint_range_upperEmbedding {K : FramedLink (𝓡 3) (standardHandlebodyUnion genera)}
    (hK : Disjoint K.image (c '' (univ ×ˢ Ici halfHeight))) :
    Disjoint K.image (range (upperEmbedding c e)) := by
  refine hK.mono_right ?_
  rintro _ ⟨p, rfl⟩
  exact ⟨Prod.map e id (Skein.raise p), ⟨mem_univ _, (halfHeight_lt_raise p).le⟩, rfl⟩

variable [J.Boundaryless] [CompactSpace G]
  {Φ : SkeinAlgebra o' R A →ₗ[R] Module.End R (bhmvStateSpace R A genera)}
  (hΦ : ∀ L, IsTQFTOperator hc L (Φ (SkeinAlgebra.mk o' R A L)))

omit [J.Boundaryless] [CompactSpace G] in
include hΦ in
/-- On the vector of a link below half height a skein of `F` acts by being placed in the upper
embedding beside it. -/
theorem operator_map_vector {K : FramedLink (𝓡 3) (standardHandlebodyUnion genera)}
    (hK : Disjoint K.image (c '' (univ ×ˢ Ici halfHeight))) (x : SkeinAlgebra o R A) :
    Φ (SkeinAlgebra.inducedMap R A he hei heo x) (bhmvStateSpace.vector R A K) =
      Submodule.Quotient.mk (SkeinModule.unionMap R A (hc.contMDiff_upperEmbedding he)
        (hc.injective_upperEmbedding hei) (hc.isOrientationPreserving_upperEmbedding he heo) K
        (disjoint_range_upperEmbedding hK) x) := by
  refine LinearMap.congr_fun
    (f := (LinearMap.applyₗ (bhmvStateSpace.vector R A K)).comp
      (Φ.comp (SkeinAlgebra.inducedMap R A he hei heo).toLinearMap))
    (g := (Submodule.mkQ _).comp (SkeinModule.unionMap R A (hc.contMDiff_upperEmbedding he)
      (hc.injective_upperEmbedding hei) (hc.isOrientationPreserving_upperEmbedding he heo) K
      (disjoint_range_upperEmbedding hK))) (SkeinModule.hom_ext fun L => ?_) x
  show Φ (SkeinAlgebra.inducedMap R A he hei heo (SkeinAlgebra.mk o R A L))
      (bhmvStateSpace.vector R A K) = _
  let L' : FramedLink (J.prod 𝓘(ℝ)) (G × openUnitInterval) :=
    L.map ((Skein.contMDiff_thicken he).comp Skein.contMDiff_raise)
      ((hei.prodMap Function.injective_id).comp Skein.raise_injective)
      (injective_mfderiv_comp (Skein.contMDiff_thicken he) Skein.contMDiff_raise
        (Skein.isOrientationPreserving_thicken he heo).injective_mfderiv
        Skein.injective_mfderiv_raise)
  have hL : SkeinAlgebra.inducedMap R A he hei heo (SkeinAlgebra.mk o R A L) =
      SkeinAlgebra.mk o' R A L' := by
    have hr : SkeinAlgebra.mk o R A L = SkeinAlgebra.mk o R A
        (L.map Skein.contMDiff_raise Skein.raise_injective Skein.injective_mfderiv_raise) := by
      refine (SkeinAlgebra.mk_eq_of_isIsotopic o R A ?_).symm
      rw [L.map_congr Skein.raise_eq_vmap]
      exact FramedLink.isIsotopic_map_vmap Skein.upperHalf L
    rw [hr, SkeinAlgebra.inducedMap_mk]
    exact congrArg _ L.map_map
  have himg : L'.image ⊆ univ ×ˢ Ioi halfHeight := by
    rw [FramedLink.image_map]
    rintro _ ⟨p, -, rfl⟩
    exact ⟨mem_univ _, halfHeight_lt_raise p⟩
  have hd : Disjoint (L'.map hc.contMDiff hc.injective hc.injective_mfderiv).image K.image := by
    rw [FramedLink.image_map]
    exact (hK.symm.mono_left (image_mono (himg.trans (prod_mono Subset.rfl Ioi_subset_Ici_self))))
  rw [hL, hΦ L' halfHeight K himg hK hd, bhmvStateSpace.vector]
  show Submodule.Quotient.mk _ = Submodule.Quotient.mk
    (SkeinModule.unionMap R A _ _ _ K _ (SkeinModule.mk _ R A L))
  rw [SkeinModule.unionMap_mk]
  refine congrArg (fun z => Submodule.Quotient.mk (SkeinModule.mk _ R A z)) ?_
  exact FramedLink.union_congr L.map_map rfl _ _

include hΦ in
/-- A skein of `F` acts by zero through the collar exactly when, along the upper embedding in
space, it pairs to zero with every union of a link below half height and a link outside the
handlebodies. -/
theorem operator_eq_zero_iff (x : SkeinAlgebra o R A) :
    Φ (SkeinAlgebra.inducedMap R A he hei heo x) = 0 ↔
      ∀ (K : FramedLink (𝓡 3) (standardHandlebodyUnion genera))
        (hK : Disjoint K.image (c '' (univ ×ˢ Ici halfHeight)))
        (K' : FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)))
        (hK' : Disjoint K'.image
          (range (Subtype.val : standardHandlebodyUnion genera → EuclideanSpace ℝ (Fin 3)))),
        SkeinModule.unionMap R A (contMDiff_subtype_val.comp (hc.contMDiff_upperEmbedding he))
          (Subtype.val_injective.comp (hc.injective_upperEmbedding hei))
          ((isOrientationPreserving_standardHandlebodyOrientation genera).comp
            (hc.isOrientationPreserving_upperEmbedding he heo)
            (contMDiff_subtype_val.mdifferentiable (n := ∞) (by simp))
            ((hc.contMDiff_upperEmbedding he).mdifferentiable (by simp)))
          ((K.map contMDiff_subtype_val Subtype.val_injective
              (isOrientationPreserving_standardHandlebodyOrientation
                genera).injective_mfderiv).union K'
            (K.disjoint_image_map _ _ _ hK'))
          (FramedLink.disjoint_union_map_range_comp (disjoint_range_upperEmbedding hK)
            _ _ _ hK') x = 0 := by
  refine ⟨fun h K hK K' hK' => ?_, fun h => ?_⟩
  · have h' := hc.operator_map_vector he hei heo hΦ hK x
    rw [h, LinearMap.zero_apply] at h'
    have := mem_pairingRadical.1 ((Submodule.Quotient.mk_eq_zero _).1 h'.symm) K' hK'
    exact (SkeinModule.unionMap_unionMap _ _ _ _ _ _ K (disjoint_range_upperEmbedding hK)
      K' hK' x).symm.trans this
  · refine Submodule.linearMap_qext _ (SkeinModule.hom_ext fun K₀ => ?_)
    obtain ⟨K, hK₀, hK⟩ := hc.exists_vector_eq_disjoint (R := R) (A := A) halfHeight K₀
    show Φ _ (bhmvStateSpace.vector R A K₀) = 0
    rw [hK₀, hc.operator_map_vector he hei heo hΦ hK x, Submodule.Quotient.mk_eq_zero,
      mem_pairingRadical]
    intro K' hK'
    exact (SkeinModule.unionMap_unionMap _ _ _ _ _ _ K (disjoint_range_upperEmbedding hK)
      K' hK' x).trans (h K hK K' hK')

include hΦ in
/-- A skein that pairs to zero with all outside links along every orientation preserving embedding
of the thickened surface in space acts by zero through every collar and embedding. -/
theorem operator_eq_zero_of_forall_pairing {x : SkeinAlgebra o R A}
    (hx : ∀ (f : F × openUnitInterval → EuclideanSpace ℝ (Fin 3))
      (hf : ContMDiff (I.prod 𝓘(ℝ)) (𝓡 3) ∞ f) (hinj : Function.Injective f)
      (ho : IsOrientationPreserving (Skein.thickeningOrientation o) (standardOrientation 3) f),
      x ∈ pairingRadical R A hf hinj ho) :
    Φ (SkeinAlgebra.inducedMap R A he hei heo x) = 0 :=
  (hc.operator_eq_zero_iff he hei heo hΦ x).2 fun _ _ _ _ =>
    mem_pairingRadical.1 (hx _ _ _ _) _ _

end IsBoundaryCollar

end Canon
