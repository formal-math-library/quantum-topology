import Canon.Other.Proofs.Lemmas.Manifold.ComponentInduction
import Canon.Other.Proofs.Lemmas.Manifold.Cylinder
import Canon.Other.Proofs.Lemmas.Manifold.DiffeomorphOrientation
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.Components
import Canon.Other.Proofs.Lemmas.TQFT.StandardCollar
import Canon.Other.Proofs.Lemmas.TQFT.StandardSurface.Classification
import Canon.Other.Proofs.Skein.SkeinAlgebra.Map

/-!
# Surfaces with several components bound standard handlebodies

Collars of two lists of standard handlebodies together give a collar of their union, the second
list being lifted, and a collar composed with a diffeomorphism of surfaces is a collar. As
connected closed oriented surfaces are standard surfaces, every closed oriented surface bounds
standard handlebodies, one for each component.

## Main results

* `Canon.IsBoundaryCollar.comp_diffeomorph`: transport along a diffeomorphism;
* `Canon.IsBoundaryCollar.union`: the collar of a disjoint union;
* `Canon.StandardCollar.exists_isBoundaryCollar_closedSurface`: every closed oriented surface has a collar.
-/

noncomputable section

open Set Topology
open scoped Manifold ContDiff

namespace Canon

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F]

namespace BHMVPlanar

variable (g : ℕ) (l : List ℕ)

/-- The inclusion of the first handlebody is an open embedding. -/
theorem isOpenEmbedding_firstIncl : IsOpenEmbedding (firstIncl g l) :=
  .of_comp (firstIncl g l) (standardHandlebodyUnion (g :: l)).isOpenEmbedding'
    (standardHandlebodyUnion [g]).isOpenEmbedding'

/-- The inclusion of the other handlebodies is an open embedding. -/
theorem isOpenEmbedding_restIncl : IsOpenEmbedding (restIncl g l) :=
  .of_comp (restIncl g l) (standardHandlebodyUnion (g :: l)).isOpenEmbedding'
    ((Homeomorph.addRight
      ((2 : ℝ) • EuclideanSpace.single (2 : Fin 3) (1 : ℝ))).isOpenEmbedding.comp
        (standardHandlebodyUnion l).isOpenEmbedding')

/-- The first handlebody and the others make up the whole. -/
theorem range_firstIncl_union_range_restIncl :
    range (firstIncl g l) ∪ range (restIncl g l) = univ := by
  refine eq_univ_of_forall fun x => ((mem_union_cons g l).1 x.2).imp
    (fun h => ⟨⟨x, h⟩, rfl⟩) fun h => ⟨⟨_, h⟩, Subtype.ext ?_⟩
  simp [restIncl, raiseTwo, lowerTwo]

end BHMVPlanar

namespace IsBoundaryCollar

section Diffeomorph

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H' G] [IsManifold J ∞ G]
  {U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3))} {oU : ManifoldOrientation (𝓡 3) U}
  {o : ManifoldOrientation I F} {o' : ManifoldOrientation J G}
  {c : G × openUnitInterval → U}

/-- A collar composed with an orientation preserving diffeomorphism of surfaces is a collar. -/
theorem comp_diffeomorph (hc : IsBoundaryCollar (Skein.thickeningOrientation o') oU c)
    (e : F ≃ₘ^∞⟮I, J⟯ G) (he : IsOrientationPreserving o o' e) :
    IsBoundaryCollar (Skein.thickeningOrientation o) oU (c ∘ Prod.map e id) := by
  have ho := hc.isOrientationPreserving.comp
    (Skein.isOrientationPreserving_thicken e.contMDiff he)
    (hc.contMDiff.mdifferentiable (by simp))
    ((Skein.contMDiff_thicken e.contMDiff).mdifferentiable (by simp))
  have himg : ∀ t : openUnitInterval,
      (c ∘ Prod.map e id) '' (univ ×ˢ Ioi t) = c '' (univ ×ˢ Ioi t) := fun t => by
    rw [image_comp, prodMap_image_prod, image_univ, (EquivLike.surjective e).range_eq, image_id]
  exact ⟨hc.contMDiff.comp (Skein.contMDiff_thicken e.contMDiff), fun p => (ho p).bijective,
    hc.isOpenEmbedding.comp (e.toHomeomorph.isOpenEmbedding.prodMap IsOpenEmbedding.id), ho,
    fun t => himg t ▸ hc.isCompact_compl t,
    fun K hK => (hc.exists_disjoint K hK).imp fun t ht => (himg t).symm ▸ ht⟩

end Diffeomorph

section Union

open BHMVPlanar

variable {g : ℕ} {l : List ℕ}
  {F' : Type*} [TopologicalSpace F'] [ChartedSpace H F'] [IsManifold I ∞ F']
  {o : ManifoldOrientation I F} {o' : ManifoldOrientation I F'}

/-- The map of a thickened disjoint union into the handlebodies of `g :: l` made of maps of the
two thickened parts. -/
def sumCollar (c : F × openUnitInterval → standardHandlebodyUnion [g])
    (c' : F' × openUnitInterval → standardHandlebodyUnion l) :
    (F ⊕ F') × openUnitInterval → standardHandlebodyUnion (g :: l) :=
  Sum.elim (firstIncl g l ∘ c) (restIncl g l ∘ c') ∘ Homeomorph.sumProdDistrib

/-- Two collars together are a collar of the disjoint union. -/
theorem union {c : F × openUnitInterval → standardHandlebodyUnion [g]}
    {c' : F' × openUnitInterval → standardHandlebodyUnion l}
    (hc : IsBoundaryCollar (Skein.thickeningOrientation o) (standardHandlebodyOrientation [g]) c)
    (hc' : IsBoundaryCollar (Skein.thickeningOrientation o')
      (standardHandlebodyOrientation l) c') :
    IsBoundaryCollar (Skein.thickeningOrientation (o.sum o'))
      (standardHandlebodyOrientation (g :: l)) (sumCollar c c') := by
  have hl : IsLocalDiffeomorph (I.prod 𝓘(ℝ)) (I.prod 𝓘(ℝ)) ∞
      (Prod.map (Sum.inl : F → F ⊕ F') (id : openUnitInterval → openUnitInterval)) :=
    isLocalDiffeomorph_inl.prodMap (Diffeomorph.refl 𝓘(ℝ) _ ∞).isLocalDiffeomorph
  have hr : IsLocalDiffeomorph (I.prod 𝓘(ℝ)) (I.prod 𝓘(ℝ)) ∞
      (Prod.map (Sum.inr : F' → F ⊕ F') (id : openUnitInterval → openUnitInterval)) :=
    isLocalDiffeomorph_inr.prodMap (Diffeomorph.refl 𝓘(ℝ) _ ∞).isLocalDiffeomorph
  have hs : ContMDiff (I.prod 𝓘(ℝ)) (𝓡 3) ∞ (sumCollar c c') := by
    rintro ⟨x | x, t⟩
    · exact (hl (x, t)).contMDiffAt_comp_iff_o.1
        ((contMDiff_firstIncl g l).comp hc.contMDiff (x, t))
    · exact (hr (x, t)).contMDiffAt_comp_iff_o.1
        ((contMDiff_restIncl g l).comp hc'.contMDiff (x, t))
  have ho : IsOrientationPreserving (Skein.thickeningOrientation (o.sum o'))
      (standardHandlebodyOrientation (g :: l)) (sumCollar c c') := by
    rintro ⟨x | x, t⟩
    · exact PreservesOrientationAt.of_comp_right (g := sumCollar c c')
        (f := Prod.map Sum.inl id) (x := (x, t))
        (Skein.isOrientationPreserving_thicken ContMDiff.inl
          (o.isOrientationPreserving_inl o') (x, t))
        ((isOrientationPreserving_firstIncl g l).comp hc.isOrientationPreserving
          ((contMDiff_firstIncl g l).mdifferentiable (by simp))
          (hc.contMDiff.mdifferentiable (by simp)) (x, t))
        ((hs.mdifferentiable (by simp)) _) ((hl.mdifferentiable (by simp)) _)
    · exact PreservesOrientationAt.of_comp_right (g := sumCollar c c')
        (f := Prod.map Sum.inr id) (x := (x, t))
        (Skein.isOrientationPreserving_thicken ContMDiff.inr
          (o.isOrientationPreserving_inr o') (x, t))
        ((isOrientationPreserving_restIncl g l).comp hc'.isOrientationPreserving
          ((contMDiff_restIncl g l).mdifferentiable (by simp))
          (hc'.contMDiff.mdifferentiable (by simp)) (x, t))
        ((hs.mdifferentiable (by simp)) _) ((hr.mdifferentiable (by simp)) _)
  have h₁ := isOpenEmbedding_firstIncl g l
  have h₂ := isOpenEmbedding_restIncl g l
  have hdis := disjoint_range_firstIncl_restIncl g l
  have hcov := range_firstIncl_union_range_restIncl g l
  have himg : ∀ t : openUnitInterval, sumCollar c c' '' (univ ×ˢ Ioi t) =
      firstIncl g l '' (c '' (univ ×ˢ Ioi t)) ∪ restIncl g l '' (c' '' (univ ×ˢ Ioi t)) := by
    refine fun t => Set.ext fun y => ⟨?_, ?_⟩
    · rintro ⟨⟨x | x, s⟩, hs, rfl⟩
      exacts [.inl ⟨_, ⟨(x, s), ⟨mem_univ _, hs.2⟩, rfl⟩, rfl⟩,
        .inr ⟨_, ⟨(x, s), ⟨mem_univ _, hs.2⟩, rfl⟩, rfl⟩]
    · rintro (⟨_, ⟨⟨x, s⟩, hs, rfl⟩, rfl⟩ | ⟨_, ⟨⟨x, s⟩, hs, rfl⟩, rfl⟩)
      exacts [⟨(.inl x, s), ⟨mem_univ _, hs.2⟩, rfl⟩, ⟨(.inr x, s), ⟨mem_univ _, hs.2⟩, rfl⟩]
  have hcompl : IsCompl (range (firstIncl g l)) (range (restIncl g l)) :=
    ⟨hdis, codisjoint_iff.2 hcov⟩
  have hemb : IsOpenEmbedding (sumCollar c c') := by
    refine .of_continuous_injective_isOpenMap hs.continuous ?_ ?_
    · refine Function.Injective.comp ((h₁.injective.comp hc.injective).sumElim
        (h₂.injective.comp hc'.injective) fun a b => ?_) Homeomorph.sumProdDistrib.injective
      exact fun h => Set.disjoint_left.1 hdis ⟨c a, rfl⟩ ⟨c' b, h.symm⟩
    · exact ((h₁.comp hc.isOpenEmbedding).isOpenMap.sumElim
        (h₂.comp hc'.isOpenEmbedding).isOpenMap).comp Homeomorph.sumProdDistrib.isOpenMap
  refine ⟨hs, fun p => (ho p).bijective, hemb, ho, fun t => ?_, fun K hK => ?_⟩
  · have : (sumCollar c c' '' (univ ×ˢ Ioi t))ᶜ =
        firstIncl g l '' (c '' (univ ×ˢ Ioi t))ᶜ ∪
          restIncl g l '' (c' '' (univ ×ˢ Ioi t))ᶜ := by
      rw [himg]
      refine Set.ext fun y => ?_
      rcases hcov.ge (mem_univ y) with ⟨x, rfl⟩ | ⟨x, rfl⟩
      · have : ∀ z, restIncl g l z ≠ firstIncl g l x := fun z h =>
          Set.disjoint_left.1 hdis ⟨x, rfl⟩ ⟨z, h⟩
        simp [h₁.injective.mem_set_image, mem_image (f := restIncl g l), this]
      · have : ∀ z, firstIncl g l z ≠ restIncl g l x := fun z h =>
          Set.disjoint_left.1 hdis ⟨z, h⟩ ⟨x, rfl⟩
        simp [h₂.injective.mem_set_image, mem_image (f := firstIncl g l), this]
    rw [this]
    exact ((hc.isCompact_compl t).image h₁.continuous).union
      ((hc'.isCompact_compl t).image h₂.continuous)
  · obtain ⟨t₁, ht₁⟩ := hc.exists_disjoint _ (IsClosedEmbedding.isCompact_preimage
      ⟨h₁.isEmbedding, hcompl.symm.compl_eq ▸ h₂.isOpen_range.isClosed_compl⟩ hK)
    obtain ⟨t₂, ht₂⟩ := hc'.exists_disjoint _ (IsClosedEmbedding.isCompact_preimage
      ⟨h₂.isEmbedding, hcompl.compl_eq ▸ h₁.isOpen_range.isClosed_compl⟩ hK)
    refine ⟨max t₁ t₂, Set.disjoint_left.2 fun y hy hy' => ?_⟩
    rw [himg] at hy'
    rcases hy' with ⟨z, ⟨q, hq, rfl⟩, rfl⟩ | ⟨z, ⟨q, hq, rfl⟩, rfl⟩
    · exact Set.disjoint_left.1 ht₁ hy ⟨q, ⟨hq.1, (le_max_left t₁ t₂).trans_lt hq.2⟩, rfl⟩
    · exact Set.disjoint_left.1 ht₂ hy ⟨q, ⟨hq.1, (le_max_right t₁ t₂).trans_lt hq.2⟩, rfl⟩

end Union

end IsBoundaryCollar

namespace StandardCollar

open ClosedOrientedManifold

/-- An empty closed surface bounds the empty list of handlebodies. -/
theorem exists_isBoundaryCollar_nil (X : ClosedOrientedManifold 2) (hX : IsEmpty X.carrier) :
    ∃ c : X.carrier × openUnitInterval → standardHandlebodyUnion [],
      IsBoundaryCollar (Skein.thickeningOrientation X.orientation)
        (standardHandlebodyOrientation []) c := by
  have : IsEmpty (standardHandlebodyUnion []) := ⟨fun p => by
    obtain ⟨k, -⟩ := mem_standardHandlebodyUnion.1 p.2
    exact k.elim0⟩
  refine ⟨fun p => hX.elim p.1, fun p => hX.elim p.1, fun p => hX.elim p.1, .of_isEmpty _,
    fun p => hX.elim p.1, fun _ => ?_, fun _ _ => ?_⟩
  · rw [Set.eq_empty_of_isEmpty (_ : Set (standardHandlebodyUnion []))ᶜ]
    exact isCompact_empty
  · exact ⟨⟨1 / 2, by norm_num, by norm_num⟩, Set.disjoint_left.2 fun x => isEmptyElim x⟩

/-- Every closed oriented surface bounds standard handlebodies through a collar. -/
theorem exists_isBoundaryCollar_closedSurface (S : ClosedOrientedManifold 2) :
    ∃ (genera : List ℕ) (c : S.carrier × openUnitInterval → standardHandlebodyUnion genera),
      IsBoundaryCollar (Skein.thickeningOrientation S.orientation)
        (standardHandlebodyOrientation genera) c := by
  induction S using induction_components with
  | hempty X hX => exact ⟨[], exists_isBoundaryCollar_nil X hX⟩
  | hunion X Y Z hY ih e he =>
    obtain ⟨g, φ, hφ⟩ := StandardSurface.exists_diffeomorph_standardSurface Y
    obtain ⟨l, c', hc'⟩ := ih
    exact ⟨g :: l, _, ((IsBoundaryCollar.union ((isBoundaryCollar g).comp_diffeomorph φ hφ)
      hc').comp_diffeomorph e.symm he.symm_diffeomorph)⟩

end StandardCollar

end Canon

end
