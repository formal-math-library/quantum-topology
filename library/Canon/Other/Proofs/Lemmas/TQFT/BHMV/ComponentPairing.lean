import Canon.Other.Proofs.Lemmas.Skein.SpaceBracket
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.OuterSqueeze
import Canon.Other.Proofs.Lemmas.TQFT.Collar.Kernel
import Canon.Other.Proofs.Lemmas.TQFT.StandardSurface.Union

/-!
# Pairings of skeins of a surface with several components

A surface bounding one standard handlebody and the rest bounding the further ones: a skein of the
rest pairs, with links that avoid the further handlebodies, like a multiple of the empty skein of
the first component.
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Canon

/-- Mapping a link twice is mapping it by the composite. -/
lemma FramedLink.map_map_comp {E E' E'' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [NormedAddCommGroup E''] [NormedSpace ℝ E'']
    {H H' H'' : Type*} [TopologicalSpace H] [TopologicalSpace H'] [TopologicalSpace H'']
    {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ E' H'}
    {K : ModelWithCorners ℝ E'' H''}
    {M N P : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N]
    [TopologicalSpace P] [ChartedSpace H'' P] [IsManifold K ∞ P] (L : FramedLink I M)
    {f : M → N} {g : N → P} (hf : ContMDiff I J ∞ f) (hinj : Injective f)
    (himm : ∀ x, Injective (mfderiv I J f x)) (hg : ContMDiff J K ∞ g) (hginj : Injective g)
    (hgimm : ∀ x, Injective (mfderiv J K g x)) :
    (L.map hf hinj himm).map hg hginj hgimm =
      L.map (hg.comp hf) (hginj.comp hinj) (injective_mfderiv_comp hg hf hgimm himm) :=
  L.map_map

namespace IsBoundaryCollar

open BHMVPlanar Skein.SpaceBracket

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F]
  {F' : Type*} [TopologicalSpace F'] [ChartedSpace H F'] [IsManifold I ∞ F']
  {o : ManifoldOrientation I F} {o' : ManifoldOrientation I F'}
  {R : Type*} [CommRing R] {A : Rˣ} {g : ℕ} {l : List ℕ}
  {c : F × openUnitInterval → standardHandlebodyUnion [g]}
  {c' : F' × openUnitInterval → standardHandlebodyUnion l}
  (hc : IsBoundaryCollar (Skein.thickeningOrientation o) (standardHandlebodyOrientation [g]) c)
  (hc' : IsBoundaryCollar (Skein.thickeningOrientation o')
    (standardHandlebodyOrientation l) c')

section Pairing

variable {genera : List ℕ} {G : Type*} [TopologicalSpace G] [ChartedSpace H G]
  [IsManifold I ∞ G] {oG : ManifoldOrientation I G}
  {d : G × openUnitInterval → standardHandlebodyUnion genera}
  (hd : IsBoundaryCollar (Skein.thickeningOrientation oG)
    (standardHandlebodyOrientation genera) d)

/-- The pairing of the skeins of a surface, seen through a collar, with an outer link. -/
def pairing (K : FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)))
    (hK : Disjoint K.image
      (range (Subtype.val : standardHandlebodyUnion genera → EuclideanSpace ℝ (Fin 3)))) :
    SkeinAlgebra oG R A →ₗ[R] R :=
  (spaceBracket A).comp ((SkeinModule.unionMap R A
    (contMDiff_subtype_val (I := 𝓡 3) (U := standardHandlebodyUnion genera))
    Subtype.val_injective (isOrientationPreserving_standardHandlebodyOrientation genera) K hK).comp
    (SkeinModule.map R A (hd.contMDiff_upperEmbedding contMDiff_id)
      (hd.injective_upperEmbedding injective_id)
      (hd.isOrientationPreserving_upperEmbedding contMDiff_id (isOrientationPreserving_id oG))))

/-- The pairing of a link is the bracket of the union. -/
lemma pairing_mk (K : FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)))
    (hK : Disjoint K.image
      (range (Subtype.val : standardHandlebodyUnion genera → EuclideanSpace ℝ (Fin 3))))
    (L : FramedLink (I.prod 𝓘(ℝ)) (G × openUnitInterval)) :
    pairing hd K hK (SkeinAlgebra.mk oG R A L) =
      spaceBracket A (Skein.joinClass R A (inSpace (L.map
        (hd.contMDiff_upperEmbedding contMDiff_id) (hd.injective_upperEmbedding injective_id)
        (hd.isOrientationPreserving_upperEmbedding contMDiff_id
          (isOrientationPreserving_id oG)).injective_mfderiv)) K) :=
  congrArg (spaceBracket A)
    ((congrArg _ (SkeinModule.map_mk ..)).trans (unionMap_eq_joinClass A _ K hK))

end Pairing

/-- The empty link avoids everything. -/
lemma disjoint_image_empty (X : Set (EuclideanSpace ℝ (Fin 3))) :
    Disjoint (FramedLink.emptyLink (𝓡 3) (EuclideanSpace ℝ (Fin 3))).image X := by
  simp [FramedLink.image, FramedLink.support, FramedLink.emptyLink]

/-- The pairing with a skein of the first component and one of the others is a pairing of the
first component alone. -/
theorem exists_pairing_sum (hspan : SpanSpace R A) (w : SkeinAlgebra o' R A)
    (y : SkeinAlgebra o R A) (K : FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)))
    (hK : Disjoint K.image
      (range (Subtype.val : standardHandlebodyUnion [g] → EuclideanSpace ℝ (Fin 3)))) :
    ∃ (K' : FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3))) (hK' : Disjoint K'.image
        (range (Subtype.val : standardHandlebodyUnion (g :: l) → EuclideanSpace ℝ (Fin 3)))),
        pairing (hc.union hc') K' hK'
            (SkeinAlgebra.inducedMap R A ContMDiff.inl Sum.inl_injective
              (o.isOrientationPreserving_inl o') y +
            SkeinAlgebra.inducedMap R A ContMDiff.inr Sum.inr_injective
              (o.isOrientationPreserving_inr o') w) =
          pairing hc K hK (y + pairing hc' _ (disjoint_image_empty _) w • 1) := by
  have he := disjoint_image_empty
    (range (Subtype.val : standardHandlebodyUnion l → EuclideanSpace ℝ (Fin 3)))
  obtain ⟨K', hK', hz, hone, hpair⟩ := exists_outer_joinClass_eq A g l K
    (by rwa [Subtype.range_coe_subtype] at hK)
  have hK'r : Disjoint K'.image
      (range (Subtype.val : standardHandlebodyUnion (g :: l) → EuclideanSpace ℝ (Fin 3))) := by
    rwa [Subtype.range_coe_subtype]
  refine ⟨K', hK'r, ?_⟩
  have h0 : Skein.joinClass R A (FramedLink.emptyLink _ _) K' = SkeinModule.mk _ R A K' :=
    Skein.joinClass_eq_mk R A (by simp [FramedLink.image, FramedLink.support, FramedLink.emptyLink])
      (by simp [FramedLink.support, FramedLink.emptyLink])
  have h0' : Skein.joinClass R A (FramedLink.emptyLink _ _) K = SkeinModule.mk _ R A K :=
    Skein.joinClass_eq_mk R A (by simp [FramedLink.image, FramedLink.support, FramedLink.emptyLink])
      (by simp [FramedLink.support, FramedLink.emptyLink])
  have hv : linkValue A K' = linkValue A K := by
    have := congrArg (spaceBracket A) (h0.symm.trans (hone.trans h0'))
    rwa [spaceBracket_mk, spaceBracket_mk] at this
  have hfirst : ∀ z : SkeinAlgebra o R A, pairing (hc.union hc') K' hK'r
      (SkeinAlgebra.inducedMap R A ContMDiff.inl Sum.inl_injective
          (o.isOrientationPreserving_inl o') z) =
        pairing hc K hK z := fun z => by
    induction z using SkeinAlgebra.induction_on with
    | h0 => simp
    | hadd a b ha hb => simp only [map_add, ha, hb]
    | hmk r L =>
      rw [map_smul, map_smul, map_smul, SkeinAlgebra.inducedMap_mk, pairing_mk, pairing_mk, ← hpair]
      refine congrArg (fun M => r • spaceBracket A (Skein.joinClass R A M K')) ?_
      rw [inSpace, inSpace, FramedLink.map_map_comp, FramedLink.map_map_comp,
        FramedLink.map_map_comp]
      exact FramedLink.map_congr _ rfl
  have hsecond : ∀ z : SkeinAlgebra o' R A, pairing (hc.union hc') K' hK'r
      (SkeinAlgebra.inducedMap R A ContMDiff.inr Sum.inr_injective
          (o.isOrientationPreserving_inr o') z) =
        pairing hc' _ he z * linkValue A K := fun z => by
    induction z using SkeinAlgebra.induction_on with
    | h0 => simp
    | hadd a b ha hb => simp only [map_add, ha, hb, add_mul]
    | hmk r L =>
      rw [map_smul, map_smul, map_smul, SkeinAlgebra.inducedMap_mk, pairing_mk, pairing_mk,
          smul_eq_mul,
        smul_eq_mul, mul_assoc]
      congr 1
      let M := inSpace (L.map (hc'.contMDiff_upperEmbedding contMDiff_id)
        (hc'.injective_upperEmbedding injective_id)
        (hc'.isOrientationPreserving_upperEmbedding contMDiff_id
          (isOrientationPreserving_id o')).injective_mfderiv)
      obtain ⟨t, ht⟩ := hspan M
      obtain ⟨u, hu⟩ := hspan K'
      have hrinj : Injective raiseTwo := fun _ _ h => add_right_cancel h
      let Q := M.map contMDiff_raiseTwo hrinj
        isOrientationPreserving_raiseTwo.injective_mfderiv
      have htQ : SkeinModule.mk (standardOrientation 3) R A Q =
          t • SkeinModule.mk _ R A (FramedLink.emptyLink _ _) := by
        have h := congrArg (SkeinModule.map R A contMDiff_raiseTwo
          hrinj isOrientationPreserving_raiseTwo) ht
        rw [map_smul, SkeinModule.map_mk, SkeinModule.map_mk] at h
        refine h.trans (congrArg (t • ·) (SkeinModule.mk_eq_mk_of_isIsotopic
          (FramedLink.isIsotopic_of_support_eq ?_)))
        rw [FramedLink.support_map]
        simp [FramedLink.support, FramedLink.emptyLink]
      have hQ : ∀ x ∈ Q.image, (7 / 4 : ℝ) < x 2 := fun x hx => by
        rw [FramedLink.image_map] at hx
        obtain ⟨y, hy, rfl⟩ := hx
        rw [FramedLink.image_map] at hy
        obtain ⟨p, -, rfl⟩ := hy
        obtain ⟨k, -, -, hk⟩ := mem_standardHandlebodyUnion.1 p.2
        have : (0 : ℝ) ≤ 2 * ((k : ℕ) : ℝ) := by positivity
        have := hk.1
        simp [raiseTwo] at this ⊢
        linarith
      have hd : Disjoint K'.image Q.image := disjoint_left.2 fun x hx hx' => by
        linarith [hz x hx, hQ x hx']
      have hval : ∀ (N : FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3))) (q : R),
          SkeinModule.mk (standardOrientation 3) R A N =
            q • SkeinModule.mk _ R A (FramedLink.emptyLink _ _) → linkValue A N = q :=
          fun N q h => by
        have := congrArg (spaceBracket A) h
        rwa [map_smul, spaceBracket_mk, spaceBracket_empty, smul_eq_mul, mul_one] at this
      have hjoin : Skein.joinClass R A
          (inSpace ((L.map (Skein.contMDiff_thicken ContMDiff.inr)
            (Sum.inr_injective.prodMap injective_id)
            (Skein.isOrientationPreserving_thicken ContMDiff.inr
              (o.isOrientationPreserving_inr o')).injective_mfderiv).map
            ((hc.union hc').contMDiff_upperEmbedding contMDiff_id)
            ((hc.union hc').injective_upperEmbedding injective_id)
            ((hc.union hc').isOrientationPreserving_upperEmbedding contMDiff_id
              (isOrientationPreserving_id _)).injective_mfderiv)) K' =
          Skein.joinClass R A K' Q := by
        have hQeq : inSpace ((L.map (Skein.contMDiff_thicken ContMDiff.inr)
            (Sum.inr_injective.prodMap injective_id)
            (Skein.isOrientationPreserving_thicken ContMDiff.inr
              (o.isOrientationPreserving_inr o')).injective_mfderiv).map
            ((hc.union hc').contMDiff_upperEmbedding contMDiff_id)
            ((hc.union hc').injective_upperEmbedding injective_id)
            ((hc.union hc').isOrientationPreserving_upperEmbedding contMDiff_id
              (isOrientationPreserving_id _)).injective_mfderiv) = Q := by
          simp only [Q, M, inSpace, FramedLink.map_map_comp]
          exact FramedLink.map_congr _ rfl
        rw [hQeq, Skein.joinClass_eq R A hd, Skein.joinClass_eq_mk R A hd.symm
          (U := K'.union Q hd) (by rw [FramedLink.support_union, union_comm])]
      have hMe : Skein.joinClass R A M (FramedLink.emptyLink _ _) = SkeinModule.mk _ R A M :=
        Skein.joinClass_eq_mk R A
          (by simp [FramedLink.image, FramedLink.support, FramedLink.emptyLink])
          (by simp [FramedLink.support, FramedLink.emptyLink])
      rw [hjoin,
        Skein.joinClass_of_separated R A (by norm_num : (3 / 2 : ℝ) < 7 / 4) hz hQ hu htQ,
        map_smul, spaceBracket_empty, smul_eq_mul, mul_one, hMe, spaceBracket_mk, hval M t ht,
        ← hv, hval K' u hu, mul_comm]
  have hempty : pairing hc K hK (1 : SkeinAlgebra o R A) = linkValue A K := by
    rw [show (1 : SkeinAlgebra o R A) = SkeinAlgebra.mk o R A (FramedLink.emptyLink _ _) from rfl,
      pairing_mk, Skein.joinClass_eq_mk R A (U := K)
        (by rw [FramedLink.image_map, FramedLink.image_map]
            simp [FramedLink.image, FramedLink.support, FramedLink.emptyLink])
        (by rw [FramedLink.support_map, FramedLink.support_map]
            simp [FramedLink.support, FramedLink.emptyLink]),
      spaceBracket_mk]
  rw [map_add, hfirst, hsecond, map_add, map_smul, hempty, smul_eq_mul]

end IsBoundaryCollar

end Canon
