import Canon.Other.Proofs.Lemmas.Skein.MapIsotopy
import Canon.Other.Proofs.Lemmas.Skein.FramedLink.UnionAssoc
import Canon.Other.Proofs.Lemmas.Skein.UnionIsotopy
import Canon.Other.Proofs.Lemmas.TQFT.Collar.Push
import Canon.Other.Proofs.Lemmas.TQFT.Handlebody.Push
import Canon.Other.Proofs.Skein.SkeinAlgebra
import Canon.Other.Proofs.TQFT.BHMV.StateSpace

/-!
# The action of skeins of a collar on the state space

A skein of the thickened boundary of standard handlebodies, seen through a collar, acts on the
skein module of the handlebodies after their skeins have been pushed below it. Pushing it further
out of the handlebodies shows that the action keeps the radical of the bracket pairing, so it
descends to the state space, where it is the only operator of the skein.
-/

noncomputable section

open Set
open scoped Manifold ContDiff

namespace Canon

section Link

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {E' H' N : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N]
  {E'' H'' P : Type*} [NormedAddCommGroup E''] [NormedSpace ℝ E''] [TopologicalSpace H'']
  {J' : ModelWithCorners ℝ E'' H''} [TopologicalSpace P] [ChartedSpace H'' P] [IsManifold J' ∞ P]

/-- Mapping by the identity changes nothing. -/
lemma FramedLink.map_id_eq (L : FramedLink I M) {hf : ContMDiff I I ∞ (id : M → M)}
    {hinj : Function.Injective (id : M → M)}
    {himm : ∀ x : M, Function.Injective (mfderiv I I id x)} : L.map hf hinj himm = L := by
  obtain ⟨n, band, h⟩ := L
  simp [FramedLink.map, tangentMap_id]

/-- Mapping twice is mapping by the composite. -/
lemma FramedLink.map_map (L : FramedLink I M) {f : M → N} {g : N → P}
    {hf : ContMDiff I J ∞ f} {hinj : Function.Injective f}
    {himm : ∀ x, Function.Injective (mfderiv I J f x)}
    {hg : ContMDiff J J' ∞ g} {hginj : Function.Injective g}
    {hgimm : ∀ x, Function.Injective (mfderiv J J' g x)}
    {hgf : ContMDiff I J' ∞ (g ∘ f)} {hgfinj : Function.Injective (g ∘ f)}
    {hgfimm : ∀ x, Function.Injective (mfderiv I J' (g ∘ f) x)} :
    (L.map hf hinj himm).map hg hginj hgimm = L.map hgf hgfinj hgfimm := by
  unfold FramedLink.map
  congr 1
  funext i t
  rw [tangentMap_comp (hg.mdifferentiable (by simp)) (hf.mdifferentiable (by simp))]
  rfl

/-- Unions of equal links are equal. -/
lemma FramedLink.union_congr {A A' B B' : FramedLink I M} (ha : A = A') (hb : B = B')
    (h : Disjoint A.image B.image) (h' : Disjoint A'.image B'.image) :
    A.union B h = A'.union B' h' := by
  subst ha hb
  rfl

/-- Mapping along equal maps gives equal links. -/
lemma FramedLink.map_congr (L : FramedLink I M) {f f' : M → N} (e : f = f')
    {hf : ContMDiff I J ∞ f} {hinj : Function.Injective f}
    {himm : ∀ x, Function.Injective (mfderiv I J f x)}
    {hf' : ContMDiff I J ∞ f'} {hinj' : Function.Injective f'}
    {himm' : ∀ x, Function.Injective (mfderiv I J f' x)} :
    L.map hf hinj himm = L.map hf' hinj' himm' := by
  subst e
  rfl

/-- A map carries a union to the union of the images. -/
lemma FramedLink.map_union_eq (L K : FramedLink I M) (h : Disjoint L.image K.image) {f : M → N}
    (hf : ContMDiff I J ∞ f) (hinj : Function.Injective f)
    (himm : ∀ x, Function.Injective (mfderiv I J f x))
    (h' : Disjoint (L.map hf hinj himm).image (K.map hf hinj himm).image) :
    (L.union K h).map hf hinj himm = (L.map hf hinj himm).union (K.map hf hinj himm) h' := by
  unfold FramedLink.map FramedLink.union
  congr 1
  funext i t
  revert i
  refine Fin.addCases (m := L.numComponents) (n := K.numComponents) (fun i => ?_) fun i => ?_
  · simp only [Fin.append_left]
  · simp only [Fin.append_right]

omit [IsManifold I ∞ M] [IsManifold J ∞ N] [IsManifold J' ∞ P] in
lemma injective_mfderiv_comp {f : M → N} {g : N → P} (hg : ContMDiff J J' ∞ g)
    (hf : ContMDiff I J ∞ f) (hg' : ∀ x, Function.Injective (mfderiv J J' g x))
    (hf' : ∀ x, Function.Injective (mfderiv I J f x)) (x : M) :
    Function.Injective (mfderiv I J' (g ∘ f) x) := by
  rw [mfderiv_comp x (hg.mdifferentiableAt (by simp)) (hf.mdifferentiableAt (by simp))]
  exact (hg' _).comp (hf' x)

end Link

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F]

omit [FiniteDimensional ℝ E] in
/-- A framed link of a thickening lies above some positive height. -/
lemma FramedLink.exists_image_subset_Ioi (L : FramedLink (I.prod 𝓘(ℝ)) (F × openUnitInterval)) :
    ∃ a : openUnitInterval, L.image ⊆ univ ×ˢ Ioi a := by
  rcases L.image.eq_empty_or_nonempty with h | h
  · exact ⟨⟨1 / 2, by norm_num, by norm_num⟩, by simp [h]⟩
  · obtain ⟨p, hp, hmin⟩ := L.isCompact_image.exists_isMinOn h
      (continuous_subtype_val.comp continuous_snd).continuousOn
    refine ⟨⟨(p.2 : ℝ) / 2, by linarith [p.2.2.1], by linarith [p.2.2.1, p.2.2.2]⟩,
      fun q hq => ⟨mem_univ _, ?_⟩⟩
    have := hmin hq
    show (p.2 : ℝ) / 2 < q.2
    simp at this
    linarith [p.2.2.1, (Subtype.coe_le_coe.2 this : (p.2 : ℝ) ≤ q.2)]

variable [I.Boundaryless] [CompactSpace F] {o : ManifoldOrientation I F} {genera : List ℕ}
  {R : Type*} [CommRing R] {A : Rˣ}
  {c : F × openUnitInterval → standardHandlebodyUnion genera}

/-- A link of the handlebodies can be pushed below any height of a collar without changing its
vector. -/
lemma IsBoundaryCollar.exists_vector_eq_disjoint
    {oP : ManifoldOrientation (I.prod 𝓘(ℝ)) (F × openUnitInterval)}
    (hc : IsBoundaryCollar oP (standardHandlebodyOrientation genera) c) (a : openUnitInterval)
    (K : FramedLink (𝓡 3) (standardHandlebodyUnion genera)) :
    ∃ K' : FramedLink (𝓡 3) (standardHandlebodyUnion genera),
      bhmvStateSpace.vector R A K = bhmvStateSpace.vector R A K' ∧
        Disjoint K'.image (c '' (univ ×ˢ Ici a)) := by
  obtain ⟨g, hg, hinj, himm, h0, -, hdis, -, -⟩ := hc.exists_push a
  have h1 : ContMDiff (𝓡 3) (𝓡 3) ∞ (g 1) := hg.comp (contMDiff_const.prodMk contMDiff_id)
  refine ⟨K.map h1 (hinj 1) (himm 1), congrArg Submodule.Quotient.mk
    (SkeinModule.mk_eq_mk_of_isIsotopic ?_), hdis.mono_left ?_⟩
  · have := K.isotopyStep_map_family hg hinj himm h0 rfl contMDiff_id h1 Function.injective_id
      (hinj 1) (fun x => by rw [mfderiv_id]; exact Function.injective_id) (himm 1)
    rw [FramedLink.map_id_eq] at this
    exact .rel _ _ this
  · rw [FramedLink.image_map]
    exact image_subset_range _ _

variable {hc : IsBoundaryCollar (Skein.thickeningOrientation o)
  (standardHandlebodyOrientation genera) c}

/-- A framed link of the thickened surface induces at most one operator. -/
theorem IsTQFTOperator.unique {L : FramedLink (I.prod 𝓘(ℝ)) (F × openUnitInterval)}
    {T T' : Module.End R (bhmvStateSpace R A genera)} (h : IsTQFTOperator hc L T)
    (h' : IsTQFTOperator hc L T') : T = T' := by
  refine Submodule.linearMap_qext _ (SkeinModule.hom_ext fun K => ?_)
  obtain ⟨a, ha⟩ := L.exists_image_subset_Ioi
  obtain ⟨K', hK', hdis⟩ := hc.exists_vector_eq_disjoint (R := R) (A := A) a K
  have hd : Disjoint (L.map hc.contMDiff hc.injective hc.injective_mfderiv).image K'.image := by
    rw [FramedLink.image_map]
    exact hdis.symm.mono_left (image_mono (ha.trans (prod_mono Subset.rfl Ioi_subset_Ici_self)))
  show T (bhmvStateSpace.vector R A K) = T' (bhmvStateSpace.vector R A K)
  rw [hK', h a K' ha hdis hd, h' a K' ha hdis hd]

variable (hc) in
/-- Skeins of the thickened surface induce operators on the state space, linearly. -/
theorem exists_linearMap_isTQFTOperator :
    ∃ Φ : SkeinAlgebra o R A →ₗ[R] Module.End R (bhmvStateSpace R A genera),
      ∀ L, IsTQFTOperator hc L (Φ (SkeinAlgebra.mk o R A L)) := by
  let half : openUnitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  obtain ⟨g, hg, hginj, hgimm, hg0, hgo, hgdis, hgfix, hgdown⟩ := hc.exists_push half
  have hS : ContMDiff (𝓡 3) (𝓡 3) ∞ (g 1) := hg.comp (contMDiff_const.prodMk contMDiff_id)
  have hcr : ContMDiff (I.prod 𝓘(ℝ)) (𝓡 3) ∞ (c ∘ Skein.raise) :=
    hc.contMDiff.comp Skein.contMDiff_raise
  have hcro : IsOrientationPreserving (Skein.thickeningOrientation o)
      (standardHandlebodyOrientation genera) (c ∘ Skein.raise) :=
    hc.isOrientationPreserving.comp (Skein.isOrientationPreserving_raise o)
      (hc.contMDiff.mdifferentiable (by simp)) (Skein.contMDiff_raise.mdifferentiable (by simp))
  have hraise : ∀ p : F × openUnitInterval, half < (Skein.raise p).2 := fun p => by
    show (1 / 2 : ℝ) < (1 + p.2) / 2
    linarith [p.2.2.1]
  have hdis : Disjoint (range (c ∘ Skein.raise)) (range (g 1)) :=
    hgdis.symm.mono_left (by
      rintro _ ⟨p, rfl⟩
      exact ⟨Skein.raise p, ⟨mem_univ _, (hraise p).le⟩, rfl⟩)
  let T₀ := SkeinModule.union₂ R A (o := Skein.thickeningOrientation o)
    (o₂ := standardHandlebodyOrientation genera) hcr
    (hc.injective.comp Skein.raise_injective) hcro hS (hginj 1) hgo hdis
  let rad := pairingRadical R A
      (contMDiff_subtype_val (I := 𝓡 3) (U := standardHandlebodyUnion genera))
    Subtype.val_injective (isOrientationPreserving_standardHandlebodyOrientation genera)
  have hrad : ∀ x, rad ≤ rad.comap (T₀ x) := by
    intro x y hy
    rw [Submodule.mem_comap]
    induction x using SkeinModule.induction_on with
    | h0 => simp
    | hadd a b ha hb => rw [map_add]; exact rad.add_mem ha hb
    | hmk r L =>
    rw [map_smul]
    refine rad.smul_mem r (mem_pairingRadical.2 fun K hK => ?_)
    let C := Subtype.val '' (c '' (univ ×ˢ Ioi half))ᶜ
    have hSC : ∀ p, (g 1 p : EuclideanSpace ℝ (Fin 3)) ∈ C := fun p =>
      ⟨_, fun h => Set.disjoint_left.1 hgdis (mem_range_self p)
        (image_mono (prod_mono Subset.rfl Ioi_subset_Ici_self) h), rfl⟩
    obtain ⟨e, D, he, heinj, heimm, he0, heo, heC, hD, heD⟩ := exists_handlebodyPush genera
      (C := C) ((hc.isCompact_compl half).image continuous_subtype_val)
      (by rintro _ ⟨q, -, rfl⟩; exact q.2)
    obtain ⟨t, ht⟩ := hc.exists_disjoint D hD
    let J : Skein.Subinterval := ⟨t, 1, t.2.1.le, t.2.2, le_rfl⟩
    let L' := L.map (Skein.Subinterval.contMDiff_vmap I J) J.vmap_injective
      (Skein.Subinterval.injective_mfderiv_vmap I J)
    rw [← SkeinModule.mk_eq_mk_of_isIsotopic (FramedLink.isIsotopic_map_vmap J L),
      show T₀ (SkeinModule.mk _ R A L') = SkeinModule.unionMap R A hS (hginj 1) hgo
        (L'.map hcr (hc.injective.comp Skein.raise_injective) hcro.injective_mfderiv)
        (hdis.mono_left (by rw [FramedLink.image_map]; exact image_subset_range _ _)) from
        SkeinModule.lift_mk ..]
    let z := ((L'.map hcr (hc.injective.comp Skein.raise_injective) hcro.injective_mfderiv).map
      (contMDiff_subtype_val (I := 𝓡 3) (U := standardHandlebodyUnion genera)) Subtype.val_injective
      (isOrientationPreserving_standardHandlebodyOrientation genera).injective_mfderiv).union K
      (FramedLink.disjoint_image_map _ _ _ _ hK)
    have he1 : ContMDiff (𝓡 3) (𝓡 3) ∞ (e 1) := he.comp (contMDiff_const.prodMk contMDiff_id)
    let K₁ := z.map he1 (heinj 1) (heimm 1)
    have hK₁ : Disjoint K₁.image
        (range (Subtype.val : standardHandlebodyUnion genera → EuclideanSpace ℝ (Fin 3))) := by
      rw [FramedLink.image_map, Set.disjoint_left]
      rintro _ ⟨q, hq, rfl⟩ ⟨u, hu⟩
      obtain ⟨d, hd, rfl⟩ := heD q (hu ▸ u.2)
      rw [FramedLink.image_union] at hq
      rcases hq with hq | hq
      · rw [FramedLink.image_map, Subtype.val_injective.mem_set_image, FramedLink.image_map,
          FramedLink.image_map] at hq
        obtain ⟨_, ⟨p, -, rfl⟩, rfl⟩ := hq
        refine Set.disjoint_left.1 ht hd ⟨_, ⟨mem_univ _, ?_⟩, rfl⟩
        show (t : ℝ) < (1 + (J.toFun p.2 : ℝ)) / 2
        linarith [J.lo_lt_toFun p.2, (J.toFun p.2).2.2, show J.lo = (t : ℝ) from rfl]
      · exact Set.disjoint_left.1 hK hq (mem_range_self d)
    let G : ℝ → standardHandlebodyUnion genera → standardHandlebodyUnion genera :=
      fun s p => ⟨e s (g 1 p), heC s _ (hSC p)⟩
    have hG : ContMDiff (𝓘(ℝ).prod (𝓡 3)) (𝓡 3) ∞ fun p : ℝ × _ => G p.1 p.2 := by
      rw [← ContMDiff.subtypeVal_comp_iff]
      exact he.comp (contMDiff_fst.prodMk (contMDiff_subtype_val.comp (hS.comp contMDiff_snd)))
    have hGs : ∀ s, ContMDiff (𝓡 3) (𝓡 3) ∞ (G s) := fun s =>
      hG.comp (contMDiff_const.prodMk contMDiff_id)
    have hes : ∀ s, ContMDiff (𝓡 3) (𝓡 3) ∞ (e s) := fun s =>
      he.comp (contMDiff_const.prodMk contMDiff_id)
    have hGinj : ∀ s, Function.Injective (G s) := fun s p q h =>
      hginj 1 (Subtype.ext (heinj s (congrArg Subtype.val h)))
    have hvalimm := (isOrientationPreserving_standardHandlebodyOrientation genera).injective_mfderiv
    have hincl : ∀ s x, Function.Injective (mfderiv (𝓡 3) (𝓡 3)
        (e s ∘ (Subtype.val : standardHandlebodyUnion genera → _) ∘ g 1) x) := fun s =>
      injective_mfderiv_comp (hes s) (contMDiff_subtype_val.comp hS) (heimm s)
        (injective_mfderiv_comp contMDiff_subtype_val hS hvalimm (hgimm 1))
    have hGimm : ∀ s p, Function.Injective (mfderiv (𝓡 3) (𝓡 3) (G s) p) := fun s p => by
      have h : Function.Injective (mfderiv (𝓡 3) (𝓡 3)
          ((Subtype.val : standardHandlebodyUnion genera → _) ∘ G s) p) := hincl s p
      rw [mfderiv_comp p (contMDiff_subtype_val.mdifferentiableAt (n := ∞) (by simp))
        ((hGs s).mdifferentiableAt (by simp))] at h
      exact Function.Injective.of_comp h
    have hG0 : G 0 = g 1 := funext fun p => Subtype.ext (congrFun he0 _)
    have hGo : IsOrientationPreserving (standardHandlebodyOrientation genera)
        (standardHandlebodyOrientation genera) (G 1) := fun p => by
      refine preservesOrientation_family (f := fun q : ℝ × _ => G q.1 q.2)
        (fun s => (hG (s, p)).of_le (by simp)) (fun s => ⟨hGimm s p, ?_⟩) _ _ ?_
      · exact (LinearMap.injective_iff_surjective
          (f := (differential (𝓡 3) (𝓡 3) (G s) p).toLinearMap)).1 (hGimm s p)
      · rw [show (fun q => G (0, q).1 (0, q).2) = g 1 from hG0, show G (0 : ℝ) p = g 1 p from
          congrFun hG0 p]
        exact hgo p
    have hmap : SkeinModule.map R A (hGs 1) (hGinj 1) hGo y = y := by
      rw [← SkeinModule.map_eq_of_family (R := R) (A := A) hG hGinj hGimm hG0 rfl hS (hGs 1)
          (hginj 1) (hGinj 1) hgo hGo,
        ← SkeinModule.map_eq_of_family (R := R) (A := A) hg hginj hgimm hg0 rfl contMDiff_id hS
          Function.injective_id (hginj 1) (isOrientationPreserving_id _) hgo]
      refine LinearMap.congr_fun (SkeinModule.hom_ext (h := LinearMap.id) fun M => ?_) y
      rw [SkeinModule.map_mk, FramedLink.map_id_eq, LinearMap.id_apply]
    have key : ∀ M, SkeinModule.unionMap R A
          (contMDiff_subtype_val (I := 𝓡 3) (U := standardHandlebodyUnion genera))
          Subtype.val_injective (isOrientationPreserving_standardHandlebodyOrientation genera) K hK
        (SkeinModule.unionMap R A hS (hginj 1) hgo
          (L'.map hcr (hc.injective.comp Skein.raise_injective) hcro.injective_mfderiv)
          (hdis.mono_left (by rw [FramedLink.image_map]; exact image_subset_range _ _))
          (SkeinModule.mk _ R A M)) =
        SkeinModule.unionMap R A
          (contMDiff_subtype_val (I := 𝓡 3) (U := standardHandlebodyUnion genera))
          Subtype.val_injective (isOrientationPreserving_standardHandlebodyOrientation genera)
          K₁ hK₁ (SkeinModule.map R A (hGs 1) (hGinj 1) hGo (SkeinModule.mk _ R A M)) := by
      intro M
      rw [SkeinModule.unionMap_mk hS, SkeinModule.unionMap_mk_union _ _ _ hS (hginj 1)
        hgo hcr (hc.injective.comp Skein.raise_injective) hcro.injective_mfderiv hdis.symm K hK M L'
        (FramedLink.disjoint_image_map M hS (hginj 1) hgo.injective_mfderiv
          (hdis.mono_left
              (by rw [FramedLink.image_map]; exact image_subset_range _ _))),
                  SkeinModule.unionMap_mk, SkeinModule.map_mk,
        SkeinModule.unionMap_mk]
      refine SkeinModule.mk_eq_mk_of_isIsotopic ?_
      have hfam : ∀ s, Disjoint ((e s ∘ Subtype.val ∘ g 1) '' M.image) (e s '' z.image) := fun s =>
          by
        rw [image_comp (e s), Set.disjoint_image_iff (heinj s), FramedLink.image_union,
          disjoint_union_right, image_comp Subtype.val]
        refine ⟨?_, (hK.mono_right (image_subset_range _ _)).symm⟩
        rw [FramedLink.image_map, Set.disjoint_image_iff Subtype.val_injective,
          FramedLink.image_map]
        exact hdis.symm.mono (image_subset_range _ _) (image_subset_range _ _)
      have hid : ∀ x, Function.Injective
          (mfderiv (𝓡 3) (𝓡 3) (id : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) x) :=
              fun x => by
        rw [mfderiv_id]; exact Function.injective_id
      have d₀ : Disjoint (M.map (f := Subtype.val ∘ g 1) (contMDiff_subtype_val.comp hS)
          (Subtype.val_injective.comp (hginj 1))
          (injective_mfderiv_comp contMDiff_subtype_val hS hvalimm (hgimm 1))).image
          (z.map contMDiff_id Function.injective_id hid).image := by
        rw [FramedLink.image_map, FramedLink.image_map]
        simpa [he0] using hfam 0
      have d₁ : Disjoint (M.map (f := e 1 ∘ Subtype.val ∘ g 1)
          ((hes 1).comp (contMDiff_subtype_val.comp hS))
          ((heinj 1).comp (Subtype.val_injective.comp (hginj 1))) (hincl 1)).image
          (z.map (hes 1) (heinj 1) (heimm 1)).image := by
        rw [FramedLink.image_map, FramedLink.image_map]
        exact hfam 1
      have h := M.isIsotopic_union_families z (g := fun s => e s ∘ Subtype.val ∘ g 1) (g' := e)
        (he.comp (contMDiff_fst.prodMk (contMDiff_subtype_val.comp (hS.comp contMDiff_snd))))
        he (fun s => (heinj s).comp (Subtype.val_injective.comp (hginj 1))) heinj hincl heimm hfam
        (f₀ := Subtype.val ∘ g 1) (f₀' := id) (f₁ := e 1 ∘ Subtype.val ∘ g 1) (f₁' := e 1)
        (congrArg (fun f => f ∘ Subtype.val ∘ g 1) he0) rfl he0 rfl d₀ d₁
      refine Eq.mpr (congrArg₂ FramedLink.IsIsotopic ?_ ?_) h
      · exact FramedLink.union_congr rfl z.map_id_eq.symm _ _
      · exact FramedLink.union_congr M.map_map rfl _ _
    have := LinearMap.congr_fun (SkeinModule.hom_ext
      (g := (SkeinModule.unionMap R A
          (contMDiff_subtype_val (I := 𝓡 3) (U := standardHandlebodyUnion genera))
          Subtype.val_injective (isOrientationPreserving_standardHandlebodyOrientation genera)
          K hK).comp (SkeinModule.unionMap R A hS (hginj 1) hgo
          (L'.map hcr (hc.injective.comp Skein.raise_injective) hcro.injective_mfderiv)
          (hdis.mono_left (by rw [FramedLink.image_map]; exact image_subset_range _ _))))
      (h := (SkeinModule.unionMap R A
          (contMDiff_subtype_val (I := 𝓡 3) (U := standardHandlebodyUnion genera))
          Subtype.val_injective (isOrientationPreserving_standardHandlebodyOrientation genera)
          K₁ hK₁).comp (SkeinModule.map R A (hGs 1) (hGinj 1) hGo)) key) y
    rw [LinearMap.comp_apply, LinearMap.comp_apply, hmap] at this
    rw [this]
    exact mem_pairingRadical.1 hy K₁ hK₁
  let Φ : SkeinModule (Skein.thickeningOrientation o) R A →ₗ[R] Module.End R
      (bhmvStateSpace R A genera) :=
    { toFun := fun x => Submodule.mapQ rad rad (T₀ x) (hrad x)
      map_add' := fun x y => Submodule.linearMap_qext _ (LinearMap.ext fun z => by
        simp [map_add T₀])
      map_smul' := fun r x => Submodule.linearMap_qext _ (LinearMap.ext fun z => by
        simp [map_smul T₀]) }
  refine ⟨Φ, fun L a K hL hK h => ?_⟩
  show Submodule.Quotient.mk (T₀ (SkeinModule.mk _ R A L) (SkeinModule.mk _ R A K)) = _
  rw [bhmvStateSpace.vector, show T₀ _ _ = _ from SkeinModule.union₂_mk ..]
  refine congrArg Submodule.Quotient.mk (SkeinModule.mk_eq_mk_of_isIsotopic ?_)
  have hup : ∀ s (p : F × openUnitInterval),
      p.2 ≤ ((Skein.Subinterval.full.slide Skein.upperHalf s).vmap F p).2 := fun s p => by
    have := mul_nonneg (Real.smoothTransition.nonneg s) (sub_nonneg.2 p.2.2.2.le)
    show (p.2 : ℝ) ≤ _
    simp only [Skein.Subinterval.vmap, Skein.Subinterval.toFun, Skein.Subinterval.slide,
      Skein.Subinterval.lerp, Skein.Subinterval.full, Skein.upperHalf]
    nlinarith
  have hup : ∀ s (p : F × openUnitInterval),
      p.2 ≤ ((Skein.Subinterval.full.slide Skein.upperHalf s).vmap F p).2 := fun s p => by
    have := mul_nonneg (Real.smoothTransition.nonneg s) (sub_nonneg.2 p.2.2.2.le)
    show (p.2 : ℝ) ≤ _
    simp only [Skein.Subinterval.vmap, Skein.Subinterval.toFun, Skein.Subinterval.slide,
      Skein.Subinterval.lerp, Skein.Subinterval.full, Skein.upperHalf]
    nlinarith
  have hdisj : ∀ s, Disjoint
      ((c ∘ (Skein.Subinterval.full.slide Skein.upperHalf s).vmap F) '' L.image)
      (g s '' K.image) := fun s => by
    rw [Set.disjoint_left]
    rintro _ ⟨p, hp, rfl⟩ ⟨q, hq, he⟩
    have hpa : a < ((Skein.Subinterval.full.slide Skein.upperHalf s).vmap F p).2 :=
      (hL hp).2.trans_le (hup s p)
    by_cases hqc : q ∈ range c
    · obtain ⟨⟨x, t⟩, rfl⟩ := hqc
      obtain ⟨t', ht', he'⟩ := hgdown s x t
      rw [he'] at he
      have h2 := congrArg Prod.snd (hc.injective he)
      refine Set.disjoint_left.1 hK hq ⟨(x, t), ⟨mem_univ _, ?_⟩, rfl⟩
      exact (hpa.trans_eq h2.symm).le.trans ht'
    · rw [hgfix s q hqc] at he
      exact hqc ⟨_, he.symm⟩
  have hid : ∀ x, Function.Injective
      (mfderiv (𝓡 3) (𝓡 3) (id : standardHandlebodyUnion genera → _) x) := fun x => by
    rw [mfderiv_id]; exact Function.injective_id
  have d₀ : Disjoint (L.map hc.contMDiff hc.injective hc.injective_mfderiv).image
      (K.map contMDiff_id Function.injective_id hid).image := by
    rwa [FramedLink.map_id_eq]
  have d₁ : Disjoint (L.map hcr (hc.injective.comp Skein.raise_injective)
      hcro.injective_mfderiv).image (K.map hS (hginj 1) hgo.injective_mfderiv).image := by
    rw [FramedLink.image_map, FramedLink.image_map]
    exact hdis.mono (image_subset_range _ _) (image_subset_range _ _)
  have hfam := L.isIsotopic_union_families K
    (g := fun s => c ∘ (Skein.Subinterval.full.slide Skein.upperHalf s).vmap F) (g' := g)
    (hc.contMDiff.comp (Skein.Subinterval.contMDiff_slide I _ _)) hg
    (fun s => hc.injective.comp (Skein.Subinterval.vmap_injective _)) hginj
    (fun s => injective_mfderiv_comp hc.contMDiff (Skein.Subinterval.contMDiff_vmap I _)
      hc.injective_mfderiv (Skein.Subinterval.injective_mfderiv_vmap I _)) hgimm hdisj
    (f₀ := c) (f₁ := c ∘ Skein.raise) (f₀' := id) (f₁' := g 1)
    (by rw [Skein.Subinterval.slide_of_nonpos _ _ le_rfl, Skein.Subinterval.vmap_full]; rfl)
    (by rw [Skein.Subinterval.slide_of_one_le _ _ le_rfl, ← Skein.raise_eq_vmap]) hg0 rfl d₀ d₁
  refine Relation.EqvGen.symm _ _ ?_
  refine Eq.mpr (congrArg (FramedLink.IsIsotopic · _) ?_) hfam
  exact FramedLink.union_congr rfl K.map_id_eq.symm _ _

variable (hc) in
/-- The operators of skeins of the thickened surface form a homomorphism of algebras. -/
theorem exists_algHom_isTQFTOperator :
    ∃ Φ : SkeinAlgebra o R A →ₐ[R] Module.End R (bhmvStateSpace R A genera),
      ∀ L, IsTQFTOperator hc L (Φ (SkeinAlgebra.mk o R A L)) := by
  obtain ⟨Φ, hΦ⟩ := exists_linearMap_isTQFTOperator (R := R) (A := A) hc
  have hone : Φ 1 = 1 := (hΦ _).unique fun a K _ _ h =>
    congrArg Submodule.Quotient.mk (SkeinModule.mk_eq_mk_of_isIsotopic
      (Relation.EqvGen.symm _ _ (FramedLink.empty_union _ K rfl h)))
  have hmk : ∀ L L', Φ (SkeinAlgebra.mk o R A L * SkeinAlgebra.mk o R A L') =
      Φ (SkeinAlgebra.mk o R A L) * Φ (SkeinAlgebra.mk o R A L') := fun L L' => by
    rw [SkeinAlgebra.mk_mul_mk]
    refine (hΦ _).unique fun a K hLK hK h => ?_
    let Lr := L.map Skein.contMDiff_raise Skein.raise_injective Skein.injective_mfderiv_raise
    let Ll := L'.map Skein.contMDiff_lower Skein.lower_injective Skein.injective_mfderiv_lower
    have er : SkeinAlgebra.mk o R A L = SkeinAlgebra.mk o R A Lr := by
      refine (SkeinAlgebra.mk_eq_of_isIsotopic o R A ?_).symm
      show (L.map _ _ _).IsIsotopic L
      rw [L.map_congr Skein.raise_eq_vmap]
      exact FramedLink.isIsotopic_map_vmap Skein.upperHalf L
    have el : SkeinAlgebra.mk o R A L' = SkeinAlgebra.mk o R A Ll := by
      refine (SkeinAlgebra.mk_eq_of_isIsotopic o R A ?_).symm
      show (L'.map _ _ _).IsIsotopic L'
      rw [L'.map_congr Skein.lower_eq_vmap]
      exact FramedLink.isIsotopic_map_vmap Skein.lowerHalf L'
    have hrl : Disjoint Lr.image Ll.image := by
      rw [FramedLink.image_map, FramedLink.image_map]
      exact Skein.disjoint_range_raise_lower.mono (image_subset_range _ _) (image_subset_range _ _)
    have hst : (L.stack L').image = Lr.image ∪ Ll.image := FramedLink.image_union ..
    rw [hst, union_subset_iff] at hLK
    have hd : Disjoint (Ll.map hc.contMDiff hc.injective hc.injective_mfderiv).image K.image := by
      refine h.mono_left ?_
      rw [FramedLink.image_map, FramedLink.image_map _ hc.contMDiff, hst]
      exact image_mono subset_union_right
    let a' : openUnitInterval :=
      ⟨max (a : ℝ) (1 / 2), lt_max_of_lt_left a.2.1, max_lt a.2.2 (by norm_num)⟩
    have ha' : Lr.image ⊆ univ ×ˢ Ioi a' := fun p hp => by
      refine ⟨mem_univ _, ?_⟩
      rw [FramedLink.image_map] at hp
      obtain ⟨q, hq, rfl⟩ := hp
      have h1 : (a : ℝ) < (Skein.raise q).2 :=
        (hLK.1 (by rw [FramedLink.image_map]; exact mem_image_of_mem _ hq)).2
      show max (a : ℝ) (1 / 2) < _
      exact max_lt h1 (show (1 / 2 : ℝ) < (1 + q.2) / 2 by linarith [q.2.2.1])
    have hK₂ : Disjoint ((Ll.map hc.contMDiff hc.injective hc.injective_mfderiv).union K hd).image
        (c '' (univ ×ˢ Ici a')) := by
      rw [FramedLink.image_union, disjoint_union_left]
      refine ⟨?_, hK.mono_right (image_mono (prod_mono Subset.rfl
        (Ici_subset_Ici.2 (show (a : ℝ) ≤ max (a : ℝ) (1 / 2) from le_max_left _ _))))⟩
      rw [FramedLink.image_map, FramedLink.image_map, Set.disjoint_image_iff hc.injective,
        Set.disjoint_left]
      rintro _ ⟨q, -, rfl⟩ hq
      have h2 : max (a : ℝ) (1 / 2) ≤ (q.2 : ℝ) / 2 := hq.2
      linarith [le_max_right (a : ℝ) (1 / 2), q.2.2.2]
    have hd' : Disjoint (Lr.map hc.contMDiff hc.injective hc.injective_mfderiv).image
        ((Ll.map hc.contMDiff hc.injective hc.injective_mfderiv).union K hd).image := by
      refine (hK₂.mono_right ?_).symm
      rw [FramedLink.image_map]
      exact image_mono (ha'.trans (prod_mono Subset.rfl Ioi_subset_Ici_self))
    show Φ (SkeinAlgebra.mk o R A L) (Φ (SkeinAlgebra.mk o R A L') (bhmvStateSpace.vector R A K))
      = _
    rw [el, hΦ Ll a K hLK.2 hK hd, er, hΦ Lr a' _ ha' hK₂ hd']
    refine congrArg Submodule.Quotient.mk (SkeinModule.mk_eq_mk_of_isIsotopic ?_)
    have hrl' : Disjoint (Lr.map hc.contMDiff hc.injective hc.injective_mfderiv).image
        (Ll.map hc.contMDiff hc.injective hc.injective_mfderiv).image := by
      rw [Lr.image_map hc.contMDiff, Ll.image_map hc.contMDiff,
        Set.disjoint_image_iff hc.injective]
      exact hrl
    have e : (L.stack L').map hc.contMDiff hc.injective hc.injective_mfderiv =
        (Lr.map hc.contMDiff hc.injective hc.injective_mfderiv).union
          (Ll.map hc.contMDiff hc.injective hc.injective_mfderiv) hrl' :=
      Lr.map_union_eq Ll hrl _ _ _ hrl'
    refine Eq.mpr (congrArg (FramedLink.IsIsotopic _)
      (FramedLink.union_congr e rfl h (e ▸ h))) ?_
    exact Relation.EqvGen.symm _ _ (FramedLink.union_assoc _ _ _ hrl' _ hd hd')
  refine ⟨AlgHom.ofLinearMap Φ hone fun x y => ?_, fun L => hΦ L⟩
  induction x using SkeinAlgebra.induction_on with
  | h0 => simp
  | hadd x₁ x₂ h₁ h₂ => simp only [add_mul, map_add, h₁, h₂]
  | hmk r L =>
  induction y using SkeinAlgebra.induction_on with
  | h0 => simp
  | hadd y₁ y₂ h₁ h₂ => simp only [mul_add, map_add, h₁, h₂]
  | hmk r' L' => simp only [smul_mul_assoc, mul_smul_comm, map_smul, hmk]

end Canon
