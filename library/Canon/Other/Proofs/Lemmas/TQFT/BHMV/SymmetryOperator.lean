import Canon.Other.Proofs.Lemmas.Skein.IsotopyFamily
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.PlanarSymmetry
import Canon.Other.Proofs.Lemmas.TQFT.StandardCollar
import Canon.Other.Proofs.TQFT.BHMV.Representation

/-!
# The operator of a symmetry of the profile on a state space

A symmetry of the profile carries the levels of the standard collar to themselves, and along the
levels its action on the feet of the normal lines joins that of its restriction to the surface. So
it gives an automorphism of the state space that conjugates the operator of each skein of the
surface to that of its image.

## Main definitions

* `Canon.HandlebodyProfile.PlanarSymmetry.stateEquiv`: the automorphism.

## Main results

* `Canon.HandlebodyProfile.PlanarSymmetry.stateEquiv_mul_bhmvRepresentation`.
-/

noncomputable section

open Set Function Filter
open scoped Manifold Topology ContDiff

namespace Canon

namespace StandardCollar

open HandlebodyProfile RegularFunction

variable {g : ℕ}

/-- Sinking inverts climbing down to the surface. -/
theorem sink_spec_of_nonneg {p : Surface g × ℝ} (hp : p.2 ∈ Ico 0 (level g)) :
    sink g p ∈ band g ∧ climb g (sink g p) = p := by
  rcases hp.1.eq_or_lt with h0 | h0
  · obtain ⟨a, v⟩ := p
    obtain rfl : (0 : ℝ) = v := h0
    have hm : (a, (0 : ℝ)) ∈ band g :=
      ⟨mem_univ _, by linarith [(width_spec g).1], by linarith [(width_spec g).1]⟩
    have he : climb g (a, 0) = (a, 0) := Prod.ext rfl (rounded_normalMap_zero g a)
    exact ⟨invFunOn_mem ⟨_, hm, he⟩, invFunOn_eq ⟨_, hm, he⟩⟩
  · exact sink_spec g ⟨h0, hp.2⟩

/-- A point of a small level is on a normal line of the band. -/
theorem mem_image_band {q : EuclideanSpace ℝ (Fin 3)} (h0 : 0 ≤ rounded g q)
    (h : rounded g q < level g) : q ∈ normalMap g '' band g := by
  by_contra hq
  exact not_le.2 h ((level_spec g).2 q h0 fun hq' => hq (image_mono
    (Set.prod_mono Subset.rfl (Ioo_subset_Ioo le_rfl (by linarith [(width_spec g).1]))) hq'))

/-- Sinking is smooth down to the surface. -/
theorem contMDiffAt_sink_of_nonneg {p : Surface g × ℝ} (hp : p.2 ∈ Ico 0 (level g)) :
    ContMDiffAt ((𝓡 2).prod 𝓘(ℝ)) ((𝓡 2).prod 𝓘(ℝ)) ∞ (sink g) p := by
  obtain ⟨hm, he⟩ := sink_spec_of_nonneg hp
  have := (map_nhds_and_contMDiffAt_invFunOn (isOpen_band g) (contMDiff_climb g).contMDiffOn
    (injOn_climb g) hm (bijective_mfderiv_climb g hm)).2
  rw [he] at this
  exact this

end StandardCollar

namespace HandlebodyProfile.PlanarSymmetry

open StandardCollar RegularFunction

variable {g : ℕ} (P : PlanarSymmetry g)

/-- The foot of the image of the point with a given foot and value. -/
def levelShift (p : Surface g × ℝ) : Surface g :=
  (invFunOn (normalMap g) (band g) (P.space (normalMap g (sink g p)))).1

lemma levelShift_spec {p : Surface g × ℝ} (hp : p.2 ∈ Ico 0 (level g)) :
    P.space (normalMap g (sink g p)) ∈ normalMap g '' band g ∧
      normalMap g (sink g (P.levelShift p, p.2)) = P.space (normalMap g (sink g p)) := by
  have hr : rounded g (P.space (normalMap g (sink g p))) = p.2 :=
    (P.rounded_space _).trans (congrArg Prod.snd (sink_spec_of_nonneg hp).2)
  have hm := mem_image_band (hp.1.trans_eq hr.symm) (hr.trans_lt hp.2)
  refine ⟨hm, ?_⟩
  set y := invFunOn (normalMap g) (band g) (P.space (normalMap g (sink g p))) with hy
  have hyb : y ∈ band g := invFunOn_mem hm
  have hye : normalMap g y = P.space (normalMap g (sink g p)) := invFunOn_eq hm
  have hc : climb g y = (P.levelShift p, p.2) := Prod.ext rfl (by rw [climb, hye, hr])
  obtain ⟨h1, h2⟩ := sink_spec_of_nonneg (p := (P.levelShift p, p.2)) hp
  rw [injOn_climb g h1 hyb (h2.trans hc.symm), hye]

lemma levelShift_levelShift {p : Surface g × ℝ} (hp : p.2 ∈ Ico 0 (level g)) :
    P.symm.levelShift (P.levelShift p, p.2) = p.1 := by
  obtain ⟨h1, h2⟩ := sink_spec_of_nonneg hp
  rw [levelShift, (P.levelShift_spec hp).2, symm_space_space,
    (width_spec g).2.1.leftInvOn_invFunOn h1]
  have h3 := congrArg Prod.fst h2
  exact h3

lemma levelShift_zero (a : Surface g) : P.levelShift (a, 0) = P.surfaceDiffeo a := by
  have hw := (width_spec g).1
  have hz : ∀ b : Surface g, (b, (0 : ℝ)) ∈ band g ∧ normalMap g (b, 0) = incl b := fun b =>
    ⟨⟨mem_univ _, by linarith, by linarith⟩, by simp [normalMap]⟩
  have hs : sink g (a, (0 : ℝ)) = (a, 0) := by
    obtain ⟨h1, h2⟩ := sink_spec_of_nonneg (p := (a, (0 : ℝ))) ⟨le_rfl, (level_spec g).1⟩
    exact injOn_climb g h1 (hz a).1 (h2.trans (Prod.ext rfl (rounded_normalMap_zero g a).symm))
  rw [levelShift, hs, (hz a).2, show P.space (incl a) = normalMap g (P.surfaceDiffeo a, 0) from
    ((hz (P.surfaceDiffeo a)).2.trans (P.incl_surfaceMap a)).symm,
    (width_spec g).2.1.leftInvOn_invFunOn (hz _).1]

lemma contMDiffAt_levelShift {p : Surface g × ℝ} (hp : p.2 ∈ Ico 0 (level g)) :
    ContMDiffAt ((𝓡 2).prod 𝓘(ℝ)) (𝓡 2) ∞ P.levelShift p := by
  obtain ⟨hm, -⟩ := P.levelShift_spec hp
  obtain ⟨y, hy, he⟩ := hm
  have h1 := (map_nhds_and_contMDiffAt_invFunOn (isOpen_band g)
    (contMDiff_normalMap g).contMDiffOn (width_spec g).2.1 hy ((width_spec g).2.2.1 y hy)).2
  rw [he] at h1
  exact contMDiffAt_fst.comp p (h1.comp p (P.contMDiff_space.contMDiffAt.comp p
    ((contMDiff_normalMap g).contMDiffAt.comp p (contMDiffAt_sink_of_nonneg hp))))

/-- The symmetry on the levels of the collar at the time `s`, from the surface at zero to the
levels themselves at one. -/
def slide (s : ℝ) (q : Surface g × openUnitInterval) : Surface g × openUnitInterval :=
  (P.levelShift (q.1, Real.smoothTransition s * (level g * (1 - q.2))), q.2)

lemma value_mem (s : ℝ) (t : openUnitInterval) :
    Real.smoothTransition s * (level g * (1 - (t : ℝ))) ∈ Ico 0 (level g) := by
  have hl := (level_spec g).1
  have h0 := Real.smoothTransition.nonneg s
  have h1 := Real.smoothTransition.le_one s
  have h2 := levelPoint_snd_mem g (Classical.arbitrary (Surface g), t)
  simp only [levelPoint, mem_Ioo] at h2
  exact ⟨mul_nonneg h0 h2.1.le, (mul_le_of_le_one_left h2.1.le h1).trans_lt h2.2⟩

lemma symm_slide_slide (s : ℝ) (q : Surface g × openUnitInterval) :
    P.symm.slide s (P.slide s q) = q :=
  Prod.ext (P.levelShift_levelShift (p := (q.1, Real.smoothTransition s * (level g * (1 - q.2))))
    (value_mem s q.2)) rfl

lemma contMDiff_slide :
    ContMDiff (𝓘(ℝ).prod ((𝓡 2).prod 𝓘(ℝ))) ((𝓡 2).prod 𝓘(ℝ)) ∞
      fun p : ℝ × (Surface g × openUnitInterval) => P.slide p.1 p.2 := fun p =>
  ((P.contMDiffAt_levelShift (p := (p.2.1, _)) (value_mem p.1 p.2.2)).comp p
    ((((contMDiff_fst.comp contMDiff_snd).prodMk
      ((Real.smoothTransition.contDiff.contMDiff.comp contMDiff_fst).mul
        ((contDiff_const.mul (contDiff_const.sub contDiff_id)).contMDiff.comp
          (contMDiff_subtype_val.comp (contMDiff_snd.comp contMDiff_snd)))))) p)).prodMk
    ((contMDiff_snd.comp contMDiff_snd) p)

lemma contMDiff_slide_fixed (s : ℝ) :
    ContMDiff ((𝓡 2).prod 𝓘(ℝ)) ((𝓡 2).prod 𝓘(ℝ)) ∞ (P.slide s) :=
  ContMDiff.comp (g := fun p : ℝ × (Surface g × openUnitInterval) => P.slide p.1 p.2)
    (f := fun q : Surface g × openUnitInterval => (s, q)) P.contMDiff_slide
    (contMDiff_const.prodMk contMDiff_id)

lemma injective_slide (s : ℝ) : Injective (P.slide s) := fun a b h => by
  rw [← P.symm_slide_slide s a, h, P.symm_slide_slide s b]

lemma injective_mfderiv_slide (s : ℝ) (x : Surface g × openUnitInterval) :
    Injective (mfderiv ((𝓡 2).prod 𝓘(ℝ)) ((𝓡 2).prod 𝓘(ℝ)) (P.slide s) x) :=
  (bijective_differential_of_leftInverse
    ((P.contMDiff_slide_fixed s).mdifferentiableAt (by simp))
    ((P.symm.contMDiff_slide_fixed s).mdifferentiableAt (by simp))
    (P.symm_slide_slide s)).injective

lemma slide_zero : P.slide 0 = Prod.map P.surfaceDiffeo id := funext fun q => by
  simp only [slide, Real.smoothTransition.zero, zero_mul, levelShift_zero, Prod.map, id_eq]

/-- At the time one the slide is the symmetry of the handlebody. -/
lemma collar_slide_one (q : Surface g × openUnitInterval) :
    collar g (P.slide 1 q) = P.handlebodyDiffeo (collar g q) := by
  have h := levelPoint_snd_mem g q
  refine Subtype.ext ?_
  show squeeze g (normalMap g (sink g (levelPoint g (P.slide 1 q)))) =
    P.space (squeeze g (normalMap g (sink g (levelPoint g q))))
  rw [space_squeeze, ← (P.levelShift_spec (p := levelPoint g q) ⟨h.1.le, h.2⟩).2]
  simp only [slide, levelPoint, Real.smoothTransition.one, one_mul]

/-- A link of the thickened surface slid to the time one is isotopic to its image under the
restriction to the surface. -/
lemma isIsotopic_map_slide
    (L : FramedLink ((𝓡 2).prod 𝓘(ℝ)) (Surface g × openUnitInterval))
    (himm : ∀ x, Injective (mfderiv ((𝓡 2).prod 𝓘(ℝ)) ((𝓡 2).prod 𝓘(ℝ))
      (Prod.map P.surfaceDiffeo id) x)) :
    (L.map (Skein.contMDiff_thicken P.surfaceDiffeo.contMDiff)
      (P.surfaceDiffeo.injective.prodMap injective_id) himm).IsIsotopic
      (L.map (P.contMDiff_slide_fixed 1) (P.injective_slide 1) (P.injective_mfderiv_slide 1)) := by
  have hfam := FramedLink.isSmoothFamily_map L P.contMDiff_slide P.injective_slide
    P.injective_mfderiv_slide
  refine Relation.EqvGen.trans _ _ _ ?_ hfam.isIsotopic
  refine FramedLink.isIsotopic_of_band_eq (Equiv.refl _) fun i => funext fun t => ?_
  show tangentMap _ _ (P.slide 0) (L.band i t) = tangentMap _ _ _ (L.band i t)
  rw [slide_zero]

variable {R : Type*} [CommRing R] {A : Rˣ}

lemma map_mem_pairingRadical {x : SkeinModule (standardHandlebodyOrientation [g]) R A}
    (hx : x ∈ pairingRadical R A
      (contMDiff_subtype_val (I := 𝓡 3) (U := standardHandlebodyUnion [g])) Subtype.val_injective
      (isOrientationPreserving_standardHandlebodyOrientation [g])) :
    SkeinModule.map R A P.handlebodyDiffeo.contMDiff P.handlebodyDiffeo.injective
        P.isOrientationPreserving_handlebodyDiffeo x ∈ pairingRadical R A
      (contMDiff_subtype_val (I := 𝓡 3) (U := standardHandlebodyUnion [g])) Subtype.val_injective
      (isOrientationPreserving_standardHandlebodyOrientation [g]) := by
  refine mem_pairingRadical.2 fun K hK => ?_
  rw [SkeinModule.unionMap_map]
  exact BHMVPlanar.unionMap_eq_zero_of_shift R A P.contMDiff_space P.symm.contMDiff_space
    P.isOrientationPreserving_space P.symm.isOrientationPreserving_space P.symm_space_space
    P.space_symm_space rfl _ _ _ _ _ hx

variable (R A) in
/-- The operator on the state space of the symmetry. -/
def stateMap : Module.End R (bhmvStateSpace R A [g]) :=
  Submodule.mapQ _ _ (SkeinModule.map R A P.handlebodyDiffeo.contMDiff
    P.handlebodyDiffeo.injective P.isOrientationPreserving_handlebodyDiffeo) fun _ hx =>
      P.map_mem_pairingRadical hx

lemma stateMap_vector (K : FramedLink (𝓡 3) (standardHandlebodyUnion [g])) :
    P.stateMap R A (bhmvStateSpace.vector R A K) = bhmvStateSpace.vector R A
      (K.map P.handlebodyDiffeo.contMDiff P.handlebodyDiffeo.injective
        P.isOrientationPreserving_handlebodyDiffeo.injective_mfderiv) :=
  congrArg Submodule.Quotient.mk (SkeinModule.map_mk ..)

lemma stateMap_symm_stateMap (x : bhmvStateSpace R A [g]) :
    P.symm.stateMap R A (P.stateMap R A x) = x := by
  refine LinearMap.congr_fun (f := (P.symm.stateMap R A).comp (P.stateMap R A))
    (g := LinearMap.id) (Submodule.linearMap_qext _ (SkeinModule.hom_ext fun K => ?_)) x
  show P.symm.stateMap R A (P.stateMap R A (bhmvStateSpace.vector R A K)) =
    bhmvStateSpace.vector R A K
  rw [stateMap_vector, stateMap_vector]
  refine congrArg Submodule.Quotient.mk (SkeinModule.mk_eq_mk_of_isIsotopic
    (FramedLink.isIsotopic_of_band_eq (Equiv.refl _) fun i => funext fun t => ?_))
  show K.band i t = tangentMap _ _ _ (tangentMap _ _ _ (K.band i t))
  rw [← tangentMap_comp_at _ (P.symm.handlebodyDiffeo.contMDiff.mdifferentiableAt (by simp))
    (P.handlebodyDiffeo.contMDiff.mdifferentiableAt (by simp)),
    show ⇑P.symm.handlebodyDiffeo ∘ ⇑P.handlebodyDiffeo = id from
      funext P.handlebodyDiffeo.symm_apply_apply, tangentMap_id]
  rfl

variable (R A) in
/-- The automorphism of the state space given by the symmetry. -/
def stateEquiv : bhmvStateSpace R A [g] ≃ₗ[R] bhmvStateSpace R A [g] :=
  LinearEquiv.ofLinearMap (P.stateMap R A) (P.symm.stateMap R A)
    (LinearMap.ext P.symm.stateMap_symm_stateMap) (LinearMap.ext P.stateMap_symm_stateMap)

/-- The operator of a symmetry conjugates the operator of a skein of the surface to that of its
image. -/
theorem stateEquiv_mul_bhmvRepresentation
    (ho : IsOrientationPreserving (StandardCollar.orientation g) (StandardCollar.orientation g)
      P.surfaceDiffeo) (y : SkeinAlgebra (StandardCollar.orientation g) R A) :
    (P.stateEquiv R A).toLinearMap * bhmvRepresentation R A (isBoundaryCollar g) y =
      bhmvRepresentation R A (isBoundaryCollar g)
          (SkeinAlgebra.inducedMap R A P.surfaceDiffeo.contMDiff P.surfaceDiffeo.injective ho y) *
        (P.stateEquiv R A).toLinearMap := by
  suffices key : ∀ L, bhmvRepresentation R A (isBoundaryCollar g)
      (SkeinAlgebra.inducedMap R A P.surfaceDiffeo.contMDiff P.surfaceDiffeo.injective ho
        (SkeinAlgebra.mk _ R A L)) = (P.stateMap R A) *
      bhmvRepresentation R A (isBoundaryCollar g) (SkeinAlgebra.mk _ R A L) *
        (P.symm.stateMap R A) by
    have hi : (P.symm.stateMap R A) * (P.stateEquiv R A).toLinearMap = 1 :=
      LinearMap.ext P.stateMap_symm_stateMap
    induction y using SkeinAlgebra.induction_on with
    | h0 => simp
    | hadd a b ha hb => simp only [map_add, mul_add, add_mul, ha, hb]
    | hmk r L =>
      rw [map_smul, map_smul, map_smul, mul_smul_comm, smul_mul_assoc, key, mul_assoc, hi, mul_one]
      rfl
  intro L
  rw [SkeinAlgebra.inducedMap_mk,
    show SkeinAlgebra.mk (StandardCollar.orientation g) R A (L.map _ _ _) =
      SkeinAlgebra.mk (StandardCollar.orientation g) R A (L.map (P.contMDiff_slide_fixed 1)
        (P.injective_slide 1) (P.injective_mfderiv_slide 1)) from
      SkeinModule.mk_eq_mk_of_isIsotopic (P.isIsotopic_map_slide L _)]
  refine (IsTQFTOperator.eq_bhmvRepresentation ?_).symm
  intro a K hLa hKa hd
  have hc := isBoundaryCollar g
  set K₀ := K.map P.symm.handlebodyDiffeo.contMDiff P.symm.handlebodyDiffeo.injective
    P.symm.isOrientationPreserving_handlebodyDiffeo.injective_mfderiv
  have hheight : L.image ⊆ univ ×ˢ Ioi a := fun q hq =>
    ⟨mem_univ _, (hLa (by rw [FramedLink.image_map]; exact mem_image_of_mem _ hq) :
      P.slide 1 q ∈ _).2⟩
  have hK₀ : Disjoint K₀.image (collar g '' (univ ×ˢ Ici a)) := by
    rw [FramedLink.image_map, disjoint_left]
    rintro _ ⟨x, hx, rfl⟩ ⟨q, hq, he⟩
    refine disjoint_left.1 hKa hx ⟨P.slide 1 q, ⟨mem_univ _, hq.2⟩, ?_⟩
    rw [collar_slide_one, he]
    exact P.handlebodyDiffeo.apply_symm_apply x
  have hd₀ : Disjoint (L.map hc.contMDiff hc.injective hc.injective_mfderiv).image K₀.image := by
    rw [FramedLink.image_map]
    exact hK₀.symm.mono_left
      (image_mono (hheight.trans (Set.prod_mono Subset.rfl Ioi_subset_Ici_self)))
  show P.stateMap R A (bhmvRepresentation R A hc (SkeinAlgebra.mk _ R A L)
    (P.symm.stateMap R A (bhmvStateSpace.vector R A K))) = _
  rw [stateMap_vector, isTQFTOperator_bhmvRepresentation R A hc L a K₀ hheight hK₀ hd₀,
    stateMap_vector]
  refine congrArg Submodule.Quotient.mk (SkeinModule.mk_eq_mk_of_isIsotopic
    (FramedLink.isIsotopic_of_support_eq ?_))
  rw [FramedLink.support_map, FramedLink.support_union, FramedLink.support_union,
    FramedLink.support_map, FramedLink.support_map, FramedLink.support_map,
    FramedLink.support_map, image_union, image_image, image_image, image_image]
  congr 1
  · refine image_congr' fun v => ?_
    rw [← tangentMap_comp_at _ (P.handlebodyDiffeo.contMDiff.mdifferentiableAt (by simp))
      (hc.contMDiff.mdifferentiableAt (by simp)), ← tangentMap_comp_at _
      (hc.contMDiff.mdifferentiableAt (by simp))
      ((P.contMDiff_slide_fixed 1).mdifferentiableAt (by simp))]
    exact congrArg (fun f => tangentMap _ _ f v) (funext fun q => (P.collar_slide_one q).symm)
  · refine (image_congr' fun v => ?_).trans (image_id _)
    rw [← tangentMap_comp_at _ (P.handlebodyDiffeo.contMDiff.mdifferentiableAt (by simp))
      (P.symm.handlebodyDiffeo.contMDiff.mdifferentiableAt (by simp)),
      show ⇑P.handlebodyDiffeo ∘ ⇑P.symm.handlebodyDiffeo = id from
        funext P.handlebodyDiffeo.apply_symm_apply, tangentMap_id]

end HandlebodyProfile.PlanarSymmetry

end Canon

end
