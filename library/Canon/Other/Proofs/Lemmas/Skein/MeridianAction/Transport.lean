import Canon.Other.Proofs.Lemmas.Skein.MeridianAction

/-!
# The meridian operator through a diffeomorphism of the sphere

An orientation-preserving diffeomorphism of the sphere that takes a knot onto the core of a tube
takes the complement of the knot onto that of the core, and a meridian extension there to the
operator of the meridian of the core.

## Main results

* `Canon.Knot.coreMeridianAction_map_mk`
* `Canon.Knot.surjective_map_toCoreComplement`
-/

noncomputable section

open Set Function
open Canon.SolidTorus (coreComplement coreMeridianAction radialShift shell tubeProfile
  isRadialProfile_tubeProfile)
open Canon.KnotPolynomial (coreMeridian meridianFlat)
open scoped Manifold ContDiff Topology

namespace Canon.Knot

variable {K : Knot} {g : SphereThree ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ SphereThree}
  {τ : Circle × ℂ → SphereThree}
  (hgo : IsOrientationPreserving (ManifoldOrientation.sphere 3) (ManifoldOrientation.sphere 3) g)
  (hτ : ContMDiff ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ τ) (hi : Injective τ)
  (ho : IsOrientationPreserving SolidTorus.orientation (ManifoldOrientation.sphere 3) τ)
  (hK : g '' K.1.sphereImage = range fun z : Circle => τ (z, 0))

include hτ hK in
lemma mem_coreComplement_apply (x : K.sphereComplement) : g x ∈ coreComplement τ :=
  (SolidTorus.mem_coreComplement hτ.continuous).2 fun h => by
    obtain ⟨y, hy, e⟩ := hK.ge h
    exact x.2 (g.injective e ▸ hy)

/-- A diffeomorphism of the sphere on the complement of a knot that it takes to the core. -/
def toCoreComplement (x : K.sphereComplement) : coreComplement τ :=
  ⟨g x, mem_coreComplement_apply hτ hK x⟩

lemma contMDiff_toCoreComplement : ContMDiff (𝓡 3) (𝓡 3) ∞ (toCoreComplement hτ hK) :=
  (ContMDiff.subtypeVal_comp_iff _ _).1 (g.contMDiff.comp contMDiff_subtype_val)

lemma toCoreComplement_injective : Injective (toCoreComplement hτ hK) := fun _ _ e =>
  Subtype.ext (g.injective (congrArg Subtype.val e))

include hgo in
lemma isOrientationPreserving_toCoreComplement :
    IsOrientationPreserving K.complementOrientation
      ((ManifoldOrientation.sphere 3).restrict (coreComplement τ)) (toCoreComplement hτ hK) :=
  IsOrientationPreserving.codRestrict (g.contMDiff.comp contMDiff_subtype_val)
    (fun x => PreservesOrientationAt.comp (hgo x)
        (ManifoldOrientation.isOrientationPreserving_restrict _ _ x)
      (g.mdifferentiable (by simp) _)
      (contMDiff_subtype_val.mdifferentiableAt (n := ∞) (by simp))) _ _

lemma toCoreComplement_surjective : Surjective (toCoreComplement hτ hK) := fun y =>
  ⟨⟨g.symm y, fun h => (SolidTorus.mem_coreComplement hτ.continuous).1 y.2
      (hK ▸ ⟨_, h, g.apply_symm_apply y⟩)⟩, Subtype.ext (g.apply_symm_apply y)⟩

include hτ hi ho hK in
/-- The tube pulled back is a tube about the knot. -/
lemma isSmoothTube_symm_comp : K.IsSmoothTube (g.symm ∘ τ) := by
  refine ⟨g.symm.toHomeomorph.isOpenEmbedding.comp
    (Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap hτ.continuous hi
      (IsOpenMap.of_nhds_le fun p => (map_nhds_and_contMDiffAt_invFunOn isOpen_univ
        hτ.contMDiffOn hi.injOn (mem_univ p) (ho p).bijective).1.ge)),
    g.symm.contMDiff.comp hτ, fun p => ?_, ?_⟩
  · rw [mfderiv_comp p (g.symm.mdifferentiable (by simp) _) (hτ.mdifferentiableAt (by simp))]
    exact (g.symm.isLocalDiffeomorph (τ p) |>.mfderivToContinuousLinearEquiv
        (by simp)).injective.comp
      (ho.injective_mfderiv p)
  · rw [show (fun z : Circle => (g.symm ∘ τ) (z, 0)) = g.symm ∘ fun z => τ (z, 0) from rfl,
      range_comp, ← hK, image_image]
    simp

include hτ hi ho in
/-- The small meridian of the core, read in the sphere. -/
lemma image_support_coreMeridian {ε : ℝ} (hε : 0 < ε) :
    tangentMap (𝓡 3) (𝓡 3) Subtype.val '' (coreMeridian hτ hi ho hε).support =
      ringSupport (smallMeridianRing τ ε) := by
  have hp := isRadialProfile_tubeProfile.const_mul hε
  set H : Circle × ℂ → SphereThree := τ ∘ radialShift fun r => ε * tubeProfile r
  have hH : ∀ p : Circle × ℂ, p.2 ≠ 0 →
      MDifferentiableAt ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) H p := fun p hp0 =>
    (hτ.mdifferentiableAt (by simp)).comp p
      ((SolidTorus.contMDiffAt_radialShift hp hp0).mdifferentiableAt (by simp))
  rw [show (coreMeridian hτ hi ho hε).support = _ from FramedLink.support_map _ _ _ _, image_image]
  refine Eq.trans (image_congr fun v _ => ?_) ((tangentMap_meridianFlat_support hH).trans
    (ringSupport_congr fun ζ hζ => ?_))
  · exact (tangentMap_comp_at v (contMDiff_subtype_val.mdifferentiableAt (n := ∞) (by simp))
      ((SolidTorus.contMDiff_coreShift hτ hi hp).mdifferentiableAt (by simp))).symm
  · have hne := ne_zero_of_mem_ringDomain hζ
    have hs := SolidTorus.shellRadius_pos (mem_Ioo_sub_half hζ.1 hζ.2)
    refine congrArg τ (Prod.ext rfl ?_)
    show (_ / ‖(SolidTorus.shellRadius (‖ζ‖ - 1 / 2) / ‖ζ‖) • ζ‖) • _ • ζ = _
    rw [norm_smul, Real.norm_of_nonneg (div_pos hs (norm_pos_iff.2 hne)).le,
      div_mul_cancel₀ _ (norm_ne_zero_iff.2 hne), smul_smul, meridianProfile]
    congr 1
    exact div_mul_div_cancel₀ hs.ne'

variable (R : Type*) [CommRing R] (A : Rˣ)

/-- The skein module of the complement of the knot maps onto that of the core. -/
lemma surjective_map_toCoreComplement :
    Surjective (SkeinModule.map R A (contMDiff_toCoreComplement hτ hK)
      (toCoreComplement_injective hτ hK)
      (isOrientationPreserving_toCoreComplement hgo hτ hK)) := by
  intro x
  induction x using SkeinModule.induction_on with
  | h0 => exact ⟨0, map_zero _⟩
  | hadd u v hu hv =>
    obtain ⟨a, rfl⟩ := hu
    obtain ⟨b, rfl⟩ := hv
    exact ⟨a + b, map_add _ _ _⟩
  | hmk r L =>
    have : Nonempty K.sphereComplement := ⟨⟨_, K.1.northPole_notMem_sphereImage⟩⟩
    have hk := isOrientationPreserving_toCoreComplement hgo hτ hK
    obtain ⟨L', hL'⟩ := FramedLink.exists_map_eq_of_image_subset
      (contMDiff_toCoreComplement hτ hK) (toCoreComplement_injective hτ hK)
      (fun p => (hk p).bijective) L
      (by simp [(toCoreComplement_surjective hτ hK).range_eq])
    exact ⟨r • SkeinModule.mk _ R A L', by rw [map_smul, SkeinModule.map_mk, hL']⟩

include hgo hK in
/-- The diffeomorphism takes a meridian extension of the knot to the operator of the meridian of
the core. -/
theorem coreMeridianAction_map_mk {L U : FramedLink (𝓡 3) K.sphereComplement}
    (h : K.IsMeridianExtension L U) :
    coreMeridianAction hτ hi ho R A (SkeinModule.map R A (contMDiff_toCoreComplement hτ hK)
        (toCoreComplement_injective hτ hK) (isOrientationPreserving_toCoreComplement hgo hτ hK)
        (SkeinModule.mk K.complementOrientation R A L)) =
      SkeinModule.map R A (contMDiff_toCoreComplement hτ hK) (toCoreComplement_injective hτ hK)
        (isOrientationPreserving_toCoreComplement hgo hτ hK)
        (SkeinModule.mk K.complementOrientation R A U) := by
  obtain ⟨η, hη, hL, hnormal⟩ :=
    h.exists_isIsotopic_small (isSmoothTube_symm_comp hτ hi ho hK)
  obtain ⟨U', hU', hiso⟩ := hnormal η hη le_rfl
  rw [SkeinModule.mk_eq_mk_of_isIsotopic hiso, SkeinModule.map_mk, SkeinModule.map_mk]
  refine SolidTorus.coreUnion_mk hτ hi ho R A meridianFlat hη (fun p hp hp' => ?_) ?_
  · rw [FramedLink.image_map] at hp'
    obtain ⟨_, ⟨x, hx, rfl⟩, e⟩ := hp'
    refine hL p hp.le ⟨x, hx, ?_⟩
    show (x : SphereThree) = g.symm (τ p)
    rw [← e]
    exact (g.symm_apply_apply _).symm
  refine (injective_tangentMap Subtype.val_injective
    ((ManifoldOrientation.sphere 3).isOrientationPreserving_restrict
      (coreComplement τ)).injective_mfderiv).image_injective ?_
  have hcomm : ∀ v : TangentBundle (𝓡 3) K.sphereComplement,
      tangentMap (𝓡 3) (𝓡 3) Subtype.val (tangentMap (𝓡 3) (𝓡 3) (toCoreComplement hτ hK) v) =
        tangentMap (𝓡 3) (𝓡 3) g (tangentMap (𝓡 3) (𝓡 3) Subtype.val v) := fun v => by
    rw [← tangentMap_comp_at v (contMDiff_subtype_val.mdifferentiableAt (n := ∞) (by simp))
        ((contMDiff_toCoreComplement hτ hK).mdifferentiableAt (by simp)),
      ← tangentMap_comp_at v (g.mdifferentiable (by simp) _)
        (contMDiff_subtype_val.mdifferentiableAt (n := ∞) (by simp))]
    rfl
  have hring : tangentMap (𝓡 3) (𝓡 3) g '' ringSupport (smallMeridianRing (g.symm ∘ τ) η) =
      ringSupport (smallMeridianRing τ η) := by
    rw [ringSupport, image_image]
    refine image_congr fun w hw => ?_
    have hw' : w ∈ ringDomain := sphere_subset_ringDomain hw
    have hne := ne_zero_of_mem_ringDomain hw'
    rw [← tangentMap_comp_at _ (g.mdifferentiable (by simp) _)]
    · exact congrArg (fun F => tangentMap 𝓘(ℝ, ℂ) (𝓡 3) F _)
        (funext fun ζ => g.apply_symm_apply _)
    · refine MDifferentiableAt.comp w ((g.symm.contMDiff.comp hτ).mdifferentiableAt (by simp))
        (mdifferentiableAt_const.prodMk (DifferentiableAt.mdifferentiableAt ?_))
      have hn : ContDiffAt ℝ ∞ (fun ζ : ℂ => ‖ζ‖) w := contDiffAt_norm ℝ hne
      exact (((((meridianProfile_spec hη hw'.1 hw'.2).1.comp w hn).div hn
        (norm_ne_zero_iff.2 hne)).smul contDiffAt_id).differentiableAt (by simp))
  rw [FramedLink.support_map, image_image, image_congr fun v _ => hcomm v, ← image_image,
    hU', image_union, hring, image_union, image_image, FramedLink.support_map, image_image]
  refine congrArg₂ (· ∪ ·) (image_support_coreMeridian hτ hi ho hη).symm
    (image_congr fun v _ => (hcomm v).symm) |>.trans ?_
  rw [show (coreMeridian hτ hi ho hη).support = _ from FramedLink.support_map _ _ _ _,
    FramedLink.support_map L, image_image, image_image]

end Canon.Knot

end
