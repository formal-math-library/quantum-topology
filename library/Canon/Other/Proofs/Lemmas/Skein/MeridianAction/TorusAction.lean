import Canon.Other.Proofs.Lemmas.KnotPolynomial.ExteriorPairing.KnotExterior
import Canon.Other.Proofs.Lemmas.Skein.MeridianAction
import Canon.Other.Proofs.Lemmas.Skein.Torus.Threaded

/-!
# Skeins of the torus acting on the skein module of a knot exterior

A skein of the thickened torus acts on the skein module of the complement of a knot: the skein
is pushed away from the knot and the skein of the torus is put on the shell inside. The meridian
acts as the meridian action, and on skeins of the shell the action is left multiplication.

## Main results

* `Canon.SolidTorus.coreUnion_coreSkein`
* `Canon.Knot.torusAction`
* `Canon.Knot.torusAction_shellSkein`
-/

noncomputable section

open Set Function
open Canon.Skein (thickeningOrientation)
open scoped Manifold ContDiff Topology

namespace Canon

namespace SolidTorus

open Canon.Skein.Torus (push)
open Canon.KnotPolynomial (coreSkein)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace H M] [IsManifold I ∞ M]
  {o : ManifoldOrientation I M} {τ : Circle × ℂ → M}
  (hτ : ContMDiff ((𝓡 1).prod 𝓘(ℝ, ℂ)) I ∞ τ) (hi : Injective τ)
  (ho : IsOrientationPreserving orientation o τ)

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M] in
/-- The last move takes the shell to the pushed shell. -/
lemma coreMove_coreShift_id :
    coreMove hτ hi 1 ∘ coreShift hτ hi isRadialProfile_id =
      coreShift hτ hi isRadialProfile_push := by
  funext q
  refine Subtype.ext ((radialMove_apply hi 1 _).trans (congrArg τ ?_))
  rw [radialShift_id]
  exact congrFun (congrArg radialShift (blendProfile_one id push)) _

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M] in
/-- The upper half of the shell is the shell of the tube. -/
lemma coreShift_id_raise (q : Torus × openUnitInterval) :
    coreShift hτ hi isRadialProfile_id (Skein.raise q) =
      coreShift hτ hi isRadialProfile_tubeProfile q := by
  refine Subtype.ext (congrArg τ ?_)
  rw [radialShift_id, ← tube_eq_radialShift (shell_snd_ne_zero q)]
  exact congrFun shell_comp_raise q

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M] in
/-- The lower half of the shell is the shell of the lower profile. -/
lemma coreShift_id_lower (q : Torus × openUnitInterval) :
    coreShift hτ hi isRadialProfile_id (Skein.lower q) =
      coreShift hτ hi isRadialProfile_lowerProfile q :=
  Subtype.ext (congrArg τ ((radialShift_id _).trans (shell_lower_eq_radialShift q)))

/-- The profiles from the lower half of the shell to the push stay outside the tube. -/
lemma isRadialProfile_lowerToPush (s : ℝ) :
    IsRadialProfile 1 fun r => blendProfile lowerProfile push (s, r) :=
  isRadialProfile_lowerProfile.blend (isRadialProfile_push.mono zero_le_one (by norm_num)) s

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M] in
/-- The shell of the tube lies off the shells between the lower half and the push. -/
lemma disjoint_range_coreShift_lowerToPush (s : ℝ) :
    Disjoint (range (coreShift hτ hi isRadialProfile_tubeProfile))
      (range (coreShift hτ hi (isRadialProfile_lowerToPush s))) := by
  refine disjoint_left.2 ?_
  rintro _ ⟨q, rfl⟩ ⟨q', e⟩
  obtain ⟨r, -, hr⟩ := exists_norm_radialShift_shell isRadialProfile_tubeProfile q
  have h := lt_norm_radialShift_shell (isRadialProfile_lowerToPush s) q'
  rw [hi (congrArg Subtype.val e), hr] at h
  exact lt_asymm (tubeProfile_lt_one r) h

variable (R : Type*) [CommRing R] (A : Rˣ)

/-- Next to the core a product of skeins of the torus is the first put inside the second. -/
theorem coreUnion_coreSkein (y z : SkeinAlgebra Skein.Torus.orientation R A) :
    coreUnion hτ hi ho R A y (coreSkein hτ hi ho z) = coreSkein hτ hi ho (y * z) := by
  induction y using SkeinAlgebra.induction_on with
  | h0 => simp
  | hadd a b ha hb => rw [add_mul, map_add, map_add, LinearMap.add_apply, ha, hb]
  | hmk r L =>
  induction z using SkeinAlgebra.induction_on with
  | h0 => simp
  | hadd a b ha hb => rw [mul_add, map_add, map_add, map_add, ha, hb]
  | hmk s K =>
  simp only [smul_mul_assoc, mul_smul_comm, map_smul, LinearMap.smul_apply,
    SkeinAlgebra.mk_mul_mk]
  congr 2
  rw [coreSkein, coreUnion]
  change SkeinModule.union₂ R A _ _ _ _ _ _ _ (SkeinModule.mk _ R A L)
    (SkeinModule.map R A _ _ _ (SkeinModule.mk _ R A K)) =
      SkeinModule.map R A _ _ _ (SkeinModule.mk _ R A (L.stack K))
  rw [SkeinModule.map_mk, SkeinModule.map_mk, SkeinModule.union₂_mk]
  have hfam : ContMDiff (𝓘(ℝ).prod (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ))) I ∞
      fun q : ℝ × (Torus × openUnitInterval) =>
        coreShift hτ hi (isRadialProfile_lowerToPush q.1) q.2 :=
    (ContMDiff.subtypeVal_comp_iff _ _).1 fun q =>
      (hτ _).comp q ((contMDiffAt_radialShift_family (x := (q.1, shell q.2))
          (shell_snd_ne_zero q.2) (contDiffAt_blendProfile isRadialProfile_lowerProfile
            (isRadialProfile_push.mono zero_le_one (by norm_num))
            (norm_pos_iff.2 (shell_snd_ne_zero q.2)))).comp
        (f := fun q : ℝ × (Torus × openUnitInterval) => (q.1, shell q.2)) q
        ((contMDiff_fst.prodMk (contMDiff_shell.comp contMDiff_snd)) q))
  have e0 : coreShift hτ hi (isRadialProfile_lowerToPush 0) =
      coreShift hτ hi isRadialProfile_lowerProfile :=
    funext fun q => Subtype.ext (by simp [coreShift, blendProfile_zero])
  have e1 : coreShift hτ hi (isRadialProfile_lowerToPush 1) =
      coreShift hτ hi isRadialProfile_push :=
    funext fun q => Subtype.ext (by simp [coreShift, blendProfile_one])
  have himm := fun {b : ℝ} {ρ : ℝ → ℝ} (h : IsRadialProfile b ρ) =>
    (isOrientationPreserving_coreShift hτ hi ho h).injective_mfderiv
  have hd : ∀ s, Disjoint (coreShift hτ hi isRadialProfile_tubeProfile '' L.image)
      (coreShift hτ hi (isRadialProfile_lowerToPush s) '' K.image) := fun s =>
    (disjoint_range_coreShift_lowerToPush hτ hi s).mono (image_subset_range _ _)
      (image_subset_range _ _)
  have hends : ∀ (f : Torus × openUnitInterval → coreComplement τ)
      (hf : ContMDiff (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ)) I ∞ f) (hfi : Injective f)
      (hfd : ∀ x, Injective (mfderiv (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ)) I f x)) (s : ℝ),
      coreShift hτ hi (isRadialProfile_lowerToPush s) = f →
      Disjoint (L.map (contMDiff_coreShift hτ hi isRadialProfile_tubeProfile)
          (coreShift_injective hτ hi _) (himm isRadialProfile_tubeProfile)).image
        (K.map hf hfi hfd).image := by
    rintro _ hf hfi hfd s rfl
    rw [FramedLink.image_map, FramedLink.image_map]
    exact hd s
  have hiso := FramedLink.isIsotopic_union_families L K
    (g := fun _ => coreShift hτ hi isRadialProfile_tubeProfile)
    (g' := fun s => coreShift hτ hi (isRadialProfile_lowerToPush s))
    ((contMDiff_coreShift hτ hi _).comp contMDiff_snd) hfam
    (fun _ => coreShift_injective hτ hi _) (fun s => coreShift_injective hτ hi _)
    (fun _ => himm _) (fun s => himm _) hd rfl rfl e0 e1
    (hf₀ := contMDiff_coreShift hτ hi isRadialProfile_tubeProfile)
    (hi₀ := coreShift_injective hτ hi _) (hd₀ := himm _)
    (hf₁ := contMDiff_coreShift hτ hi isRadialProfile_tubeProfile)
    (hi₁ := coreShift_injective hτ hi _) (hd₁ := himm _)
    (hf₀' := contMDiff_coreShift hτ hi isRadialProfile_lowerProfile)
    (hi₀' := coreShift_injective hτ hi _) (hd₀' := himm _)
    (hf₁' := contMDiff_coreShift hτ hi isRadialProfile_push)
    (hi₁' := coreShift_injective hτ hi _) (hd₁' := himm _)
    (hends _ _ _ _ 0 e0) (hends _ _ _ _ 1 e1)
  refine SkeinModule.mk_eq_mk_of_isIsotopic (.trans _ _ _
    (FramedLink.isIsotopic_of_support_eq ?_) (.trans _ _ _ (.symm _ _ hiso)
      (FramedLink.isIsotopic_of_support_eq ?_)))
  · simp only [FramedLink.support_union, FramedLink.support_map, image_image]
    congr 1
    refine image_congr fun v _ => ?_
    rw [← tangentMap_comp_at v ((contMDiff_coreMove_member hτ hi ho 1).mdifferentiableAt (by simp))
      ((contMDiff_coreShift hτ hi _).mdifferentiableAt (by simp)), coreMove_coreShift_id]
  · simp only [FramedLink.stack, FramedLink.support_union, FramedLink.support_map, image_union,
      image_image]
    congr 1 <;> refine image_congr fun v _ => ?_ <;>
      rw [← tangentMap_comp_at v ((contMDiff_coreShift hτ hi _).mdifferentiableAt (by simp))]
    · exact congrArg (fun f => tangentMap (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ)) I f v)
        (funext fun q => (coreShift_id_raise hτ hi q).symm)
    · exact Skein.contMDiff_raise.mdifferentiableAt (by simp)
    · exact congrArg (fun f => tangentMap (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ)) I f v)
        (funext fun q => (coreShift_id_lower hτ hi q).symm)
    · exact Skein.contMDiff_lower.mdifferentiableAt (by simp)

end SolidTorus

namespace Knot

open Canon.SolidTorus (coreUnion coreComplement)

variable {K : Knot} {τ : Circle × ℂ → EuclideanSpace ℝ (Fin 3)}
  (hτ : ContMDiff ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ τ) (hi : Injective τ)
  (ho : IsOrientationPreserving SolidTorus.orientation (standardOrientation 3) τ)
  (hcore : range (fun z : Circle => τ (z, 0)) = K.1.image)
  {R : Type*} [CommRing R] (A : Rˣ)

/-- The action of the skeins of the thickened torus on the skein module of the complement of a
knot, through a tube in space. -/
def torusAction : SkeinAlgebra Skein.Torus.orientation R A →ₗ[R]
    SkeinModule K.complementOrientation R A →ₗ[R] SkeinModule K.complementOrientation R A :=
  (complementSkeinEquiv hτ hcore A).conj.toLinearMap ∘ₗ coreUnion hτ hi ho R A

/-- The meridian acts by adding a meridian. -/
theorem torusAction_threaded_meridian :
    torusAction hτ hi ho hcore A (Skein.Torus.threaded A 0 1) =
      meridianAction hτ hi ho hcore A := by
  rw [Skein.Torus.threaded_of_isCoprime A 0 1 isCoprime_one_right]
  rfl

/-- On the skeins of the shell the action is left multiplication. -/
theorem torusAction_shellSkein (y z : SkeinAlgebra Skein.Torus.orientation R A) :
    torusAction hτ hi ho hcore A y (shellSkein hτ hi ho hcore A z) =
      shellSkein hτ hi ho hcore A (y * z) := by
  simp only [torusAction, shellSkein, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    LinearEquiv.conj_apply_apply, LinearEquiv.symm_apply_apply,
    SolidTorus.coreUnion_coreSkein]

end Knot

end Canon

end
