import Canon.Other.Proofs.Lemmas.Skein.RootOfUnity.CoreAction
import Canon.Other.Proofs.Lemmas.Skein.RootOfUnity.SpectatorMap
import Canon.Other.Proofs.Lemmas.Skein.Slide.CoreColour

/-!
# Skeins of the torus beside a coloured core

A skein of the torus put next to the core of a tube, beside the core threaded with a colour, is the
union of the colour multiplied by that skein in the shell of the solid torus with a skein outside.

## Main results

* `Canon.SolidTorus.spectatorMap_coreUnion`
-/

noncomputable section

open Set Function
open Polynomial (aeval)
open Canon.Skein (spectatorMap spectatorSkein thickeningOrientation)
open Canon.Skein.Torus (push)
open Canon.KnotPolynomial (pushInto collar collarUnion collar_eq_shellInto pushInto_coreShift
  isRadialProfile_collar collar_lt_one contMDiff_collar collar_injective
  isOrientationPreserving_collar thinInclusion contMDiff_thinInclusion
  isOrientationPreserving_comp_tube union₂_collarUnion)
open scoped Manifold ContDiff Topology

namespace Canon.SolidTorus

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace H M] [IsManifold I ∞ M]
  {o : ManifoldOrientation I M} {τ : Circle × ℂ → M}
  (hτ : ContMDiff ((𝓡 1).prod 𝓘(ℝ, ℂ)) I ∞ τ) (hi : Injective τ)
  (ho : IsOrientationPreserving orientation o τ) {A : ℂˣ}

/-- The core of a tube, framed by a small positive multiple of the first direction across. -/
abbrev innerCore : FramedLink I M :=
  (coreLink 0).map ((hτ.comp contMDiff_tube).comp contMDiff_tube)
    ((hi.comp tube_injective).comp tube_injective) (isOrientationPreserving_comp_tube
      (hτ.comp contMDiff_tube) (isOrientationPreserving_comp_tube hτ ho)).injective_mfderiv

/-- The push off the core moves no skein. -/
lemma map_coreMove_one (x : SkeinModule (o.restrict (coreComplement τ)) ℂ A) :
    SkeinModule.map ℂ A (contMDiff_coreMove_member hτ hi ho 1) (coreMove_injective hτ hi 1)
      (isOrientationPreserving_coreMove hτ hi ho 1) x = x := by
  refine Eq.trans (LinearMap.congr_fun (?_ : _ = LinearMap.id) x) rfl
  refine SkeinModule.hom_ext fun L => ?_
  rw [SkeinModule.map_mk]
  exact Skein.mk_map_coreMove hτ hi ho L

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M] in
/-- The last move agrees with the push. -/
lemma coreMove_one_val (x : coreComplement τ) :
    (coreMove hτ hi 1 x : M) = pushMap τ x := by
  show radialMove τ 1 x = pushMap τ x
  by_cases hx : (x : M) ∈ range τ
  · obtain ⟨p, hp⟩ := hx
    rw [← hp, radialMove_apply hi, pushMap_apply hi]
    exact congrArg (fun ρ => τ (radialShift ρ p)) (funext fun r => by
      simp [moveProfile, blendProfile, Real.smoothTransition.one])
  · rw [radialMove, if_neg hx, pushMap, if_neg hx]

/-- A skein of the torus next to the core, pushed off the thin tube, is that skein in the collar
united with the pushed skein. -/
theorem map_pushInto_coreUnion (y : SkeinAlgebra Skein.Torus.orientation ℂ A)
    (x : SkeinModule (o.restrict (coreComplement τ)) ℂ A) :
    SkeinModule.map ℂ A (KnotPolynomial.contMDiff_pushInto hτ hi ho)
        (KnotPolynomial.pushInto_injective hτ hi)
        (KnotPolynomial.isOrientationPreserving_pushInto hτ hi ho) (coreUnion hτ hi ho ℂ A y x) =
      collarUnion (hτ.comp contMDiff_tube) (hi.comp tube_injective)
        (isOrientationPreserving_comp_tube hτ ho) y
        (SkeinModule.map ℂ A (contMDiff_pushOutside hτ hi ho) (pushOutside_injective hτ hi)
          (isOrientationPreserving_pushOutside hτ hi ho) x) := by
  conv_rhs => rw [← map_coreMove_one hτ hi ho x]
  induction y using SkeinAlgebra.induction_on with
  | h0 => simp
  | hadd a b ha hb => simp only [map_add, LinearMap.add_apply, ha, hb]
  | hmk r Y =>
  induction x using SkeinModule.induction_on with
  | h0 => simp
  | hadd a b ha hb => simp only [map_add, ha, hb]
  | hmk r' L =>
  simp only [map_smul, LinearMap.smul_apply]
  congr 2
  set L' := L.map (contMDiff_coreMove_member hτ hi ho 1) (coreMove_injective hτ hi 1)
    (isOrientationPreserving_coreMove hτ hi ho 1).injective_mfderiv with hL'
  rw [SkeinModule.map_mk, coreUnion, collarUnion]
  change SkeinModule.map ℂ A _ _ _ (SkeinModule.union₂ ℂ A _ _ _ _ _ _ _
      (SkeinModule.mk _ ℂ A Y) (SkeinModule.mk _ ℂ A L)) =
    SkeinModule.union₂ ℂ A _ _ _ _ _ _ _ (SkeinModule.mk _ ℂ A Y)
      (SkeinModule.map ℂ A _ _ _ (SkeinModule.mk _ ℂ A L'))
  rw [SkeinModule.union₂_mk, SkeinModule.map_mk, SkeinModule.map_mk, SkeinModule.union₂_mk]
  have hρ : IsRadialProfile (tubeProfile 1) (push ∘ tubeProfile) :=
    (isRadialProfile_push.comp isRadialProfile_tubeProfile).mono
      (isRadialProfile_tubeProfile.pos one_pos).le ((tubeProfile_lt_one 1).le.trans (by norm_num))
  have hd : ∀ t, Disjoint (shellInto hτ hi (hρ.blend isRadialProfile_collar t) '' Y.image)
      (pushInto hτ hi '' L'.image) := fun t => by
    refine disjoint_left.2 ?_
    rintro _ ⟨q, -, rfl⟩ ⟨x, hxL, e⟩
    rw [hL', FramedLink.image_map] at hxL
    obtain ⟨z, -, rfl⟩ := hxL
    have e' : pushMap τ (pushMap τ z) = radialShell τ
        (fun r => blendProfile (push ∘ tubeProfile) (tubeProfile ∘ lowerProfile) (t, r)) q := by
      rw [← coreMove_one_val hτ hi]; exact congrArg Subtype.val e
    obtain ⟨r, hr, hn⟩ := exists_norm_radialShift_shell (hρ.blend isRadialProfile_collar t) q
    rcases pushMap_cases hτ hi z.2 with ⟨hz', ez⟩ | ⟨p, hp, hpz, ez⟩ <;> rw [ez] at e'
    · rcases pushMap_cases hτ hi z.2 with ⟨-, ez'⟩ | ⟨p, -, hpz, -⟩
      · exact hz' ⟨_, (ez'.symm.trans e').symm⟩
      · exact hz' ⟨p, hpz⟩
    · rw [pushMap_apply hi] at e'
      have hq := congrArg (fun w : Circle × ℂ => ‖w.2‖) (hi e')
      simp only [hn, norm_radialShift_snd isRadialProfile_push
        (radialShift_snd_ne_zero isRadialProfile_push hp),
        norm_radialShift_snd isRadialProfile_push hp] at hq
      have h1 : push (tubeProfile r) < push (push ‖p.2‖) := Skein.Torus.strictMono_push
        ((tubeProfile_lt_one r).trans (by linarith [Skein.Torus.lt_push (norm_pos_iff.2 hp)]))
      have h2 : (tubeProfile ∘ lowerProfile) r < push (push ‖p.2‖) := by
        refine (collar_lt_one r).trans ?_
        have h3 := Skein.Torus.lt_push (norm_pos_iff.2 hp)
        linarith [Skein.Torus.lt_push (show 0 < push ‖p.2‖ by linarith)]
      have hw0 := Real.smoothTransition.nonneg t
      have hw1 := Real.smoothTransition.le_one t
      simp only [blendProfile, comp_apply] at hq h2
      nlinarith [mul_le_mul_of_nonneg_left h1.le (sub_nonneg.2 hw1),
        mul_le_mul_of_nonneg_left h2.le hw0, mul_nonneg hw0 hw0]
  have e0 : shellInto hτ hi (hρ.blend isRadialProfile_collar 0) = shellInto hτ hi hρ :=
    funext fun q => Subtype.ext (by simp [shellInto, blendProfile_zero])
  have e1 : shellInto hτ hi (hρ.blend isRadialProfile_collar 1) =
      collar (hτ.comp contMDiff_tube) (hi.comp tube_injective) :=
    (funext fun q => Subtype.ext (by simp [shellInto, blendProfile_one])).trans
      (collar_eq_shellInto hτ hi).symm
  have hends : ∀ (f : Torus × openUnitInterval → outside ((τ ∘ tube) ∘ tube))
      (hf : ContMDiff (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ)) I ∞ f) (hfi : Injective f)
      (hfd : ∀ x, Injective (mfderiv (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ)) I f x)) (t : ℝ),
      shellInto hτ hi (hρ.blend isRadialProfile_collar t) = f →
      Disjoint (Y.map hf hfi hfd).image
        (L'.map (KnotPolynomial.contMDiff_pushInto hτ hi ho)
          (KnotPolynomial.pushInto_injective hτ hi)
          (KnotPolynomial.isOrientationPreserving_pushInto hτ hi ho).injective_mfderiv).image := by
    rintro _ hf hfi hfd t rfl
    rw [FramedLink.image_map, FramedLink.image_map]
    exact hd t
  have hiso := FramedLink.isIsotopic_union_families Y L'
    (g := fun t => shellInto hτ hi (hρ.blend isRadialProfile_collar t))
    (g' := fun _ => pushInto hτ hi)
    (contMDiff_shellInto_blend hτ hi hρ isRadialProfile_collar)
    ((KnotPolynomial.contMDiff_pushInto hτ hi ho).comp contMDiff_snd)
    (fun t => shellInto_injective hτ hi _) (fun _ => KnotPolynomial.pushInto_injective hτ hi)
    (fun t => (isOrientationPreserving_shellInto hτ hi ho _).injective_mfderiv)
    (fun _ => (KnotPolynomial.isOrientationPreserving_pushInto hτ hi ho).injective_mfderiv) hd
    e0 e1 rfl rfl
    (hf₀ := contMDiff_shellInto hτ hi hρ) (hi₀ := shellInto_injective hτ hi hρ)
    (hd₀ := (isOrientationPreserving_shellInto hτ hi ho hρ).injective_mfderiv)
    (hf₁ := contMDiff_collar (hτ.comp contMDiff_tube) (hi.comp tube_injective))
    (hi₁ := collar_injective _ _)
    (hd₁ := (isOrientationPreserving_collar _ _
      (isOrientationPreserving_comp_tube hτ ho)).injective_mfderiv)
    (hf₀' := KnotPolynomial.contMDiff_pushInto hτ hi ho)
    (hi₀' := KnotPolynomial.pushInto_injective hτ hi)
    (hd₀' := (KnotPolynomial.isOrientationPreserving_pushInto hτ hi ho).injective_mfderiv)
    (hf₁' := KnotPolynomial.contMDiff_pushInto hτ hi ho)
    (hi₁' := KnotPolynomial.pushInto_injective hτ hi)
    (hd₁' := (KnotPolynomial.isOrientationPreserving_pushInto hτ hi ho).injective_mfderiv)
    (hends _ _ _ _ 0 e0) (hends _ _ _ _ 1 e1)
  refine SkeinModule.mk_eq_mk_of_isIsotopic (.trans _ _ _
    (FramedLink.isIsotopic_of_support_eq ?_) (.trans _ _ _ hiso
      (FramedLink.isIsotopic_of_support_eq ?_)))
  · simp only [hL', FramedLink.support_union, FramedLink.support_map, image_union, image_image]
    congr 1
    refine image_congr fun v _ => ?_
    rw [← tangentMap_comp_at v
      ((KnotPolynomial.contMDiff_pushInto hτ hi ho).mdifferentiableAt (by simp))
      ((contMDiff_coreShift hτ hi _).mdifferentiableAt (by simp)), pushInto_coreShift]
  · simp only [FramedLink.support_union, FramedLink.support_map, image_image]
    congr 1
    exact image_congr fun v _ => tangentMap_comp_at v
      ((contMDiff_thinInclusion _).mdifferentiableAt (by simp))
      ((contMDiff_pushOutside hτ hi ho).mdifferentiableAt (by simp))

/-- Beside a core threaded with a colour a skein is the union of the colour with the pushed
skein. -/
theorem spectatorMap_coreLink
    (hK : Disjoint ((coreComplement τ : TopologicalSpace.Opens M) : Set M)
      (innerCore hτ hi ho).image)
    (Q : Polynomial ℂ) (x : SkeinModule (o.restrict (coreComplement τ)) ℂ A) :
    spectatorMap o A hK (fun _ => Q) x =
      SkeinModule.union₂ ℂ A ((hτ.comp contMDiff_tube).comp contMDiff_tube)
        ((hi.comp tube_injective).comp tube_injective)
        (isOrientationPreserving_comp_tube (hτ.comp contMDiff_tube)
          (isOrientationPreserving_comp_tube hτ ho)) contMDiff_subtype_val Subtype.val_injective
        (o.isOrientationPreserving_restrict (outside ((τ ∘ tube) ∘ tube)))
        (disjoint_range_outside ((τ ∘ tube) ∘ tube))
        (LensSpace.shellMap ℂ A (aeval (shearedCurve A 0 (1, 0)) Q))
        (SkeinModule.map ℂ A (KnotPolynomial.contMDiff_pushInto hτ hi ho)
          (KnotPolynomial.pushInto_injective hτ hi)
          (KnotPolynomial.isOrientationPreserving_pushInto hτ hi ho) x) := by
  conv_lhs => rw [← map_coreMove_one hτ hi ho x]
  suffices h : (spectatorMap o A hK fun _ => Q).comp (SkeinModule.map ℂ A
      (contMDiff_coreMove_member hτ hi ho 1) (coreMove_injective hτ hi 1)
      (isOrientationPreserving_coreMove hτ hi ho 1)) =
    (SkeinModule.union₂ ℂ A ((hτ.comp contMDiff_tube).comp contMDiff_tube)
        ((hi.comp tube_injective).comp tube_injective)
        (isOrientationPreserving_comp_tube (hτ.comp contMDiff_tube)
          (isOrientationPreserving_comp_tube hτ ho)) contMDiff_subtype_val Subtype.val_injective
        (o.isOrientationPreserving_restrict (outside ((τ ∘ tube) ∘ tube)))
        (disjoint_range_outside ((τ ∘ tube) ∘ tube))
        (LensSpace.shellMap ℂ A (aeval (shearedCurve A 0 (1, 0)) Q))).comp
      (SkeinModule.map ℂ A (KnotPolynomial.contMDiff_pushInto hτ hi ho)
        (KnotPolynomial.pushInto_injective hτ hi)
        (KnotPolynomial.isOrientationPreserving_pushInto hτ hi ho)) from
    LinearMap.congr_fun h x
  refine SkeinModule.hom_ext fun L => ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply, SkeinModule.map_mk, SkeinModule.map_mk,
    Skein.spectatorMap_mk, ← threadEach_coreLink, ← SkeinModule.threadEach_X]
  set L' := L.map (contMDiff_coreMove_member hτ hi ho 1) (coreMove_injective hτ hi 1)
    (isOrientationPreserving_coreMove hτ hi ho 1).injective_mfderiv with hL'
  set L'' := L.map (KnotPolynomial.contMDiff_pushInto hτ hi ho)
    (KnotPolynomial.pushInto_injective hτ hi)
    (KnotPolynomial.isOrientationPreserving_pushInto hτ hi ho).injective_mfderiv with hL''
  have hd : Disjoint ((coreLink 0).map ((hτ.comp contMDiff_tube).comp contMDiff_tube)
        ((hi.comp tube_injective).comp tube_injective) (isOrientationPreserving_comp_tube
          (hτ.comp contMDiff_tube)
          (isOrientationPreserving_comp_tube hτ ho)).injective_mfderiv).image
      (L''.map (contMDiff_subtype_val (n := ∞)) Subtype.val_injective
        (o.isOrientationPreserving_restrict _).injective_mfderiv).image := by
    rw [FramedLink.image_map, FramedLink.image_map]
    exact (disjoint_range_outside _).mono (image_subset_range _ _) (image_subset_range _ _)
  refine Eq.trans ?_ (SkeinModule.threadEach_union_map (o' := o) (R := ℂ) (A := A)
    (coreLink 0) L'' (fun _ => Q) (fun _ => Polynomial.X) _ _ _ _ _ _ _ hd)
  refine Eq.trans ?_ (SkeinModule.threadEach_of_band_eq (o := o) (A := A)
    (K := ((coreLink 0).map ((hτ.comp contMDiff_tube).comp contMDiff_tube)
        ((hi.comp tube_injective).comp tube_injective) (isOrientationPreserving_comp_tube
          (hτ.comp contMDiff_tube)
          (isOrientationPreserving_comp_tube hτ ho)).injective_mfderiv).union
      (L''.map (contMDiff_subtype_val (n := ∞)) Subtype.val_injective
        (o.isOrientationPreserving_restrict _).injective_mfderiv) hd)
    (K' := (L'.map (contMDiff_subtype_val (n := ∞)) Subtype.val_injective
      (o.isOrientationPreserving_restrict _).injective_mfderiv).union _
        (Skein.disjoint_image_val hK L')) finAddFlip (fun _ => false) (fun i t => ?_)
    (Fin.append (fun _ => Q) fun _ => Polynomial.X))
  · refine congrArg (SkeinModule.threadEach o A _) (funext fun i => ?_)
    show Fin.append _ _ i = Fin.append _ _ (finAddFlip.symm i)
    induction i using Fin.addCases with
    | left i =>
      simp [finAddFlip]
      exact (Fin.append_right (fun _ : Fin 1 => Q)
        (fun _ : Fin L.numComponents => (Polynomial.X : Polynomial ℂ)) i).symm
    | right i =>
      simp [finAddFlip]
      exact (Fin.append_left (fun _ : Fin 1 => Q)
        (fun _ : Fin L.numComponents => (Polynomial.X : Polynomial ℂ)) i).symm
  · show Fin.append (α := ℝ → TangentBundle I M) _ _ (finAddFlip i) t =
      Fin.append (α := ℝ → TangentBundle I M) _ _ i t
    induction i using Fin.addCases with
    | left i =>
      rw [finAddFlip_apply_castAdd, Fin.append_left]
      exact congrFun (Fin.append_right (m := L.numComponents) (n := 1) _ _ i) t
    | right i =>
      rw [finAddFlip_apply_natAdd, Fin.append_right]
      refine (congrFun (Fin.append_left (m := L.numComponents) (n := 1) _ _ i) t).trans ?_
      show tangentMap I I (Subtype.val : coreComplement τ → M)
          (tangentMap I I (coreMove hτ hi 1) (L.band i t)) =
        tangentMap I I (Subtype.val : outside ((τ ∘ tube) ∘ tube) → M)
          (tangentMap I I (pushInto hτ hi) (L.band i t))
      rw [← tangentMap_comp_at _ (contMDiff_subtype_val.mdifferentiableAt (n := ∞) (by simp))
          ((contMDiff_coreMove_member hτ hi ho 1).mdifferentiableAt (by simp)),
        ← tangentMap_comp_at _ (contMDiff_subtype_val.mdifferentiableAt (n := ∞) (by simp))
          ((KnotPolynomial.contMDiff_pushInto hτ hi ho).mdifferentiableAt (by simp))]
      exact congrArg (fun f => tangentMap I I f (L.band i t))
        (funext fun y => coreMove_one_val hτ hi y)

/-- Beside a core threaded with a colour, a skein of the torus put next to the core multiplies the
colour in the shell of the solid torus. -/
theorem spectatorMap_coreUnion
    (hK : Disjoint ((coreComplement τ : TopologicalSpace.Opens M) : Set M)
      (innerCore hτ hi ho).image)
    (Q : Polynomial ℂ) (y : SkeinAlgebra Skein.Torus.orientation ℂ A)
    (x : SkeinModule (o.restrict (coreComplement τ)) ℂ A) :
    spectatorMap o A hK (fun _ => Q) (coreUnion hτ hi ho ℂ A y x) =
      SkeinModule.union₂ ℂ A (hτ.comp contMDiff_tube) (hi.comp tube_injective)
        (isOrientationPreserving_comp_tube hτ ho) contMDiff_subtype_val Subtype.val_injective
        (o.isOrientationPreserving_restrict (outside (τ ∘ tube)))
        (disjoint_range_outside (τ ∘ tube))
        (LensSpace.shellMap ℂ A (aeval (shearedCurve A 0 (1, 0)) Q * y))
        (SkeinModule.map ℂ A (contMDiff_pushOutside hτ hi ho) (pushOutside_injective hτ hi)
          (isOrientationPreserving_pushOutside hτ hi ho) x) := by
  rw [spectatorMap_coreLink hτ hi ho, map_pushInto_coreUnion, shellMap_mul]
  exact union₂_collarUnion _ _ _ _ y _

end Canon.SolidTorus

end
