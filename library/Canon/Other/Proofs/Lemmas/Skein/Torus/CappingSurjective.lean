import Canon.Other.Proofs.Lemmas.Skein.MapIsotopy
import Canon.Other.Proofs.Lemmas.Skein.Torus.PuncturedCrossing
import Mathlib.Topology.MetricSpace.HausdorffDimension

/-!
# Filling the puncture of the torus is surjective on skeins

The projection of a link to the torus is too thin to cover it, so a translation, which is isotopic
to the identity, moves every link of the thickened torus off the puncture.
-/

noncomputable section

open scoped Manifold ContDiff Topology
open Set

namespace Canon

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  [IsManifold J ∞ N]

/-- A framed link lying in an open set over which an injective immersion has a smooth inverse has
the same framed points as the image of a link of the source. -/
lemma FramedLink.exists_support_map_eq (L : FramedLink J N) {f : M → N} (hf : ContMDiff I J ∞ f)
    (hinj : Function.Injective f) (himm : ∀ x, Function.Injective (mfderiv I J f x)) {r : N → M}
    {W : Set N} (hW : IsOpen W) (hr : ContMDiffOn J I ∞ r W) (hfr : ∀ x ∈ W, f (r x) = x)
    (hL : ∀ i t, (L.band i t).proj ∈ W) :
    ∃ K : FramedLink I M, (K.map hf hinj himm).support = L.support := by
  have hband : ∀ i t, tangentMap I J f (tangentMap J I r (L.band i t)) = L.band i t := fun i t => by
    have hx : MDifferentiableAt J I r (L.band i t).proj :=
      (hr.contMDiffAt (hW.mem_nhds (hL i t))).mdifferentiableAt (by simp)
    rw [← tangentMap_comp_at _ (hf.mdifferentiableAt (by simp)) hx]
    have he : f ∘ r =ᶠ[𝓝 (L.band i t).proj] id := by
      filter_upwards [hW.mem_nhds (hL i t)] with x hx using hfr x hx
    refine Bundle.TotalSpace.ext (he.eq_of_nhds) ?_
    simp only [tangentMap, he.mfderiv_eq, mfderiv_id]
    rfl
  have hs : ∀ i, ContMDiff 𝓘(ℝ) I.tangent ∞ fun t => tangentMap J I r (L.band i t) := fun i t => by
    have h1 : ContMDiffOn J.tangent I.tangent ∞ (tangentMap J I r)
        (Bundle.TotalSpace.proj ⁻¹' W) :=
      (hr.contMDiffOn_tangentMapWithin (by simp) hW.uniqueMDiffOn).congr fun p hp =>
        (tangentMapWithin_eq_tangentMap (hW.uniqueMDiffOn _ hp)
          ((hr.contMDiffAt (hW.mem_nhds hp)).mdifferentiableAt (by simp))).symm
    exact (h1.contMDiffAt ((hW.preimage (FiberBundle.continuous_proj E' (TangentSpace J :
      N → Type _))).mem_nhds (hL i t))).comp t (L.isFramedLinkBand.smooth i t)
  refine ⟨⟨L.numComponents, fun i t => tangentMap J I r (L.band i t),
    .of_map hs hf hinj himm (by simpa only [hband] using L.isFramedLinkBand)⟩, ?_⟩
  rw [FramedLink.support_map]
  simp only [FramedLink.support, image_iUnion, ← range_comp]
  exact iUnion_congr fun i => congrArg range (funext (hband i))

end Canon

namespace Canon.Skein.Torus

/-- Some point of the torus lies below no point of a given link of the thickened torus. -/
lemma exists_forall_band_ne (L : FramedLink torusModel (Torus × openUnitInterval)) :
    ∃ p : Torus, ∀ i t, (L.band i t).proj.1 ≠ p := by
  have : Fact (Module.finrank ℝ ℂ = 1 + 1) := ⟨Complex.finrank_real_complex⟩
  let g : Fin L.numComponents → ℝ → ℝ × ℝ := fun i t =>
    (((L.band i t).proj.1.1 : ℂ).re, ((L.band i t).proj.1.2 : ℂ).re)
  have hg : ∀ i, ContDiff ℝ ∞ (g i) := fun i => by
    have hp := contMDiff_fst.comp (L.isFramedLinkBand.contMDiff_proj i)
    have h1 := Complex.reCLM.contDiff.contMDiff.comp
      (contMDiff_coe_sphere.comp (contMDiff_fst.comp hp))
    have h2 := Complex.reCLM.contDiff.contMDiff.comp
      (contMDiff_coe_sphere.comp (contMDiff_snd.comp hp))
    exact (contMDiff_iff_contDiff.1 h1).prodMk (contMDiff_iff_contDiff.1 h2)
  have hd : Dense (⋃ i, range (g i))ᶜ := by
    refine dense_compl_of_dimH_lt_finrank ?_
    rw [dimH_iUnion]
    refine lt_of_le_of_lt (iSup_le fun i => le_trans
      (ContDiff.dimH_range_le ((hg i).of_le (by simp))) (le_of_eq (by simp)))
      (show (1 : ENNReal) < _ by simp)
  obtain ⟨⟨a, b⟩, ⟨ha, hb⟩, hab⟩ := hd.inter_open_nonempty (Ioo (-1 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1)
    (isOpen_Ioo.prod isOpen_Ioo) ⟨0, by simp⟩
  refine ⟨(Circle.exp (Real.arccos a), Circle.exp (Real.arccos b)), fun i t h =>
    hab (mem_iUnion.2 ⟨i, t, ?_⟩)⟩
  simp only [g, h, Circle.coe_exp, Complex.exp_ofReal_mul_I_re,
    Real.cos_arccos ha.1.le ha.2.le, Real.cos_arccos hb.1.le hb.2.le]

/-- Multiplication by a point of the torus. -/
def translation (z w : Torus) : Torus := (z.1 * w.1, z.2 * w.2)

lemma contMDiff_translation (z : Torus) :
    ContMDiff ((𝓡 1).prod (𝓡 1)) ((𝓡 1).prod (𝓡 1)) ∞ (translation z) :=
  (contMDiff_mul_left.comp contMDiff_fst).prodMk (contMDiff_mul_left.comp contMDiff_snd)

lemma translation_injective (z : Torus) : Function.Injective (translation z) := fun _ _ h =>
  Prod.ext (mul_left_cancel (congrArg Prod.fst h)) (mul_left_cancel (congrArg Prod.snd h))

lemma isOrientationPreserving_translation (z : Torus) :
    IsOrientationPreserving orientation orientation (translation z) := by
  intro w
  obtain ⟨y, rfl⟩ : ∃ y, angleMap 1 y = w := ⟨(Complex.arg w.1, Complex.arg w.2),
    Prod.ext (by simp [angleMap, Circle.exp_arg]) (by simp [angleMap, Circle.exp_arg])⟩
  obtain ⟨v, rfl⟩ : ∃ v, angleMap 1 v = z := ⟨(Complex.arg z.1, Complex.arg z.2),
    Prod.ext (by simp [angleMap, Circle.exp_arg]) (by simp [angleMap, Circle.exp_arg])⟩
  have hA : ContMDiff 𝓘(ℝ, ℝ × ℝ) ((𝓡 1).prod (𝓡 1)) ∞ (angleMap 1) := contMDiff_angleMap 1
  have hs : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ fun x : ℝ × ℝ => v + x :=
    (contDiff_const.add contDiff_id).contMDiff
  have hL : IsOrientationPreserving planeManifoldOrientation planeManifoldOrientation
      fun x : ℝ × ℝ => v + x := fun x => by
    show PreservesOrientation
      (differential 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (fun x : ℝ × ℝ => v + x) x).toLinearMap
      planeOrientation planeOrientation
    rw [show differential 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (fun x : ℝ × ℝ => v + x) x =
      ContinuousLinearMap.id ℝ (ℝ × ℝ) from
        (mfderiv_eq_fderiv (𝕜 := ℝ)).trans ((hasFDerivAt_id x).const_add v).fderiv]
    exact preservesOrientation_id _
  have hcomp := isOrientationPreserving_angleMap.comp hL (hA.mdifferentiable (by simp))
    (hs.mdifferentiable (by simp))
  refine PreservesOrientationAt.of_comp_right (f := angleMap 1) (o := planeManifoldOrientation)
    (isOrientationPreserving_angleMap y) ?_
    ((contMDiff_translation _).mdifferentiableAt (by simp)) (hA.mdifferentiableAt (by simp))
  rw [show translation (angleMap 1 v) ∘ angleMap 1 = angleMap 1 ∘ fun x => v + x from
    funext fun x => by simp [translation, angleMap, Circle.exp_add]]
  exact hcomp y

variable (R : Type*) [CommRing R] (A : Rˣ)

/-- Filling the puncture induces a surjection of skein algebras. -/
theorem capping_surjective :
    Function.Surjective (SkeinAlgebra.inducedMap R A contMDiff_subtype_val Subtype.val_injective
      (ManifoldOrientation.isOrientationPreserving_comap _ _ _ _) :
      SkeinAlgebra puncturedOrientation R A →ₐ[R] SkeinAlgebra orientation R A) := fun x => by
  induction x using SkeinAlgebra.induction_on with
  | h0 => exact ⟨0, map_zero _⟩
  | hadd a b ha hb =>
    obtain ⟨a', rfl⟩ := ha
    obtain ⟨b', rfl⟩ := hb
    exact ⟨a' + b', map_add ..⟩
  | hmk c L =>
  obtain ⟨p, hp⟩ := exists_forall_band_ne L
  obtain ⟨v, hv⟩ : ∃ v, angleMap 1 v = translation puncture (p.1⁻¹, p.2⁻¹) :=
    ⟨(Complex.arg (translation puncture (p.1⁻¹, p.2⁻¹)).1,
      Complex.arg (translation puncture (p.1⁻¹, p.2⁻¹)).2),
      Prod.ext (by simp [angleMap, Circle.exp_arg]) (by simp [angleMap, Circle.exp_arg])⟩
  let τ : ℝ → Torus × openUnitInterval → Torus × openUnitInterval := fun s =>
    Prod.map (translation (angleMap 1 (s • v))) id
  have hτ : ContMDiff (𝓘(ℝ).prod torusModel) torusModel ∞
      fun q : ℝ × (Torus × openUnitInterval) => τ q.1 q.2 := by
    have h1 := (contMDiff_angleMap 1).comp
      ((contMDiff_id.smul contMDiff_const).comp
        (contMDiff_fst : ContMDiff (𝓘(ℝ).prod torusModel) 𝓘(ℝ) ∞ _) : ContMDiff _ _ ∞ fun
          q : ℝ × (Torus × openUnitInterval) => q.1 • v)
    have h2 : ContMDiff (𝓘(ℝ).prod torusModel) ((𝓡 1).prod (𝓡 1)) ∞
        fun q : ℝ × (Torus × openUnitInterval) => q.2.1 := contMDiff_fst.comp contMDiff_snd
    exact (((contMDiff_fst.comp h1).mul (contMDiff_fst.comp h2)).prodMk
      ((contMDiff_snd.comp h1).mul (contMDiff_snd.comp h2))).prodMk
        (contMDiff_snd.comp contMDiff_snd)
  have hi : ∀ s, Function.Injective (τ s) := fun s =>
    (translation_injective _).prodMap Function.injective_id
  have ho : ∀ s, IsOrientationPreserving (thickeningOrientation orientation)
      (thickeningOrientation orientation) (τ s) := fun s =>
    isOrientationPreserving_thicken (contMDiff_translation _)
      (isOrientationPreserving_translation _)
  have hs : ∀ s, ContMDiff torusModel torusModel ∞ (τ s) := fun s =>
    contMDiff_thicken (contMDiff_translation _)
  let L' := L.map (hs 1) (hi 1) (ho 1).injective_mfderiv
  have hiso : SkeinAlgebra.mk orientation R A L = SkeinAlgebra.mk orientation R A L' := by
    refine SkeinAlgebra.mk_eq_of_isIsotopic _ R A (.trans _ _ _ ?_ (.rel _ _
      (L.isotopyStep_map_family hτ hi (fun s => (ho s).injective_mfderiv) rfl rfl (hs 0) (hs 1)
        (hi 0) (hi 1) (ho 0).injective_mfderiv (ho 1).injective_mfderiv)))
    refine FramedLink.isIsotopic_of_band_eq (Equiv.refl _) fun i => funext fun t => ?_
    show tangentMap torusModel torusModel (τ 0) (L.band i t) = L.band i t
    rw [show τ 0 = id from funext fun q => Prod.ext
      (Prod.ext (by simp [τ, translation, angleMap]) (by simp [τ, translation, angleMap])) rfl,
      tangentMap_id]
    rfl
  let r : Torus × openUnitInterval → punctured × openUnitInterval := fun q =>
    open Classical in
    (if h : q.1 ∈ punctured then ⟨q.1, h⟩ else ⟨_, angleMap_zero_mem_punctured⟩, q.2)
  have hW : IsOpen {q : Torus × openUnitInterval | q.1 ∈ punctured} :=
    punctured.isOpen.preimage continuous_fst
  have hr : ContMDiffOn torusModel torusModel ∞ r {q | q.1 ∈ punctured} := fun q hq => by
    refine (ContMDiffAt.prodMk ?_ contMDiffAt_snd).contMDiffWithinAt
    rw [← ContMDiffAt.subtypeVal_comp_iff]
    refine contMDiffAt_fst.congr_of_eventuallyEq ?_
    filter_upwards [hW.mem_nhds hq] with u hu
    simp [dif_pos (show u.1 ∈ punctured from hu)]
  have hfr : ∀ q ∈ {q : Torus × openUnitInterval | q.1 ∈ punctured},
      puncturedInclusion (r q) = q := fun q hq =>
    Prod.ext (by simp [r, puncturedInclusion, dif_pos (show q.1 ∈ punctured from hq)]) rfl
  have hmem : ∀ i t, (L'.band i t).proj ∈ {q : Torus × openUnitInterval | q.1 ∈ punctured} := by
    intro i t he
    change translation (angleMap 1 ((1 : ℝ) • v)) (L.band i t).proj.1 = puncture at he
    rw [one_smul, hv] at he
    exact hp i t (Prod.ext
      (inv_mul_eq_one.1 (mul_eq_left.1 ((mul_assoc ..).symm.trans (congrArg Prod.fst he)))).symm
      (inv_mul_eq_one.1 (mul_eq_left.1 ((mul_assoc ..).symm.trans (congrArg Prod.snd he)))).symm)
  obtain ⟨K, hK⟩ := L'.exists_support_map_eq contMDiff_puncturedInclusion
    puncturedInclusion_injective
    isOrientationPreserving_puncturedInclusion.injective_mfderiv hW hr hfr hmem
  refine ⟨c • SkeinAlgebra.mk puncturedOrientation R A K, ?_⟩
  refine (map_smul ..).trans (congrArg (c • ·)
    ((SkeinAlgebra.inducedMap_mk ..).trans (Eq.trans ?_ hiso.symm)))
  exact SkeinAlgebra.mk_eq_of_isIsotopic _ R A (FramedLink.isIsotopic_of_support_eq hK)

end Canon.Skein.Torus

end
