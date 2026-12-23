import Canon.Other.Proofs.Lemmas.Manifold.GlueProd.Orientation
import Canon.Other.Proofs.Lemmas.Manifold.Orientation.Local
import Canon.Other.Proofs.Lemmas.TQFT.StandardCollar
import Canon.Other.Proofs.Lemmas.TQFT.StandardSurface.Quarters
import Canon.Other.Proofs.Lemmas.Skein.Torus.SpaceEmbedding
import Canon.Other.Proofs.Skein.SkeinAlgebra.Map

/-!
# The collar over the flat part of the upper sheet

Where the profile is constant the gradient of the rounded profile is vertical, so over the upper
sheet the collar keeps the horizontal coordinates and raises the height with the level. Hence the
projection to the horizontal plane preserves orientations there, and so does a map of one standard
surface to another that is a horizontal translation.

## Main results

* `Canon.StandardSurface.preservesOrientationAt_plane`;
* `Canon.StandardSurface.preservesOrientationAt_of_translation`.
-/

noncomputable section

open Set Filter
open scoped Manifold Topology ContDiff

namespace Canon.StandardSurface

open HandlebodyProfile RegularFunction StandardCollar
open Skein.Torus (planeOrientation planeManifoldOrientation preservesOrientation_of_det)

variable {g : ℕ}

/-- The height of the collar over the flat part of the upper sheet at a level. -/
def flatHeight (g : ℕ) (t : ℝ) : ℝ :=
  1 / 2 + √(edge - level g * (1 - t)) / (2 * √edge)

/-- Space with its last coordinate replaced. -/
def raiseTo (W : ℝ → ℝ) (u : (ℝ × ℝ) × ℝ) : Space := !₂[u.1.1, u.1.2, W u.2]

/-- Over the flat part of the upper sheet the collar is horizontal projection and height. -/
theorem eventually_collar_flat {p : Surface g} (hp : 0 < incl p 2)
    (hflat : profile g =ᶠ[𝓝 (incl p)] fun _ => edge) (t : openUnitInterval) :
    0 < edge - level g * (1 - t) ∧ ∀ᶠ q in 𝓝 (p, t),
      ((StandardCollar.collar g q).1 : Space) = raiseTo (flatHeight g) (plane q.1, q.2) := by
  have hc : Continuous fun q : Surface g × openUnitInterval => incl q.1 :=
    isEmbedding_incl.continuous.comp continuous_fst
  have hev : ∀ᶠ q in 𝓝 (p, t), 0 < incl q.1 2 ∧ profile g =ᶠ[𝓝 (incl q.1)] fun _ => edge := by
    refine Filter.Eventually.and ?_ ((hc.continuousAt (x := (p, t))).eventually
      (show ∀ᶠ b in 𝓝 (incl p), profile g =ᶠ[𝓝 b] fun _ => edge from hflat.eventuallyEq_nhds))
    exact (((EuclideanSpace.proj (2 : Fin 3)).continuous.comp hc).continuousAt.eventually
      (eventually_gt_nhds (show 0 < incl (p, t).1 2 from hp)))
  have key : ∀ q : Surface g × openUnitInterval, 0 < incl q.1 2 →
      profile g =ᶠ[𝓝 (incl q.1)] (fun _ => edge) → 0 < edge - level g * (1 - q.2) ∧
        ((StandardCollar.collar g q).1 : Space) = raiseTo (flatHeight g) (plane q.1, q.2) := by
    intro q hz hfl
    set a := incl q.1
    have hd : fderiv ℝ (profile g) a = 0 := by rw [hfl.fderiv_eq]; simp
    have hgrad : ∀ i : Fin 3, i ≠ 2 → gradient g a i = 0 := fun i hi => by
      have h : HasFDerivAt (rounded g) _ a :=
        (((contDiff_profile g).differentiable (by simp)) a).hasFDerivAt.sub
          ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).hasFDerivAt.pow 2)
      simp [gradient, h.fderiv, hd, EuclideanSpace.proj, Ne.symm hi]
    have hgrad2 : gradient g a 2 = -(2 * a 2) := by
      show fderiv ℝ (rounded g) a (EuclideanSpace.single 2 1) = _
      exact fderiv_rounded_vertical a
    set y := sink g (levelPoint g q) with hy
    obtain ⟨hyb, hye⟩ := sink_spec g (levelPoint_snd_mem g q)
    have hy1 : y.1 = q.1 := congrArg Prod.fst hye
    have hv : rounded g (normalMap g y) = level g * (1 - q.2) := rounded_normalMap_sink g q
    set n := normalMap g y with hn
    have hn0 : n 0 = a 0 := by simp [hn, normalMap, hy1, a, hgrad 0 (by decide)]
    have hn1 : n 1 = a 1 := by simp [hn, normalMap, hy1, a, hgrad 1 (by decide)]
    have hprof : profile g n = edge := (profile_congr hn0 hn1).trans hfl.self_of_nhds
    have hsq : n 2 ^ 2 = edge - level g * (1 - q.2) := by
      rw [← hv]; simp [rounded, hprof]
    have hpos : 0 < n 2 := by
      have h := (width_spec g).2.2.2 y hyb
      have e : gradient g a = (-(2 * a 2)) • EuclideanSpace.single (2 : Fin 3) (1 : ℝ) := by
        ext i
        fin_cases i <;> simp [hgrad, hgrad2]
      rw [hy1, ← hn] at h
      rw [show incl q.1 = a from rfl, e, map_smul, fderiv_rounded_vertical, smul_eq_mul] at h
      nlinarith
    refine ⟨hsq ▸ pow_pos hpos 2, ?_⟩
    show squeeze g n = _
    ext i
    fin_cases i
    · simpa [squeeze, raiseTo, plane] using hn0
    · simpa [squeeze, raiseTo, plane] using hn1
    · simp [squeeze, raiseTo, flatHeight, hprof, ← hsq, Real.sqrt_sq hpos.le]
  exact ⟨(key (p, t) hp hflat).1, hev.mono fun q hq => (key q hq.1 hq.2).2⟩

/-- Over the flat part of the upper sheet the projection to the horizontal plane preserves the
orientation given by the collar, the plane oriented by its two coordinates. -/
theorem preservesOrientationAt_plane {p : Surface g} (hp : 0 < incl p 2)
    (hflat : profile g =ᶠ[𝓝 (incl p)] fun _ => edge) :
    PreservesOrientationAt (StandardCollar.orientation g) planeManifoldOrientation plane p := by
  let t : openUnitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  obtain ⟨h0, hX⟩ := eventually_collar_flat hp hflat t
  set X : Surface g × openUnitInterval → Space := fun q => (StandardCollar.collar g q).1
  have hXo : PreservesOrientationAt (Skein.thickeningOrientation (StandardCollar.orientation g))
      (standardOrientation 3) X (p, t) :=
    ((isOrientationPreserving_standardHandlebodyOrientation [g]).comp
      (isBoundaryCollar g).isOrientationPreserving
      (contMDiff_subtype_val.mdifferentiable (n := ∞) (by simp))
      ((contMDiff_collar g).mdifferentiable (by simp))) (p, t)
  set P : Surface g × openUnitInterval → (ℝ × ℝ) × ℝ := Prod.map plane Subtype.val
  have hπd : MDifferentiableAt (𝓡 2) 𝓘(ℝ, ℝ × ℝ) plane p :=
    contMDiff_plane.mdifferentiableAt (by simp)
  have hvd : MDifferentiableAt 𝓘(ℝ) 𝓘(ℝ) (Subtype.val : openUnitInterval → ℝ) t :=
    (contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp)
  set W := flatHeight g
  obtain ⟨w, hw, hWd⟩ : ∃ w : ℝ, 0 < w ∧ HasDerivAt W w t := by
    refine ⟨_, ?_, ((((hasDerivAt_id (t : ℝ)).const_sub 1).const_mul (level g)).const_sub
      edge |>.sqrt h0.ne' |>.div_const _).const_add (1 / 2)⟩
    have := (level_spec g).1
    have := Real.sqrt_pos.2 h0
    have := Real.sqrt_pos.2 edge_pos
    simp only [id, mul_neg, mul_one, neg_neg]
    positivity
  set D := (EuclideanSpace.equiv (Fin 3) ℝ).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi
      ![(ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ),
        (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ),
        w • ContinuousLinearMap.snd ℝ (ℝ × ℝ) ℝ]) with hD
  have hΦ : ∀ {W : ℝ → ℝ}, HasDerivAt W w t → HasFDerivAt (raiseTo W) D (plane p, (t : ℝ)) :=
    fun {W} hWd =>
    (EuclideanSpace.equiv (Fin 3) ℝ).symm.hasFDerivAt.comp (plane p, (t : ℝ))
      (hasFDerivAt_pi (φ := fun i (z : (ℝ × ℝ) × ℝ) => ![z.1.1, z.1.2, W z.2] i)
        (φ' := ![(ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ),
          (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ),
          w • ContinuousLinearMap.snd ℝ (ℝ × ℝ) ℝ]) |>.2
        (Fin.forall_fin_succ.2 ⟨(hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ × ℝ) (F := ℝ)).fst,
          Fin.forall_fin_two.2 ⟨(hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ × ℝ) (F := ℝ)).snd,
          hWd.comp_hasFDerivAt (plane p, (t : ℝ))
            (hasFDerivAt_snd (𝕜 := ℝ) (p := (plane p, (t : ℝ))))⟩⟩))
  have hΦm : HasMFDerivAt (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)) (𝓡 3) (raiseTo W) (plane p, (t : ℝ)) D := by
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact (hΦ hWd).hasMFDerivAt
  have hΦo : PreservesOrientationAt (planeManifoldOrientation.prod ManifoldOrientation.real)
      (standardOrientation 3) (raiseTo W) (plane p, (t : ℝ)) := by
    show PreservesOrientation (differential (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)) (𝓡 3) (raiseTo W)
      (plane p, (t : ℝ))).toLinearMap (prodOrientation planeOrientation realOrientation)
      (euclideanOrientation 3)
    rw [differential, hΦm.mfderiv]
    refine preservesOrientation_of_det _ ?_
    simpa [hD, EuclideanSpace.equiv, Matrix.det_fin_three] using hw
  have hPd : MDifferentiableAt ((𝓡 2).prod 𝓘(ℝ)) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)) P (p, t) :=
    hπd.prodMap hvd
  have e : X =ᶠ[𝓝 (p, t)] raiseTo W ∘ P := hX
  have hb : Function.Bijective (differential (𝓡 2) 𝓘(ℝ, ℝ × ℝ) (plane (g := g)) p) := by
    have hinj : Function.Injective
        (differential ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) (raiseTo W ∘ P) (p, t)) := by
      rw [differential, ← e.mfderiv_eq]
      exact hXo.bijective.injective
    rw [differential_comp (g := raiseTo W) (f := P) (x := (p, t)) hΦm.mdifferentiableAt hPd,
        ContinuousLinearMap.coe_comp] at hinj
    have hinj' := hinj.of_comp
    rw [differential, mfderiv_prodMap hπd hvd] at hinj'
    have hi : Function.Injective (differential (𝓡 2) 𝓘(ℝ, ℝ × ℝ) (plane (g := g)) p) :=
      fun v v' hv => congrArg Prod.fst (@hinj' (v, 0) (v', 0) (Prod.ext hv rfl))
    exact ⟨hi, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
        (by simp [finrank_euclideanSpace])).1 hi⟩
  refine (preservesOrientationAt_or_neg hb).resolve_right fun hneg => hXo.not_neg ?_
  have hPneg : PreservesOrientationAt (Skein.thickeningOrientation (StandardCollar.orientation g))
      (-(planeManifoldOrientation.prod ManifoldOrientation.real)) P (p, t) := by
    have h := PreservesOrientationAt.prodMap hneg
      (ManifoldOrientation.isOrientationPreserving_restrict ManifoldOrientation.real
        openUnitInterval t) hπd hvd
    rwa [show (-planeManifoldOrientation).prod ManifoldOrientation.real =
      -(planeManifoldOrientation.prod ManifoldOrientation.real) from
      ManifoldOrientation.ext (funext fun x => prodOrientation_neg_left _ _)] at h
  exact (PreservesOrientationAt.comp (f := P) (x := (p, t))
    (preservesOrientationAt_neg_neg_iff.2 hΦo) hPneg hΦm.mdifferentiableAt hPd).congr e

/-- A map which over the flat part of the upper sheet translates the horizontal coordinates
preserves the orientations of the standard surfaces there. -/
theorem preservesOrientationAt_of_translation {g' : ℕ} {e : Surface g → Surface g'} {p : Surface g}
    (c : ℝ × ℝ) (he : ContMDiffAt (𝓡 2) (𝓡 2) ∞ e p)
    (hp : 0 < incl p 2) (hflat : profile g =ᶠ[𝓝 (incl p)] fun _ => edge)
    (hp' : 0 < incl (e p) 2) (hflat' : profile g' =ᶠ[𝓝 (incl (e p))] fun _ => edge)
    (hplane : ∀ᶠ a in 𝓝 p, plane (e a) = plane a + c) :
    PreservesOrientationAt (StandardCollar.orientation g) (StandardCollar.orientation g') e p := by
  have ht : HasMFDerivAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (fun u : ℝ × ℝ => u + c) (plane p)
      (ContinuousLinearMap.id ℝ (ℝ × ℝ)) :=
    ((hasFDerivAt_id (𝕜 := ℝ) (plane p)).add_const c).hasMFDerivAt
  have hto : PreservesOrientationAt planeManifoldOrientation planeManifoldOrientation
      (fun u : ℝ × ℝ => u + c) (plane p) := by
    show PreservesOrientation (differential _ _ _ _).toLinearMap _ _
    rw [differential, ht.mfderiv]
    exact preservesOrientation_id _
  refine (preservesOrientationAt_plane hp' hflat').of_comp_left ?_
    (contMDiff_plane.mdifferentiableAt (by simp)) (he.mdifferentiableAt (by simp))
  exact (hto.comp (preservesOrientationAt_plane hp hflat) ht.mdifferentiableAt
    (contMDiff_plane.mdifferentiableAt (by simp))).congr hplane

end Canon.StandardSurface

end
