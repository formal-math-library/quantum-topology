import Canon.Other.Proofs.Lemmas.KnotPolynomial.ExteriorPairing.TubePairing
import Canon.Other.Proofs.Lemmas.Skein.TorusKnotSurgery.PunctureCircles

/-!
# Sections in small circles about the punctures

The inner loops of a section and its outer loop, in the product over the plane without the
punctures, are the classes of small circles about the punctures, the angle along the circle making
the turns of the section.

## Main results

* `Canon.Skein.PantsCircle.exists_sectionHom_inner`
* `Canon.Skein.PantsCircle.exists_sectionHom_outer`
-/

noncomputable section

open scoped Manifold ContDiff Topology
open Real Set Function
open Canon.LensGluing (phase)
open Canon.SolidTorus (coverPoint)
open Canon.Skein.Torus (toHeight coe_toHeight)

namespace Canon.Skein.PantsCircle

open Skein.TwicePuncturedDisc

/-- The product over the disc lies in that over the plane without the punctures. -/
def toAmbient (x : space) : ambient := ⟨x, ne_zero_of_mem x.2⟩

/-- The inclusion is smooth. -/
lemma contMDiff_toAmbient :
    ContMDiff ((𝓡 1).prod 𝓘(ℝ, ℂ)) ((𝓡 1).prod 𝓘(ℝ, ℂ)) ∞ toAmbient :=
  (ContMDiff.subtypeVal_comp_iff _ _).1 contMDiff_subtype_val

/-- The inclusion is injective. -/
lemma toAmbient_injective : Injective toAmbient := fun _ _ h =>
  Subtype.ext (congrArg (fun x : ambient => (x : Circle × ℂ)) h)

/-- The inclusion preserves the orientation. -/
lemma isOrientationPreserving_toAmbient :
    IsOrientationPreserving orientation ambientOrientation toAmbient :=
  IsOrientationPreserving.codRestrict contMDiff_subtype_val
    (SolidTorus.orientation.isOrientationPreserving_restrict space) _ _

/-- The direction of a point of a circle about the origin. -/
lemma phase_circleAt {r : ℝ} (hr : 0 < r) (t : ℝ) :
    phase (circleAt r t) = Circle.exp (2 * π * t) := by
  rw [circleAt, show SolidTorus.turn 1 t = (Circle.exp (2 * π * t) : ℂ) by
      rw [SolidTorus.turn, Circle.coe_exp]; push_cast; ring_nf, LensGluing.phase_ofReal_mul hr]

/-- A framed point of a loop of the disc at a height, in the ambient product, turned by a
shear. -/
lemma tangentMap_val_section (e : ℤ × ℤ) {v : ℝ × ℝ} (hv : v ∈ twicePuncturedDisc) {z : ℝ}
    (hz : z ∈ Ioo (0 : ℝ) 1) (c : ℝ) {k : Fin 3} {t : ℝ}
    (h : Complex.equivRealProdCLM.symm v = punctureChart k (circleAt (punctureRadius k) t)) :
    tangentMap ((𝓡 1).prod 𝓘(ℝ, ℂ)) ((𝓡 1).prod 𝓘(ℝ, ℂ)) (Subtype.val : ambient → Circle × ℂ)
        (tangentMap ((𝓡 1).prod 𝓘(ℝ, ℂ)) ((𝓡 1).prod 𝓘(ℝ, ℂ)) toAmbient
          (tangentMap ((𝓡 1).prod 𝓘(ℝ, ℂ)) ((𝓡 1).prod 𝓘(ℝ, ℂ)) (shearMap e)
            (tangentMap discModel ((𝓡 1).prod 𝓘(ℝ, ℂ)) fibreMap (discPoint c v z)))) =
      coverPoint (punctureLoop e k (2 * π * z) (punctureRadius k) t) (2 * π * c, 0) := by
  have hR : 0 < punctureRadius k := by fin_cases k <;> norm_num [punctureRadius]
  have hn := norm_circleAt hR t
  have h0 := norm_pos_iff.1 (hn.symm ▸ hR)
  have hp : fibreCoord (discToSpace (toDisc v, toHeight z)) =
      (2 * π * z, punctureChart k (circleAt (punctureRadius k) t)) := by
    rw [fibreCoord_apply, ← h]
    simp [discToSpace, coe_toDisc hv, coe_toHeight hz]
  rw [← tangentMap_comp_at _ ((contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp))
    (contMDiff_toAmbient.mdifferentiableAt (by simp))]
  show tangentMap _ _ (Subtype.val : space → Circle × ℂ) _ = _
  refine (tangentMap_shearMap e (y := (2 * π * z, punctureChart k (circleAt (punctureRadius k) t)))
    (a := 2 * π * punctureTurns e k * t + twistAngle e k (circleAt (punctureRadius k) t))
    ?_ ?_ ((tangentMap_fibreMap _ c).trans (by rw [hp]))).trans ?_
  · simpa [mem_space, SolidTorus.cover, ← h] using hv
  · rw [twist_punctureChart e h0 hn.le, Circle.exp_add, phase_circleAt hR, ← Circle.exp_zsmul,
      zsmul_eq_mul]
    congr 2
    ring
  · simp only [punctureLoop, add_assoc]

/-- A point of the loop about the left or right puncture in the chart there. -/
lemma equivRealProdCLM_symm_circlePoint (c r t : ℝ) :
    Complex.equivRealProdCLM.symm (circlePoint c r t) = (c : ℂ) + circleAt r t := by
  rw [circleAt, show SolidTorus.turn 1 t = Complex.exp ((2 * π * t : ℝ) * Complex.I) by
    rw [SolidTorus.turn]; push_cast; ring_nf]
  apply Complex.ext <;>
    simp [circlePoint, Complex.equivRealProdCLM_symm_apply,
      Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, -Complex.ofReal_mul]

variable (R : Type*) [CommRing R] (A : Rˣ)

/-- The inner loops of a section are small circles about the first two punctures. -/
theorem exists_sectionHom_inner (e : ℤ × ℤ) {ε : Fin 2 → ℝ}
    (hε : ∀ i, ε i ∈ Ioc 0 (punctureRadius (![0, 1] i))) :
    ∃ W : FramedLink ((𝓡 1).prod 𝓘(ℝ, ℂ)) ambient,
      tangentMap ((𝓡 1).prod 𝓘(ℝ, ℂ)) ((𝓡 1).prod 𝓘(ℝ, ℂ))
          (Subtype.val : ambient → Circle × ℂ) '' W.support =
        (⋃ i, range fun t => coverPoint (punctureLoop e (![0, 1] i)
          (![2 * π * (3 / 4), 2 * π * (1 / 4)] i) (ε i) t) (2 * π, 0)) ∧
      SkeinModule.map R A contMDiff_toAmbient toAmbient_injective
          isOrientationPreserving_toAmbient (sectionHom R A e
            (SkeinAlgebra.mk _ R A loopLeft.flatLift * SkeinAlgebra.mk _ R A loopRight.flatLift)) =
        SkeinModule.mk ambientOrientation R A W := by
  rw [SkeinAlgebra.mk_mul_mk, sectionHom_mk, SkeinModule.map_mk]
  refine Exists.imp (fun W h => ⟨h.1, SkeinModule.mk_eq_mk_of_isIsotopic h.2⟩)
    (exists_smallLoops e (m := 2) (σ := ![0, 1]) (by decide)
    ![2 * π * (3 / 4), 2 * π * (1 / 4)] (c := 2 * π * (1 / 2)) (by positivity) hε
    (L := (((loopLeft.flatLift.stack loopRight.flatLift).map contMDiff_fibreMap fibreMap_injective
        isOrientationPreserving_fibreMap.injective_mfderiv).map (contMDiff_shearMap e)
          (shearMap_injective e) (isOrientationPreserving_shearMap e).injective_mfderiv).map
      contMDiff_toAmbient toAmbient_injective
      isOrientationPreserving_toAmbient.injective_mfderiv) ?_)
  have hh : (1 : ℝ) / 2 ∈ Ioo (0 : ℝ) 1 := by norm_num
  have key : ∀ (J : Subinterval) (γ : SimpleClosedCurve 𝓘(ℝ, ℝ × ℝ) twicePuncturedDisc) (k : Fin 3)
      (t : ℝ), J.lo + (J.hi - J.lo) * (1 / 2) ∈ Ioo (0 : ℝ) 1 →
      Complex.equivRealProdCLM.symm (γ t : twicePuncturedDisc).1 =
        punctureChart k (circleAt (punctureRadius k) t) →
      tangentMap ((𝓡 1).prod 𝓘(ℝ, ℂ)) ((𝓡 1).prod 𝓘(ℝ, ℂ)) (Subtype.val : ambient → Circle × ℂ)
        (tangentMap ((𝓡 1).prod 𝓘(ℝ, ℂ)) ((𝓡 1).prod 𝓘(ℝ, ℂ)) toAmbient
          (tangentMap ((𝓡 1).prod 𝓘(ℝ, ℂ)) ((𝓡 1).prod 𝓘(ℝ, ℂ)) (shearMap e)
            (tangentMap discModel ((𝓡 1).prod 𝓘(ℝ, ℂ)) fibreMap
              (tangentMap discModel discModel (J.vmap twicePuncturedDisc) (γ.flatBand t))))) =
        coverPoint (punctureLoop e k (2 * π * (J.lo + (J.hi - J.lo) * (1 / 2)))
          (punctureRadius k) t) (2 * π * (J.hi - J.lo), 0) := fun J γ k t hJ hγ => by
    rw [flatBand_eq, tangentMap_vmap_discPoint J _ _ hh, mul_one]
    exact tangentMap_val_section e (γ t).2 hJ _ hγ
  simp only [FramedLink.support_map, FramedLink.stack, FramedLink.support_union, image_union,
    image_image]
  rw [show (⋃ i : Fin 2, range fun t => coverPoint (punctureLoop e (![0, 1] i)
      (![2 * π * (3 / 4), 2 * π * (1 / 4)] i) (punctureRadius (![0, 1] i)) t)
        (2 * π * (1 / 2), 0)) =
    (range fun t => coverPoint (punctureLoop e 0 (2 * π * (3 / 4)) (punctureRadius 0) t)
        (2 * π * (1 / 2), 0)) ∪
      range fun t => coverPoint (punctureLoop e 1 (2 * π * (1 / 4)) (punctureRadius 1) t)
        (2 * π * (1 / 2), 0) by
    ext x; simp [Fin.exists_fin_two]]
  simp only [FramedLink.support, SimpleClosedCurve.flatLift, raise_eq_vmap, lower_eq_vmap,
    iUnion_const, ← range_comp]
  refine congrArg₂ (· ∪ ·) (congrArg range (funext fun t => ?_))
    (congrArg range (funext fun t => ?_))
  · refine (key upperHalf loopLeft 0 t (by norm_num [upperHalf]) ?_).trans
      (by norm_num [upperHalf])
    show Complex.equivRealProdCLM.symm (circlePoint (-2) 1 t) = _
    simp [equivRealProdCLM_symm_circlePoint, punctureChart, punctureRadius]
  · refine (key lowerHalf loopRight 1 t (by norm_num [lowerHalf]) ?_).trans
      (by norm_num [lowerHalf])
    show Complex.equivRealProdCLM.symm (circlePoint 2 1 t) = _
    simp [equivRealProdCLM_symm_circlePoint, punctureChart, punctureRadius]

/-- The outer loop of a section is a small circle about the puncture at infinity. -/
theorem exists_sectionHom_outer (e : ℤ × ℤ) {ε : Fin 1 → ℝ}
    (hε : ∀ i, ε i ∈ Ioc 0 (punctureRadius 2)) :
    ∃ W : FramedLink ((𝓡 1).prod 𝓘(ℝ, ℂ)) ambient,
      tangentMap ((𝓡 1).prod 𝓘(ℝ, ℂ)) ((𝓡 1).prod 𝓘(ℝ, ℂ))
          (Subtype.val : ambient → Circle × ℂ) '' W.support =
        (⋃ i, range fun t => coverPoint (punctureLoop e 2 π (ε i) t) (2 * π, 0)) ∧
      SkeinModule.map R A contMDiff_toAmbient toAmbient_injective
          isOrientationPreserving_toAmbient
          (sectionHom R A e (SkeinAlgebra.mk _ R A loopOuter.flatLift)) =
        SkeinModule.mk ambientOrientation R A W := by
  rw [sectionHom_mk, SkeinModule.map_mk]
  refine Exists.imp (fun W h => ⟨h.1, SkeinModule.mk_eq_mk_of_isIsotopic h.2⟩)
    (exists_smallLoops e (m := 1) (σ := fun _ => 2) (injective_of_subsingleton _)
    (fun _ => π) (c := 2 * π) two_pi_pos hε
    (L := (((loopOuter.flatLift).map contMDiff_fibreMap fibreMap_injective
        isOrientationPreserving_fibreMap.injective_mfderiv).map (contMDiff_shearMap e)
          (shearMap_injective e) (isOrientationPreserving_shearMap e).injective_mfderiv).map
      contMDiff_toAmbient toAmbient_injective
      isOrientationPreserving_toAmbient.injective_mfderiv) ?_)
  simp only [FramedLink.support_map, image_image]
  simp only [FramedLink.support, SimpleClosedCurve.flatLift, iUnion_const, ← range_comp]
  refine (congrArg range (funext fun t => ?_)).trans
    ((Equiv.neg ℝ).surjective.range_comp (fun t => coverPoint
      (punctureLoop e 2 π (punctureRadius 2) t) (2 * π, 0)))
  rw [comp_apply, flatBand_eq, tangentMap_val_section e (loopOuter t).2 (z := 1 / 2)
    (by norm_num) 1 (k := 2) (t := -t) ?_]
  · simp only [comp_apply, Equiv.neg_apply, mul_one]
    congr 2
    ring
  · show Complex.equivRealProdCLM.symm (circlePoint 0 (7 / 2) t) = _
    rw [equivRealProdCLM_symm_circlePoint]
    show _ = (circleAt (2 / 7) (-t))⁻¹
    simp only [circleAt, SolidTorus.turn, mul_inv, ← Complex.exp_neg, Complex.ofReal_zero, zero_add]
    push_cast
    congr 1
    · norm_num
    · ring_nf

end Canon.Skein.PantsCircle

end
