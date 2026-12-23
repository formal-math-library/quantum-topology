import Canon.Other.Proofs.Lemmas.Skein.HorizontalLoop.Tube
import Canon.Other.Proofs.Lemmas.Skein.Slide.CoreColour

/-!
# Threading a loop and an upright oval linked with it

A vertically framed horizontal loop and a horizontally framed upright oval round one of its points
are the image of the core and a meridian under the tube round the loop. So a polynomial threaded
along both gives the value it gives on the core and a meridian.

## Main results

* `Canon.Skein.LoopShape.exists_threadEach_tube`
-/

noncomputable section

open Module Set Function Bundle
open scoped Manifold ContDiff Real

namespace Canon.Skein.LoopShape

open Closure SkeinModule
open SolidTorus (windingCurve windingFraming coverPoint IsCoverLink turn)

/-- The framing of the core and the meridian circle at a time of the change from the framings of
the solid torus to those which the tube makes vertical and horizontal. -/
lemma isCoverLink_tubeFraming {w : ℂ} (hw : w ≠ 0) {η : ℝ → ℝ} (hη : ContDiff ℝ ∞ η)
    (hper : ∀ t, η (t + 1) = η t) (hη0 : ∀ t, η t ≠ 0) :
    IsCoverLink ![windingCurve 1 0 0, windingCurve 0 1 1]
      ![windingFraming 0 0 w, fun t => (η t, 0)] := by
  have h := SolidTorus.isCoverLink_coreMeridian (η := 1) (w := 0) one_pos (.inl one_ne_zero)
  have hi : ∀ i, ContDiff ℝ ∞ (![windingFraming 0 0 w, fun t => (η t, 0)] i) := fun i => by
    fin_cases i
    exacts [SolidTorus.contDiff_windingFraming _ _ _, hη.prodMk contDiff_const]
  refine ⟨h.smooth, hi, h.periodic, fun i t => ?_, h.injective, fun i t => ?_⟩
  · fin_cases i
    · simp [windingFraming, SolidTorus.turn_add_one]
    · simp [hper]
  · fin_cases i
    · exact (SolidTorus.isCoverLink_parallel 0 (r := fun _ : Fin 1 => (0 : ℝ))
        (fun _ _ _ => Subsingleton.elim _ _) (w := fun _ => w) fun _ => hw).independent 0 t
    · show LinearIndependent ℝ ![deriv (windingCurve 0 1 1) t, ((η t, 0) : ℝ × ℂ)]
      rw [SolidTorus.deriv_windingCurve, LinearIndependent.pair_iff]
      intro a b hab
      simp only [Prod.smul_mk, Prod.mk_add_mk, Prod.mk_eq_zero, Int.cast_zero, mul_zero,
        smul_eq_mul, zero_add, smul_zero, add_zero] at hab
      exact ⟨by simpa [turn, Complex.exp_ne_zero, Real.pi_ne_zero] using hab.2,
        (mul_eq_zero.1 hab.1).resolve_right (hη0 t)⟩

variable (S : LoopShape)

/-- The upright oval round the point of the middle loop on the negative half of the first axis,
framed along the second axis. -/
def ovalBand (ε : ℝ) (t : ℝ) : TangentBundle (𝓡 3) (EuclideanSpace ℝ (Fin 3)) :=
  ⟨!₂[S.fst (-tubeSize (cn t)), S.snd 0, S.height + ε / 4 * sn t], EuclideanSpace.single 1 1⟩

lemma turn_one (t : ℝ) : turn 1 t = ⟨cn t, sn t⟩ := by
  refine Complex.ext ?_ ?_ <;> simp [turn, cn, sn, Complex.exp_re, Complex.exp_im]

lemma tangentMap_tube_coverPoint (ε : ℝ) (x w : ℝ × ℂ) :
    tangentMap ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) (S.tube ε) (coverPoint x w) =
      (⟨S.tubeLift ε x, fderiv ℝ (S.tubeLift ε) x w⟩ :
        TangentBundle (𝓡 3) (EuclideanSpace ℝ (Fin 3))) := by
  rw [coverPoint, ← tangentMap_comp_at _ ((S.contMDiff_tube ε).mdifferentiableAt (by simp))
    (SolidTorus.contMDiff_cover.mdifferentiableAt (by simp)),
    show S.tube ε ∘ SolidTorus.cover = S.tubeLift ε from funext (S.tube_cover ε)]
  refine Bundle.TotalSpace.ext rfl (heq_of_eq ?_)
  show mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (S.tubeLift ε) x w = fderiv ℝ (S.tubeLift ε) x w
  rw [mfderiv_eq_fderiv]
  rfl

/-- Threading a polynomial along a loop and an oval linked with it, moved into an open piece by an
embedding of space, gives what it gives on the core and a meridian of the solid torus. -/
theorem exists_threadEach_tube {ε : ℝ} (hε : 0 < ε)
    {f : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} (hf : ContMDiff (𝓡 3) (𝓡 3) ∞ f)
    (hfi : Injective f) (hfo : IsOrientationPreserving (standardOrientation 3)
      (standardOrientation 3) f) {W : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3))}
    (hW : ∀ x, f (S.tube ε x) ∈ W) :
    ∃ L : FramedLink (𝓡 3) W,
      tangentMap (𝓡 3) (𝓡 3) (Subtype.val : W → EuclideanSpace ℝ (Fin 3)) '' L.support =
        tangentMap (𝓡 3) (𝓡 3) f ''
          (Closure.lift '' (S.shrink (1 / 2) one_half_pos).curve ∪ range (S.ovalBand ε)) ∧
      ∀ {R : Type*} [CommRing R] {A : Rˣ} (P : Polynomial R) (c : R),
        threadEach SolidTorus.orientation A (SolidTorus.coreMeridian 1 one_pos) (fun _ => P) =
          c • SkeinModule.mk _ R A (FramedLink.emptyLink _ _) →
        threadEach ((standardOrientation 3).restrict W) A L (fun _ => P) =
          c • SkeinModule.mk _ R A (FramedLink.emptyLink _ _) := by
  let χ : Circle × ℂ → W := fun x => ⟨f (S.tube ε x), hW x⟩
  have hfχ : ContMDiff ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ (f ∘ S.tube ε) :=
    hf.comp (S.contMDiff_tube ε)
  have hχ : ContMDiff ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ χ := fun p =>
    (ContMDiffWithinAt.subtypeVal_comp_iff _ χ univ p).1 (hfχ p)
  have hχi : Injective χ := fun _ _ h => S.tube_injective hε (hfi (congrArg Subtype.val h))
  have hχo : IsOrientationPreserving SolidTorus.orientation
      ((standardOrientation 3).restrict W) χ := fun p =>
    PreservesOrientationAt.of_comp_left (o'' := standardOrientation 3) (g := Subtype.val)
      (ManifoldOrientation.isOrientationPreserving_restrict _ _ _)
      ((hfo.comp (S.isOrientationPreserving_tube hε) (hf.mdifferentiable (by simp))
        ((S.contMDiff_tube ε).mdifferentiable (by simp))) p)
      ((contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp))
      (hχ.mdifferentiableAt (by simp))
  let a : ℝ → ℝ := Real.smoothTransition
  let w : ℝ → ℂ := fun u => ((1 - a u : ℝ) : ℂ) + ((a u * (4 / ε) : ℝ) : ℂ) * Complex.I
  let η : ℝ → ℝ → ℝ := fun u t => 1 - a u + a u / (deriv S.snd 0 * tubeSize (cn t))
  have hw : ∀ u, w u ≠ 0 := fun u h => by
    obtain ⟨h1, h2⟩ : 1 - a u = 0 ∧ a u * (4 / ε) = 0 := by simpa [w, Complex.ext_iff] using h
    rw [show a u = 1 by linarith, one_mul] at h2
    exact (div_pos four_pos hε).ne' h2
  have hη : ∀ u t, 0 < η u t := fun u t => by
    have hp := mul_pos (S.deriv_snd_pos 0) (tubeSize_pos (cn t))
    rcases (Real.smoothTransition.le_one u).eq_or_lt with h | h
    · simp only [η, a, h]
      positivity
    · exact add_pos_of_pos_of_nonneg (sub_pos.2 h)
        (div_nonneg (Real.smoothTransition.nonneg u) hp.le)
  let X : Fin 2 → ℝ × ℝ → ℝ × ℂ :=
    ![fun p => windingCurve 1 0 0 p.2, fun p => windingCurve 0 1 1 p.2]
  let V : Fin 2 → ℝ × ℝ → ℝ × ℂ :=
    ![fun p => windingFraming 0 0 (w p.1) p.2, fun p => (η p.1 p.2, 0)]
  have hac : ContDiff ℝ ∞ fun p : ℝ × ℝ => a p.1 :=
    Real.smoothTransition.contDiff.comp _root_.contDiff_fst
  have hηc : ContDiff ℝ ∞ fun p : ℝ × ℝ => η p.1 p.2 :=
    (contDiff_const.sub hac).add (hac.div
      (contDiff_const.mul (contDiff_tubeSize.comp (contDiff_cn.comp _root_.contDiff_snd)))
      fun p => (mul_pos (S.deriv_snd_pos 0) (tubeSize_pos _)).ne')
  have hlink : ∀ u, IsCoverLink (fun i t => X i (u, t)) fun i t => V i (u, t) := fun u => by
    convert isCoverLink_tubeFraming (hw u)
      (hηc.comp (contDiff_const.prodMk contDiff_id) : ContDiff ℝ ∞ fun t => η u t)
      (fun t => by simp [η, cn_add_one]) (fun t => (hη u t).ne') using 1 <;>
    · funext i t
      fin_cases i <;> rfl
  have hX : ∀ i, ContDiff ℝ ∞ (X i) := fun i => by
    fin_cases i <;> exact (SolidTorus.contDiff_windingCurve _ _ _).comp _root_.contDiff_snd
  have hV : ∀ i, ContDiff ℝ ∞ (V i) := fun i => by
    fin_cases i
    · refine contDiff_const.prodMk (ContDiff.mul ?_
        ((SolidTorus.contDiff_turn 0).comp _root_.contDiff_snd))
      exact (Complex.ofRealCLM.contDiff.comp (contDiff_const.sub hac)).add
        ((Complex.ofRealCLM.contDiff.comp (hac.mul contDiff_const)).mul contDiff_const)
    · exact hηc.prodMk contDiff_const
  have hfam : FramedLink.IsSmoothFamily fun i (p : ℝ × ℝ) => coverPoint (X i p) (V i p) :=
    ⟨fun i => SolidTorus.contMDiff_coverPoint (hX i) (hV i),
      fun u => (hlink u).isFramedLinkBand⟩
  refine ⟨(hfam.member 1).map hχ hχi hχo.injective_mfderiv, ?_, fun {R} _ {A} P c hP => ?_⟩
  · have e : ∀ i t, tangentMap ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) (S.tube ε)
        (coverPoint (X i (1, t)) (V i (1, t))) =
        ![fun t => Closure.lift !₂[S.fst (-(cn t / 2)), S.snd (sn t / 2), S.height],
          S.ovalBand ε] i t := fun i t => by
      rw [tangentMap_tube_coverPoint, fderiv_tubeLift]
      fin_cases i
      · refine Bundle.TotalSpace.ext ?_ (heq_of_eq ?_)
        · refine PiLp.ext fun j => ?_
          fin_cases j <;> simp [X, tubeLift, windingCurve, Closure.lift, tubeSize, cn, sn,
            Torus.squash_eq_self, turn] <;> ring_nf
        · refine PiLp.ext fun j => ?_
          fin_cases j <;> simp [X, V, w, a, windingCurve, windingFraming, Closure.lift, turn,
            Real.smoothTransition.one, Torus.deriv_squash_eq_one]
          field_simp
      · have hc : |sn t| ≤ 1 := abs_le_one_iff_mul_self_le_one.2 (by nlinarith [sn_sq_le_one t])
        have hne := (mul_pos (S.deriv_snd_pos 0) (tubeSize_pos (cn t))).ne'
        refine Bundle.TotalSpace.ext ?_ (heq_of_eq ?_)
        · refine PiLp.ext fun j => ?_
          fin_cases j <;> simp [X, ovalBand, tubeLift, windingCurve, turn_one,
            Torus.squash_eq_self hc]
        · refine PiLp.ext fun j => ?_
          fin_cases j <;> simp [X, V, η, a, ovalBand, windingCurve, turn_one,
            Real.smoothTransition.one]
          field_simp
          exact div_self hne
    rw [FramedLink.support_map, image_image]
    have hcomp : ∀ v, tangentMap (𝓡 3) (𝓡 3) (Subtype.val : W → EuclideanSpace ℝ (Fin 3))
        (tangentMap ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) χ v) =
        tangentMap (𝓡 3) (𝓡 3) f (tangentMap ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) (S.tube ε) v) :=
      fun v => by
      rw [← tangentMap_comp_at _ ((contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp))
        (hχ.mdifferentiableAt (by simp)),
        ← tangentMap_comp_at _ (hf.mdifferentiableAt (by simp))
          ((S.contMDiff_tube ε).mdifferentiableAt (by simp))]
      rfl
    simp only [hcomp]
    rw [← image_image (tangentMap (𝓡 3) (𝓡 3) f)]
    congr 1
    have hcore : Closure.lift '' (S.shrink (1 / 2) one_half_pos).curve =
        range fun t => Closure.lift !₂[S.fst (-(cn t / 2)), S.snd (sn t / 2), S.height] := by
      have key : ∀ t, (S.shrink (1 / 2) one_half_pos).band (1 / 2 - t) =
          Closure.lift !₂[S.fst (-(cn t / 2)), S.snd (sn t / 2), S.height] := fun t => by
        have hs : sn (2⁻¹ - t) = sn t := by
          rw [sn, sn, ← Real.sin_pi_sub]
          ring_nf
        have hc : cn (2⁻¹ - t) = -cn t := by
          rw [cn, cn, ← Real.cos_pi_sub]
          ring_nf
        refine Bundle.TotalSpace.ext (PiLp.ext fun j => ?_) HEq.rfl
        fin_cases j <;> simp [band, vband, shrink, Closure.lift, hs, hc] <;> ring_nf
      rw [← range_band]
      refine Subset.antisymm ?_ ?_ <;> rintro _ ⟨t, rfl⟩
      · exact ⟨1 / 2 - t, (key _).symm.trans (by rw [sub_sub_cancel])⟩
      · exact ⟨1 / 2 - t, key t⟩
    rw [hcore, FramedLink.support, image_iUnion]
    simp only [← range_comp]
    refine Subset.antisymm (iUnion_subset fun i => ?_) (union_subset
      (subset_iUnion_of_subset (0 : Fin 2) ?_) (subset_iUnion_of_subset (1 : Fin 2) ?_))
    · refine range_subset_iff.2 fun t => ?_
      revert i
      show ∀ i : Fin 2, tangentMap _ _ _ (coverPoint (X i (1, t)) (V i (1, t))) ∈ _
      intro i
      rw [e]
      fin_cases i
      exacts [.inl ⟨t, rfl⟩, .inr ⟨t, rfl⟩]
    · exact range_subset_iff.2 fun t => ⟨t, e 0 t⟩
    · exact range_subset_iff.2 fun t => ⟨t, e 1 t⟩
  · have h0 : threadEach SolidTorus.orientation A (hfam.member 0) (fun _ => P) =
        c • SkeinModule.mk _ R A (FramedLink.emptyLink _ _) := by
      refine (threadEach_of_band_eq (K := SolidTorus.coreMeridian 1 one_pos)
        (K' := hfam.member 0) (Equiv.refl (Fin 2)) (fun _ => false) (fun (i : Fin 2) t => ?_)
        fun _ => P).trans hP
      show coverPoint (X i (0, t)) (V i (0, t)) = coverPoint _ _
      fin_cases i <;> simp [X, V, w, η, a, Real.smoothTransition.zero, windingFraming]
    refine (threadEach_map (hfam.member 1) (fun _ => P) hχ hχi hχo).trans ?_
    refine (congrArg (SkeinModule.map R A hχ hχi hχo) ((hfam.threadEach_eq
      (o := SolidTorus.orientation) (A := A) (fun _ => P) 1 0).trans h0)).trans ?_
    rw [map_smul, map_mk]
    congr 1
    refine mk_eq_mk_of_isIsotopic (FramedLink.isIsotopic_of_support_eq ?_)
    simp [FramedLink.support, FramedLink.emptyLink, FramedLink.map]

end Canon.Skein.LoopShape
