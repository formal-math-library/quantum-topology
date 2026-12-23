import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SpaceValue.Carried
import Canon.Other.Proofs.Lemmas.Manifold.RibbonGraph.Pullback
import Canon.Other.Proofs.Lemmas.Skein.RibbonExamples
import Canon.Other.Proofs.Manifold.Surgery.FullTwist

/-!
# Stretching space about a vertical line

The stretching about the vertical line through `(1, 0, 0)` that multiplies the horizontal
distances by `1/ε` and the heights by three is the end of an isotopy. It takes framed links to
framed links, and the framing may be scaled back.

## Main definitions

* `Canon.kinkStretch`, `Canon.SpatialFramedLink.stretch`
-/

noncomputable section

open Set Real Function Filter Topology
open scoped Manifold ContDiff

namespace Canon

open Skein.RibbonExamples (Space)

/-- The point about which space is stretched. -/
def kinkCentre : Space := !₂[1, 0, 0]

/-- The linear part of the stretching. -/
def kinkLinear (ε : ℝ) : Space →L[ℝ] Space :=
  LinearMap.toContinuousLinearMap
    { toFun := fun z => !₂[ε⁻¹ * z 0, ε⁻¹ * z 1, 3 * z 2]
      map_add' := fun x y => by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun c x => by ext i; fin_cases i <;> simp <;> ring }

lemma kinkLinear_apply (ε : ℝ) (z : Space) :
    kinkLinear ε z = !₂[ε⁻¹ * z 0, ε⁻¹ * z 1, 3 * z 2] := rfl

lemma kinkLinear_injective {ε : ℝ} (hε : ε ≠ 0) : Injective (kinkLinear ε) := fun x y h => by
  have h0 := congrArg (fun z : Space => z 0) h
  have h1 := congrArg (fun z : Space => z 1) h
  have h2 := congrArg (fun z : Space => z 2) h
  simp [kinkLinear_apply, hε] at h0 h1 h2
  ext i; fin_cases i <;> assumption

/-- The stretching. -/
def kinkStretch (ε : ℝ) (z : Space) : Space := kinkLinear ε (z - kinkCentre)

lemma hasFDerivAt_kinkStretch (ε : ℝ) (z : Space) :
    HasFDerivAt (kinkStretch ε) (kinkLinear ε) z :=
  (kinkLinear ε).hasFDerivAt.comp z ((hasFDerivAt_id z).sub_const kinkCentre)

lemma contDiff_kinkStretch (ε : ℝ) : ContDiff ℝ ∞ (kinkStretch ε) :=
  (kinkLinear ε).contDiff.comp (contDiff_id.sub contDiff_const)

lemma kinkStretch_injective {ε : ℝ} (hε : ε ≠ 0) : Injective (kinkStretch ε) := fun _ _ h =>
  sub_left_injective (kinkLinear_injective hε h)

lemma injective_mfderiv_kinkStretch {ε : ℝ} (hε : ε ≠ 0) (z : Space) :
    Injective (mfderiv (𝓡 3) (𝓡 3) (kinkStretch ε) z) := by
  rw [mfderiv_eq_fderiv, (hasFDerivAt_kinkStretch ε z).fderiv]
  exact kinkLinear_injective hε

/-- The isotopy that ends in the stretching. -/
def kinkIsotopy (ε : ℝ) (hε : 0 < ε) : AmbientIsotopy where
  toFun u z := !₂[(1 - smoothTransition u + smoothTransition u * ε⁻¹) *
      (z 0 - smoothTransition u),
    (1 - smoothTransition u + smoothTransition u * ε⁻¹) * z 1,
    (1 + 2 * smoothTransition u) * z 2]
  invFun u z := !₂[z 0 / (1 - smoothTransition u + smoothTransition u * ε⁻¹) +
      smoothTransition u,
    z 1 / (1 - smoothTransition u + smoothTransition u * ε⁻¹),
    z 2 / (1 + 2 * smoothTransition u)]
  smooth := by
    have hw : ContDiff ℝ ∞ fun p : ℝ × Space => smoothTransition p.1 :=
      smoothTransition.contDiff.comp contDiff_fst
    refine contDiff_euclidean.2 fun i => ?_
    fin_cases i <;> simp [Function.uncurry] <;> fun_prop
  smooth_inv := by
    have hw : ContDiff ℝ ∞ fun p : ℝ × Space => smoothTransition p.1 :=
      smoothTransition.contDiff.comp contDiff_fst
    have hp : ∀ p : ℝ × Space, 1 - smoothTransition p.1 + smoothTransition p.1 * ε⁻¹ ≠ 0 ∧
        1 + 2 * smoothTransition p.1 ≠ 0 := fun p => by
      have h0 := smoothTransition.nonneg p.1
      rcases (smoothTransition.le_one p.1).lt_or_eq with h | h
      · exact ⟨(add_pos_of_pos_of_nonneg (sub_pos.2 h) (by positivity)).ne', by positivity⟩
      · rw [h]; exact ⟨by simp [hε.ne'], by norm_num⟩
    refine contDiff_euclidean.2 fun i => ?_
    fin_cases i <;> simp [Function.uncurry]
    · exact ((show ContDiff ℝ ∞ fun p : ℝ × Space => p.2 0 by fun_prop).div
        (by fun_prop) fun p => (hp p).1).add hw
    · exact (show ContDiff ℝ ∞ fun p : ℝ × Space => p.2 1 by fun_prop).div
        (by fun_prop) fun p => (hp p).1
    · exact (show ContDiff ℝ ∞ fun p : ℝ × Space => p.2 2 by fun_prop).div
        (by fun_prop) fun p => (hp p).2
  left_inv u z := by
    have h0 := smoothTransition.nonneg u
    have hc : 0 < 1 - smoothTransition u + smoothTransition u * ε⁻¹ := by
      rcases (smoothTransition.le_one u).lt_or_eq with h | h
      · exact add_pos_of_pos_of_nonneg (sub_pos.2 h) (by positivity)
      · rw [h]; simp [hε]
    have hd : 0 < 1 + 2 * smoothTransition u := by positivity
    ext i
    fin_cases i <;> simp [hc.ne', hd.ne']
  right_inv u z := by
    have h0 := smoothTransition.nonneg u
    have hc : 0 < 1 - smoothTransition u + smoothTransition u * ε⁻¹ := by
      rcases (smoothTransition.le_one u).lt_or_eq with h | h
      · exact add_pos_of_pos_of_nonneg (sub_pos.2 h) (by positivity)
      · rw [h]; simp [hε]
    have hd : 0 < 1 + 2 * smoothTransition u := by positivity
    ext i
    fin_cases i <;> simp [mul_div_cancel₀ _ hc.ne', mul_div_cancel₀ _ hd.ne']
  map_zero z := by ext i; fin_cases i <;> simp

lemma kinkIsotopy_one (ε : ℝ) (hε : 0 < ε) :
    (kinkIsotopy ε hε).toFun 1 = kinkStretch ε := funext fun z => by
  ext i
  fin_cases i <;> simp [kinkIsotopy, kinkStretch, kinkLinear_apply, kinkCentre]
  norm_num

namespace SpatialFramedLink

/-- A framed link in stretched space, its framing scaled back. -/
abbrev stretch (K : SpatialFramedLink) (ε : ℝ) (hε : 0 < ε) : SpatialFramedLink where
  numComponents := K.numComponents
  curve i t := kinkStretch ε (K.curve i t)
  smooth i := (contDiff_kinkStretch ε).comp (K.smooth i)
  periodic i t := by show kinkStretch ε _ = _; rw [K.periodic i t]
  deriv_ne_zero i t h := by
    refine K.deriv_ne_zero i t (kinkLinear_injective hε.ne' ?_)
    rw [map_zero, ← h]
    exact ((hasFDerivAt_kinkStretch ε _).comp_hasDerivAt t
      ((K.smooth i).differentiable (by simp) t).hasDerivAt).deriv.symm
  eq_imp i j s t h := K.eq_imp i j s t (kinkStretch_injective hε.ne' h)
  framing i t := ε • kinkLinear ε (K.framing i t)
  isFraming i :=
    { smooth := (contDiff_const (c := ε)).smul ((kinkLinear ε).contDiff.comp (K.isFraming i).smooth)
      periodic := fun t => by show ε • kinkLinear ε _ = _; rw [(K.isFraming i).periodic t]
      ne_smul_deriv := fun t c h => by
        refine (K.isFraming i).ne_smul_deriv t (ε⁻¹ * c) (kinkLinear_injective hε.ne' ?_)
        rw [show deriv (fun t => kinkStretch ε (K.curve i t)) t =
          kinkLinear ε (deriv (K.curve i) t) from ((hasFDerivAt_kinkStretch ε _).comp_hasDerivAt t
            ((K.smooth i).differentiable (by simp) t).hasDerivAt).deriv] at h
        rw [map_smul, mul_smul, ← h, inv_smul_smul₀ hε.ne'] }

lemma deriv_curve_stretch (K : SpatialFramedLink) (ε : ℝ) (hε : 0 < ε) (i : Fin K.numComponents)
    (t : ℝ) : deriv ((K.stretch ε hε).curve i) t = kinkLinear ε (deriv (K.curve i) t) :=
  ((hasFDerivAt_kinkStretch ε _).comp_hasDerivAt t
    ((K.smooth i).differentiable (by simp) t).hasDerivAt).deriv

lemma image_stretch (K : SpatialFramedLink) (ε : ℝ) (hε : 0 < ε) :
    (K.stretch ε hε).toFramedLink.image = kinkStretch ε '' K.toFramedLink.image := by
  simp only [FramedLink.image, FramedLink.support, image_iUnion, ← range_comp]
  exact iUnion_congr fun i => rfl

end SpatialFramedLink

namespace SpaceRibbonGraph

variable {r : ℕ} [r.AtLeastTwo]

/-- The graph in stretched space. -/
def stretched (G : SpaceRibbonGraph r) (ε : ℝ) (hε : 0 < ε) : SpaceRibbonGraph r :=
  G.map (contDiff_kinkStretch ε).contMDiff (kinkStretch_injective hε.ne')
    (injective_mfderiv_kinkStretch hε.ne')

lemma disjoint_stretch (G : SpaceRibbonGraph r) (ε : ℝ) (hε : 0 < ε) (K : SpatialFramedLink)
    (hd : Disjoint K.toFramedLink.image G.1.image) :
    Disjoint (K.stretch ε hε).toFramedLink.image (G.stretched ε hε).1.image := by
  rw [K.image_stretch, show (G.stretched ε hε).1.image = kinkStretch ε '' G.1.image from
    G.1.image_map (contDiff_kinkStretch ε).contMDiff (kinkStretch_injective hε.ne')
      (injective_mfderiv_kinkStretch hε.ne')]
  exact (disjoint_image_iff (kinkStretch_injective hε.ne')).2 hd

/-- Stretching a graph and loops gives an isotopic graph with loops. -/
theorem withLoops_isIsotopic_stretched (G : SpaceRibbonGraph r) (ε : ℝ) (hε : 0 < ε)
    (K : SpatialFramedLink) (c : Fin K.numComponents → UnrolledWeightModule r)
    (hd : Disjoint K.toFramedLink.image G.1.image) :
    (G.withLoops K.toFramedLink c hd).IsIsotopic
      ((G.stretched ε hε).withLoops (K.stretch ε hε).toFramedLink c
        (G.disjoint_stretch ε hε K hd)) := by
  refine withLoops_isIsotopic_of_motion K (K.stretch ε hε) (Equiv.refl _) (kinkIsotopy ε hε)
    (fun i => ⟨.id, fun t => congrFun (kinkIsotopy_one ε hε) _, ?_⟩) ?_ c hd _
  · rw [kinkIsotopy_one]
    refine ⟨fun u t => (1 - smoothTransition u + smoothTransition u * ε) •
      kinkLinear ε (K.framing i t), ?_, fun u => ?_, ?_, ?_⟩
    · exact ((contDiff_const.sub (smoothTransition.contDiff.comp contDiff_fst)).add
        ((smoothTransition.contDiff.comp contDiff_fst).mul contDiff_const)).smul
        (((kinkLinear ε).contDiff.comp (K.isFraming i).smooth).comp contDiff_snd)
    · have hpos : 0 < 1 - smoothTransition u + smoothTransition u * ε := by
        rcases (smoothTransition.le_one u).lt_or_eq with h | h
        · exact add_pos_of_pos_of_nonneg (sub_pos.2 h)
            (mul_nonneg (smoothTransition.nonneg u) hε.le)
        · rw [h]; simpa using hε
      refine ⟨((kinkLinear ε).contDiff.comp (K.isFraming i).smooth).const_smul _,
        fun t => ?_, fun t a h => ?_⟩
      · show _ • kinkLinear ε (K.framing i (t + 1)) = _
        rw [(K.isFraming i).periodic t]
      · refine (K.isFraming i).ne_smul_deriv t
          ((1 - smoothTransition u + smoothTransition u * ε)⁻¹ * a)
          (kinkLinear_injective hε.ne' ?_)
        replace h : _ • kinkLinear ε (K.framing i t) = a • deriv ((K.stretch ε hε).curve i) t := h
        rw [K.deriv_curve_stretch] at h
        rw [map_smul, mul_smul, ← h, inv_smul_smul₀ hpos.ne']
    · funext t
      simp [(hasFDerivAt_kinkStretch ε _).fderiv]
    · funext t
      simp [SpatialFramedLink.stretch]
      rfl
  · rw [kinkIsotopy_one]
    exact .of_tangentMap_eq (Equiv.refl _) (Equiv.refl _) (Equiv.refl _) (fun _ => rfl)
      (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl) (fun _ _ _ => rfl) fun _ _ _ => rfl

end SpaceRibbonGraph

end Canon

end
