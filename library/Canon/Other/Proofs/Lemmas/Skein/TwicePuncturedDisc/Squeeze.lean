import Canon.Other.Proofs.Lemmas.Skein.ClosedCrossing
import Canon.Other.Proofs.Lemmas.Skein.Torus.Chart
import Canon.Other.Proofs.Lemmas.Manifold.OpensVal
import Canon.Other.Proofs.Lemmas.Skein.TwicePuncturedDisc.DiscLink

/-!
# The closed crossing squeezed into the twice-punctured disc

A squeeze of space carries the crossing in the model cube to a positively embedded ball of the
thickened disc, and the coordinate `9` of the lobes to the punctures.
-/

noncomputable section

open scoped Manifold ContDiff Topology
open Real Set Module

namespace Canon.Skein.TwicePuncturedDisc

open Closure Skein.Torus

/-- The scale of the horizontal squeeze. -/
def holeScale : ℝ := 2 * √10 / 9

lemma holeScale_pos : 0 < holeScale := by unfold holeScale; positivity

lemma holeScale_sq : holeScale ^ 2 = 40 / 81 := by
  rw [holeScale, div_pow, mul_pow, sq_sqrt (by norm_num)]; norm_num

lemma squash_strictMono : StrictMono squash := strictMono_of_deriv_pos deriv_squash_pos

lemma squash_three : squash 3 = 9 / √10 := by
  have h : squashWeight 3 = 0 := Real.smoothTransition.zero_of_nonpos (by norm_num)
  simp [squash, h, squashTail]
  norm_num

lemma squash_neg (x : ℝ) : squash (-x) = -squash x := by
  simp [squash, squashWeight, squashTail]; ring

/-- The horizontal squeeze of the first coordinate, carrying `±9` to the punctures. -/
def squeezeX (u : ℝ) : ℝ := holeScale * squash (u / 3)

lemma squeezeX_strictMono : StrictMono squeezeX := fun a b h =>
  mul_lt_mul_of_pos_left (squash_strictMono (by linarith)) holeScale_pos

lemma squeezeX_nine : squeezeX 9 = 2 := by
  rw [squeezeX, show (9 : ℝ) / 3 = 3 by norm_num, squash_three, holeScale]
  have : √10 ≠ 0 := by positivity
  field_simp

lemma squeezeX_neg (u : ℝ) : squeezeX (-u) = -squeezeX u := by
  simp [squeezeX, neg_div, squash_neg]

lemma squeezeX_zero : squeezeX 0 = 0 := by
  have := squeezeX_neg 0
  rw [neg_zero] at this
  linarith

lemma squeezeX_sq_lt (u : ℝ) : squeezeX u ^ 2 < 40 / 9 := by
  have h : squash (u / 3) ^ 2 < 9 := by
    have := abs_lt.1 (squash_abs_lt (u / 3))
    nlinarith
  rw [squeezeX, mul_pow, holeScale_sq]
  linarith

lemma contDiff_squeezeX : ContDiff ℝ ∞ squeezeX :=
  contDiff_const.mul (contDiff_squash.comp (contDiff_id.div_const 3))

lemma hasDerivAt_squeezeX_comp {f : ℝ → ℝ} {f' t : ℝ} (hf : HasDerivAt f f' t) :
    HasDerivAt (fun x => squeezeX (f x)) (holeScale * deriv squash (f t / 3) / 3 * f') t :=
  (((contDiff_squash.differentiable (by simp) _).hasDerivAt.comp t (hf.div_const 3)).const_mul
    holeScale).congr_deriv (by ring)

/-- The window around the origin of the disc, linear on the cube. -/
def crossWindow : Window where
  centre := (0, 0)
  fstEdge := (holeScale / 3, 1 / 10)
  sndEdge := (-holeScale / 3, 1 / 10)
  det_pos := by have := holeScale_pos; nlinarith
  small_fst := by
    have := holeScale_pos
    have : holeScale < 1 := by nlinarith [holeScale_sq]
    simp [abs_div, abs_of_pos holeScale_pos]
    linarith
  small_snd := by norm_num

lemma crossWindow_angles (x y : ℝ) :
    crossWindow.angles x y = (holeScale * ((x - y) / 3), (x + y) / 10) := by
  simp only [Window.angles, crossWindow, Prod.smul_mk, smul_eq_mul, Prod.mk_add_mk, Prod.mk.injEq]
  constructor <;> ring

lemma crossWindow_mem {x y : ℝ} (hx : |x| < 3) (hy : |y| < 3) :
    crossWindow.angles x y ∈ twicePuncturedDisc := by
  rw [crossWindow_angles, mem_twicePuncturedDisc]
  rw [abs_lt] at hx hy
  have hk := holeScale_sq
  have hkp := holeScale_pos
  have h1 : ((x - y) / 3) ^ 2 < 4 := by nlinarith
  have h2 : ((x + y) / 10) ^ 2 < 4 / 11 := by nlinarith
  refine ⟨by simp only [mul_pow, hk]; nlinarith, fun h => ?_, fun h => ?_⟩ <;>
  · have h' := congrArg (fun p : ℝ × ℝ => p.1 ^ 2) h
    simp only [mul_pow, hk] at h'
    nlinarith

/-- The ball of the crossing in the thickened disc. -/
def crossChart (p : EuclideanSpace ℝ (Fin 3)) : twicePuncturedDisc × openUnitInterval :=
  (toDisc (crossWindow.planeMap p).1, (crossWindow.planeMap p).2)

lemma val_crossChart :
    Prod.map (Subtype.val : twicePuncturedDisc → ℝ × ℝ) id ∘ crossChart = crossWindow.planeMap :=
  funext fun _ => Prod.ext (coe_toDisc (crossWindow_mem (squash_abs_lt _) (squash_abs_lt _))) rfl

lemma contMDiff_crossChart : ContMDiff (𝓡 3) discModel ∞ crossChart :=
  (contMDiff_toDisc (contMDiff_fst.comp crossWindow.contMDiff_planeMap)
    fun _ => crossWindow_mem (squash_abs_lt _) (squash_abs_lt _)).prodMk
    (contMDiff_snd.comp crossWindow.contMDiff_planeMap)

lemma differential_planeMap_eq (p : EuclideanSpace ℝ (Fin 3)) :
    differential (𝓡 3) discModel crossWindow.planeMap p =
      differential (𝓡 3) discModel crossChart p := by
  have hv := contMDiff_subtype_val (n := ∞) (I := 𝓘(ℝ, ℝ × ℝ)) (U := twicePuncturedDisc)
  have h := mfderiv_comp p
    ((hv.prodMap (contMDiff_id (I := 𝓘(ℝ)) (n := ∞) (M := openUnitInterval))).mdifferentiableAt
      (by simp)) (contMDiff_crossChart.mdifferentiableAt (by simp) (x := p))
  rw [val_crossChart] at h
  have hpm := (HasMFDerivAt.prodMap (p := crossChart p)
    ((hv.mdifferentiableAt (by simp)).hasMFDerivAt)
    (mdifferentiableAt_id (I := 𝓘(ℝ))).hasMFDerivAt).mfderiv
  rw [hpm, mfderiv_opens_val, mfderiv_id] at h
  exact h.trans (ContinuousLinearMap.ext fun v => rfl)

lemma isOrientationPreserving_val :
    IsOrientationPreserving orientation planeManifoldOrientation
      (Subtype.val : twicePuncturedDisc → ℝ × ℝ) :=
  ManifoldOrientation.isOrientationPreserving_comap _ _ _ _

theorem isPositiveEmbedding_crossChart :
    IsPositiveEmbedding (thickeningOrientation orientation) crossChart := by
  have h3 : finrank ℝ ((ℝ × ℝ) × ℝ) = 3 := by simp
  have hframe : ∀ p, IsPositiveFrame ((thickeningOrientation orientation).orient (crossChart p))
      fun i => differential (𝓡 3) discModel crossChart p
        (EuclideanSpace.single (Fin.cast h3 i) (1 : ℝ)) := fun p => by
    have h' := crossWindow.isPositiveFrame_planeMap p h3
    rw [differential_planeMap_eq] at h'
    convert h' using 2
    show prodOrientation (orientation.orient (crossChart p).1) _ =
      prodOrientation planeOrientation _
    congr 1
    have hp := isOrientationPreserving_val (crossChart p).1
    rw [show differential 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (Subtype.val : twicePuncturedDisc → ℝ × ℝ)
      (crossChart p).1 = ContinuousLinearMap.id ℝ _ from mfderiv_opens_val _ _] at hp
    exact ((preservesOrientation_id _).unique hp).trans rfl
  have hinj : Function.Injective crossChart := by
    intro p q h
    have h' := congrArg (Prod.map (Subtype.val : twicePuncturedDisc → ℝ × ℝ) id) h
    rw [← Function.comp_apply (f := Prod.map _ _), ← Function.comp_apply (f := Prod.map _ _),
      val_crossChart] at h'
    exact crossWindow.chart_injective (congrArg angleCover h')
  refine ⟨.of_continuous_injective_isOpenMap contMDiff_crossChart.continuous hinj
    (isOpenMap_of_bijective_mfderiv (contMDiff_crossChart.of_le (by simp)) fun p => ?_),
    contMDiff_crossChart, h3, hframe⟩
  show Function.Bijective (differential (𝓡 3) discModel crossChart p)
  rw [← differential_planeMap_eq]
  set D : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] (ℝ × ℝ) × ℝ :=
    (differential (𝓡 3) discModel crossWindow.planeMap p).toLinearMap
  have hD : Function.Injective D := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    have hv' : differential (𝓡 3) discModel crossWindow.planeMap p v = 0 := hv
    rw [crossWindow.differential_planeMap] at hv'
    simp only [crossWindow, Prod.ext_iff, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
      Prod.smul_snd, smul_eq_mul, Prod.fst_zero, Prod.snd_zero] at hv'
    obtain ⟨⟨e1, e2⟩, e3⟩ := hv'
    have := holeScale_pos.ne'
    have e1' : deriv squash (p 0) * v 0 - deriv squash (p 1) * v 1 = 0 :=
      (mul_eq_zero.1 (show holeScale / 3 * (deriv squash (p 0) * v 0 -
        deriv squash (p 1) * v 1) = 0 by linear_combination e1)).resolve_left (by positivity)
    ext k
    fin_cases k
    · have : deriv squash (p 0) * v 0 = 0 := by linarith
      simpa [(deriv_squash_pos (p 0)).ne'] using this
    · have : deriv squash (p 1) * v 1 = 0 := by linarith
      simpa [(deriv_squash_pos (p 1)).ne'] using this
    · simpa [(deriv_squash_pos (p 2)).ne'] using e3
  exact ⟨hD, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := D) (by simp)).1 hD⟩

/-- A point of space seen in the disc, framed upwards. -/
def squeezePoint (p : EuclideanSpace ℝ (Fin 3)) :
    TangentBundle discModel (twicePuncturedDisc × openUnitInterval) :=
  discPoint (1 / 8) (squeezeX (p 0 - p 1), (p 0 + p 1) / 10) (Window.height (p 2))

lemma squeezePoint_pt (u w z : ℝ) :
    squeezePoint (pt u w z) = discPoint (1 / 8) (squeezeX u, w / 10) (Window.height z) := by
  simp only [squeezePoint, pt_zero, pt_one, pt_two]
  congr 3 <;> ring

lemma tangentMap_crossChart {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ modelBox) :
    tangentMap (𝓡 3) discModel crossChart ⟨p, vertical⟩ = squeezePoint p := by
  have hb : ∀ k, squash (p k) = p k := Window.mem_box_squash hp
  have hsq : squash ((p 0 - p 1) / 3) = (p 0 - p 1) / 3 := by
    refine squash_eq_self ?_
    have := abs_lt.1 (hp 0); have := abs_lt.1 (hp 1)
    rw [abs_le]; constructor <;> linarith
  refine Bundle.TotalSpace.ext (Prod.ext ?_ ?_) (heq_of_eq ?_)
  · show toDisc (crossWindow.angles (squash (p 0)) (squash (p 1))) = _
    rw [crossWindow_angles, hb, hb]
    simp [squeezePoint, discPoint, squeezeX, hsq]
  · show toHeight (Window.height (squash (p 2))) = _
    rw [hb]; rfl
  · show differential (𝓡 3) discModel crossChart p vertical = ((0, 1 / 8) : (ℝ × ℝ) × ℝ)
    rw [← differential_planeMap_eq, crossWindow.differential_planeMap,
      deriv_squash_eq_one (hp 2)]
    simp [vertical]

lemma sn_cn_ne (t : ℝ) : sn t ≠ 0 ∨ cn t ≠ 0 := by
  by_contra h
  simp only [not_or, not_ne_iff] at h
  have := sn_sq_add_cn_sq t
  rw [h.1, h.2] at this
  norm_num at this

lemma ucoord_lt {s t : ℝ} (h : sn s < sn t) : ucoord s < ucoord t := by
  simpa [oneU] using oneU_lt (σ := 0) le_rfl zero_le_one h

lemma nine_lt_abs_ucoord {t : ℝ} (h : cn t = 0) : 9 < |ucoord t| := by
  have hs : sn t ^ 2 = 1 := by have := sn_sq_add_cn_sq t; rw [h] at this; linarith
  have : 128 ≤ ucoord t ^ 2 := by
    rw [ucoord_sq, hs]
    simpa [gsq] using le_push (show (1 : ℝ) / 2 ≤ 1 by norm_num)
  nlinarith [sq_abs (ucoord t), abs_nonneg (ucoord t)]

lemma squeezeX_ucoord_of_sn_eq_zero {t : ℝ} (h : sn t = 0) : squeezeX (ucoord t) = 0 := by
  simp [ucoord, h, squeezeX_zero]

lemma cn_mul_mcoord_sq_le (t : ℝ) : (cn t * mcoord t) ^ 2 ≤ 17 := by
  rw [cn_mul_mcoord_sq]
  nlinarith [bend_le (ucoord t ^ 2), sq_nonneg (2 * sn t ^ 2 - 1)]

lemma lt_blend {σ a b c : ℝ} (h₀ : 0 ≤ σ) (h₁ : σ ≤ 1) (ha : c < a) (hb : c < b) :
    c < (1 - σ) * a + σ * b :=
  convex_Ioi c ha hb (sub_nonneg.2 h₁) h₀ (sub_add_cancel 1 σ)

lemma blend_lt {σ a b c : ℝ} (h₀ : 0 ≤ σ) (h₁ : σ ≤ 1) (ha : a < c) (hb : b < c) :
    (1 - σ) * a + σ * b < c :=
  convex_Iio c ha hb (sub_nonneg.2 h₁) h₀ (sub_add_cancel 1 σ)

lemma blend_mono {σ a b a' b' : ℝ} (h₀ : 0 ≤ σ) (h₁ : σ ≤ 1) (ha : a < a') (hb : b < b') :
    (1 - σ) * a + σ * b < (1 - σ) * a' + σ * b' := by
  linarith [lt_blend h₀ h₁ (sub_pos.2 ha) (sub_pos.2 hb)]

lemma two_lt_abs_blend {σ t k : ℝ} (h₀ : 0 ≤ σ) (h₁ : σ ≤ 1) (hc : cn t = 0)
    (hk : 2 < k) : 2 < |(1 - σ) * squeezeX (ucoord t) + σ * (k * sn t)| := by
  have hu := nine_lt_abs_ucoord hc
  have hs : sn t ^ 2 = 1 := by have := sn_sq_add_cn_sq t; rw [hc] at this; linarith
  have hp := sqrt_pos.2 (ucoord_radicand_pos t)
  rcases sq_eq_one_iff.1 hs with hs | hs
  · rw [abs_of_pos (by simpa [ucoord, hs] using hp)] at hu
    refine (lt_blend h₀ h₁ (squeezeX_nine ▸ squeezeX_strictMono hu) ?_).trans_le (le_abs_self _)
    rw [hs, mul_one]; exact hk
  · rw [abs_of_neg (by simpa [ucoord, hs] using hp)] at hu
    refine lt_of_lt_of_le (lt_neg.1 (blend_lt h₀ h₁ ?_ ?_)) (neg_le_abs _)
    · have := squeezeX_strictMono hu
      rw [squeezeX_nine, squeezeX_neg] at this
      linarith
    · rw [hs, mul_neg_one]; linarith

end Canon.Skein.TwicePuncturedDisc

end
