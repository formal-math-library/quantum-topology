import Canon.Other.Proofs.Lemmas.Skein.FramedLink.SpaceKnot
import Canon.Other.Proofs.Lemmas.Skein.Torus.Spanning
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.CoreValue
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.LoopStacks
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.SpaceSpan
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

/-!
# The colour `p - 2` on a longitude

A stack of longitudes over a link of the handlebodies, beside a link outside them, is the image
of parallel cores of the round tube beside a link away from it, under an affine map of space which
flattens the tube into a slab. So at a primitive `2p`-th root of unity with `p` odd the colour
`p - 2` of an operator adding a longitude is the identity of the state space.

## Main results

* `Canon.BHMVPlanar.map_aeval_apply_vector`: a polynomial in an operator adding a longitude is
  that polynomial of the round tube placed in a slab;
* `Canon.BHMVPlanar.aeval_longitude_eq_one`
-/

noncomputable section

open Set Function Polynomial
open scoped Manifold ContDiff

namespace Canon.BHMVPlanar

open Skein (LoopShape spaceFramedPoint)

namespace LongitudeColour

/-- The linear part of the placing of the round tube: the vertical axis is scaled. -/
def flattening {δ : ℝ} (hδ : δ ≠ 0) :
    EuclideanSpace ℝ (Fin 3) ≃L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun p => !₂[p 0, p 1, δ * p 2]
      map_add' := fun p q => by ext i; fin_cases i <;> simp; ring
      map_smul' := fun r p => by ext i; fin_cases i <;> simp; ring
      invFun := fun p => !₂[p 0, p 1, p 2 / δ]
      left_inv := fun p => by ext i; fin_cases i <;> simp [hδ]
      right_inv := fun p => by ext i; fin_cases i <;> simp [mul_div_cancel₀, hδ] }

/-- The placing of the round tube about the vertical axis through `(c, 0, 0)`, in a slab of
thickness `δ` about the height `h`. -/
def place (c h : ℝ) {δ : ℝ} (hδ : δ ≠ 0) (p : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  flattening hδ p + !₂[c - 3, 0, h - δ / 2]

variable (c h : ℝ) {δ : ℝ} (hδ : δ ≠ 0)

lemma place_apply (p : EuclideanSpace ℝ (Fin 3)) :
    place c h hδ p = !₂[p 0 + (c - 3), p 1, δ * p 2 + (h - δ / 2)] := by
  ext i
  fin_cases i <;> simp [place, flattening]

lemma contMDiff_place : ContMDiff (𝓡 3) (𝓡 3) ∞ (place c h hδ) :=
  ((flattening hδ).contDiff.add contDiff_const).contMDiff

lemma place_injective : Injective (place c h hδ) := fun _ _ e =>
  (flattening hδ).injective (add_right_cancel e)

lemma fderiv_place (x : EuclideanSpace ℝ (Fin 3)) :
    fderiv ℝ (place c h hδ) x =
      (flattening hδ : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) :=
  ((flattening hδ).hasFDerivAt.add_const _).fderiv

lemma isOrientationPreserving_place (h0 : 0 < δ) :
    IsOrientationPreserving (standardOrientation 3) (standardOrientation 3)
      (place c h h0.ne') := fun x => by
  show PreservesOrientation _ (euclideanOrientation 3) (euclideanOrientation 3)
  rw [preservesOrientation_self_iff_det_pos,
    ← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis, Matrix.det_fin_three]
  simp [LinearMap.toMatrix_apply, differential, fderiv_place, flattening, h0]

/-- A horizontal circle of radius `3/2`. -/
def wideCircle (z : ℝ) : LoopShape where
  fst x := c + 3 / 2 * x
  snd x := 3 / 2 * x
  height := z
  contDiff_fst := contDiff_const.add (contDiff_const.mul contDiff_id)
  contDiff_snd := contDiff_const.mul contDiff_id
  deriv_fst_pos x := by simp
  deriv_snd_pos x := by simp

/-- A parallel core of the round tube, placed, is a horizontal circle of radius `3/2`. -/
lemma tangentMap_place_coverPoint (r w t : ℝ) :
    tangentMap (𝓡 3) (𝓡 3) (place c h hδ) (tangentMap ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) RoundTube.tube
        (SolidTorus.coverPoint (SolidTorus.windingCurve 1 0 r t)
          (SolidTorus.windingFraming 0 0 (w : ℂ) t))) =
      spaceFramedPoint (((wideCircle c (h + δ * (tubeHeight r - 1 / 2))).band t).proj)
        ((w * (3 / 8 * (2 / √(r ^ 2 + 2) ^ 3)) * δ) • EuclideanSpace.single 2 1) := by
  have h1 : tangentMap ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) RoundTube.tube
      (SolidTorus.coverPoint (SolidTorus.windingCurve 1 0 r t)
        (SolidTorus.windingFraming 0 0 1 t)) =
      spaceFramedPoint !₂[(coreMap t).1, (coreMap t).2, tubeHeight r]
        !₂[0, 0, 3 / 8 * (2 / √(r ^ 2 + 2) ^ 3)] := by
    rw [← tangentMap_coreTube_coverPoint r t, ← tangentMap_comp_at _
      ((contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp))
      (contMDiff_coreTube.mdifferentiableAt (by simp))]
    rfl
  have h2 : SolidTorus.windingFraming 0 0 (w : ℂ) t =
      w • SolidTorus.windingFraming 0 0 1 t := by
    simp [SolidTorus.windingFraming, SolidTorus.turn]
  rw [← tangentMap_comp_at _ ((contMDiff_place c h hδ).mdifferentiableAt (by simp))
    (RoundTube.contMDiff_tube.mdifferentiableAt (by simp)), h2]
  set g := place c h hδ ∘ RoundTube.tube
  set x := SolidTorus.windingCurve 1 0 r t
  set u := SolidTorus.windingFraming 0 0 1 t
  have hlin : (tangentMap ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) g (SolidTorus.coverPoint x (w • u))).2 =
      w • (tangentMap ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) g (SolidTorus.coverPoint x u)).2 := by
    show mfderiv _ _ g _ (mfderiv 𝓘(ℝ, ℝ × ℂ) _ SolidTorus.cover x (w • u)) = _
    erw [(mfderiv 𝓘(ℝ, ℝ × ℂ) ((𝓡 1).prod 𝓘(ℝ, ℂ)) SolidTorus.cover x).map_smul w u,
      (mfderiv ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) g (SolidTorus.cover x)).map_smul]
    rfl
  have h3 : tangentMap ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) g (SolidTorus.coverPoint x u) =
      spaceFramedPoint (place c h hδ !₂[(coreMap t).1, (coreMap t).2, tubeHeight r])
        (flattening hδ !₂[0, 0, 3 / 8 * (2 / √(r ^ 2 + 2) ^ 3)]) := by
    rw [tangentMap_comp_at _ ((contMDiff_place c h hδ).mdifferentiableAt (by simp))
      (RoundTube.contMDiff_tube.mdifferentiableAt (by simp)), h1]
    refine Bundle.TotalSpace.ext rfl (heq_of_eq ?_)
    show mfderiv (𝓡 3) (𝓡 3) (place c h hδ) _ _ = _
    rw [mfderiv_eq_fderiv, fderiv_place]
    rfl
  refine Bundle.TotalSpace.ext ?_ (heq_of_eq ?_)
  · show (tangentMap ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) g (SolidTorus.coverPoint x u)).proj = _
    rw [h3]
    show place c h hδ _ = _
    ext i
    fin_cases i <;>
      simp [place_apply, spaceFramedPoint, coreMap, holeCentre, Skein.PlanarCircle.circleCurve,
        wideCircle, LoopShape.band, Skein.Closure.vband, Skein.Closure.lift, Skein.Closure.pt,
        Skein.Closure.cn, Skein.Closure.sn] <;> ring
  · refine hlin.trans ?_
    rw [h3]
    show w • flattening hδ !₂[0, 0, _] = _
    ext i
    fin_cases i <;> simp [flattening, spaceFramedPoint]
    ring

/-- The weight which makes the framing of a placed parallel core the unit vertical vector. -/
def weight (δ r : ℝ) : ℝ := (3 / 8 * (2 / √(r ^ 2 + 2) ^ 3) * δ)⁻¹

lemma range_band_wideCircle (h0 : 0 < δ) (r : ℝ) :
    range (fun t => tangentMap (𝓡 3) (𝓡 3) (place c h h0.ne')
      (tangentMap ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) RoundTube.tube
        (SolidTorus.coverPoint (SolidTorus.windingCurve 1 0 r t)
          (SolidTorus.windingFraming 0 0 (weight δ r : ℂ) t)))) =
      Skein.Closure.lift '' (wideCircle c (h + δ * (tubeHeight r - 1 / 2))).curve := by
  rw [← LoopShape.range_band]
  refine congrArg range (funext fun t => ?_)
  rw [tangentMap_place_coverPoint]
  have : weight δ r * (3 / 8 * (2 / √(r ^ 2 + 2) ^ 3)) * δ = 1 := by
    rw [weight]
    field_simp
  rw [this, one_smul]
  rfl

/-- The closed slab of thickness `3δ / 4` about the height `h` in an annulus about the axis. -/
def slab (c h δ : ℝ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {q | 5 / 4 ≤ (q 0 - c) ^ 2 + q 1 ^ 2 ∧ (q 0 - c) ^ 2 + q 1 ^ 2 ≤ 39 / 10 ∧
    |q 2 - h| ≤ 3 / 8 * δ}

/-- The closed tube, placed, lies in the slab. -/
lemma mem_slab_of_mem_tube (h0 : 0 < δ) {p : EuclideanSpace ℝ (Fin 3)}
    (hp : p ∈ closure (range RoundTube.tube)) : place c h h0.ne' p ∈ slab c h δ := by
  rw [RoundTube.closure_range_tube] at hp
  obtain ⟨⟨u, v⟩, hv : ‖v‖ ≤ 1, rfl⟩ := hp
  have hu : (u : ℂ).re ^ 2 + (u : ℂ).im ^ 2 = 1 := by
    rw [sq, sq, ← Complex.normSq_apply, Circle.normSq_coe]
  have hre := abs_le.1 ((Complex.abs_re_le_norm v).trans hv)
  have him := abs_le.1 ((Complex.abs_im_le_norm v).trans hv)
  set e := Real.exp (v.im / 4)
  have he1 : 3 / 4 ≤ e := (show (3 : ℝ) / 4 ≤ v.im / 4 + 1 by linarith).trans
    (Real.add_one_le_exp _)
  have he2 : e ≤ 64 / 49 := by
    refine (Real.exp_le_exp.2 (show v.im / 4 ≤ ((2 : ℕ) : ℝ) * (1 / 8) by norm_num; linarith)).trans
      ?_
    rw [Real.exp_nat_mul]
    refine (pow_le_pow_left₀ (Real.exp_pos _).le
      (Real.exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)) 2).trans (by norm_num)
  have hsq : ∀ a : ℝ, (a + (c - 3) - c) = a - 3 := fun a => by ring
  refine ⟨?_, ?_, ?_⟩
  rotate_right
  · rw [abs_le]
    constructor <;> simp [place_apply, RoundTube.spin] <;> nlinarith
  all_goals
    simp [place_apply, RoundTube.spin, hsq, mul_pow]
    nlinarith

/-- A link missing the slab is the placing of a link away from the round tube. -/
lemma exists_place_eq (h0 : 0 < δ) (Z : FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)))
    (hZ : Disjoint Z.image (slab c h δ)) :
    ∃ rest : FramedLink (𝓡 3) RoundTube.outside, tangentMap (𝓡 3) (𝓡 3) (place c h h0.ne') ''
      (tangentMap (𝓡 3) (𝓡 3) (Subtype.val : RoundTube.outside → EuclideanSpace ℝ (Fin 3)) ''
        rest.support) = Z.support := by
  let g := place c h h0.ne'
  have hg := contMDiff_place c h h0.ne'
  let f : RoundTube.outside → EuclideanSpace ℝ (Fin 3) := g ∘ Subtype.val
  have hf : ContMDiff (𝓡 3) (𝓡 3) ∞ f := hg.comp contMDiff_subtype_val
  have hfi : Injective f := (place_injective c h h0.ne').comp Subtype.val_injective
  have hfd : ∀ x, Bijective (mfderiv (𝓡 3) (𝓡 3) f x) := fun x => by
    rw [mfderiv_comp x (hg.mdifferentiableAt (by simp))
      ((contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp))]
    rw [mfderiv_eq_fderiv, fderiv_place]
    exact (flattening h0.ne').bijective.comp
      (ManifoldOrientation.bijective_differential_val (I := 𝓡 3) _ x)
  obtain ⟨rest, hrest⟩ := FramedLink.exists_map_eq hf hfi hfd Z (fun q hq => by
    set q' := (flattening h0.ne').symm (q - !₂[c - 3, 0, h - δ / 2])
    have hq' : g q' = q := by simp [g, place, q']
    refine ⟨⟨q', fun hc => disjoint_left.1 hZ hq ?_⟩, hq'⟩
    rw [← hq']
    exact mem_slab_of_mem_tube c h h0 hc)
  refine ⟨rest, ?_⟩
  rw [← hrest, FramedLink.support_map, image_image]
  exact image_congr' fun v => (tangentMap_comp_at v (hg.mdifferentiableAt (by simp))
    ((contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp))).symm

/-- The heights of a stack over a slab. -/
def stackHeight (h δ : ℝ) (i : ℕ) : ℝ := h + δ * (tubeHeight i - 1 / 2)

lemma stackHeight_strictMono (h : ℝ) {δ : ℝ} (h0 : 0 < δ) : StrictMono (stackHeight h δ) :=
  fun i i' hii => by
    have := tubeHeight_strictMono (Nat.cast_lt.2 hii)
    show h + _ < h + _
    gcongr

lemma abs_stackHeight_sub_le (h : ℝ) {δ : ℝ} (h0 : 0 < δ) (i : ℕ) :
    |stackHeight h δ i - h| ≤ 3 / 8 * δ := by
  have h2 : (0 : ℝ) < (i : ℝ) ^ 2 + 2 := by positivity
  have hi : |(i : ℝ) / √((i : ℝ) ^ 2 + 2)| ≤ 1 := by
    rw [abs_div, abs_of_pos (Real.sqrt_pos.2 h2), div_le_one (Real.sqrt_pos.2 h2)]
    exact Real.abs_le_sqrt (by linarith)
  rw [show stackHeight h δ i - h = 3 / 8 * δ * ((i : ℝ) / √((i : ℝ) ^ 2 + 2)) by
    simp only [stackHeight, tubeHeight]; ring, abs_mul, abs_of_pos (by positivity : 0 < 3 / 8 * δ)]
  exact mul_le_of_le_one_right (by positivity) hi

end LongitudeColour

open LongitudeColour

variable {genera : List ℕ} (k : Fin genera.length) (j : Fin genera[k])

/-- A point of the slab of a handlebody at distance between one and two from the centre of a hole
lies in the handlebodies. -/
lemma mem_union_of_annulus {p : EuclideanSpace ℝ (Fin 3)}
    (h1 : 1 < (p 0 - holeX k j) ^ 2 + p 1 ^ 2) (h4 : (p 0 - holeX k j) ^ 2 + p 1 ^ 2 < 4)
    (hz : p 2 - 2 * (k : ℝ) ∈ Ioo (0 : ℝ) 1) : p ∈ standardHandlebodyUnion genera := by
  have hj : (j : ℝ) + 1 ≤ (genera[k] : ℝ) := mod_cast j.2
  have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg _
  obtain ⟨hl, hu⟩ := abs_lt_of_sq_lt_sq' (show (p 0 - holeX k j) ^ 2 < 2 ^ 2 by nlinarith)
    zero_le_two
  refine mem_standardHandlebodyUnion.2 ⟨k, ?_, fun i => ?_, hz⟩
  · rw [planeCoord_apply, Complex.norm_eq_sqrt_sq_add_sq]
    refine (Real.sqrt_lt' (by positivity)).2 ?_
    simp [holeX] at *
    nlinarith
  · rw [planeCoord_apply, Complex.norm_eq_sqrt_sq_add_sq]
    refine (Real.lt_sqrt zero_le_one).2 ?_
    simp [holeX] at *
    rcases lt_trichotomy (i : ℕ) (j : ℕ) with hij | hij | hij
    · have : ((i : ℕ) : ℝ) + 1 ≤ (j : ℕ) := mod_cast hij
      nlinarith
    · rw [hij]; linarith
    · have : ((j : ℕ) : ℝ) + 1 ≤ (i : ℕ) := mod_cast hij
      nlinarith

/-- The framed points of a stack of `n` longitudes in a slab. -/
def stackSupport (h δ : ℝ) (n : ℕ) : Set (TangentBundle (𝓡 3) (EuclideanSpace ℝ (Fin 3))) :=
  ⋃ i : Fin n, (longitudeKind k j).support (circleShape k j (stackHeight h δ i))

/-- The slab about the height of a handlebody lies in the handlebodies. -/
lemma slab_subset {h δ : ℝ} (hh : ∀ y : ℝ, |y - h| ≤ 3 / 8 * δ → y - 2 * (k : ℝ) ∈ Ioo (0 : ℝ) 1) :
    slab (holeX k j) h δ ⊆ standardHandlebodyUnion genera := fun _ hq =>
  mem_union_of_annulus k j (by linarith [hq.1]) (by linarith [hq.2.1]) (hh _ hq.2.2)

variable {R : Type*} [CommRing R] {A : Rˣ}

variable (R A) in
/-- The map from skeins of the shell to skeins of space which places the round tube in a slab
beside a link away from it. -/
def placedUnion (c h : ℝ) {δ : ℝ} (hδ : 0 < δ) (rest : FramedLink (𝓡 3) RoundTube.outside) :
    SkeinAlgebra Skein.Torus.orientation R A →ₗ[R] SkeinModule (standardOrientation 3) R A :=
  ((SkeinModule.map R A (contMDiff_place c h hδ.ne') (place_injective c h hδ.ne')
      (isOrientationPreserving_place c h hδ)).comp
    ((SkeinModule.union₂ R A RoundTube.contMDiff_tube RoundTube.tube_injective
      RoundTube.isOrientationPreserving_tube contMDiff_subtype_val Subtype.val_injective
      (ManifoldOrientation.isOrientationPreserving_restrict (standardOrientation 3)
        RoundTube.outside) RoundTube.disjoint_range_tube_outside).flip
      (SkeinModule.mk _ R A rest))).comp (LensSpace.shellMap R A)

variable {k j} in
/-- A stack of longitudes in a slab beside a link is the image of parallel cores of the round
tube beside a link away from it. -/
lemma mk_stack_eq {h δ : ℝ} (hδ : 0 < δ) {n : ℕ}
    (Z U : FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)))
    (hslab : Disjoint Z.image (slab (holeX k j) h δ))
    (rest : FramedLink (𝓡 3) RoundTube.outside)
    (hrest : tangentMap (𝓡 3) (𝓡 3) (place (holeX k j) h hδ.ne') '' (tangentMap (𝓡 3) (𝓡 3)
      (Subtype.val : RoundTube.outside → EuclideanSpace ℝ (Fin 3)) '' rest.support) = Z.support)
    (hU : U.support = stackSupport k j h δ n ∪ Z.support) :
    SkeinModule.mk (standardOrientation 3) R A U =
      placedUnion R A (holeX k j) h hδ rest (Skein.Torus.threaded A 1 0 ^ n) := by
  simp only [placedUnion, LinearMap.comp_apply, LinearMap.flip_apply]
  have hr : StrictMono fun i : Fin n => ((i : ℕ) : ℝ) := fun i i' e => by simpa using e
  have hw : ∀ i : Fin n, (weight δ ((i : ℕ) : ℝ) : ℂ) ≠ 0 := fun i => by
    rw [Ne, Complex.ofReal_eq_zero, weight, inv_eq_zero]; positivity
  rw [SolidTorus.shellMap_pow, ← SolidTorus.mk_parallel R A 0 hr hw, SkeinModule.union₂_mk,
    SkeinModule.map_mk]
  -- narrow circles widen
  let c : ℝ := holeX k j
  let S : Fin n → LoopShape := fun i => circleShape k j (stackHeight h δ i)
  let W : Fin n → LoopShape := fun i => wideCircle (holeX k j) (stackHeight h δ i)
  have hblend : ∀ (s : ℝ) (i : Fin n), ∀ p ∈ ((S i).blend (W i) s).curve,
      5 / 4 ≤ (p 0 - c) ^ 2 + p 1 ^ 2 ∧ (p 0 - c) ^ 2 + p 1 ^ 2 ≤ 39 / 10 ∧
        p 2 = stackHeight h δ i := by
    intro s i p hp
    obtain ⟨a, b, hab, p0, p1, p2⟩ := hp
    set χ := Real.smoothTransition s
    have χ0 := Real.smoothTransition.nonneg s
    have χ1 := Real.smoothTransition.le_one s
    set ρ := (1 - χ) * (5 / 4) + χ * (3 / 2)
    have e0 : p 0 - c = ρ * a := by
      rw [p0]; simp only [LoopShape.blend, S, W, circleShape, wideCircle, ρ, c, χ]; ring
    have e1 : p 1 = ρ * b := by
      rw [p1]; simp only [LoopShape.blend, S, W, circleShape, wideCircle, ρ, χ]; ring
    have e2 : (p 0 - c) ^ 2 + p 1 ^ 2 = ρ ^ 2 := by
      rw [e0, e1]; linear_combination ρ ^ 2 * hab
    have l1 : 5 / 4 ≤ ρ := by simp only [ρ]; nlinarith
    have l2 : ρ ≤ 3 / 2 := by simp only [ρ]; nlinarith
    refine ⟨by rw [e2]; nlinarith, by rw [e2]; nlinarith, ?_⟩
    rw [p2]; simp only [LoopShape.blend, S, W, circleShape, wideCircle]; ring
  have hsep : ∀ s, LoopShape.IsSeparated fun i => (S i).blend (W i) s := fun s i i' hii =>
    disjoint_left.2 fun p hp hp' => hii (Fin.ext ((stackHeight_strictMono h hδ).injective
      ((hblend s i p hp).2.2.symm.trans (hblend s i' p hp').2.2)))
  have hfam := LoopShape.isSmoothFamily_blend hsep
  have hmemb : ∀ s, (hfam.member s).image = ⋃ i, ((S i).blend (W i) s).curve := fun s => by
    rw [FramedLink.image_eq_iUnion]
    exact iUnion_congr fun i => LoopShape.range_proj_band ((S i).blend (W i) s)
  have hd : ∀ s, Disjoint (hfam.member s).image Z.image := fun s => by
    rw [hmemb, disjoint_iUnion_left]
    exact fun i => disjoint_left.2 fun p hp hZ => by
      obtain ⟨b1, b2, b3⟩ := hblend s i p hp
      exact disjoint_left.1 hslab hZ ⟨b1, b2, by rw [b3]; exact abs_stackHeight_sub_le h hδ i⟩
  have hiso := hfam.isIsotopic_union Z hd
  have hsupp : ∀ s, (hfam.member s).support =
      ⋃ i : Fin n, Skein.Closure.lift '' ((S i).blend (W i) s).curve := fun s =>
    iUnion_congr fun i => LoopShape.range_band ((S i).blend (W i) s)
  refine SkeinModule.mk_eq_mk_of_isIsotopic ((FramedLink.isIsotopic_of_support_eq ?_).trans _ _ _
    (hiso.trans _ _ _ (FramedLink.isIsotopic_of_support_eq ?_)))
  · rw [hU, stackSupport, FramedLink.support_union, hsupp]
    congr 1
    refine iUnion_congr fun i => ?_
    rw [LoopShape.blend_zero]
    show tangentMap (𝓡 3) (𝓡 3) id '' _ = _
    rw [tangentMap_id, image_id]
  · rw [FramedLink.support_union, FramedLink.support_map, FramedLink.support_union,
      FramedLink.support_map, FramedLink.support_map, image_union, hsupp]
    congr 1
    · rw [SolidTorus.support_coverLink, image_iUnion, image_iUnion]
      refine iUnion_congr fun i => ?_
      rw [LoopShape.blend_one, ← range_comp, ← range_comp]
      exact (range_band_wideCircle c h hδ ((i : ℕ) : ℝ)).symm
    · rw [hrest]

variable {k j} in
/-- A linear map which sends each stack of longitudes over a link to the stack beside another
link sends a polynomial in an operator adding a longitude, at the vector of the link, to that
polynomial of the placed core beside the other link. -/
lemma map_aeval_apply_vector {T : Module.End R (bhmvStateSpace R A genera)}
    (hT : (longitudeKind k j).Adds T) {h δ : ℝ} (hδ : 0 < δ)
    (hh : ∀ y : ℝ, |y - h| ≤ 3 / 8 * δ → y - 2 * (k : ℝ) ∈ Ioo (0 : ℝ) 1)
    {K : FramedLink (𝓡 3) (standardHandlebodyUnion genera)}
    (hK : ∀ q ∈ (inSpace K).image, q 2 - 2 * (k : ℝ) ∈ Ioo (0 : ℝ) 1 → q 2 < h - 3 / 8 * δ)
    {Z : FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3))} (hZ : Disjoint Z.image (slab (holeX k j) h δ))
    {rest : FramedLink (𝓡 3) RoundTube.outside}
    (hrest : tangentMap (𝓡 3) (𝓡 3) (place (holeX k j) h hδ.ne') '' (tangentMap (𝓡 3) (𝓡 3)
      (Subtype.val : RoundTube.outside → EuclideanSpace ℝ (Fin 3)) '' rest.support) = Z.support)
    {f : bhmvStateSpace R A genera →ₗ[R] SkeinModule (standardOrientation 3) R A}
    (hf : ∀ (n : ℕ) (L : FramedLink (𝓡 3) (standardHandlebodyUnion genera)),
      (inSpace L).support = stackSupport k j h δ n ∪ (inSpace K).support →
        ∃ U : FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)),
          U.support = stackSupport k j h δ n ∪ Z.support ∧
            f (bhmvStateSpace.vector R A L) = SkeinModule.mk _ R A U)
    (P : R[X]) :
    f (aeval T P (bhmvStateSpace.vector R A K)) =
      placedUnion R A (holeX k j) h hδ rest (aeval (Skein.Torus.threaded A 1 0) P) := by
  have hH := abs_stackHeight_sub_le h hδ
  let S : ∀ n, Fin n → LoopShape := fun n i => circleShape k j (stackHeight h δ i)
  have hstack := fun n => hT.exists_apply_pow n (S n) K
    (fun i => ⟨_, hh _ (hH i), rfl⟩)
    (fun i x hx hx' => (hK x hx hx').trans_le
      (show h - 3 / 8 * δ ≤ stackHeight h δ i by linarith [(abs_le.1 (hH i)).1]))
    (fun i i' hii x hx _ => by
      obtain ⟨p, ⟨a, b, -, -, -, p2⟩, rfl⟩ := hx
      show (p : EuclideanSpace ℝ (Fin 3)) 2 < _
      rw [p2]
      exact stackHeight_strictMono h hδ hii)
  have key : ∀ n : ℕ, f ((T ^ n) (bhmvStateSpace.vector R A K)) =
      placedUnion R A (holeX k j) h hδ rest (Skein.Torus.threaded A 1 0 ^ n) := fun n => by
    obtain ⟨L, hL, hTL⟩ := hstack n
    obtain ⟨U, hU, hfU⟩ := hf n L hL
    rw [hTL, hfU]
    exact mk_stack_eq hδ Z U hZ rest hrest hU
  clear hstack hf
  induction P using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, LinearMap.add_apply, hp, hq]
  | monomial n a =>
    rw [aeval_monomial, aeval_monomial, ← Algebra.smul_def, ← Algebra.smul_def,
      LinearMap.smul_apply, map_smul, map_smul, key]

variable {k j} in
/-- A polynomial in an operator adding a longitude has zero pairings as soon as that polynomial
of the core of the round tube has value zero beside everything. -/
lemma aeval_apply_vector_eq_zero {T : Module.End R (bhmvStateSpace R A genera)}
    (hT : (longitudeKind k j).Adds T) (hspace : SpanSpace R A) (P : R[X])
    (hP : ∀ ε : SkeinModule (standardOrientation 3) R A →ₗ[R] R,
      ε (SkeinModule.mk _ R A (FramedLink.emptyLink _ _)) = 1 →
      ∀ x, ε (SkeinModule.union₂ R A RoundTube.contMDiff_tube RoundTube.tube_injective
        RoundTube.isOrientationPreserving_tube contMDiff_subtype_val Subtype.val_injective
        (ManifoldOrientation.isOrientationPreserving_restrict (standardOrientation 3)
          RoundTube.outside) RoundTube.disjoint_range_tube_outside
        (LensSpace.shellMap R A (aeval (Skein.Torus.threaded A 1 0) P)) x) = 0)
    (K : FramedLink (𝓡 3) (standardHandlebodyUnion genera)) :
    aeval T P (bhmvStateSpace.vector R A K) = 0 := by
  obtain ⟨δ, hδ, hδ2, hmargin⟩ := exists_margin k j (FramedLink.isCompact_image (inSpace K))
    (image_inSpace_subset K)
  set h : ℝ := 2 * (k : ℝ) + 1 - δ / 2 with hh
  set c : ℝ := holeX k j
  have hz : ∀ y : ℝ, |y - h| ≤ 3 / 8 * δ → y - 2 * (k : ℝ) ∈ Ioo (0 : ℝ) 1 := fun y hy => by
    obtain ⟨h1, h2⟩ := abs_le.1 hy
    constructor <;> linarith
  have hKlow : ∀ q ∈ (inSpace K).image, q 2 - 2 * (k : ℝ) ∈ Ioo (0 : ℝ) 1 →
      q 2 < h - 3 / 8 * δ := fun q hq hq' => by
    linarith [(hmargin q hq hq').1.2]
  refine Submodule.Quotient.mk_surjective _ (aeval T P (bhmvStateSpace.vector R A K)) |>.elim
    fun z hzP => ?_
  rw [← hzP, Submodule.Quotient.mk_eq_zero]
  refine mem_pairingRadical.2 fun X hX => ?_
  have hXU : Disjoint X.image
      (standardHandlebodyUnion genera : Set (EuclideanSpace ℝ (Fin 3))) := by
    simpa using hX
  let pair := outerPairing R A X hXU
  have hpz : pair (aeval T P (bhmvStateSpace.vector R A K)) = SkeinModule.unionMap R A
      (contMDiff_subtype_val (I := 𝓡 3) (U := standardHandlebodyUnion genera))
      Subtype.val_injective (isOrientationPreserving_standardHandlebodyOrientation genera) X hX
      z := by
    rw [← hzP]; rfl
  rw [← hpz]
  have hKX : Disjoint (inSpace K).image X.image :=
    (hXU.mono_right (image_inSpace_subset K)).symm
  let Z := (inSpace K).union X hKX
  have hslab : Disjoint Z.image (slab c h δ) := by
    rw [FramedLink.image_union, disjoint_union_left]
    refine ⟨disjoint_left.2 fun q hq hq' => ?_, hXU.mono_right (slab_subset k j hz)⟩
    linarith [hKlow q hq (hz _ hq'.2.2), (abs_le.1 hq'.2.2).1]
  obtain ⟨rest, hrest⟩ := exists_place_eq c h hδ Z hslab
  let g := place c h hδ.ne'
  have hg := contMDiff_place c h hδ.ne'
  have hgo := isOrientationPreserving_place c h hδ
  let B := placedUnion R A c h hδ rest
  have hB : pair (aeval T P (bhmvStateSpace.vector R A K)) =
      B (aeval (Skein.Torus.threaded A 1 0) P) := by
    refine map_aeval_apply_vector hT hδ hz hKlow hslab hrest (fun n L hL => ?_) P
    have hd : Disjoint (inSpace L).image X.image :=
      (hXU.mono_right (image_inSpace_subset L)).symm
    refine ⟨(inSpace L).union X hd, ?_, by rw [outerPairing_vector, Skein.joinClass_eq R A hd]⟩
    rw [FramedLink.support_union, hL, FramedLink.support_union, union_assoc]
  obtain ⟨t, ht⟩ : ∃ t : R, pair (aeval T P (bhmvStateSpace.vector R A K)) =
      t • SkeinModule.mk (standardOrientation 3) R A (FramedLink.emptyLink _ _) := by
    generalize pair (aeval T P (bhmvStateSpace.vector R A K)) = y
    induction y using SkeinModule.induction_on with
    | h0 => exact ⟨0, (zero_smul _ _).symm⟩
    | hmk a M => obtain ⟨t, ht⟩ := hspace M; exact ⟨a * t, by rw [ht, smul_smul]⟩
    | hadd a b ha hb =>
      obtain ⟨s, rfl⟩ := ha
      obtain ⟨t, rfl⟩ := hb
      exact ⟨s + t, (add_smul _ _ _).symm⟩
  have hval : Skein.SpaceBracket.spaceBracket A (pair (aeval T P (bhmvStateSpace.vector R A K))) =
      0 := by
    rw [hB]
    refine hP ((Skein.SpaceBracket.spaceBracket A).comp
      (SkeinModule.map R A hg (place_injective c h hδ.ne') hgo)) ?_ (SkeinModule.mk _ R A rest)
    rw [LinearMap.comp_apply, SkeinModule.map_mk]
    refine (congrArg _ (SkeinModule.mk_eq_mk_of_isIsotopic (FramedLink.isIsotopic_of_support_eq
      ?_))).trans (Skein.SpaceBracket.spaceBracket_empty A)
    rw [FramedLink.support_map,
      show (FramedLink.emptyLink (𝓡 3) (EuclideanSpace ℝ (Fin 3))).support = ∅ from
        iUnion_eq_empty.2 fun i => i.elim0, image_empty]
  rw [ht, map_smul, Skein.SpaceBracket.spaceBracket_empty, smul_eq_mul, mul_one] at hval
  rw [ht, hval, zero_smul]

variable {k j} in
/-- At a `2(2m + 3)`-th root of unity at which `A² - A⁻²` is regular the colour `2m + 1` of an
operator adding a longitude is the identity. -/
theorem aeval_longitude_chebyshevS {T : Module.End R (bhmvStateSpace R A genera)}
    (hT : (longitudeKind k j).Adds T)
    (hreg : ∀ x : R, (((A ^ (2 : ℤ) : Rˣ) : R) - ((A ^ (-2 : ℤ) : Rˣ) : R)) * x = 0 → x = 0)
    {m : ℕ} (hA : A ^ (2 * (2 * m + 3)) = 1) :
    aeval T (Chebyshev.S R (2 * m + 1 : ℕ)) = 1 := by
  have hspan : Submodule.span R (insert (1 : SkeinAlgebra Skein.Torus.orientation R A)
      (range fun v : ℤ × ℤ => Skein.Torus.threaded A v.1 v.2)) = ⊤ := by
    refine top_le_iff.1 ((Skein.Torus.top_le_span_threadedFamily A).trans (Submodule.span_mono ?_))
    rintro _ ⟨_ | v, rfl⟩
    exacts [mem_insert _ _, mem_insert_of_mem _ ⟨v.1, rfl⟩]
  have hvec := aeval_apply_vector_eq_zero hT (spanSpace R A) (Chebyshev.S R (2 * m + 1 : ℕ) - 1)
    fun ε hε => RoundTube.colour_union_eq_vacuum hspan ε hε hreg hA
  refine LinearMap.ext fun v => ?_
  induction v using Submodule.Quotient.induction_on with | H z => ?_
  induction z using SkeinModule.induction_on with
  | h0 => simp
  | hadd x y hx hy => rw [Submodule.Quotient.mk_add, map_add, map_add, hx, hy]
  | hmk a K =>
    have e := hvec K
    rw [map_sub, map_one, LinearMap.sub_apply, sub_eq_zero] at e
    rw [Submodule.Quotient.mk_smul, map_smul, map_smul]
    exact congrArg (a • ·) e

variable {k j} in
/-- For odd `p` the colour `p - 2` of an operator adding a longitude is the identity at a
primitive `2p`-th root of unity. -/
theorem aeval_longitude_eq_one {𝕜 : Type*} [Field 𝕜] {A : 𝕜ˣ} {p : ℕ} (hodd : Odd p) (hp : 3 ≤ p)
    (hA : IsPrimitiveRoot (A : 𝕜) (2 * p)) {T : Module.End 𝕜 (bhmvStateSpace 𝕜 A genera)}
    (hT : (longitudeKind k j).Adds T) :
    aeval T (Chebyshev.S 𝕜 ((p : ℤ) - 2)) = 1 := by
  obtain ⟨m, rfl⟩ : ∃ m, p = 2 * m + 3 := by
    obtain ⟨l, rfl⟩ := hodd
    exact ⟨l - 1, by omega⟩
  rw [show ((2 * m + 3 : ℕ) : ℤ) - 2 = ((2 * m + 1 : ℕ) : ℤ) by push_cast; ring]
  have hpow : A ^ (2 * (2 * m + 3)) = 1 := Units.ext (by simpa using hA.pow_eq_one)
  refine aeval_longitude_chebyshevS hT (fun x hx => (mul_eq_zero.1 hx).resolve_left fun h => ?_)
    hpow
  refine hA.pow_ne_one_of_pos_of_lt (show 4 ≠ 0 by norm_num) (by omega) ?_
  have h2 : A ^ (2 : ℤ) = A ^ (-2 : ℤ) := Units.ext (sub_eq_zero.1 h)
  have h4 : A ^ 4 = 1 := by
    calc A ^ 4 = A ^ (2 : ℤ) * A ^ (2 : ℤ) := by rw [← zpow_add]; rfl
      _ = 1 := by nth_rw 2 [h2]; rw [← zpow_add, add_neg_cancel, zpow_zero]
  simpa using congrArg Units.val h4

end Canon.BHMVPlanar
