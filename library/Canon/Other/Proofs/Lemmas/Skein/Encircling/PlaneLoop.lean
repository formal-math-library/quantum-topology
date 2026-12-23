import Canon.Other.Proofs.Lemmas.Skein.Encircling.Stack
import Canon.Other.Proofs.Lemmas.Skein.Homotopy.FramingScale
import Canon.Other.Proofs.Lemmas.Skein.Torus.Squash
import Canon.Other.Proofs.Lemmas.Skein.UnionIsotopy
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# A large circle of an immersed plane shrinks onto the loop round a box

A box meets an injectively immersed plane in its slice at the level `0`, read in exponential
coordinates of the plane. A large round circle of the plane beside a link that meets the plane only
in this slice, in straight lines of the box, is isotopic to the loop round them: the circle is
moved by maps of the plane that are close to multiples of the identity.

## Main results

* `Canon.Skein.Encircling.exists_isIsotopic_meridianSet`
-/

noncomputable section

open Set Function Bundle Complex
open scoped Manifold ContDiff Real

namespace Canon.Skein.Encircling

open LineKink (Space framed)
open Torus (squash)

/-- The exponential of the plane is `δ` times the identity up to a small Lipschitz error. -/
lemma norm_exp_sub_exp_sub_le {δ r : ℝ} (hδ : 0 ≤ δ) (h : δ * r ≤ 1) {a b : ℂ} (ha : ‖a‖ ≤ r)
    (hb : ‖b‖ ≤ r) :
    ‖exp (δ * a) - exp (δ * b) - δ * (a - b)‖ ≤ 2 * δ ^ 2 * r * ‖a - b‖ := by
  have hd : ∀ u, HasDerivAt (fun u : ℂ => exp (δ * u) - δ * u)
      (exp (δ * u) * (δ * 1) - δ * 1) u := fun u =>
    ((hasDerivAt_id u).const_mul (δ : ℂ)).cexp.sub ((hasDerivAt_id u).const_mul (δ : ℂ))
  have := (convex_closedBall (0 : ℂ) r).norm_image_sub_le_of_norm_hasDerivWithin_le
    (C := 2 * δ ^ 2 * r) (fun u _ => (hd u).hasDerivWithinAt)
    (fun u hu => ?_) (mem_closedBall_zero_iff.2 hb) (mem_closedBall_zero_iff.2 ha)
  · rwa [show exp (δ * a) - exp (δ * b) - δ * (a - b) =
      exp (δ * a) - δ * a - (exp (δ * b) - δ * b) by ring]
  have hu : ‖u‖ ≤ r := mem_closedBall_zero_iff.1 hu
  have h1 : ‖(δ : ℂ) * u‖ ≤ δ * r := by
    rw [norm_mul, norm_real, Real.norm_of_nonneg hδ]
    exact mul_le_mul_of_nonneg_left hu hδ
  rw [mul_one, ← sub_one_mul, norm_mul, norm_real, Real.norm_of_nonneg hδ]
  calc _ ≤ 2 * ‖(δ : ℂ) * u‖ * δ :=
        mul_le_mul_of_nonneg_right (norm_exp_sub_one_le (h1.trans h)) hδ
    _ ≤ 2 * (δ * r) * δ := by gcongr
    _ = _ := by ring

/-- The blend between a large multiple of the identity and the exponential. -/
def planeBlend (δ s : ℝ) (v : ℂ) : ℂ := (1 - s : ℝ) * (4 * v) + s * exp (δ * v)

/-- The two coordinates squashed onto bounded intervals. -/
def planeSquash (v : ℂ) : ℂ := squash v.re + squash v.im * I

lemma contDiff_planeSquash : ContDiff ℝ ∞ planeSquash :=
  (ofRealCLM.contDiff.comp (Torus.contDiff_squash.comp reCLM.contDiff)).add
    ((ofRealCLM.contDiff.comp (Torus.contDiff_squash.comp imCLM.contDiff)).mul contDiff_const)

lemma norm_planeSquash_le (v : ℂ) : ‖planeSquash v‖ ≤ 6 := by
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_I, mul_one, norm_real, norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
  linarith [Torus.squash_abs_lt v.re, Torus.squash_abs_lt v.im]

lemma injective_planeSquash : Injective planeSquash := fun a b h =>
  Complex.ext (Torus.squash_injective (by simpa [planeSquash] using congrArg re h))
    (Torus.squash_injective (by simpa [planeSquash] using congrArg im h))

lemma fderiv_planeSquash_apply {v : ℂ} (w : ℂ) :
    fderiv ℝ planeSquash v w = deriv squash v.re * w.re + deriv squash v.im * w.im * I := by
  have hs : ∀ x, HasDerivAt squash (deriv squash x) x := fun x =>
    (Torus.contDiff_squash.differentiable (by simp) x).hasDerivAt
  have h : HasFDerivAt planeSquash _ v :=
    (ofRealCLM.hasFDerivAt.comp v ((hs v.re).hasFDerivAt.comp v reCLM.hasFDerivAt)).add
      ((ofRealCLM.hasFDerivAt.comp v ((hs v.im).hasFDerivAt.comp v imCLM.hasFDerivAt)).mul_const I)
  rw [h.fderiv]
  simp
  ring

lemma injective_fderiv_planeSquash (v : ℂ) : Injective (fderiv ℝ planeSquash v) := fun a b h => by
  rw [fderiv_planeSquash_apply, fderiv_planeSquash_apply] at h
  refine Complex.ext ?_ ?_
  · exact mul_left_cancel₀ (Torus.deriv_squash_pos v.re).ne' (by simpa using congrArg re h)
  · exact mul_left_cancel₀ (Torus.deriv_squash_pos v.im).ne' (by simpa using congrArg im h)

variable {δ : ℝ}

lemma injOn_planeBlend (hδ : 0 < δ) (hδ' : δ ≤ 1 / 16) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    InjOn (planeBlend δ s) {v | ‖v‖ ≤ 6} := by
  intro a ha b hb h
  by_contra hne
  have hpos : 0 < ‖a - b‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
  have key : (((1 - s) * 4 + s * δ : ℝ) : ℂ) * (a - b) =
      -((s : ℂ) * (exp (δ * a) - exp (δ * b) - δ * (a - b))) := by
    simp only [planeBlend] at h
    push_cast at h ⊢
    linear_combination h
  have h1 := congrArg norm key
  rw [norm_neg, norm_mul, norm_mul, norm_real, norm_real, Real.norm_of_nonneg hs.1,
    Real.norm_of_nonneg (by nlinarith [hs.1, hs.2])] at h1
  have h2 := mul_le_mul_of_nonneg_left
    (norm_exp_sub_exp_sub_le hδ.le (by linarith) ha hb) hs.1
  have h3 : s * (2 * δ ^ 2 * 6) < (1 - s) * 4 + s * δ := by
    rcases hs.1.eq_or_lt with h0 | h0
    · rw [← h0]; norm_num
    · nlinarith [hs.2, mul_pos h0 hδ]
  nlinarith

lemma hasFDerivAt_planeBlend (s : ℝ) (v : ℂ) :
    HasFDerivAt (planeBlend δ s)
      (((1 - s : ℝ) * 4 + s * (exp (δ * v) * δ) : ℂ) • (1 : ℂ →L[ℝ] ℂ)) v := by
  have h : HasDerivAt (planeBlend δ s) (((1 - s : ℝ) : ℂ) * 4 + s * (exp (δ * v) * δ)) v := by
    show HasDerivAt (fun u => ((1 - s : ℝ) : ℂ) * (4 * u) + s * exp (δ * u)) _ v
    simpa [Pi.add_def] using
      (((hasDerivAt_id v).const_mul (4 : ℂ)).const_mul ((1 - s : ℝ) : ℂ)).add
        (((hasDerivAt_id v).const_mul (δ : ℂ)).cexp.const_mul (s : ℂ))
  exact h.complexToReal_fderiv

lemma derivCoeff_ne_zero (hδ : 0 < δ) (hδ' : δ ≤ 1 / 16) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) {v : ℂ}
    (hv : ‖v‖ ≤ 6) : ((1 - s : ℝ) : ℂ) * 4 + s * (exp (δ * v) * δ) ≠ 0 := fun h => by
  have h1 : ‖exp ((δ : ℂ) * v) - 1‖ ≤ 3 / 4 := by
    have : ‖(δ : ℂ) * v‖ ≤ 3 / 8 := by
      rw [norm_mul, norm_real, Real.norm_of_nonneg hδ.le]; nlinarith
    exact (norm_exp_sub_one_le (by linarith)).trans (by linarith)
  have h2 := (abs_le.1 ((abs_re_le_norm _).trans h1)).1
  have h3 := congrArg re h
  simp at h2 h3
  rcases hs.1.eq_or_lt with h0 | h0
  · rw [← h0] at h3; norm_num at h3
  · nlinarith [mul_pos h0 hδ, hs.2]

/-- The blends keep the circle of radius `3/4` off the places of the lines. -/
lemma planeBlend_ne (hδ : 0 < δ) (hδ' : δ ≤ 1 / 16) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) {v : ℂ}
    (hv : ‖v‖ = 3 / 4) {x : ℝ} (hx : |x| ≤ 1 / 2) :
    planeBlend δ s v ≠ exp (δ * (x * I)) := fun h => by
  set a : ℂ := x * I
  have ha : ‖a‖ = |x| := by simp [a]
  have he : ‖exp ((δ : ℂ) * a)‖ = 1 := by simp [a, norm_exp]
  have hsq : v.re * v.re + v.im * v.im = 9 / 16 := by
    have := Complex.sq_norm v
    rw [hv, normSq_apply] at this
    linarith
  have key : ((1 - s : ℝ) : ℂ) * (4 * v - exp (δ * a)) = s * (δ * (a - v)) +
      s * (exp (δ * a) - exp (δ * v) - δ * (a - v)) := by
    simp only [planeBlend] at h
    push_cast at h ⊢
    linear_combination h
  have herr : ‖exp ((δ : ℂ) * a) - exp (δ * v) - δ * (a - v)‖ ≤ 2 * δ ^ 2 * (3 / 4) * (5 / 4) :=
    (norm_exp_sub_exp_sub_le hδ.le (by linarith) (by linarith) hv.le).trans
      (mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (by linarith)) (by positivity))
  set e := exp ((δ : ℂ) * a) - exp (δ * v) - δ * (a - v)
  set w := exp ((δ : ℂ) * a)
  have bound : ∀ z : ℂ, |z.re * v.re + z.im * v.im| ≤ ‖z‖ * (3 / 4) := fun z => by
    rw [show z.re * v.re + z.im * v.im = (z * (starRingEnd ℂ) v).re by simp]
    exact (abs_re_le_norm _).trans_eq (by rw [norm_mul, norm_conj, hv])
  have b1 := bound w
  rw [he] at b1
  have b2 := (bound e).trans (mul_le_mul_of_nonneg_right herr (by norm_num))
  have b3 := (bound a).trans (mul_le_mul_of_nonneg_right (ha.le.trans hx) (by norm_num))
  have k0 := congrArg re key
  have k1 := congrArg im key
  simp at k0 k1
  have k : (1 - s) * (4 * (9 / 16) - (w.re * v.re + w.im * v.im)) =
      s * (δ * ((a.re * v.re + a.im * v.im) - 9 / 16)) +
        s * (e.re * v.re + e.im * v.im) := by
    linear_combination v.re * k0 + v.im * k1 + (-4 * (1 - s) - s * δ) * hsq
  rw [abs_le] at b1 b2 b3
  have hlhs : (1 - s) * (3 / 2) ≤ (1 - s) * (4 * (9 / 16) - (w.re * v.re + w.im * v.im)) :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith [hs.2])
  rcases hs.1.eq_or_lt with h0 | h0
  · rw [← h0] at k hlhs; linarith
  · have : δ * ((a.re * v.re + a.im * v.im) - 9 / 16) + (e.re * v.re + e.im * v.im) < 0 := by
      nlinarith [mul_pos hδ hδ]
    nlinarith [mul_neg_of_pos_of_neg h0 this, hs.2]

/-- The point at the parameter `t` of the standard circle, as a unit number. -/
def circleUnit (t : ℝ) : ℂ := I * exp (2 * π * t * I)

lemma circleUnit_eq (t : ℝ) :
    circleUnit t = (-Real.sin (2 * π * t) : ℝ) + Real.cos (2 * π * t) * I := by
  rw [circleUnit, show (2 * π * t * I : ℂ) = ((2 * π * t : ℝ) : ℂ) * I by push_cast; ring,
    exp_mul_I, ← ofReal_cos, ← ofReal_sin]
  generalize Real.sin (2 * π * t) = a
  generalize Real.cos (2 * π * t) = b
  linear_combination (a : ℂ) * I_sq + (ofReal_neg a).symm

lemma norm_circleUnit (t : ℝ) : ‖circleUnit t‖ = 1 := by simp [circleUnit, norm_exp]

lemma hasDerivAt_circleUnit (t : ℝ) :
    HasDerivAt circleUnit (2 * π * I * circleUnit t) t := by
  refine (((((Complex.ofRealCLM.hasDerivAt (x := t)).const_mul (2 * π : ℂ)).mul_const I).cexp
    ).const_mul I).congr_deriv ?_
  simp [circleUnit]
  ring

/-- The circle of radius `3/4` of the plane, framed radially, as a knot of the plane. -/
def planeCircle : FramedLink 𝓘(ℝ, ℂ) ℂ where
  numComponents := 1
  band _ t := ⟨(3 / 4 : ℝ) * circleUnit t, circleUnit t⟩
  isFramedLinkBand := by
    have hu : ContDiff ℝ ∞ circleUnit :=
      contDiff_const.mul (((contDiff_const.mul ofRealCLM.contDiff).mul contDiff_const).cexp)
    refine ⟨fun _ => (contMDiff_tangentBundleModelSpaceHomeomorph_symm (I := 𝓘(ℝ, ℂ))
      (n := ∞)).comp ((contDiff_const.mul hu).prodMk hu).contMDiff, fun _ t => ?_,
      fun i j a b h => ⟨Subsingleton.elim i j, ?_⟩, fun _ t => ?_⟩
    · have : circleUnit (t + 1) = circleUnit t := by
        simp only [circleUnit]
        rw [show (2 * π * ((t + 1 : ℝ) : ℂ) * I) = 2 * π * t * I + 2 * π * I by push_cast; ring,
          exp_periodic]
      exact congrArg (fun u : ℂ => (⟨(3 / 4 : ℝ) * u, u⟩ : TangentBundle 𝓘(ℝ, ℂ) ℂ)) this
    · obtain ⟨k, hk⟩ := exp_eq_exp_iff_exists_int.1 (mul_left_cancel₀ I_ne_zero
        (mul_left_cancel₀ (ofReal_ne_zero.2 (by norm_num)) h.symm))
      refine ⟨k, ofReal_injective (mul_left_cancel₀
        (by simp [Real.pi_ne_zero] : (2 * π * I : ℂ) ≠ 0) ?_)⟩
      push_cast
      linear_combination hk
    · have hv : @Eq ℂ (curveVelocity 𝓘(ℝ, ℂ) (fun u => ((3 / 4 : ℝ) : ℂ) * circleUnit u) t)
          (((3 / 4 : ℝ) : ℂ) * (2 * π * I * circleUnit t)) := by
        rw [curveVelocity, mfderiv_eq_fderiv]
        exact (fderiv_apply_one_eq_deriv (𝕜 := ℝ)).trans
          ((hasDerivAt_circleUnit t).const_mul ((3 / 4 : ℝ) : ℂ)).deriv
      show LinearIndependent ℝ (M := ℂ)
        ![curveVelocity 𝓘(ℝ, ℂ) (fun u => ((3 / 4 : ℝ) : ℂ) * circleUnit u) t, circleUnit t]
      refine (congrArg (fun z : ℂ => LinearIndependent ℝ ![z, circleUnit t]) hv).mpr ?_
      rw [LinearIndependent.pair_iff]
      intro a b hab
      have h0 : circleUnit t ≠ 0 := norm_ne_zero_iff.1 (by rw [norm_circleUnit]; norm_num)
      rw [real_smul, real_smul,
        show (a : ℂ) * (((3 / 4 : ℝ) : ℂ) * (2 * π * I * circleUnit t)) + b * circleUnit t =
          ((b : ℂ) + (a * (3 / 4) * (2 * π) : ℝ) * I) * circleUnit t by push_cast; ring] at hab
      have h1 := (mul_eq_zero.1 hab).resolve_right h0
      have h2 := congrArg im h1
      have h3 := congrArg re h1
      simp [Real.pi_ne_zero] at h2 h3
      exact ⟨h2, h3⟩

lemma support_planeCircle :
    planeCircle.support = range fun t : ℝ =>
      (⟨((3 / 4 : ℝ) : ℂ) * circleUnit t, circleUnit t⟩ : TangentBundle 𝓘(ℝ, ℂ) ℂ) :=
  subset_antisymm (iUnion_subset fun _ => Subset.rfl)
    (subset_iUnion (fun i : Fin planeCircle.numComponents => range (planeCircle.band i))
      ⟨0, Nat.one_pos⟩)

/-- The slice at the level `0` of a cube as a part of the plane. -/
def sliceMap : ℂ →L[ℝ] Space :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => !₂[v.im, 0, v.re]
      map_add' := fun a b => by ext i; fin_cases i <;> simp
      map_smul' := fun a b => by ext i; fin_cases i <;> simp }

lemma sliceMap_apply (v : ℂ) : sliceMap v = !₂[v.im, 0, v.re] := rfl

lemma sliceMap_circleUnit (r t : ℝ) :
    sliceMap ((r : ℂ) * circleUnit t) = circlePt r (2 * π * t) := by
  rw [circleUnit_eq, sliceMap_apply, circlePt]
  generalize Real.sin (2 * π * t) = a
  generalize Real.cos (2 * π * t) = b
  ext i
  fin_cases i <;> simp

/-- The maps of the plane that shrink the circle. -/
def movingPlane (δ : ℝ) (w₀ : ℂ) (s : ℝ) (v : ℂ) : ℂ :=
  w₀ * planeBlend δ (Real.smoothTransition s) (planeSquash v)

/-- The derivative of a moving plane before squashing. -/
def movingCoeff (δ : ℝ) (w₀ : ℂ) (s : ℝ) (u : ℂ) : ℂ :=
  w₀ * (((1 - Real.smoothTransition s : ℝ) : ℂ) * 4 +
    Real.smoothTransition s * (exp (δ * u) * δ))

variable {w₀ : ℂ}

lemma smoothTransition_mem (s : ℝ) : Real.smoothTransition s ∈ Icc (0 : ℝ) 1 :=
  ⟨Real.smoothTransition.nonneg s, Real.smoothTransition.le_one s⟩

lemma contDiff_movingPlane : ContDiff ℝ ∞ fun p : ℝ × ℂ => movingPlane δ w₀ p.1 p.2 := by
  have hs : ContDiff ℝ ∞ fun p : ℝ × ℂ => Real.smoothTransition p.1 :=
    Real.smoothTransition.contDiff.comp contDiff_fst
  have hsq := contDiff_planeSquash.comp (contDiff_snd (E := ℝ) (F := ℂ))
  exact contDiff_const.mul (((ofRealCLM.contDiff.comp (contDiff_const.sub hs)).mul
    (contDiff_const.mul hsq)).add
      ((ofRealCLM.contDiff.comp hs).mul (contDiff_const.mul hsq).cexp))

lemma hasFDerivAt_movingPlane (s : ℝ) (v : ℂ) : HasFDerivAt (movingPlane δ w₀ s)
    ((movingCoeff δ w₀ s (planeSquash v) • (1 : ℂ →L[ℝ] ℂ)).comp (fderiv ℝ planeSquash v)) v := by
  have h : HasFDerivAt (fun u => w₀ * planeBlend δ (Real.smoothTransition s) u)
      (movingCoeff δ w₀ s (planeSquash v) • (1 : ℂ →L[ℝ] ℂ)) (planeSquash v) :=
    ((hasFDerivAt_planeBlend _ _).const_mul w₀).congr_fderiv (smul_smul _ _ _)
  exact h.comp v (contDiff_planeSquash.differentiable (by simp) v).hasFDerivAt

lemma injective_movingPlane (hw₀ : w₀ ≠ 0) (hδ : 0 < δ) (hδ' : δ ≤ 1 / 16) (s : ℝ) :
    Injective (movingPlane δ w₀ s) := fun a b h =>
  injective_planeSquash (injOn_planeBlend hδ hδ' (smoothTransition_mem s) (norm_planeSquash_le a)
    (norm_planeSquash_le b) (mul_left_cancel₀ hw₀ h))

lemma planeSquash_circleUnit (t : ℝ) :
    planeSquash ((3 / 4 : ℝ) * circleUnit t) = (3 / 4 : ℝ) * circleUnit t ∧
      fderiv ℝ planeSquash ((3 / 4 : ℝ) * circleUnit t) (circleUnit t) = circleUnit t := by
  set v : ℂ := (3 / 4 : ℝ) * circleUnit t
  have hv : ‖v‖ = 3 / 4 := by simp [v, norm_circleUnit]
  have h1 := (abs_re_le_norm v).trans_eq hv
  have h2 := (abs_im_le_norm v).trans_eq hv
  rw [fderiv_planeSquash_apply, planeSquash, Torus.squash_eq_self (by linarith),
    Torus.squash_eq_self (by linarith), Torus.deriv_squash_eq_one (by linarith),
    Torus.deriv_squash_eq_one (by linarith)]
  simp [re_add_im]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I' : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I' ∞ M] {φ : Space → M} {Φ : ℂ → M}
  {C : Set (TangentBundle I' M)} {K G : FramedLink I' M} {X : Finset ℝ}

omit [IsManifold I' ∞ M] in
lemma contMDiff_comp_movingPlane (hΦ : ContMDiff 𝓘(ℝ, ℂ) I' ∞ Φ) :
    ContMDiff (𝓘(ℝ).prod 𝓘(ℝ, ℂ)) I' ∞ fun p : ℝ × ℂ => Φ (movingPlane δ w₀ p.1 p.2) := by
  have h := (contDiff_movingPlane (δ := δ) (w₀ := w₀)).contMDiff
  rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod] at h
  exact hΦ.comp h

omit [IsManifold I' ∞ M] in
lemma hasMFDerivAt_comp_movingPlane (hΦ : ContMDiff 𝓘(ℝ, ℂ) I' ∞ Φ) (s : ℝ) (v : ℂ) :
    HasMFDerivAt 𝓘(ℝ, ℂ) I' (Φ ∘ movingPlane δ w₀ s) v
      ((mfderiv 𝓘(ℝ, ℂ) I' Φ (movingPlane δ w₀ s v)).comp
        ((movingCoeff δ w₀ s (planeSquash v) • (1 : ℂ →L[ℝ] ℂ)).comp (fderiv ℝ planeSquash v))) :=
  (hΦ.mdifferentiableAt (by simp)).hasMFDerivAt.comp v (hasFDerivAt_movingPlane s v).hasMFDerivAt

omit [IsManifold I' ∞ M] in
lemma injective_mfderiv_comp_movingPlane (hΦ : ContMDiff 𝓘(ℝ, ℂ) I' ∞ Φ)
    (hΦd : ∀ z, Injective (mfderiv 𝓘(ℝ, ℂ) I' Φ z)) (hw₀ : w₀ ≠ 0) (hδ : 0 < δ)
    (hδ' : δ ≤ 1 / 16) (s : ℝ) (v : ℂ) :
    Injective (mfderiv 𝓘(ℝ, ℂ) I' (Φ ∘ movingPlane δ w₀ s) v) := fun a b h => by
  rw [(hasMFDerivAt_comp_movingPlane hΦ s v).mfderiv] at h
  exact injective_fderiv_planeSquash v (mul_left_cancel₀ (mul_ne_zero hw₀
    (derivCoeff_ne_zero hδ hδ' (smoothTransition_mem s) (norm_planeSquash_le v))) (hΦd _ h))

omit [IsManifold I' ∞ M] in
lemma tangentMap_comp_movingPlane (hΦ : ContMDiff 𝓘(ℝ, ℂ) I' ∞ Φ) (s t : ℝ) :
    tangentMap 𝓘(ℝ, ℂ) I' (Φ ∘ movingPlane δ w₀ s)
        ⟨((3 / 4 : ℝ) : ℂ) * circleUnit t, circleUnit t⟩ =
      tangentMap 𝓘(ℝ, ℂ) I' Φ ⟨w₀ * planeBlend δ (Real.smoothTransition s)
        ((3 / 4 : ℝ) * circleUnit t),
        movingCoeff δ w₀ s ((3 / 4 : ℝ) * circleUnit t) * circleUnit t⟩ := by
  obtain ⟨h1, h2⟩ := planeSquash_circleUnit t
  refine TotalSpace.ext (congrArg Φ (by rw [movingPlane, h1])) (heq_of_eq ?_)
  show mfderiv 𝓘(ℝ, ℂ) I' _ ((3 / 4 : ℝ) * circleUnit t) (circleUnit t) = _
  rw [(hasMFDerivAt_comp_movingPlane hΦ s _).mfderiv]
  refine congrArg₂ (fun z (u : ℂ) => mfderiv 𝓘(ℝ, ℂ) I' Φ z u) (by rw [movingPlane, h1]) ?_
  show movingCoeff δ w₀ s _ * fderiv ℝ planeSquash _ (circleUnit t) = _
  rw [h2, h1]

omit [IsManifold I' ∞ M] in
/-- The circle at the start of the motion. -/
lemma range_tangentMap_movingPlane_zero (hΦ : ContMDiff 𝓘(ℝ, ℂ) I' ∞ Φ) :
    (range fun t : ℝ => tangentMap 𝓘(ℝ, ℂ) I' (Φ ∘ movingPlane δ w₀ 0)
        ⟨((3 / 4 : ℝ) : ℂ) * circleUnit t, circleUnit t⟩) =
      range fun t : ℝ => tangentMap 𝓘(ℝ, ℂ) I' Φ ⟨3 * (‖w₀‖ : ℂ) * exp (2 * π * t * I),
        4 * (‖w₀‖ : ℂ) * exp (2 * π * t * I)⟩ := by
  set α : ℝ := arg (w₀ * I) / (2 * π)
  have hw : ∀ t, w₀ * circleUnit t = ‖w₀‖ * exp (2 * π * (t + α : ℝ) * I) := fun t => by
    have hI := norm_mul_exp_arg_mul_I (w₀ * I)
    rw [norm_mul, norm_I, mul_one] at hI
    rw [circleUnit, ← mul_assoc, ← hI, mul_assoc, ← exp_add]
    congr 2
    have : (2 * π : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
    simp only [α]
    push_cast
    field_simp
    ring
  refine Eq.trans (congrArg range (funext fun t => ?_))
    ((add_right_surjective α).range_comp (fun t : ℝ => tangentMap 𝓘(ℝ, ℂ) I' Φ
      ⟨3 * (‖w₀‖ : ℂ) * exp (2 * π * t * I), 4 * (‖w₀‖ : ℂ) * exp (2 * π * t * I)⟩))
  have h := hw t
  push_cast at h
  refine (tangentMap_comp_movingPlane hΦ 0 t).trans
    (congrArg (tangentMap 𝓘(ℝ, ℂ) I' Φ) (TotalSpace.ext ?_ (heq_of_eq ?_)))
  · show w₀ * planeBlend _ _ _ = 3 * (‖w₀‖ : ℂ) * exp (2 * π * ((t + α : ℝ) : ℂ) * I)
    rw [planeBlend, Real.smoothTransition.zero]
    push_cast
    linear_combination (3 : ℂ) * h
  · show @Eq ℂ (movingCoeff _ _ _ _ * circleUnit t)
      (4 * (‖w₀‖ : ℂ) * exp (2 * π * ((t + α : ℝ) : ℂ) * I))
    rw [movingCoeff, Real.smoothTransition.zero]
    push_cast
    linear_combination (4 : ℂ) * h

omit [IsManifold I' ∞ M] in
/-- The circle at the end of the motion is the loop round the lines. -/
lemma range_tangentMap_movingPlane_one (hφ : ContMDiff (𝓡 3) I' ∞ φ)
    (hΦ : ContMDiff 𝓘(ℝ, ℂ) I' ∞ Φ)
    (hslice : ∀ v : ℂ, |v.re| < 1 → |v.im| < 1 → φ (sliceMap v) = Φ (w₀ * exp (δ * v))) :
    (range fun t : ℝ => tangentMap 𝓘(ℝ, ℂ) I' (Φ ∘ movingPlane δ w₀ 1)
        ⟨((3 / 4 : ℝ) : ℂ) * circleUnit t, circleUnit t⟩) =
      framed I' φ '' meridianSet (3 / 4) := by
  rw [meridianSet, ← range_comp]
  have h2π : Surjective fun t : ℝ => 2 * π * t := mul_left_surjective₀ (by positivity)
  rw [← h2π.range_comp (framed I' φ ∘ fun t => (circlePt (3 / 4) t, circlePt 1 t))]
  refine congrArg range (funext fun t => ?_)
  refine (tangentMap_comp_movingPlane hΦ 1 t).trans ?_
  set v : ℂ := (3 / 4 : ℝ) * circleUnit t
  have hv : |v.re| < 1 ∧ |v.im| < 1 := by
    have h : ‖v‖ = 3 / 4 := by simp [v, norm_circleUnit]
    constructor <;> linarith [(abs_re_le_norm v).trans_eq h, (abs_im_le_norm v).trans_eq h]
  have hev : (φ ∘ sliceMap) =ᶠ[nhds v] (Φ ∘ fun u => w₀ * exp (δ * u)) :=
    Filter.eventuallyEq_of_mem (((isOpen_lt continuous_re.abs continuous_const).inter
      (isOpen_lt continuous_im.abs continuous_const)).mem_nhds hv) fun u hu => hslice u hu.1 hu.2
  have hexp : HasFDerivAt (fun u : ℂ => w₀ * exp (δ * u))
      ((w₀ * (exp (δ * v) * δ)) • (1 : ℂ →L[ℝ] ℂ)) v := by
    have h : HasDerivAt (fun u : ℂ => w₀ * exp (δ * u)) (w₀ * (exp (δ * v) * δ)) v := by
      simpa using (((hasDerivAt_id v).const_mul (δ : ℂ)).cexp).const_mul w₀
    exact h.complexToReal_fderiv
  have hd1 := (hφ.mdifferentiableAt (n := ∞) (x := sliceMap v) (by simp)).hasMFDerivAt.comp v
    sliceMap.hasFDerivAt.hasMFDerivAt
  have hd2 := (hΦ.mdifferentiableAt (n := ∞) (x := w₀ * exp (δ * v)) (by simp)).hasMFDerivAt.comp v
    hexp.hasMFDerivAt
  show _ = tangentMap (𝓡 3) I' φ ⟨circlePt (3 / 4) (2 * π * t), circlePt 1 (2 * π * t)⟩
  rw [← sliceMap_circleUnit (3 / 4), ← sliceMap_circleUnit 1, ofReal_one, one_mul,
    show planeBlend δ (Real.smoothTransition 1) v = exp (δ * v) by
      simp [planeBlend, Real.smoothTransition.one],
    show movingCoeff δ w₀ 1 v = w₀ * (exp (δ * v) * δ) by
      simp [movingCoeff, Real.smoothTransition.one]]
  refine TotalSpace.ext (hslice v hv.1 hv.2).symm (heq_of_eq ?_)
  exact congrArg (fun L => L (circleUnit t))
    (hd2.mfderiv.symm.trans ((hev.mfderiv_eq (I := 𝓘(ℝ, ℂ))).symm.trans hd1.mfderiv))

variable [T2Space M]

/-- Beside a link the framings of another may all be multiplied by one positive number. -/
lemma isIsotopic_union_of_scale {G₀ : FramedLink I' M} (e₀ : Disjoint G₀.image K.image) {c : ℝ}
    (hc : 0 < c)
    (hG : G.support = (fun z => (⟨z.proj, c • z.2⟩ : TangentBundle I' M)) '' G₀.support) :
    ∃ e : Disjoint G.image K.image, (G.union K e).IsIsotopic (G₀.union K e₀) := by
  classical
  obtain ⟨Ls, hLs, hLsupp⟩ := (G₀.union K e₀).exists_isIsotopic_scale
    (ρ := fun z => if z.proj ∈ G₀.image then c else 1)
    (fun i => by
      revert i
      refine Fin.addCases (fun i => ?_) fun i => ?_
      · refine Eq.mpr (congrArg (ContDiff ℝ ∞) (funext fun t => ?_))
          (contDiff_const (𝕜 := ℝ) (E := ℝ) (c := c))
        show ite ((Fin.append G₀.band K.band _ t).proj ∈ G₀.image) _ _ = _
        rw [Fin.append_left, if_pos (G₀.proj_band_mem_image i t)]
      · refine Eq.mpr (congrArg (ContDiff ℝ ∞) (funext fun t => ?_))
          (contDiff_const (𝕜 := ℝ) (E := ℝ) (c := (1 : ℝ)))
        show ite ((Fin.append G₀.band K.band _ t).proj ∈ G₀.image) _ _ = _
        rw [Fin.append_right, if_neg (e₀.notMem_of_mem_right (K.proj_band_mem_image i t))])
    fun z _ => by
      show 0 < ite _ _ _
      split_ifs
      exacts [hc, one_pos]
  have himg : G.image = G₀.image := by
    rw [FramedLink.image, FramedLink.image, hG, image_image]
  refine ⟨himg.symm ▸ e₀, .trans _ _ _ (FramedLink.isIsotopic_of_support_eq ?_) (.symm _ _ hLs)⟩
  rw [hLsupp, FramedLink.support_union, FramedLink.support_union, image_union, hG]
  refine congrArg₂ (· ∪ ·) (image_congr fun z hz => ?_)
    ((image_id _).symm.trans (image_congr fun z hz => ?_))
  · rw [if_pos (show z.proj ∈ G₀.image from mem_image_of_mem _ hz)]
  · rw [if_neg (show z.proj ∉ G₀.image from e₀.notMem_of_mem_right (mem_image_of_mem _ hz)),
      one_smul, id_eq]

omit [T2Space M] in
/-- A link with the loop round the lines of a box beside it. -/
lemma HoldsInBox.union_meridianSet (hK : HoldsInBox φ C (lineSet X) K)
    {P : FramedLink I' M} (hP : P.support = framed I' φ '' meridianSet (3 / 4))
    (e : Disjoint P.image K.image) :
    HoldsInBox φ C (lineSet X ∪ meridianSet (3 / 4)) (P.union K e) := by
  refine ⟨hK.1, ?_⟩
  rw [FramedLink.support_union, hK.2, hP, union_comm, union_assoc, ← image_union]
  congr 2
  ext q
  constructor
  · rintro (h | ⟨t, rfl⟩)
    · exact ⟨.inl h.1, h.2⟩
    · refine ⟨.inr ⟨t, rfl⟩, fun i => ?_⟩
      fin_cases i
      · show |3 / 4 * Real.cos t| < 1
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 4)]
        linarith [Real.abs_cos_le_one t]
      · show |(0 : ℝ)| < 1
        norm_num
      · show |-(3 / 4 * Real.sin t)| < 1
        rw [abs_neg, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 4)]
        linarith [Real.abs_sin_le_one t]
  · rintro ⟨h | h, hb⟩
    exacts [.inl ⟨h, hb⟩, .inr h]

/-- A large circle of an immersed plane, framed radially, beside a link that meets the plane only
at straight lines of a box is isotopic to the loop round these lines. -/
theorem exists_isIsotopic_meridianSet (hφ : ContMDiff (𝓡 3) I' ∞ φ)
    (hΦ : ContMDiff 𝓘(ℝ, ℂ) I' ∞ Φ) (hΦi : Injective Φ)
    (hΦd : ∀ z, Injective (mfderiv 𝓘(ℝ, ℂ) I' Φ z)) (hw₀ : w₀ ≠ 0) (hδ : 0 < δ)
    (hδ' : δ ≤ 1 / 16)
    (hslice : ∀ v : ℂ, |v.re| < 1 → |v.im| < 1 → φ (sliceMap v) = Φ (w₀ * exp (δ * v)))
    (hX : ∀ x ∈ X, |x| ≤ 1 / 2) (hK : HoldsInBox φ C (lineSet X) K)
    (hlevel : ∀ p ∈ modelBox, φ p ∈ range Φ → p 1 = 0)
    (hout : Disjoint (TotalSpace.proj '' C) (range Φ)) {κ : ℝ} (hκ : 0 < κ)
    (hG : G.support = range fun t : ℝ => tangentMap 𝓘(ℝ, ℂ) I' Φ
      ⟨3 * (‖w₀‖ : ℂ) * exp (2 * π * t * I), (κ : ℂ) * exp (2 * π * t * I)⟩) :
    ∃ (hd : Disjoint G.image K.image) (L : FramedLink I' M),
      HoldsInBox φ C (lineSet X ∪ meridianSet (3 / 4)) L ∧ (G.union K hd).IsIsotopic L := by
  have hKΦ : ∀ z, Φ z ∈ K.image → ∃ x ∈ X, z = w₀ * exp (δ * (x * I)) := by
    rintro z ⟨k, hk, e⟩
    rcases hK.2.subset hk with h | ⟨⟨p, u⟩, ⟨⟨h0, h2, -⟩, hp⟩, rfl⟩
    · exact absurd ⟨z, e.symm⟩ (hout.notMem_of_mem_left (mem_image_of_mem _ h))
    refine ⟨p 0, h0, hΦi (e.symm.trans ?_)⟩
    have hp1 := hlevel p hp ⟨z, e.symm⟩
    have hpe : sliceMap (((p 0 : ℝ) : ℂ) * I) = p := by
      rw [sliceMap_apply]
      ext i; fin_cases i <;> simp [hp1, show p 2 = 0 from h2]
    rw [← hslice _ (by simp) (by simpa using hp 0), hpe]
    rfl
  set g : ℝ → ℂ → M := fun s => Φ ∘ movingPlane δ w₀ s
  have hg : ContMDiff (𝓘(ℝ).prod 𝓘(ℝ, ℂ)) I' ∞ fun p : ℝ × ℂ => g p.1 p.2 :=
    contMDiff_comp_movingPlane hΦ
  have hginj : ∀ s, Injective (g s) := fun s => hΦi.comp (injective_movingPlane hw₀ hδ hδ' s)
  have hgimm : ∀ s x, Injective (mfderiv 𝓘(ℝ, ℂ) I' (g s) x) := fun s x =>
    injective_mfderiv_comp_movingPlane hΦ hΦd hw₀ hδ hδ' s x
  have hgs : ∀ s, ContMDiff 𝓘(ℝ, ℂ) I' ∞ (g s) := fun s =>
    hΦ.comp (contDiff_movingPlane.comp (contDiff_const.prodMk contDiff_id)).contMDiff
  have havoid : ∀ s, Disjoint (g s '' planeCircle.image) (id '' K.image) := fun s => by
    rw [image_id, disjoint_left]
    rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩ hmem
    obtain ⟨t, rfl⟩ := support_planeCircle.subset hz
    obtain ⟨x, hx, e⟩ := hKΦ _ hmem
    change movingPlane δ w₀ s (((3 / 4 : ℝ) : ℂ) * circleUnit t) = _ at e
    rw [movingPlane, (planeSquash_circleUnit t).1] at e
    exact planeBlend_ne hδ hδ' (smoothTransition_mem s) (by simp [norm_circleUnit]) (hX x hx)
      (mul_left_cancel₀ hw₀ e)
  have hid : ∀ x, Injective (mfderiv I' I' (id : M → M) x) := fun x => by
    rw [mfderiv_id]; exact injective_id
  set K' := K.map contMDiff_id injective_id hid
  set G₀ := planeCircle.map (hgs 0) (hginj 0) (hgimm 0)
  set G₁ := planeCircle.map (hgs 1) (hginj 1) (hgimm 1)
  have e₀ : Disjoint G₀.image K'.image := by simpa [G₀, K', FramedLink.image_map] using havoid 0
  have e₁ : Disjoint G₁.image K'.image := by simpa [G₁, K', FramedLink.image_map] using havoid 1
  have hiso : (G₀.union K' e₀).IsIsotopic (G₁.union K' e₁) :=
    planeCircle.isIsotopic_union_families K hg (g' := fun _ => (id : M → M)) contMDiff_snd hginj
      (fun _ => injective_id) hgimm (fun _ => hid) havoid rfl rfl rfl rfl e₀ e₁
  have hG₀ : G₀.support = range fun t : ℝ => tangentMap 𝓘(ℝ, ℂ) I' Φ
      ⟨3 * (‖w₀‖ : ℂ) * exp (2 * π * t * I), 4 * (‖w₀‖ : ℂ) * exp (2 * π * t * I)⟩ := by
    rw [FramedLink.support_map, support_planeCircle, ← range_comp]
    exact range_tangentMap_movingPlane_zero hΦ
  have hw : (0 : ℝ) < ‖w₀‖ := norm_pos_iff.2 hw₀
  have hK' : K'.support = K.support := by
    rw [FramedLink.support_map, tangentMap_id, image_id]
  obtain ⟨e, he⟩ := isIsotopic_union_of_scale (G := G) e₀
    (div_pos hκ (by positivity : 0 < 4 * ‖w₀‖)) (by
      rw [hG, hG₀, ← range_comp]
      refine congrArg range (funext fun t => TotalSpace.ext rfl (heq_of_eq ?_))
      refine Eq.trans ?_ ((mfderiv 𝓘(ℝ, ℂ) I' Φ _).map_smul (κ / (4 * ‖w₀‖))
        (4 * (‖w₀‖ : ℂ) * exp (2 * π * t * I) : ℂ))
      refine congrArg
        (fun u : ℂ => mfderiv 𝓘(ℝ, ℂ) I' Φ (3 * (‖w₀‖ : ℂ) * exp (2 * π * t * I)) u) ?_
      show @Eq ℂ _ ((κ / (4 * ‖w₀‖)) • (4 * (‖w₀‖ : ℂ) * exp (2 * π * t * I)))
      have hw' : (‖w₀‖ : ℂ) ≠ 0 := ofReal_ne_zero.2 hw.ne'
      rw [real_smul]
      push_cast
      field_simp)
  have hKK : HoldsInBox φ C (lineSet X) K' := hK.congr_link hK'
  have hP : G₁.support = framed I' φ '' meridianSet (3 / 4) := by
    rw [FramedLink.support_map, support_planeCircle, ← range_comp]
    exact range_tangentMap_movingPlane_one hφ hΦ hslice
  have hGK : Disjoint G.image K.image := by
    have h : K'.image = K.image := by rw [FramedLink.image, hK']; rfl
    rwa [← h]
  refine ⟨hGK, G₁.union K' e₁, hKK.union_meridianSet hP e₁,
    .trans _ _ _ (FramedLink.isIsotopic_of_support_eq ?_) (.trans _ _ _ he hiso)⟩
  rw [FramedLink.support_union, FramedLink.support_union, hK']

end Canon.Skein.Encircling
