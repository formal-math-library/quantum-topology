import Canon.Other.Proofs.Lemmas.Skein.Homotopy.PositiveEmbedding
import Canon.Other.Proofs.Lemmas.Skein.PlanarTrivialCircle
import Canon.Other.Proofs.Lemmas.Skein.ParallelCopies.Evaluation
import Canon.Other.Proofs.Lemmas.Skein.Threading.Union
import Canon.Other.Proofs.Lemmas.Skein.Tubular.Threading
import Canon.Other.Proofs.Lemmas.Skein.FramedLinkSupport

/-!
# Threading and trivial circles

The thickened plane embeds in a compact part of the model cube with its unit circle on the
standard trivial circle. So threading a polynomial `P` along a link with a trivial circle added
gives `P (-A² - A⁻²)` times the skein threading `P` along the link.
-/

noncomputable section

open Set Function Real Module
open scoped Manifold ContDiff Topology

namespace Canon.Skein.PlanarCircle

/-- The unit circle of the plane as a simple closed curve. -/
def unitCircle : SimpleClosedCurve 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) where
  toFun := circleCurve
  contMDiff_toFun := contDiff_circleCurve.contMDiff
  periodic t := by simp [circleCurve, mul_add]
  injective_mod s t h := by
    simp only [circleCurve, Prod.mk.injEq] at h
    obtain ⟨k, hk⟩ := (Real.Angle.angle_eq_iff_two_pi_dvd_sub (ψ := 2 * π * s) (θ := 2 * π * t)).1
      (Real.Angle.cos_sin_inj h.1.symm h.2.symm)
    exact ⟨k, mul_left_cancel₀ (by positivity : (2 * π) ≠ 0) (by linarith)⟩
  immersion t h := by
    rw [(hasDerivAt_circleCurve t).hasFDerivAt.hasMFDerivAt.mfderiv] at h
    replace h : (1 : ℝ) • ((-sin (2 * π * t) * (2 * π), cos (2 * π * t) * (2 * π)) : ℝ × ℝ) = 0 := h
    simp [Prod.ext_iff, Real.pi_ne_zero] at h
    have := Real.sin_sq_add_cos_sq (2 * π * t)
    simp [h] at this

variable {R : Type*} [CommRing R] (A : Rˣ) (P : Polynomial R)

/-- Threading a polynomial along the circle in the thickened plane evaluates it at
`-(A² + A⁻²)`. -/
lemma isThreading_circleKnot :
    SkeinModule.IsThreading (thickeningOrientation planeOrientation) A P (circleKnot half)
      (P.eval (-((A : R) ^ 2 + (↑A⁻¹ : R) ^ 2)) •
        SkeinModule.mk (thickeningOrientation planeOrientation) R A
          (FramedLink.emptyLink planeModel Space)) := by
  refine (isThreading_flatBand_iff planeOrientation R A (fun _ : Fin 1 => unitCircle)
    (fun i j hij => absurd (Subsingleton.elim i j) hij) P _).2 ?_
  have hc : SkeinAlgebra.mk planeOrientation R A unitCircle.flatLift =
      algebraMap R _ (-((A : R) ^ 2 + (↑A⁻¹ : R) ^ 2)) := by
    rw [Algebra.algebraMap_eq_smul_one, SkeinAlgebra.one_eq_mk]
    exact mk_circleKnot R A
  rw [List.ofFn_succ, List.ofFn_zero, List.prod_singleton, hc, Polynomial.aeval_def,
    Polynomial.eval₂_at_apply, Algebra.algebraMap_eq_smul_one, SkeinAlgebra.one_eq_mk]
  rfl

/-- The squared distance from the axis. -/
def radiusSq (x : ℝ × ℝ) : ℝ := x.1 ^ 2 + x.2 ^ 2

/-- The map `(x, t) ↦ (5x / (8√(|x|² + 9/16)), t - 1/2)` of `ℝ² × ℝ` to space. -/
def intoBoxAmbient (y : (ℝ × ℝ) × ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[5 / 8 * y.1.1 / √(radiusSq y.1 + 9 / 16), 5 / 8 * y.1.2 / √(radiusSq y.1 + 9 / 16),
    y.2 - 1 / 2]

/-- The thickened plane as a bounded part of space, carrying the unit circle at the middle height
to the circle of the standard trivial knot. -/
def intoBox (x : Space) : EuclideanSpace ℝ (Fin 3) := intoBoxAmbient (x.1, x.2)

lemma radiusSq_add_pos (x : ℝ × ℝ) : 0 < radiusSq x + 9 / 16 := by unfold radiusSq; positivity

lemma contDiff_intoBoxAmbient : ContDiff ℝ ∞ intoBoxAmbient := by
  have hr : ContDiff ℝ ∞ fun y : (ℝ × ℝ) × ℝ => √(radiusSq y.1 + 9 / 16) :=
    ContDiff.sqrt (by unfold radiusSq; fun_prop) fun y => (radiusSq_add_pos y.1).ne'
  refine contDiff_piLp' 2 fun i => ?_
  fin_cases i
  · exact (by fun_prop : ContDiff ℝ ∞ fun y : (ℝ × ℝ) × ℝ => 5 / 8 * y.1.1).div hr
      fun y => (sqrt_pos.2 (radiusSq_add_pos y.1)).ne'
  · exact (by fun_prop : ContDiff ℝ ∞ fun y : (ℝ × ℝ) × ℝ => 5 / 8 * y.1.2).div hr
      fun y => (sqrt_pos.2 (radiusSq_add_pos y.1)).ne'
  · exact (by fun_prop : ContDiff ℝ ∞ fun y : (ℝ × ℝ) × ℝ => y.2 - 1 / 2)

/-- The inclusion of the thickened plane in `ℝ² × ℝ` has the identity as its differential. -/
lemma hasMFDerivAt_inclusion (x : Space) :
    HasMFDerivAt planeModel 𝓘(ℝ, (ℝ × ℝ) × ℝ) (fun y : Space => (y.1, (y.2 : ℝ))) x
      (ContinuousLinearMap.id ℝ ((ℝ × ℝ) × ℝ)) := by
  have hv : HasMFDerivAt 𝓘(ℝ) 𝓘(ℝ) (Subtype.val : openUnitInterval → ℝ) x.2
      (ContinuousLinearMap.id ℝ ℝ) := by
    have h := ((contMDiff_subtype_val (I := 𝓘(ℝ)) (U := openUnitInterval) (n := ∞)).mdifferentiable
      (by simp) x.2).hasMFDerivAt
    rwa [mfderiv_opens_val] at h
  have h1 : HasMFDerivAt planeModel 𝓘(ℝ, ℝ × ℝ) (Prod.fst : Space → ℝ × ℝ) x
      (ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ) := hasMFDerivAt_fst x
  have h2 : HasMFDerivAt planeModel 𝓘(ℝ) (Prod.snd : Space → openUnitInterval) x
      (ContinuousLinearMap.snd ℝ (ℝ × ℝ) ℝ) := hasMFDerivAt_snd x
  exact h1.prodMk (hv.comp x h2)

lemma contMDiff_intoBox : ContMDiff planeModel (𝓡 3) ∞ intoBox :=
  contDiff_intoBoxAmbient.contMDiff.comp
    (contMDiff_fst.prodMk_space (contMDiff_subtype_val.comp contMDiff_snd))

lemma differential_intoBox (x : Space) :
    differential planeModel (𝓡 3) intoBox x = fderiv ℝ intoBoxAmbient (x.1, (x.2 : ℝ)) := by
  show mfderiv planeModel (𝓡 3) (intoBoxAmbient ∘ fun y : Space => (y.1, (y.2 : ℝ))) x = _
  rw [((contDiff_intoBoxAmbient.differentiable (by simp) _).hasFDerivAt.hasMFDerivAt.comp x
    (hasMFDerivAt_inclusion x)).mfderiv]
  exact ContinuousLinearMap.comp_id _

/-- The cylinder in the cube in which the thickened plane is placed. -/
def boxCore : Set (EuclideanSpace ℝ (Fin 3)) :=
  {p | p 0 ^ 2 + p 1 ^ 2 ≤ 25 / 64 ∧ |p 2| ≤ 1 / 2}

lemma boxCore_subset : boxCore ⊆ modelBox := by
  rintro p ⟨h, h2⟩ i
  fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, abs_lt]
  · constructor <;> nlinarith [sq_nonneg (p 1)]
  · constructor <;> nlinarith [sq_nonneg (p 0)]
  · constructor <;> linarith [abs_le.1 h2]

lemma isCompact_boxCore : IsCompact boxCore := by
  refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
  · exact (isClosed_le (f := fun p : EuclideanSpace ℝ (Fin 3) => p 0 ^ 2 + p 1 ^ 2) (by fun_prop)
      continuous_const).inter
        (isClosed_le (f := fun p : EuclideanSpace ℝ (Fin
            3) => |p 2|) (by fun_prop) continuous_const)
  · refine (Metric.isBounded_closedBall (x := (0 : EuclideanSpace ℝ (Fin 3))) (r := 2)).subset ?_
    rintro p ⟨h, h2⟩
    have h3 : p 2 ^ 2 ≤ 1 / 4 := by nlinarith [abs_le.1 h2]
    simp only [Metric.mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq, Fin.sum_univ_three,
      Real.norm_eq_abs, sq_abs]
    exact (Real.sqrt_le_iff).2 ⟨by norm_num, by linarith⟩

lemma intoBox_radiusSq (x : Space) : intoBox x 0 ^ 2 + intoBox x 1 ^ 2 =
    25 / 64 * radiusSq x.1 / (radiusSq x.1 + 9 / 16) := by
  show (5 / 8 * x.1.1 / √(radiusSq x.1 + 9 / 16)) ^ 2 +
      (5 / 8 * x.1.2 / √(radiusSq x.1 + 9 / 16)) ^ 2
    = _
  rw [div_pow, div_pow, sq_sqrt (radiusSq_add_pos x.1).le, ← add_div]
  congr 1
  unfold radiusSq
  ring

lemma intoBox_mem_boxCore (x : Space) : intoBox x ∈ boxCore := by
  refine ⟨?_, ?_⟩
  · rw [intoBox_radiusSq, div_le_iff₀ (radiusSq_add_pos x.1)]
    linarith
  · obtain ⟨-, z, h₀, h₁⟩ := x
    show |z - 1 / 2| ≤ 1 / 2
    rw [abs_le]
    constructor <;> linarith

/-- A smooth left inverse of `intoBox` on the open cylinder. -/
def outOfBox (p : EuclideanSpace ℝ (Fin 3)) : (ℝ × ℝ) × ℝ :=
  ((p 0 * (3 / 4) / √(25 / 64 - (p 0 ^ 2 + p 1 ^ 2)),
    p 1 * (3 / 4) / √(25 / 64 - (p 0 ^ 2 + p 1 ^ 2))), p 2 + 1 / 2)

lemma intoBox_radiusSq_lt (x : Space) : intoBox x 0 ^ 2 + intoBox x 1 ^ 2 < 25 / 64 := by
  rw [intoBox_radiusSq, div_lt_iff₀ (radiusSq_add_pos x.1)]
  linarith

lemma outOfBox_intoBox (x : Space) : outOfBox (intoBox x) = (x.1, (x.2 : ℝ)) := by
  have hn := radiusSq_add_pos x.1
  have h : √(25 / 64 - (intoBox x 0 ^ 2 + intoBox x 1 ^ 2)) =
      5 / 8 * (3 / 4) / √(radiusSq x.1 + 9 / 16) := by
    rw [intoBox_radiusSq, show 25 / 64 - 25 / 64 * radiusSq x.1 / (radiusSq x.1 + 9 / 16) =
      (5 / 8 * (3 / 4)) ^ 2 / (radiusSq x.1 + 9 / 16) by
        rw [eq_div_iff hn.ne', sub_mul, div_mul_cancel₀ _ hn.ne']; ring,
      sqrt_div' _ hn.le, sqrt_sq (by norm_num)]
  have hs := (sqrt_pos.2 hn).ne'
  rw [outOfBox, h]
  refine Prod.ext (Prod.ext ?_ ?_) ?_
  · show 5 / 8 * x.1.1 / √(radiusSq x.1 + 9 / 16) * (3 / 4) / _ = x.1.1
    generalize √(radiusSq x.1 + 9 / 16) = r at hs ⊢
    field_simp
  · show 5 / 8 * x.1.2 / √(radiusSq x.1 + 9 / 16) * (3 / 4) / _ = x.1.2
    generalize √(radiusSq x.1 + 9 / 16) = r at hs ⊢
    field_simp
  · show (x.2 : ℝ) - 1 / 2 + 1 / 2 = x.2
    ring

lemma intoBox_injective : Injective intoBox := fun x y h => by
  have e := congrArg outOfBox h
  rw [outOfBox_intoBox, outOfBox_intoBox, Prod.ext_iff] at e
  exact Prod.ext e.1 (Subtype.ext e.2)

lemma injective_differential_intoBox (x : Space) :
    Injective (differential planeModel (𝓡 3) intoBox x) := by
  have ho : ContMDiffAt (𝓡 3) 𝓘(ℝ, (ℝ × ℝ) × ℝ) ∞ outOfBox (intoBox x) := by
    refine ContDiffAt.contMDiffAt ?_
    have hp : (0 : ℝ) < 25 / 64 - (intoBox x 0 ^ 2 + intoBox x 1 ^ 2) :=
      sub_pos.2 (intoBox_radiusSq_lt x)
    have hne := (sqrt_pos.2 hp).ne'
    have hs : ContDiffAt ℝ ∞
        (fun p : EuclideanSpace ℝ (Fin 3) => √(25 / 64 - (p 0 ^ 2 + p 1 ^ 2))) (intoBox x) :=
      ContDiffAt.sqrt (by fun_prop) hp.ne'
    exact (((by fun_prop : ContDiffAt ℝ ∞ (fun p : EuclideanSpace ℝ (Fin 3) => p 0 * (3 / 4 : ℝ))
      (intoBox x)).div hs hne).prodMk ((by fun_prop : ContDiffAt ℝ ∞
      (fun p : EuclideanSpace ℝ (Fin 3) => p 1 * (3 / 4 : ℝ)) (intoBox x)).div hs hne)).prodMk
        (by fun_prop)
  have hcomp := mfderiv_comp x (ho.mdifferentiableAt (by simp))
    (contMDiff_intoBox.mdifferentiableAt (by simp))
  rw [show outOfBox ∘ intoBox = fun y : Space => (y.1, (y.2 : ℝ)) from funext outOfBox_intoBox,
    (hasMFDerivAt_inclusion x).mfderiv] at hcomp
  intro v w hvw
  exact (DFunLike.congr_fun hcomp v).trans ((congrArg
    (mfderiv (𝓡 3) 𝓘(ℝ, (ℝ × ℝ) × ℝ) outOfBox (intoBox x)) hvw).trans
      (DFunLike.congr_fun hcomp w).symm)

lemma bijective_differential_intoBox (x : Space) :
    Bijective (differential planeModel (𝓡 3) intoBox x) :=
  ⟨injective_differential_intoBox x, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := (differential planeModel (𝓡 3) intoBox x).toLinearMap) (by simp)).1
      (injective_differential_intoBox x)⟩

lemma isOrientationPreserving_intoBox :
    IsOrientationPreserving (thickeningOrientation planeOrientation) (standardOrientation 3)
      intoBox := by
  have : PreconnectedSpace openUnitInterval := Subtype.preconnectedSpace isPreconnected_Ioo
  intro x
  refine PreservesOrientationAt.of_isPreconnected isPreconnected_univ
    (fun y _ => (contMDiff_intoBox y).of_le (by simp))
    (fun y _ => bijective_differential_intoBox y) (mem_univ (ballMap 0)) ?_ (mem_univ x)
  refine PreservesOrientationAt.of_comp_right (f := ballMap)
    (isPositiveEmbedding_ballMap.isOrientationPreserving 0) ?_
    (contMDiff_intoBox.mdifferentiableAt (by simp))
    (contMDiff_ballMap.mdifferentiableAt (by simp))
  refine (preservesOrientation_self_iff_det_pos _ _).2 ?_
  have key : HasFDerivAt (intoBox ∘ ballMap) (fderiv ℝ (intoBox ∘ ballMap) 0) 0 :=
    ((contMDiff_intoBox.comp contMDiff_ballMap).contDiff.differentiable (by simp) 0).hasFDerivAt
  have hd : ∀ v, fderiv ℝ (intoBox ∘ ballMap) 0 v =
      !₂[5 / 3 * v 0, 5 / 3 * v 1, v 2] := by
    intro v
    have hg : ∀ i : Fin 3, i ≠ 2 → HasFDerivAt (fun p : EuclideanSpace ℝ (Fin 3) =>
        5 / 4 * p i / √(4 * (p 0 ^ 2 + p 1 ^ 2) + 9 / 16))
        ((5 / 3 : ℝ) • EuclideanSpace.proj (𝕜 := ℝ) i) 0 := by
      intro i _
      have h1 : HasFDerivAt (fun p : EuclideanSpace ℝ (Fin 3) => 5 / 4 * p i)
          ((5 / 4 : ℝ) • EuclideanSpace.proj (𝕜 := ℝ) i) 0 :=
        (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.const_mul _
      have h2 : DifferentiableAt ℝ (fun p : EuclideanSpace ℝ (Fin 3) =>
          (√(4 * (p 0 ^ 2 + p 1 ^ 2) + 9 / 16))⁻¹) 0 :=
        (DifferentiableAt.sqrt (by fun_prop) (by simp)).inv (by simp)
      refine ((h1.mul h2.hasFDerivAt).congr_fderiv ?_).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun p => by simp [div_eq_mul_inv])
      ext w
      have hr : √(9 / 16 : ℝ) = 3 / 4 := by
        rw [show (9 / 16 : ℝ) = (3 / 4) ^ 2 by norm_num, sqrt_sq (by norm_num)]
      simp [hr]
      ring
    have hz : HasFDerivAt (fun p : EuclideanSpace ℝ (Fin 3) => arctan (4 * p 2) / 4)
        (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)) 0 := by
      have h := (((hasDerivAt_id (0 : ℝ)).const_mul 4).arctan.div_const 4).comp_hasFDerivAt_of_eq
        (0 : EuclideanSpace ℝ (Fin 3)) (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).hasFDerivAt
        (by simp)
      refine h.congr_fderiv ?_
      simp
    ext i
    have hi : HasFDerivAt (fun p => (intoBox ∘ ballMap) p i)
        ((EuclideanSpace.proj (𝕜 := ℝ) i).comp (fderiv ℝ (intoBox ∘ ballMap) 0)) 0 :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp 0 key
    fin_cases i
    · exact DFunLike.congr_fun (hi.unique ((hg 0 (by decide)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun p => by
          simp [intoBox, intoBoxAmbient, ballMap, horizontal, radiusSq, mul_pow]; ring_nf))) v
    · exact DFunLike.congr_fun (hi.unique ((hg 1 (by decide)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun p => by
          simp [intoBox, intoBoxAmbient, ballMap, horizontal, radiusSq, mul_pow]; ring_nf))) v
    · exact DFunLike.congr_fun (hi.unique (hz.congr_of_eventuallyEq
        (Filter.Eventually.of_forall
            fun p => by simp [intoBox, intoBoxAmbient, ballMap, height]))) v
  set b := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
  rw [← LinearMap.det_toMatrix b, Matrix.det_fin_three]
  simp [LinearMap.toMatrix_apply, Closure.differential_eq_fderiv, hd, b]

/-- The circle lands on the standard trivial knot with vertical framing. -/
lemma tangentMap_intoBox_circleBand (t : ℝ) :
    ∃ p ∈ unknotModel ∩ modelBox,
      tangentMap planeModel (𝓡 3) intoBox (circleBand half t) = ⟨p, vertical⟩ := by
  refine ⟨intoBox (circleCurve t, half), ⟨⟨?_, by simp [intoBox, intoBoxAmbient, half]⟩,
    boxCore_subset (intoBox_mem_boxCore _)⟩, ?_⟩
  · rw [intoBox_radiusSq]
    have := sin_sq_add_cos_sq (2 * π * t)
    simp only [radiusSq, circleCurve]
    rw [← add_comm (sin _ ^ 2), this]
    norm_num
  · refine Bundle.TotalSpace.ext rfl (heq_of_eq ?_)
    show differential planeModel (𝓡 3) intoBox (circleCurve t, half) ((0, 0), (1 : ℝ)) = vertical
    rw [differential_intoBox]
    set c := circleCurve t
    have hF := (contDiff_intoBoxAmbient.differentiable (by simp) (c, (1 / 2 : ℝ))).hasFDerivAt
    have h1 := hF.comp_hasDerivAt (1 / 2 : ℝ)
      ((hasDerivAt_const (1 / 2 : ℝ) c).prodMk (hasDerivAt_id (1 / 2 : ℝ)))
    have h2 : HasDerivAt (fun s : ℝ => intoBoxAmbient (c, s)) vertical (1 / 2) := by
      have e : (fun s : ℝ => intoBoxAmbient (c, s)) =
          fun s => intoBoxAmbient (c, 0) + s • vertical := by
        funext s
        ext i
        fin_cases i <;> simp [intoBoxAmbient, vertical]
        ring
      rw [e]
      simpa using ((hasDerivAt_id (1 / 2 : ℝ)).smul_const vertical).const_add
          (intoBoxAmbient (c, 0))
    exact h1.unique h2

/-- The image of the circle is the whole framed trivial knot. -/
lemma image_intoBox_circleKnot :
    tangentMap planeModel (𝓡 3) intoBox '' (circleKnot half).support =
      (fun p => ⟨p, vertical⟩) '' (unknotModel ∩ modelBox) := by
  ext v
  constructor
  · rintro ⟨w, hw, rfl⟩
    obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hw
    obtain ⟨p, hp, e⟩ := tangentMap_intoBox_circleBand t
    exact ⟨p, hp, e.symm⟩
  · rintro ⟨p, ⟨⟨h01, h2⟩, -⟩, rfl⟩
    set z : ℂ := ⟨2 * p 0, 2 * p 1⟩ with hz
    have hn : ‖z‖ = 1 := by
      rw [Complex.norm_def, hz, Complex.normSq_mk, Real.sqrt_eq_one]
      linarith
    refine ⟨circleBand half (Complex.arg z / (2 * π)), mem_iUnion.2
        ⟨⟨0, Nat.one_pos⟩, ⟨_, rfl⟩⟩, ?_⟩
    obtain ⟨q, -, e⟩ := tangentMap_intoBox_circleBand (Complex.arg z / (2 * π))
    rw [e]
    obtain rfl : intoBox (circleCurve (Complex.arg z / (2 * π)), half) = q :=
      congrArg Bundle.TotalSpace.proj e
    have hc : cos (Complex.arg z) = 2 * p 0 := by
      rw [Complex.cos_arg (norm_ne_zero_iff.1 (by rw [hn]; norm_num)), hn, div_one]
    have hs : sin (Complex.arg z) = 2 * p 1 := by rw [Complex.sin_arg, hn, div_one]
    have ea : 2 * π * (Complex.arg z / (2 * π)) = Complex.arg z := by field_simp
    have hr : √(radiusSq (circleCurve (Complex.arg z / (2 * π))) + 9 / 16) = 5 / 4 := by
      rw [radiusSq, circleCurve, cos_sq_add_sin_sq, show (1 : ℝ) + 9 / 16 = (5 / 4) ^ 2 by norm_num,
        sqrt_sq (by norm_num)]
    congr 1
    ext i
    fin_cases i
    · show 5 / 8 * cos (2 * π * (Complex.arg z / (2 * π))) / _ = p 0
      rw [hr, ea, hc]; ring
    · show 5 / 8 * sin (2 * π * (Complex.arg z / (2 * π))) / _ = p 1
      rw [hr, ea, hs]; ring
    · show (1 / 2 : ℝ) - 1 / 2 = p 2
      rw [h2]; ring

end Canon.Skein.PlanarCircle

namespace Canon.SkeinModule

open Skein Skein.PlanarCircle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {o : ManifoldOrientation I M} {R : Type*} [CommRing R] {A : Rˣ} {P : Polynomial R}

omit [T2Space M] [I.Boundaryless] in
/-- Pairing the class of an empty link with a skein is the image of that skein. -/
lemma union₂_mk_empty {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    [FiniteDimensional ℝ E₂] {H₂ : Type*} [TopologicalSpace H₂] {I₂ : ModelWithCorners ℝ E₂ H₂}
    {M₂ : Type*} [TopologicalSpace M₂] [ChartedSpace H₂ M₂] [IsManifold I₂ ∞ M₂]
    {o₂ : ManifoldOrientation I₂ M₂} {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [FiniteDimensional ℝ E₁] {H₁ : Type*} [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ E₁ H₁}
    {M₁ : Type*} [TopologicalSpace M₁] [ChartedSpace H₁ M₁] [IsManifold I₁ ∞ M₁]
    {o₁ : ManifoldOrientation I₁ M₁} {f : M₁ → M} {g : M₂ → M} (hf : ContMDiff I₁ I ∞ f)
    (hinj : Injective f) (ho : IsOrientationPreserving o₁ o f) (hg : ContMDiff I₂ I ∞ g)
    (hginj : Injective g) (hgo : IsOrientationPreserving o₂ o g)
    (hfg : Disjoint (range f) (range g)) (y : SkeinModule o₂ R A) :
    union₂ R A hf hinj ho hg hginj hgo hfg (mk o₁ R A (FramedLink.emptyLink I₁ M₁)) y =
      map R A hg hginj hgo y := by
  refine LinearMap.congr_fun (hom_ext (g := union₂ R A hf hinj ho hg hginj hgo hfg _) fun L => ?_) y
  rw [union₂_mk, map_mk]
  exact mk_eq_mk_of_isIsotopic (FramedLink.empty_union _ _ rfl _)

/-- Threading a polynomial along a link with a trivial circle added multiplies the threaded skein
by the value of the polynomial at `-(A² + A⁻²)`. -/
theorem IsThreading.of_trivialCircleExtension {L L' : FramedLink I M}
    (h : IsTrivialCircleExtension o L L') {x : SkeinModule o R A} (hx : IsThreading o A P L x) :
    IsThreading o A P L' (P.eval (-((A : R) ^ 2 + (↑A⁻¹ : R) ^ 2)) • x) := by
  obtain ⟨φ, hφ, hdisj, hsupp⟩ := h
  have hφs : ContMDiff (𝓡 3) I ∞ φ := hφ.2.1
  have hψ : ContMDiff planeModel I ∞ (φ ∘ intoBox) := hφs.comp contMDiff_intoBox
  have hψi : Injective (φ ∘ intoBox) := hφ.1.injective.comp intoBox_injective
  have hψo : IsOrientationPreserving (thickeningOrientation planeOrientation) o (φ ∘ intoBox) :=
    hφ.isOrientationPreserving.comp isOrientationPreserving_intoBox
      (hφs.mdifferentiable (by simp)) (contMDiff_intoBox.mdifferentiable (by simp))
  let U : TopologicalSpace.Opens M :=
    ⟨(φ '' boxCore)ᶜ, (isCompact_boxCore.image hφs.continuous).isClosed.isOpen_compl⟩
  have hLU : L.image ⊆ U := fun p hp hp' =>
    hdisj.notMem_of_mem_left hp (image_mono boxCore_subset hp')
  obtain ⟨L₀, hL₀⟩ := L.exists_map_subtypeVal_eq U hLU
  have hUo := o.isOrientationPreserving_restrict U
  have hfg : Disjoint (range (φ ∘ intoBox)) (range (Subtype.val : U → M)) := by
    rw [disjoint_left]
    rintro _ ⟨y, rfl⟩ ⟨u, hu⟩
    exact u.2 ⟨_, intoBox_mem_boxCore y, hu.symm⟩
  obtain ⟨y, hy, -⟩ := existsUnique_isThreading (o.restrict U) A P L₀
  have hxy : x = SkeinModule.map R A contMDiff_subtype_val Subtype.val_injective hUo y := by
    refine hx.unique ?_
    have := hy.map contMDiff_subtype_val Subtype.val_injective hUo
    rwa [hL₀] at this
  have hd := FramedLink.disjoint_image_map (circleKnot half) hψ hψi hψo.injective_mfderiv
    (K := L₀.map contMDiff_subtype_val Subtype.val_injective hUo.injective_mfderiv)
    (by rw [FramedLink.image_map]; exact hfg.symm.mono_left (image_subset_range _ _))
  have hth := (isThreading_circleKnot A P).union hy hψ hψi hψo contMDiff_subtype_val
    Subtype.val_injective hUo hfg hd
  rw [map_smul, LinearMap.smul_apply, union₂_mk_empty, ← hxy] at hth
  refine (isThreading_congr (FramedLink.isIsotopic_of_support_eq ?_)).1 hth
  rw [FramedLink.support_union, FramedLink.support_map, hL₀, hsupp, union_comm, localPiece,
    tangentMap_comp (hφs.mdifferentiable (by simp)) (contMDiff_intoBox.mdifferentiable (by simp)),
    image_comp, image_intoBox_circleKnot, image_image]

end Canon.SkeinModule

end
