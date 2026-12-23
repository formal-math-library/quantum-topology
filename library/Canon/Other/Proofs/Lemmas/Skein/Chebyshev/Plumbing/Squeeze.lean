import Canon.Other.Proofs.Lemmas.Manifold.InverseFunction
import Canon.Other.Proofs.Lemmas.Skein.Chebyshev.Plumbing.RadialPush
import Canon.Other.Proofs.Lemmas.Skein.Torus.PuncturedCrossing
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# Squeezing the thickened punctured torus onto the two axes

The torus without the two axes is a plane with the puncture at its origin. Pushing this plane away
from the origin and shrinking the heights gives a smooth family of orientation preserving
embeddings of the thickened punctured torus into itself that starts at the identity and ends
inside any given neighbourhood of the axes at the middle height. It keeps the plumbing cores: the
axes at the middle height, together with a box around their meeting point.
-/

noncomputable section

open scoped Manifold ContDiff Topology
open Real Set Filter Function

namespace Canon.Skein.Plumbing

open Torus

/-- The square cut out of the torus by the two axes, as a plane centred at the puncture. -/
def squareChart (w : ℝ × ℝ) : Torus := angleMap 1 (π + 2 * arctan w.1, π + 2 * arctan w.2)

lemma exp_pi_add_two_arctan_ne_one (x : ℝ) : Circle.exp (π + 2 * arctan x) ≠ 1 := fun h => by
  rw [Circle.exp_eq_one] at h
  obtain ⟨m, hm⟩ := h
  have h1 := neg_pi_div_two_lt_arctan x
  have h2 := arctan_lt_pi_div_two x
  have h0 : (0 : ℝ) < m := by nlinarith [pi_pos]
  have h3 : (m : ℝ) < 1 := by nlinarith [pi_pos]
  have : 0 < m := mod_cast h0
  have : m < 1 := mod_cast h3
  omega

lemma exp_pi_add_two_arctan_injective : Injective fun x => Circle.exp (π + 2 * arctan x) := by
  intro x y h
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 h
  have h1 := neg_pi_div_two_lt_arctan x
  have h2 := arctan_lt_pi_div_two x
  have h3 := neg_pi_div_two_lt_arctan y
  have h4 := arctan_lt_pi_div_two y
  have h0 : (-1 : ℝ) < m := by nlinarith [pi_pos]
  have h5 : (m : ℝ) < 1 := by nlinarith [pi_pos]
  have : -1 < m := mod_cast h0
  have : m < 1 := mod_cast h5
  obtain rfl : m = 0 := by omega
  exact arctan_injective (by simpa using hm)

lemma exists_exp_pi_add_two_arctan {z : Circle} (hz : z ≠ 1) :
    ∃ x, Circle.exp (π + 2 * arctan x) = z := by
  set a := Complex.arg (Circle.exp π * z : Circle)
  have ha : Circle.exp a = Circle.exp π * z := Circle.exp_arg _
  have hne : a ≠ π := fun h => hz <| by
    rw [h] at ha
    simpa using ha.symm
  have hlt := (Complex.arg_le_pi _).lt_of_ne hne
  have hgt := Complex.neg_pi_lt_arg ((Circle.exp π * z : Circle) : ℂ)
  refine ⟨tan (a / 2), ?_⟩
  rw [arctan_tan (by linarith) (by linarith), show 2 * (a / 2) = a by ring, Circle.exp_add, ha,
    ← mul_assoc, ← Circle.exp_add]
  simp [← two_mul]

lemma squareChart_apply (w : ℝ × ℝ) : squareChart w =
    (Circle.exp (π + 2 * arctan w.1), Circle.exp (π + 2 * arctan w.2)) := by
  simp [squareChart, angleMap]

lemma mem_range_squareChart {z : Torus} : z ∈ range squareChart ↔ z.1 ≠ 1 ∧ z.2 ≠ 1 := by
  constructor
  · rintro ⟨w, rfl⟩
    rw [squareChart_apply]
    exact ⟨exp_pi_add_two_arctan_ne_one _, exp_pi_add_two_arctan_ne_one _⟩
  · rintro ⟨h1, h2⟩
    obtain ⟨x, hx⟩ := exists_exp_pi_add_two_arctan h1
    obtain ⟨y, hy⟩ := exists_exp_pi_add_two_arctan h2
    exact ⟨(x, y), by rw [squareChart_apply, hx, hy]⟩

lemma squareChart_injective : Injective squareChart := fun v w h => by
  simp only [squareChart_apply, Prod.ext_iff] at h
  exact Prod.ext (exp_pi_add_two_arctan_injective h.1) (exp_pi_add_two_arctan_injective h.2)

lemma squareChart_eq_puncture {w : ℝ × ℝ} : squareChart w = puncture ↔ w = 0 := by
  have h : squareChart 0 = puncture := by simp [squareChart_apply, puncture]
  rw [← h]
  exact squareChart_injective.eq_iff

/-- The real part of a coordinate of the square grows with the distance from the puncture. -/
lemma re_exp_pi_add_two_arctan (x : ℝ) :
    (Circle.exp (π + 2 * arctan x) : ℂ).re = 1 - 2 / (1 + x ^ 2) := by
  rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_re, cos_add, cos_pi, sin_pi, cos_two_mul,
    cos_sq_arctan]
  ring

lemma contDiff_squareAngles :
    ContDiff ℝ ∞ fun w : ℝ × ℝ => (π + 2 * arctan w.1, π + 2 * arctan w.2) :=
  (contDiff_const.add (contDiff_const.mul (contDiff_arctan.comp contDiff_fst))).prodMk
    (contDiff_const.add (contDiff_const.mul (contDiff_arctan.comp contDiff_snd)))

lemma contMDiff_squareChart : ContMDiff 𝓘(ℝ, ℝ × ℝ) ((𝓡 1).prod (𝓡 1)) ∞ squareChart :=
  (contMDiff_angleMap 1).comp contDiff_squareAngles.contMDiff

lemma bijective_mfderiv_squareChart (w : ℝ × ℝ) :
    Bijective (mfderiv 𝓘(ℝ, ℝ × ℝ) ((𝓡 1).prod (𝓡 1)) squareChart w) := by
  have h1 : HasFDerivAt (fun w : ℝ × ℝ => (π + 2 * arctan w.1, π + 2 * arctan w.2))
      (((2 * (1 / (1 + w.1 ^ 2))) • ContinuousLinearMap.fst ℝ ℝ ℝ).prod
        ((2 * (1 / (1 + w.2 ^ 2))) • ContinuousLinearMap.snd ℝ ℝ ℝ)) w :=
    ((((hasDerivAt_arctan w.1).const_mul 2).const_add π).comp_hasFDerivAt w hasFDerivAt_fst).prodMk
      ((((hasDerivAt_arctan w.2).const_mul 2).const_add π).comp_hasFDerivAt w hasFDerivAt_snd)
  have hd : mfderiv 𝓘(ℝ, ℝ × ℝ) ((𝓡 1).prod (𝓡 1)) squareChart w =
      (mfderiv 𝓘(ℝ, ℝ × ℝ) ((𝓡 1).prod (𝓡 1)) (angleMap 1)
        (π + 2 * arctan w.1, π + 2 * arctan w.2)).comp
        (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ)
          (fun w : ℝ × ℝ => (π + 2 * arctan w.1, π + 2 * arctan w.2)) w) :=
    mfderiv_comp w ((contMDiff_angleMap 1).mdifferentiableAt (by simp))
      h1.differentiableAt.mdifferentiableAt
  rw [hd, mfderiv_eq_fderiv, h1.fderiv]
  refine (isOrientationPreserving_angleMap _).bijective.comp ⟨fun a b hab => ?_, fun v => ?_⟩
  · have e1 : 2 * (1 / (1 + w.1 ^ 2)) * a.1 = 2 * (1 / (1 + w.1 ^ 2)) * b.1 :=
      congrArg Prod.fst hab
    have e2 : 2 * (1 / (1 + w.2 ^ 2)) * a.2 = 2 * (1 / (1 + w.2 ^ 2)) * b.2 :=
      congrArg Prod.snd hab
    exact Prod.ext (mul_left_cancel₀ (by positivity) e1) (mul_left_cancel₀ (by positivity) e2)
  · refine ⟨(v.1 / (2 * (1 / (1 + w.1 ^ 2))), v.2 / (2 * (1 / (1 + w.2 ^ 2)))), ?_⟩
    have e1 : (0 : ℝ) < 2 * (1 / (1 + w.1 ^ 2)) := by positivity
    have e2 : (0 : ℝ) < 2 * (1 / (1 + w.2 ^ 2)) := by positivity
    exact Prod.ext (mul_div_cancel₀ v.1 e1.ne') (mul_div_cancel₀ v.2 e2.ne')

lemma isOpenEmbedding_squareChart : Topology.IsOpenEmbedding squareChart :=
  .of_continuous_injective_isOpenMap contMDiff_squareChart.continuous squareChart_injective
    (isOpenMap_of_bijective_mfderiv (contMDiff_squareChart.of_le (by simp))
      bijective_mfderiv_squareChart)

/-- The coordinates of a point of the square. -/
def squareCoord : Torus → ℝ × ℝ := invFunOn squareChart univ

lemma squareCoord_squareChart (w : ℝ × ℝ) : squareCoord (squareChart w) = w :=
  squareChart_injective.injOn.leftInvOn_invFunOn (mem_univ w)

lemma contMDiffAt_squareCoord (w : ℝ × ℝ) :
    ContMDiffAt ((𝓡 1).prod (𝓡 1)) 𝓘(ℝ, ℝ × ℝ) ∞ squareCoord (squareChart w) :=
  (map_nhds_and_contMDiffAt_invFunOn isOpen_univ contMDiff_squareChart.contMDiffOn
    squareChart_injective.injOn (mem_univ w) (bijective_mfderiv_squareChart w)).2

namespace Push

variable (P : Push)

open Classical in
/-- The push at time `s`, carried to the torus and extended to the axes by the identity. -/
def onTorus (s : ℝ) (z : Torus) : Torus :=
  if z ∈ range squareChart then squareChart (P.toFun s (squareCoord z)) else z

lemma onTorus_squareChart (s : ℝ) (w : ℝ × ℝ) :
    P.onTorus s (squareChart w) = squareChart (P.toFun s w) := by
  rw [onTorus, if_pos ⟨w, rfl⟩, squareCoord_squareChart]

lemma onTorus_of_notMem {z : Torus} (hz : z ∉ range squareChart) (s : ℝ) : P.onTorus s z = z :=
  if_neg hz

lemma onTorus_zero (z : Torus) : P.onTorus 0 z = z := by
  by_cases hz : z ∈ range squareChart
  · obtain ⟨w, rfl⟩ := hz
    rw [onTorus_squareChart, toFun_zero]
  · exact P.onTorus_of_notMem hz 0

lemma onTorus_eq_self (s : ℝ) {z : Torus}
    (hz : z ∉ squareChart '' {w | radiusSq w < 2 * P.cutoff}) : P.onTorus s z = z := by
  by_cases h : z ∈ range squareChart
  · obtain ⟨w, rfl⟩ := h
    rw [onTorus_squareChart, P.toFun_eq_self_of_le s (not_lt.1 fun h' => hz ⟨w, h', rfl⟩)]
  · exact P.onTorus_of_notMem h s

lemma onTorus_ne_puncture (s : ℝ) {z : Torus} (hz : z ≠ puncture) :
    P.onTorus s z ≠ puncture := by
  by_cases h : z ∈ range squareChart
  · obtain ⟨w, rfl⟩ := h
    rw [onTorus_squareChart, Ne, squareChart_eq_puncture]
    exact P.toFun_ne_zero s (squareChart_eq_puncture.not.1 hz)
  · rwa [P.onTorus_of_notMem h]

lemma injOn_onTorus (s : ℝ) : InjOn (P.onTorus s) {z | z ≠ puncture} := by
  intro y hy z hz h
  by_cases h1 : y ∈ range squareChart <;> by_cases h2 : z ∈ range squareChart
  · obtain ⟨v, rfl⟩ := h1
    obtain ⟨w, rfl⟩ := h2
    rw [onTorus_squareChart, onTorus_squareChart] at h
    exact congrArg _ (P.injOn_toFun s (squareChart_eq_puncture.not.1 hy)
      (squareChart_eq_puncture.not.1 hz) (squareChart_injective h))
  · obtain ⟨v, rfl⟩ := h1
    rw [onTorus_squareChart, P.onTorus_of_notMem h2] at h
    exact absurd ⟨_, h⟩ h2
  · obtain ⟨w, rfl⟩ := h2
    rw [onTorus_squareChart, P.onTorus_of_notMem h1] at h
    exact absurd ⟨_, h.symm⟩ h1
  · rwa [P.onTorus_of_notMem h1, P.onTorus_of_notMem h2] at h

/-- The closed disc outside which a push moves nothing. -/
lemma isCompact_moved : IsCompact {w : ℝ × ℝ | radiusSq w ≤ 2 * P.cutoff} :=
  (isCompact_closedBall (0 : ℝ × ℝ) √(2 * P.cutoff)).of_isClosed_subset
    (isClosed_le contDiff_radiusSq.continuous continuous_const) fun w hw => by
      rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, max_le_iff, norm_eq_abs,
        norm_eq_abs]
      have hw' : w.1 ^ 2 + w.2 ^ 2 ≤ 2 * P.cutoff := hw
      constructor <;> refine Real.le_sqrt_of_sq_le ?_ <;> rw [sq_abs] <;>
        nlinarith [sq_nonneg w.1, sq_nonneg w.2]

lemma onTorus_eventuallyEq_self {z : Torus}
    (hz : z ∉ squareChart '' {w | radiusSq w ≤ 2 * P.cutoff}) :
    ∀ᶠ y in 𝓝 z, ∀ s, P.onTorus s y = y :=
  ((P.isCompact_moved.image contMDiff_squareChart.continuous).isClosed.isOpen_compl.eventually_mem
    hz).mono fun _ hy s => P.onTorus_eq_self s fun ⟨w, hw, e⟩ =>
      hy ⟨w, (show radiusSq w < _ from hw).le, e⟩

lemma contMDiffAt_onTorus (s : ℝ) {z : Torus} (hz : z ≠ puncture) :
    ContMDiffAt (𝓘(ℝ).prod ((𝓡 1).prod (𝓡 1))) ((𝓡 1).prod (𝓡 1)) ∞
      (fun p : ℝ × Torus => P.onTorus p.1 p.2) (s, z) := by
  by_cases h : z ∈ range squareChart
  · obtain ⟨w, rfl⟩ := h
    have hpush : ContMDiffAt 𝓘(ℝ, ℝ × (ℝ × ℝ)) 𝓘(ℝ, ℝ × ℝ) ∞
        (fun p : ℝ × (ℝ × ℝ) => P.toFun p.1 p.2) (s, w) :=
      (P.contDiffAt_toFun (p := (s, w)) (squareChart_eq_puncture.not.1 hz)).contMDiffAt
    have hcoord : ContMDiffAt (𝓘(ℝ).prod ((𝓡 1).prod (𝓡 1))) 𝓘(ℝ, ℝ × ℝ) ∞
        (fun p : ℝ × Torus => squareCoord p.2) (s, squareChart w) :=
      ContMDiffAt.comp (s, squareChart w) (g := squareCoord) (f := Prod.snd)
        (contMDiffAt_squareCoord w) contMDiffAt_snd
    have hin : ContMDiffAt (𝓘(ℝ).prod ((𝓡 1).prod (𝓡 1))) 𝓘(ℝ, ℝ × (ℝ × ℝ)) ∞
        (fun p : ℝ × Torus => (p.1, squareCoord p.2)) (s, squareChart w) :=
      ContMDiffAt.prodMk_space
        (contMDiffAt_fst (I := 𝓘(ℝ)) (J := (𝓡 1).prod (𝓡 1)) (n := ∞) (p := (s, squareChart w)))
        hcoord
    have hout : ContMDiffAt 𝓘(ℝ, ℝ × (ℝ × ℝ)) ((𝓡 1).prod (𝓡 1)) ∞
        (squareChart ∘ fun p : ℝ × (ℝ × ℝ) => P.toFun p.1 p.2) (s, w) :=
      contMDiff_squareChart.contMDiffAt.comp (s, w) hpush
    refine (ContMDiffAt.comp_of_eq hout hin ?_).congr_of_eventuallyEq ?_
    · exact Prod.ext rfl (squareCoord_squareChart w)
    have hev : ∀ᶠ p in 𝓝 (s, squareChart w), p.2 ∈ range squareChart :=
      continuous_snd.continuousAt.eventually_mem
        (isOpenEmbedding_squareChart.isOpen_range.mem_nhds ⟨w, rfl⟩)
    filter_upwards [hev] with p hp
    simp [onTorus, if_pos hp]
  · refine contMDiffAt_snd.congr_of_eventuallyEq ?_
    have hz' : z ∉ squareChart '' {w | radiusSq w ≤ 2 * P.cutoff} :=
      fun hm => h (image_subset_range _ _ hm)
    filter_upwards [(continuousAt_snd (p := (s, z))).eventually
      (P.onTorus_eventuallyEq_self hz')] with p hp
    exact hp p.1

lemma contMDiffAt_onTorus_time (s : ℝ) {z : Torus} (hz : z ≠ puncture) :
    ContMDiffAt ((𝓡 1).prod (𝓡 1)) ((𝓡 1).prod (𝓡 1)) ∞ (P.onTorus s) z :=
  (P.contMDiffAt_onTorus s hz).comp z (contMDiffAt_const.prodMk contMDiffAt_id)

lemma bijective_differential_onTorus (s : ℝ) {z : Torus} (hz : z ≠ puncture) :
    Bijective (differential ((𝓡 1).prod (𝓡 1)) ((𝓡 1).prod (𝓡 1)) (P.onTorus s) z) := by
  by_cases h : z ∈ range squareChart
  · obtain ⟨w, rfl⟩ := h
    have hw := squareChart_eq_puncture.not.1 hz
    have hpd : DifferentiableAt ℝ (P.toFun s) w :=
      ((P.contDiffAt_toFun (p := (s, w)) hw).comp w
        (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by simp)
    have e := mfderiv_comp w ((P.contMDiffAt_onTorus_time s hz).mdifferentiableAt (by simp))
      (contMDiff_squareChart.mdifferentiableAt (by simp))
    rw [show P.onTorus s ∘ squareChart = squareChart ∘ P.toFun s from
      funext fun v => P.onTorus_squareChart s v,
      mfderiv_comp w (contMDiff_squareChart.mdifferentiableAt (by simp)) hpd.mdifferentiableAt,
      mfderiv_eq_fderiv] at e
    have hb : Bijective (fderiv ℝ (P.toFun s) w) :=
      ⟨P.injective_fderiv_toFun s hw, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
        (f := (fderiv ℝ (P.toFun s) w).toLinearMap) rfl).1 (P.injective_fderiv_toFun s hw)⟩
    have h2 := (bijective_mfderiv_squareChart (P.toFun s w)).comp hb
    refine (Bijective.of_comp_iff _ (bijective_mfderiv_squareChart w)).1 ?_
    exact (congrArg Bijective (congrArg DFunLike.coe e)).mp h2
  · have he : P.onTorus s =ᶠ[𝓝 z] id :=
      (P.onTorus_eventuallyEq_self fun hm => h (image_subset_range _ _ hm)).mono fun y hy => hy s
    rw [differential, he.mfderiv_eq, mfderiv_id]
    exact bijective_id

/-- The push at time `s` on the punctured torus. -/
def onPunctured (s : ℝ) (p : punctured) : punctured :=
  ⟨P.onTorus s p, P.onTorus_ne_puncture s p.2⟩

lemma contMDiff_onPunctured :
    ContMDiff (𝓘(ℝ).prod ((𝓡 1).prod (𝓡 1))) ((𝓡 1).prod (𝓡 1)) ∞
      fun p : ℝ × punctured => P.onPunctured p.1 p.2 := by
  rw [← ContMDiff.subtypeVal_comp_iff]
  intro x
  have hin : ContMDiffAt (𝓘(ℝ).prod ((𝓡 1).prod (𝓡 1))) (𝓘(ℝ).prod ((𝓡 1).prod (𝓡 1))) ∞
      (fun x : ℝ × punctured => (x.1, (x.2 : Torus))) x :=
    contMDiffAt_fst.prodMk (contMDiff_subtype_val.comp contMDiff_snd).contMDiffAt
  exact ContMDiffAt.comp x (g := fun q : ℝ × Torus => P.onTorus q.1 q.2)
    (P.contMDiffAt_onTorus x.1 x.2.2) hin

lemma contMDiff_onPunctured_time (s : ℝ) :
    ContMDiff ((𝓡 1).prod (𝓡 1)) ((𝓡 1).prod (𝓡 1)) ∞ (P.onPunctured s) :=
  P.contMDiff_onPunctured.comp (contMDiff_const.prodMk contMDiff_id)

lemma onPunctured_zero (p : punctured) : P.onPunctured 0 p = p := Subtype.ext (P.onTorus_zero p)

lemma onPunctured_injective (s : ℝ) : Injective (P.onPunctured s) := fun p q h =>
  Subtype.ext (P.injOn_onTorus s p.2 q.2 (congrArg Subtype.val h))

lemma isOrientationPreserving_onPunctured (s : ℝ) :
    IsOrientationPreserving puncturedOrientation puncturedOrientation (P.onPunctured s) := by
  set f : punctured → Torus := fun p => P.onTorus s p with hfdef
  have hf : ∀ p, ContMDiffAt ((𝓡 1).prod (𝓡 1)) ((𝓡 1).prod (𝓡 1)) ∞ f p := fun p =>
    (P.contMDiffAt_onTorus_time s p.2).comp p contMDiff_subtype_val.contMDiffAt
  have hval : ∀ q : punctured, PreservesOrientationAt puncturedOrientation orientation
      Subtype.val q := fun q => orientation.isOrientationPreserving_comap _ _ _ q
  have hvd : ∀ q : punctured, MDifferentiableAt ((𝓡 1).prod (𝓡 1)) ((𝓡 1).prod (𝓡 1))
      (Subtype.val : punctured → Torus) q := fun q =>
    (contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp)
  have hb : ∀ p, Bijective (differential ((𝓡 1).prod (𝓡 1)) ((𝓡 1).prod (𝓡 1)) f p) := fun p => by
    rw [hfdef, show (fun q : punctured => P.onTorus s q) = P.onTorus s ∘ Subtype.val from rfl,
      differential_comp ((P.contMDiffAt_onTorus_time s p.2).mdifferentiableAt (by simp)) (hvd p)]
    exact (P.bijective_differential_onTorus s p.2).comp (hval p).bijective
  have hfix : ∀ p : punctured, (p : Torus) ∉ squareChart '' {w | radiusSq w ≤ 2 * P.cutoff} →
      PreservesOrientationAt puncturedOrientation orientation f p := fun p hp =>
    (hval p).congr <| (continuous_subtype_val.continuousAt.eventually
      (P.onTorus_eventuallyEq_self hp)).mono fun q hq => hq s
  have hall : ∀ p, PreservesOrientationAt puncturedOrientation orientation f p := by
    intro p
    by_cases hp : (p : Torus) ∈ range squareChart
    swap
    · exact hfix p fun hm => hp (image_subset_range _ _ hm)
    set T : Set punctured := Subtype.val ⁻¹' range squareChart with hT
    have hTc : IsPreconnected T := by
      rw [← Topology.IsInducing.subtypeVal.isPreconnected_image, hT]
      convert ((isConnected_compl_singleton_of_one_lt_rank (E := ℝ × ℝ)
        (by simp; norm_num) 0).isPreconnected.image squareChart
          contMDiff_squareChart.continuous.continuousOn) using 1
      ext z
      constructor
      · rintro ⟨q, ⟨w, hq⟩, rfl⟩
        exact ⟨w, fun hw => q.2 (hq ▸ squareChart_eq_puncture.2 hw), hq⟩
      · rintro ⟨w, hw, rfl⟩
        exact ⟨⟨squareChart w, squareChart_eq_puncture.not.2 hw⟩, ⟨w, rfl⟩, rfl⟩
    set w₀ : ℝ × ℝ := (2 * P.cutoff + 1, 0)
    have hw₀ : 2 * P.cutoff < radiusSq w₀ := by
      show _ < (2 * P.cutoff + 1) ^ 2 + (0 : ℝ) ^ 2
      nlinarith [P.cutoff_pos]
    have hw0' : w₀ ≠ 0 := fun h => by
      have := congrArg Prod.fst h
      simp only [w₀, Prod.fst_zero] at this
      linarith [P.cutoff_pos]
    refine PreservesOrientationAt.of_isPreconnected hTc (fun q _ => (hf q).of_le (by simp))
      (fun q _ => hb q) (x := ⟨squareChart w₀, squareChart_eq_puncture.not.2 hw0'⟩) ⟨w₀, rfl⟩
      (hfix _ ?_) hp
    rintro ⟨w, hw, e⟩
    rw [squareChart_injective e] at hw
    exact absurd hw (not_le.2 hw₀)
  exact fun p => (hval (P.onPunctured s p)).of_comp_left (hall p) (hvd _)
    ((P.contMDiff_onPunctured_time s).mdifferentiableAt (by simp))

/-- A push moves no real part of a coordinate down. -/
lemma re_le_re_onPunctured (s : ℝ) (p : punctured) :
    ((p : Torus).1 : ℂ).re ≤ ((P.onPunctured s p : Torus).1 : ℂ).re ∧
      ((p : Torus).2 : ℂ).re ≤ ((P.onPunctured s p : Torus).2 : ℂ).re := by
  show _ ≤ ((P.onTorus s p).1 : ℂ).re ∧ _ ≤ ((P.onTorus s p).2 : ℂ).re
  by_cases hp : (p : Torus) ∈ range squareChart
  · obtain ⟨w, hw⟩ := hp
    obtain ⟨h1, h2⟩ := P.sq_le_sq_toFun s w
    rw [← hw, onTorus_squareChart, squareChart_apply, squareChart_apply,
      re_exp_pi_add_two_arctan, re_exp_pi_add_two_arctan, re_exp_pi_add_two_arctan,
      re_exp_pi_add_two_arctan]
    constructor <;> gcongr
  · rw [P.onTorus_of_notMem hp]
    exact ⟨le_rfl, le_rfl⟩

end Push

/-- The two axes of the punctured torus. -/
def axes : Set punctured := {p | (p : Torus).1 = 1 ∨ (p : Torus).2 = 1}

lemma image_val_axes : Subtype.val '' axes = {z : Torus | z.1 = 1 ∨ z.2 = 1} := by
  refine Subset.antisymm
      (by rintro _ ⟨p, hp, rfl⟩; exact hp) fun z hz => ⟨⟨z, fun h => ?_⟩, hz, rfl⟩
  rw [mem_singleton_iff] at h
  subst h
  exact hz.elim Circle.exp_pi_ne_one Circle.exp_pi_ne_one

lemma isCompact_axes : IsCompact axes := by
  rw [Topology.IsEmbedding.subtypeVal.isCompact_iff, image_val_axes]
  exact ((isClosed_eq continuous_fst continuous_const).union
    (isClosed_eq continuous_snd continuous_const)).isCompact

/-- Every neighbourhood of the axes is reached by some push. -/
lemma exists_push_into {U : Set punctured} (hU : IsOpen U) (hA : axes ⊆ U) :
    ∃ P : Push, ∀ p, P.onPunctured 1 p ∈ U := by
  have hUT : IsOpen (Subtype.val '' U) := punctured.isOpen.isOpenMap_subtype_val _ hU
  have hsub : (Subtype.val '' U)ᶜ ⊆ range squareChart := fun z hz =>
    mem_range_squareChart.2 <| not_or.1 fun h => hz <| image_mono hA <| by
      rw [image_val_axes]; exact h
  have hK : IsCompact (squareChart ⁻¹' (Subtype.val '' U)ᶜ) := by
    rw [isOpenEmbedding_squareChart.isEmbedding.isCompact_iff, image_preimage_eq_of_subset hsub]
    exact hUT.isClosed_compl.isCompact
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn contDiff_radiusSq.continuous.continuousOn
  obtain ⟨P, hP⟩ := exists_push (C + 1)
  refine ⟨P, fun p => ?_⟩
  by_cases hp : (p : Torus) ∈ range squareChart
  · obtain ⟨w, hw⟩ := hp
    have hw0 : w ≠ 0 := fun h => p.2 (by rw [← hw]; exact squareChart_eq_puncture.2 h)
    have hmem : squareChart (P.toFun 1 w) ∈ Subtype.val '' U := by
      by_contra hn
      have h1 := (le_abs_self _).trans (hC _ hn)
      rw [P.radiusSq_toFun 1 hw0] at h1
      linarith [P.radius_le_add_added_one (radiusSq_nonneg w)]
    obtain ⟨q, hq, hqe⟩ := hmem
    convert hq
    refine Subtype.ext ?_
    rw [hqe, ← P.onTorus_squareChart, hw]
    rfl
  · rw [show P.onPunctured 1 p = p from Subtype.ext (P.onTorus_of_notMem hp 1)]
    exact hA (or_iff_not_imp_left.2 fun h1 => by_contra fun h2 => hp
      (mem_range_squareChart.2 ⟨h1, h2⟩))

/-- The part of the thickened punctured torus that a plumbing prescribes: the axes at the middle
height and the box of angles with cosines at least `c` and heights within `b` of the middle. -/
def core (c b : ℝ) : Set (punctured × openUnitInterval) :=
  axes ×ˢ {middleHeight} ∪
    {x | (c ≤ ((x.1 : Torus).1 : ℂ).re ∧ c ≤ ((x.1 : Torus).2 : ℂ).re) ∧
      |(x.2 : ℝ) - 1 / 2| ≤ b}

lemma isCompact_core {c b : ℝ} (hc : -1 < c) (hb : b < 1 / 2) : IsCompact (core c b) := by
  have h1 : IsCompact {p : punctured | c ≤ ((p : Torus).1 : ℂ).re ∧ c ≤ ((p : Torus).2 : ℂ).re} :=
      by
    rw [Topology.IsEmbedding.subtypeVal.isCompact_iff]
    have he : Subtype.val '' {p : punctured | c ≤ ((p : Torus).1 : ℂ).re ∧
        c ≤ ((p : Torus).2 : ℂ).re} = {z : Torus | c ≤ (z.1 : ℂ).re ∧ c ≤ (z.2 : ℂ).re} := by
      refine Subset.antisymm (by rintro _ ⟨p, hp, rfl⟩; exact hp) fun z hz =>
        ⟨⟨z, fun h => ?_⟩, hz, rfl⟩
      rw [mem_singleton_iff] at h
      subst h
      have h1 := hz.1
      rw [puncture, Circle.coe_exp, Complex.exp_ofReal_mul_I_re, cos_pi] at h1
      linarith
    rw [he]
    have hcl : IsClosed {z : Torus | c ≤ (z.1 : ℂ).re ∧ c ≤ (z.2 : ℂ).re} :=
      (isClosed_le continuous_const
        (Complex.continuous_re.comp (continuous_subtype_val.comp continuous_fst))).inter
      (isClosed_le continuous_const
        (Complex.continuous_re.comp (continuous_subtype_val.comp continuous_snd)))
    exact hcl.isCompact
  have h2 : IsCompact {t : openUnitInterval | |(t : ℝ) - 1 / 2| ≤ b} := by
    rw [Topology.IsEmbedding.subtypeVal.isCompact_iff]
    have he : Subtype.val '' {t : openUnitInterval | |(t : ℝ) - 1 / 2| ≤ b} =
        {t : ℝ | |t - 1 / 2| ≤ b} := by
      refine Subset.antisymm (by rintro _ ⟨t, ht, rfl⟩; exact ht) fun t ht =>
        ⟨⟨t, ⟨?_, ?_⟩⟩, ht, rfl⟩ <;> linarith [(abs_le.1 (show |t - 1 / 2| ≤ b from ht)).1,
          (abs_le.1 (show |t - 1 / 2| ≤ b from ht)).2]
    rw [he]
    simpa [Real.closedBall_eq_Icc, Real.dist_eq, Metric.closedBall] using
      isCompact_closedBall (1 / 2 : ℝ) b
  exact (isCompact_axes.prod isCompact_singleton).union (h1.prod h2)

/-- The height moved towards the middle, at time `s` by the factor `d` once `s` reaches `1`. -/
def squeezeHeight (d s : ℝ) (t : openUnitInterval) : openUnitInterval :=
  toHeight (1 / 2 + (1 - smoothTransition s * (1 - d)) * ((t : ℝ) - 1 / 2))

lemma squeezeHeight_factor_mem {d : ℝ} (hd : d ∈ Ioc (0 : ℝ) 1) (s : ℝ) :
    1 - smoothTransition s * (1 - d) ∈ Ioc (0 : ℝ) 1 := by
  have h0 := smoothTransition.nonneg s
  have h1 := smoothTransition.le_one s
  constructor <;> nlinarith [hd.1, hd.2]

lemma coe_squeezeHeight {d : ℝ} (hd : d ∈ Ioc (0 : ℝ) 1) (s : ℝ) (t : openUnitInterval) :
    (squeezeHeight d s t : ℝ) =
      1 / 2 + (1 - smoothTransition s * (1 - d)) * ((t : ℝ) - 1 / 2) := by
  obtain ⟨h1, h2⟩ := squeezeHeight_factor_mem hd s
  refine coe_toHeight ⟨?_, ?_⟩ <;> nlinarith [t.2.1, t.2.2]

lemma squeezeHeight_zero {d : ℝ} (hd : d ∈ Ioc (0 : ℝ) 1) (t : openUnitInterval) :
    squeezeHeight d 0 t = t := Subtype.ext <| by
  rw [coe_squeezeHeight hd]
  simp

lemma squeezeHeight_injective {d : ℝ} (hd : d ∈ Ioc (0 : ℝ) 1) (s : ℝ) :
    Injective (squeezeHeight d s) := fun t u h => Subtype.ext <| by
  have := congrArg Subtype.val h
  simp only [coe_squeezeHeight hd, add_right_inj] at this
  simpa using mul_left_cancel₀ (squeezeHeight_factor_mem hd s).1.ne' this

lemma squeezeHeight_middleHeight {d : ℝ} (hd : d ∈ Ioc (0 : ℝ) 1) (s : ℝ) :
    squeezeHeight d s middleHeight = middleHeight := Subtype.ext <| by
  rw [coe_squeezeHeight hd, show (middleHeight : ℝ) = 1 / 2 from rfl]
  ring

lemma abs_squeezeHeight_sub_le {d : ℝ} (hd : d ∈ Ioc (0 : ℝ) 1) (s : ℝ) (t : openUnitInterval) :
    |(squeezeHeight d s t : ℝ) - 1 / 2| ≤ |(t : ℝ) - 1 / 2| := by
  obtain ⟨h0, h1⟩ := squeezeHeight_factor_mem hd s
  rw [coe_squeezeHeight hd, add_sub_cancel_left, abs_mul, abs_of_pos h0]
  exact mul_le_of_le_one_left (abs_nonneg _) h1

lemma dist_squeezeHeight_one_lt {d : ℝ} (hd : d ∈ Ioc (0 : ℝ) 1) (t : openUnitInterval) :
    dist (squeezeHeight d 1 t) middleHeight < d := by
  show dist ((squeezeHeight d 1 t : openUnitInterval) : ℝ) (middleHeight : ℝ) < d
  rw [coe_squeezeHeight hd, smoothTransition.one, Real.dist_eq,
    show (middleHeight : ℝ) = 1 / 2 from rfl,
    show 1 / 2 + (1 - 1 * (1 - d)) * ((t : ℝ) - 1 / 2) - 1 / 2 = d * ((t : ℝ) - 1 / 2) by
      ring, abs_mul, abs_of_pos hd.1]
  have h2 : |(t : ℝ) - 1 / 2| < 1 := abs_lt.2 ⟨by linarith [t.2.1], by linarith [t.2.2]⟩
  nlinarith [hd.1]

lemma contMDiff_squeezeHeight {d : ℝ} (hd : d ∈ Ioc (0 : ℝ) 1) :
    ContMDiff (𝓘(ℝ).prod 𝓘(ℝ)) 𝓘(ℝ) ∞
      fun p : ℝ × openUnitInterval => squeezeHeight d p.1 p.2 := by
  rw [Skein.contMDiff_iff_val]
  simp only [fun p : ℝ × openUnitInterval => coe_squeezeHeight hd p.1 p.2]
  have hv : ContMDiff (𝓘(ℝ).prod 𝓘(ℝ)) 𝓘(ℝ) ∞ fun p : ℝ × openUnitInterval => (p.2 : ℝ) :=
    contMDiff_subtype_val.comp contMDiff_snd
  exact (contDiff_const.add ((contDiff_const.sub
    ((smoothTransition.contDiff.comp contDiff_fst).mul contDiff_const)).mul
    (contDiff_snd.sub contDiff_const))).contMDiff.comp
    (contMDiff_fst.prodMk_space hv)

lemma contMDiff_squeezeHeight_time {d : ℝ} (hd : d ∈ Ioc (0 : ℝ) 1) (s : ℝ) :
    ContMDiff 𝓘(ℝ) 𝓘(ℝ) ∞ (squeezeHeight d s) :=
  ContMDiff.comp (g := fun p : ℝ × openUnitInterval => squeezeHeight d p.1 p.2)
    (f := fun t => (s, t)) (contMDiff_squeezeHeight hd) (contMDiff_const.prodMk contMDiff_id)

lemma isOrientationPreserving_squeezeHeight {d : ℝ} (hd : d ∈ Ioc (0 : ℝ) 1) (s : ℝ) :
    IsOrientationPreserving heightOrientation heightOrientation (squeezeHeight d s) :=
  isOrientationPreserving_affineHeight (squeezeHeight_factor_mem hd s).1
    (d := (smoothTransition s * (1 - d)) / 2) (fun t => by rw [coe_squeezeHeight hd]; ring)
    ((contMDiff_squeezeHeight_time hd s).mdifferentiable (by simp))

/-- A smooth family of orientation preserving embeddings from the identity into any neighbourhood
of the axes at the middle height; it keeps every core. -/
theorem exists_squeeze {W : Set (punctured × openUnitInterval)} (hW : IsOpen W)
    (hA : axes ×ˢ {middleHeight} ⊆ W) :
    ∃ S : ℝ → punctured × openUnitInterval → punctured × openUnitInterval,
      ContMDiff (𝓘(ℝ).prod torusModel) torusModel ∞
        (fun p : ℝ × (punctured × openUnitInterval) => S p.1 p.2) ∧
      (∀ x, S 0 x = x) ∧ (∀ s, Injective (S s)) ∧
      (∀ s, IsOrientationPreserving (thickeningOrientation puncturedOrientation)
        (thickeningOrientation puncturedOrientation) (S s)) ∧
      (∀ x, S 1 x ∈ W) ∧ ∀ c b s, MapsTo (S s) (core c b) (core c b) := by
  obtain ⟨U, V, hU, hV, hAU, hmV, hUV⟩ :=
    generalized_tube_lemma isCompact_axes isCompact_singleton hW hA
  obtain ⟨P, hP⟩ := exists_push_into hU hAU
  obtain ⟨ε, hε, hεV⟩ := Metric.isOpen_iff.1 hV middleHeight (hmV rfl)
  set d := min ε 1
  have hd : d ∈ Ioc (0 : ℝ) 1 := ⟨lt_min hε zero_lt_one, min_le_right _ _⟩
  refine ⟨fun s x => (P.onPunctured s x.1, squeezeHeight d s x.2), ?_,
    fun x => Prod.ext (P.onPunctured_zero x.1) (squeezeHeight_zero hd x.2),
    fun s x y h => Prod.ext (P.onPunctured_injective s (congrArg Prod.fst h))
      (squeezeHeight_injective hd s (congrArg Prod.snd h)),
    fun s => (P.isOrientationPreserving_onPunctured s).prodMap
      (isOrientationPreserving_squeezeHeight hd s)
      ((P.contMDiff_onPunctured_time s).mdifferentiable (by simp))
      ((contMDiff_squeezeHeight_time hd s).mdifferentiable (by simp)),
    fun x => hUV (Set.mk_mem_prod (hP x.1)
      (hεV ((dist_squeezeHeight_one_lt hd x.2).trans_le (min_le_left _ _)))),
    fun c b s x hx => ?_⟩
  · exact (P.contMDiff_onPunctured.comp
      (contMDiff_fst.prodMk (contMDiff_fst.comp contMDiff_snd))).prodMk
      (ContMDiff.comp (g := fun q : ℝ × openUnitInterval => squeezeHeight d q.1 q.2)
        (f := fun p : ℝ × (punctured × openUnitInterval) => (p.1, p.2.2))
        (contMDiff_squeezeHeight hd) (contMDiff_fst.prodMk (contMDiff_snd.comp contMDiff_snd)))
  · rcases hx with ⟨hxa, hxm⟩ | ⟨⟨h1, h2⟩, h3⟩
    · refine .inl ⟨?_, ?_⟩
      · show P.onPunctured s x.1 ∈ axes
        rw [show P.onPunctured s x.1 = x.1 from Subtype.ext (P.onTorus_of_notMem (fun hm => by
          obtain ⟨ha, hb⟩ := mem_range_squareChart.1 hm
          exact hxa.elim ha hb) s)]
        exact hxa
      · rw [mem_singleton_iff] at hxm ⊢
        show squeezeHeight d s x.2 = middleHeight
        rw [hxm, squeezeHeight_middleHeight hd]
    · exact .inr ⟨⟨h1.trans (P.re_le_re_onPunctured s x.1).1,
        h2.trans (P.re_le_re_onPunctured s x.1).2⟩, (abs_squeezeHeight_sub_le hd s x.2).trans h3⟩

end Canon.Skein.Plumbing

end
