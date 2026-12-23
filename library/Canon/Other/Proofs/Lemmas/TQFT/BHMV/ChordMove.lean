import Canon.Other.Proofs.Lemmas.Analysis.IncreasingSqueeze
import Canon.Other.Proofs.Lemmas.Skein.LineKink.Splice
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# The move of a chord across the unit disc

A compactly supported motion of space pushes, in the horizontal plane, a segment of the line
`x = -2` over the unit disc to the other side, keeping it transversal to the rays to the right.

## Main results

* `Canon.SeamSlide.exists_chordMove`
-/

noncomputable section

open Set Function Filter
open scoped ContDiff Topology Real

namespace Canon

namespace SeamSlide

open Skein.LineKink (Space)

/-- The turns of the points of a chord lie strictly between a quarter and three quarters. -/
lemma half_add_arctan_mem (Y : ℝ) :
    1 / 2 + Real.arctan Y / (2 * π) ∈ Ioo (1 / 4 : ℝ) (3 / 4) := by
  have h1 := Real.arctan_lt_pi_div_two Y
  have h2 := Real.neg_pi_div_two_lt_arctan Y
  constructor
  · rw [← sub_lt_iff_lt_add', lt_div_iff₀ (by positivity)]
    linarith
  · rw [← lt_sub_iff_add_lt', div_lt_iff₀ (by positivity)]
    linarith

/-- The weight of the move of the chord at the second coordinate `y`. -/
def chordWeight (y : ℝ) : ℝ := Real.smoothTransition ((121 / 25 - y ^ 2) / (96 / 25))

/-- The first coordinate of the moved chord. -/
def movedChord (a y : ℝ) : ℝ := -2 + chordWeight y * (a + 2)

lemma contDiff_chordWeight : ContDiff ℝ ∞ chordWeight :=
  Real.smoothTransition.contDiff.comp ((contDiff_const.sub (contDiff_id.pow 2)).div_const _)

lemma contDiff_movedChord (a : ℝ) : ContDiff ℝ ∞ (movedChord a) :=
  contDiff_const.add (contDiff_chordWeight.mul contDiff_const)

lemma chordWeight_eq_one {y : ℝ} (hy : |y| ≤ 1) : chordWeight y = 1 :=
  Real.smoothTransition.one_of_one_le (by
    rw [le_div_iff₀ (by norm_num)]
    nlinarith [sq_abs y, abs_nonneg y])

/-- The moved chord lies between the chord and its copy at the other side, outside the unit
disc. -/
lemma movedChord_bounds {a y : ℝ} (ha : a ∈ Ioo (19 / 10 : ℝ) (21 / 10)) (hy : |y| ≤ 12 / 5) :
    |movedChord a y| ≤ 21 / 10 ∧ 1 < movedChord a y ^ 2 + y ^ 2 ∧
      movedChord a y ^ 2 + y ^ 2 < (18 / 5) ^ 2 := by
  have h0 := Real.smoothTransition.nonneg ((121 / 25 - y ^ 2) / (96 / 25))
  have h1 := Real.smoothTransition.le_one ((121 / 25 - y ^ 2) / (96 / 25))
  have hX : |movedChord a y| ≤ 21 / 10 := by
    rw [movedChord, chordWeight, abs_le]
    constructor <;> nlinarith [ha.1, ha.2]
  refine ⟨hX, ?_, ?_⟩
  · rcases le_or_gt |y| 1 with h | h
    · rw [movedChord, chordWeight_eq_one h]
      nlinarith [ha.1, sq_nonneg y]
    · nlinarith [sq_abs y, sq_nonneg (movedChord a y)]
  · nlinarith [sq_abs y, sq_abs (movedChord a y), abs_nonneg y, abs_nonneg (movedChord a y)]

/-- The moved chord recedes from the axis, so it crosses the rays to the right transversally. -/
lemma mul_deriv_movedChord_nonpos {a : ℝ} (ha : -2 ≤ a) (y : ℝ) :
    y * deriv (movedChord a) y ≤ 0 := by
  set q : ℝ → ℝ := fun y => (121 / 25 - y ^ 2) / (96 / 25)
  have hq : HasDerivAt q (-(2 * y) / (96 / 25)) y := by
    simpa using ((hasDerivAt_pow 2 y).const_sub (121 / 25)).div_const (96 / 25)
  have hs := (Real.smoothTransition.contDiff.differentiable (by simp : (∞ : WithTop ℕ∞) ≠ 0)
    (q y)).hasDerivAt
  have hd : HasDerivAt (movedChord a)
      (deriv Real.smoothTransition (q y) * (-(2 * y) / (96 / 25)) * (a + 2)) y :=
    ((hs.comp y hq).mul_const (a + 2)).const_add (-2)
  rw [hd.deriv]
  have h0 : 0 ≤ deriv Real.smoothTransition (q y) :=
    Real.smoothTransition.monotone.deriv_nonneg
  have := mul_nonneg (mul_nonneg h0 (mul_self_nonneg y)) (by linarith : (0 : ℝ) ≤ a + 2)
  nlinarith

/-- A combination of the identity and an increasing function which fixes the points outside an
interval is bijective. -/
lemma bijective_blend {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hf' : ∀ x, 0 < deriv f x) {l r : ℝ}
    (hfix : ∀ x, x ∉ Ioo l r → f x = x) {μ : ℝ} (hμ : μ ∈ Icc (0 : ℝ) 1) :
    Bijective fun x => x + μ * (f x - x) := by
  have hd : ∀ x, HasDerivAt (fun x => x + μ * (f x - x)) (1 + μ * (deriv f x - 1)) x := fun x =>
    (hasDerivAt_id' x).add
      (((hf.differentiable (by simp) x).hasDerivAt.sub (hasDerivAt_id' x)).const_mul μ)
  have hpos : ∀ x, 0 < deriv (fun x => x + μ * (f x - x)) x := fun x => by
    rw [(hd x).deriv]
    rcases hμ.2.eq_or_lt with h | h
    · rw [h]; linarith [hf' x]
    · nlinarith [hf' x, hμ.1, mul_nonneg hμ.1 (hf' x).le]
  refine ⟨(strictMono_of_deriv_pos hpos).injective, fun v => ?_⟩
  by_cases hv : v ∈ Ioo l r
  · obtain ⟨x, -, hx⟩ := intermediate_value_Icc (hv.1.trans hv.2).le
      (continuous_id.add (continuous_const.mul (hf.continuous.sub continuous_id))).continuousOn
      (show v ∈ Icc (l + μ * (f l - l)) (r + μ * (f r - r)) by
        rw [hfix l fun h => lt_irrefl _ h.1, hfix r fun h => lt_irrefl _ h.2]
        constructor <;> simp <;> linarith [hv.1, hv.2])
    exact ⟨x, hx⟩
  · exact ⟨v, by simp [hfix v hv]⟩

/-- The box in which the chord moves. -/
def moveBox : Set Space := {p | |p 0| ≤ 13 / 5 ∧ |p 1| ≤ 12 / 5 ∧ |p 2| ≤ 1 / 2}

lemma isCompact_moveBox : IsCompact moveBox := by
  refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
  · exact (isClosed_le (continuous_abs.comp (by fun_prop : Continuous fun p : Space => p 0))
      continuous_const).inter
      ((isClosed_le (continuous_abs.comp (by fun_prop : Continuous fun p : Space => p 1))
        continuous_const).inter
        (isClosed_le (continuous_abs.comp (by fun_prop : Continuous fun p : Space => p 2))
          continuous_const))
  · refine (Metric.isBounded_closedBall (x := (0 : Space)) (r := 5)).subset fun p hp => ?_
    rw [mem_closedBall_zero_iff, EuclideanSpace.norm_eq, Real.sqrt_le_iff]
    refine ⟨by norm_num, ?_⟩
    simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
    nlinarith [sq_abs (p 0), sq_abs (p 1), sq_abs (p 2), abs_nonneg (p 0), abs_nonneg (p 1),
      abs_nonneg (p 2), hp.1, hp.2.1, hp.2.2]

lemma mem_moveBox {p : Space} (hp : p ∈ moveBox) :
    p 0 ^ 2 + p 1 ^ 2 < (18 / 5) ^ 2 ∧ |p 2| < 1 := by
  obtain ⟨h0, h1, h2⟩ := hp
  exact ⟨by nlinarith [sq_abs (p 0), sq_abs (p 1), abs_nonneg (p 0), abs_nonneg (p 1)],
    h2.trans_lt (by norm_num)⟩

/-- A compactly supported motion of space carrying the chord near the plane to the moved one. -/
theorem exists_chordMove : ∃ (a : ℝ) (g : ℝ → Space → Space),
    a ∈ Ioo (19 / 10 : ℝ) (21 / 10) ∧ ContDiff ℝ ∞ (fun q : ℝ × Space => g q.1 q.2) ∧
    (∀ s, Bijective (g s)) ∧ (∀ s p, Bijective (fderiv ℝ (g s) p)) ∧
    (∀ s p, p ∉ moveBox → g s p = p) ∧ g 0 = id ∧
    ∀ y z, |z| ≤ 1 / 4 → g 1 !₂[-2, y, z] = !₂[movedChord a y, y, z] := by
  obtain ⟨f, hf, hf', hfix, hfm⟩ := exists_increasing_squeeze (l := -(13 / 5)) (l' := -2) (m := 2)
    (r' := 2) (r := 13 / 5) (δ := 1 / 10) (by norm_num) (by norm_num) le_rfl (by norm_num)
    (by norm_num)
  set ζ : ℝ → ℝ := fun z => Real.smoothTransition ((1 / 4 - z ^ 2) / (3 / 16))
  set μ : ℝ → Space → ℝ := fun s p => Real.smoothTransition s * chordWeight (p 1) * ζ (p 2)
  have hμ : ∀ s p, μ s p ∈ Icc (0 : ℝ) 1 := fun s p => by
    have h1 := Real.smoothTransition.nonneg s
    have h2 := Real.smoothTransition.le_one s
    have h3 := Real.smoothTransition.nonneg ((121 / 25 - p 1 ^ 2) / (96 / 25))
    have h4 := Real.smoothTransition.le_one ((121 / 25 - p 1 ^ 2) / (96 / 25))
    exact ⟨mul_nonneg (mul_nonneg h1 h3) (Real.smoothTransition.nonneg _),
      mul_le_one₀ (mul_le_one₀ h2 h3 h4) (Real.smoothTransition.nonneg _)
        (Real.smoothTransition.le_one _)⟩
  set g : ℝ → Space → Space := fun s p => !₂[p 0 + μ s p * (f (p 0) - p 0), p 1, p 2]
  have hcoord : ∀ i : Fin 3, ContDiff ℝ ∞ fun q : ℝ × Space => q.2 i := fun i =>
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp contDiff_snd
  have hμs : ContDiff ℝ ∞ fun q : ℝ × Space => μ q.1 q.2 :=
    ((Real.smoothTransition.contDiff.comp contDiff_fst).mul
      (contDiff_chordWeight.comp (hcoord 1))).mul
      (Real.smoothTransition.contDiff.comp
        ((contDiff_const.sub ((hcoord 2).pow 2)).div_const _))
  have hgs : ContDiff ℝ ∞ fun q : ℝ × Space => g q.1 q.2 := by
    refine contDiff_euclidean.2 fun i => ?_
    fin_cases i
    exacts [(hcoord 0).add (hμs.mul ((hf.comp (hcoord 0)).sub (hcoord 0))), hcoord 1, hcoord 2]
  refine ⟨f (-2), g, ⟨?_, ?_⟩, hgs, fun s => ⟨fun p q h => ?_, fun v => ?_⟩, fun s p => ?_,
    fun s p hp => ?_, ?_, fun y z hz => ?_⟩
  · linarith [abs_lt.1 (hfm (-2) ⟨le_rfl, by norm_num⟩)]
  · linarith [abs_lt.1 (hfm (-2) ⟨le_rfl, by norm_num⟩)]
  · have e : ∀ i, g s p i = g s q i := fun i => by rw [h]
    have e1 : p 1 = q 1 := e 1
    have e2 : p 2 = q 2 := e 2
    have eμ : μ s p = μ s q := by simp only [μ, e1, e2]
    have e0 : p 0 + μ s p * (f (p 0) - p 0) = q 0 + μ s q * (f (q 0) - q 0) := e 0
    rw [eμ] at e0
    ext i
    fin_cases i
    exacts [(bijective_blend hf hf' hfix (hμ s q)).1 e0, e1, e2]
  · obtain ⟨x, hx⟩ := (bijective_blend hf hf' hfix (hμ s v)).2 (v 0)
    refine ⟨!₂[x, v 1, v 2], ?_⟩
    ext i
    fin_cases i
    exacts [by simpa [g, μ] using hx, rfl, rfl]
  · have hgd : DifferentiableAt ℝ (g s) p :=
      ((hgs.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp) p :)
    have hi : ∀ i, HasFDerivAt (fun q => g s q i)
        ((EuclideanSpace.proj (𝕜 := ℝ) i).comp (fderiv ℝ (g s) p)) p := fun i =>
      (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp p hgd.hasFDerivAt
    have hinj : Injective (fderiv ℝ (g s) p) := (injective_iff_map_eq_zero _).2 fun v hv => by
      have h1 : v 1 = 0 := by
        have := DFunLike.congr_fun ((hi 1).unique
          (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).hasFDerivAt) v
        simpa [hv] using this.symm
      have h2 : v 2 = 0 := by
        have := DFunLike.congr_fun ((hi 2).unique
          (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).hasFDerivAt) v
        simpa [hv] using this.symm
      have hline : HasDerivAt (fun t : ℝ => p + t • EuclideanSpace.single (0 : Fin 3) (1 : ℝ))
          (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const
          (EuclideanSpace.single (0 : Fin 3) (1 : ℝ))).const_add p
      have hA := (hi 0).comp_hasDerivAt_of_eq 0 hline (by simp)
      have hB : HasDerivAt (fun t : ℝ => (p 0 + t) + μ s p * (f (p 0 + t) - (p 0 + t)))
          (1 + μ s p * (deriv f (p 0) - 1)) 0 := by
        have ht : HasDerivAt (fun t : ℝ => p 0 + t) 1 0 := (hasDerivAt_id 0).const_add (p 0)
        have hft := (hf.differentiable (by simp) (p 0)).hasDerivAt.comp_of_eq (0 : ℝ) ht
          (by simp)
        exact ht.add ((((hft.congr_deriv (mul_one _))).sub ht).const_mul (μ s p))
      have h0 := hA.unique (hB.congr_of_eventuallyEq (Eventually.of_forall fun t => by
        simp [g, μ]))
      have hv' : v = v 0 • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) := by
        ext i
        fin_cases i <;> simp [h1, h2]
      rw [hv', map_smul] at hv
      have h3 := congrArg (fun u : Space => u 0) hv
      simp only [ContinuousLinearMap.coe_comp, comp_apply, PiLp.proj_apply] at h0
      simp only [PiLp.smul_apply, h0, PiLp.zero_apply, smul_eq_mul, mul_eq_zero] at h3
      have hpos : 0 < 1 + μ s p * (deriv f (p 0) - 1) := by
        rcases (hμ s p).2.eq_or_lt with h | h
        · rw [h]; linarith [hf' (p 0)]
        · nlinarith [(hμ s p).1, mul_nonneg (hμ s p).1 (hf' (p 0)).le]
      rw [hv', h3.resolve_right hpos.ne', zero_smul]
    exact ⟨hinj, LinearMap.surjective_of_injective (f := (fderiv ℝ (g s) p).toLinearMap) hinj⟩
  · have key : μ s p * (f (p 0) - p 0) = 0 := by
      simp only [moveBox, mem_ofPred_eq, not_and_or, not_le] at hp
      rcases hp with h | h | h
      · rw [hfix (p 0) fun hI => absurd h (not_lt.2 (abs_le.2 ⟨hI.1.le, hI.2.le⟩)), sub_self,
          mul_zero]
      · have : chordWeight (p 1) = 0 := Real.smoothTransition.zero_of_nonpos
          (div_nonpos_of_nonpos_of_nonneg (by nlinarith [sq_abs (p 1)]) (by norm_num))
        simp [μ, this]
      · have : ζ (p 2) = 0 := Real.smoothTransition.zero_of_nonpos
          (div_nonpos_of_nonpos_of_nonneg (by nlinarith [sq_abs (p 2)]) (by norm_num))
        simp [μ, this]
    ext i
    fin_cases i <;> simp [g, key]
  · funext p
    ext i
    fin_cases i <;> simp [g, μ, Real.smoothTransition.zero]
  · have hζ : ζ z = 1 := Real.smoothTransition.one_of_one_le (by
      rw [le_div_iff₀ (by norm_num)]; nlinarith [sq_abs z, abs_nonneg z])
    ext i
    fin_cases i <;> simp [g, μ, hζ, Real.smoothTransition.one, movedChord]

/-- Polar coordinates with the angle counted in turns. -/
lemma exists_polar (a b : ℝ) : ∃ r t, 0 ≤ r ∧ r ^ 2 = a ^ 2 + b ^ 2 ∧
    a = r * Real.cos (2 * π * t) ∧ b = r * Real.sin (2 * π * t) := by
  set z : ℂ := ⟨a, b⟩
  refine ⟨‖z‖, z.arg / (2 * π), norm_nonneg _, ?_, ?_, ?_⟩
  · rw [Complex.sq_norm, Complex.normSq_apply]; ring
  · rw [mul_div_cancel₀ _ (by positivity), Complex.norm_mul_cos_arg]
  · rw [mul_div_cancel₀ _ (by positivity), Complex.norm_mul_sin_arg]

end SeamSlide

end Canon
