import Canon.Other.Proofs.Lemmas.Skein.Slide.Finger
import Canon.Other.Proofs.Lemmas.Skein.Slide.PeriodicPatch
import Canon.Other.Proofs.Lemmas.Skein.Slide.SlideData

/-!
# The finger of the first curve across the band

The curve at the side `x = -1` of a band, bent in the chart into the finger, framed by the vertical
vector of the chart. It is embedded and, bent fully and raised at the second crossing, meets the
other curve exactly once.
-/

noncomputable section

open Set Filter
open scoped ContDiff Topology

namespace Canon.Skein.Slide

/-- The vertical vector of a chart is linear in the direction, so smooth in the point. -/
lemma contDiff_chartVertical {φ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hφ : ContDiff ℝ ∞ φ) : ContDiff ℝ ∞ (chartVertical φ) :=
  (hφ.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

namespace SlideData

variable {S : Set (EuclideanSpace ℝ (Fin 3))} (D : SlideData S)

/-- The differential of the chart is injective. -/
lemma injective_fderiv (q : EuclideanSpace ℝ (Fin 3)) : Function.Injective (fderiv ℝ D.φ q) := by
  refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
  refine PiLp.ext fun k => congrFun (Matrix.eq_zero_of_mulVec_eq_zero (D.pos_chart q).ne'
    (v := fun k => v k) ?_) k
  funext i
  have hsum : v = ∑ k, v k • EuclideanSpace.single k (1 : ℝ) := by
    refine PiLp.ext fun j => ?_
    simp [Pi.single_apply]
  have h : fderiv ℝ D.φ q (∑ k, v k • EuclideanSpace.single k (1 : ℝ)) i = 0 := by
    rw [← hsum, hv]; rfl
  simp only [Fin.sum_univ_three] at h
  simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply, Fin.sum_univ_three]
  simp at h
  linarith

/-- The first curve bent by `d` into the finger with height `η`. -/
def fingerPath (η d : ℝ) : ℝ → EuclideanSpace ℝ (Fin 3) :=
  periodicPatch (fun t => D.φ (fingerCurve η d (16 * t - 2))) D.a

/-- The framing of the finger. -/
def fingerFraming (η d : ℝ) : ℝ → EuclideanSpace ℝ (Fin 3) :=
  periodicPatch (fun t => chartVertical D.φ (fingerCurve η d (16 * t - 2))) D.va

/-- Near the ends of the quarter the finger is the side. -/
lemma fingerCurve_of_ends (η d : ℝ) {t : ℝ}
    (h : t ≤ 1 / 160 ∨ 1 / 4 - 1 / 160 ≤ t) :
    fingerCurve η d (16 * t - 2) = !₂[-1, 16 * t - 2, 0] := by
  have hy : 19 / 10 ≤ |16 * t - 2| := by
    rcases h with h | h
    · rw [abs_of_nonpos (by linarith)]; linarith
    · rw [abs_of_nonneg (by linarith)]; linarith
  rw [fingerCurve, fingerBump_eq_zero hy, fingerHeight_eq_zero hy]
  simp

/-- The finger curve is smooth in the height, the bend and the time. -/
lemma contDiff_fingerCurve_joint :
    ContDiff ℝ ∞ fun q : (ℝ × ℝ) × ℝ => fingerCurve q.1.1 q.1.2 (16 * q.2 - 2) := by
  have hy : ContDiff ℝ ∞ fun q : (ℝ × ℝ) × ℝ => 16 * q.2 - 2 :=
    (contDiff_const.mul contDiff_snd).sub contDiff_const
  refine contDiff_euclidean.2 fun i => ?_
  fin_cases i
  · exact contDiff_const.add ((contDiff_snd.comp contDiff_fst).mul (contDiff_fingerBump.comp hy))
  · exact hy
  · exact (contDiff_fst.comp contDiff_fst).mul
      (((Real.smoothTransition.contDiff.comp (contDiff_const.mul contDiff_id)).mul
        contDiff_fingerCutoff).comp hy)

/-- The finger is smooth in the height, the bend and the time. -/
lemma contDiff_fingerPath :
    ContDiff ℝ ∞ fun q : (ℝ × ℝ) × ℝ => D.fingerPath q.1.1 q.1.2 q.2 :=
  contDiff_periodicPatch (f := fun _ : ℝ × ℝ => D.a)
    (g := fun p t => D.φ (fingerCurve p.1 p.2 (16 * t - 2))) (κ := 1 / 160) (by norm_num)
    (by norm_num) (D.smooth_chart.comp contDiff_fingerCurve_joint)
    (D.smooth_a.comp contDiff_snd) (fun _ => D.periodic_a)
    fun p t ht h => by rw [fingerCurve_of_ends p.1 p.2 h, (D.side_a t ht).1]

/-- The framing of the finger is smooth in the height, the bend and the time. -/
lemma contDiff_fingerFraming :
    ContDiff ℝ ∞ fun q : (ℝ × ℝ) × ℝ => D.fingerFraming q.1.1 q.1.2 q.2 :=
  contDiff_periodicPatch (f := fun _ : ℝ × ℝ => D.va)
    (g := fun p t => chartVertical D.φ (fingerCurve p.1 p.2 (16 * t - 2))) (κ := 1 / 160)
    (by norm_num) (by norm_num)
    ((contDiff_chartVertical D.smooth_chart).comp contDiff_fingerCurve_joint)
    (D.smooth_va.comp contDiff_snd) (fun _ => D.periodic_va)
    fun p t ht h => by rw [fingerCurve_of_ends p.1 p.2 h, (D.side_a t ht).2]

/-- The finger is periodic. -/
lemma periodic_fingerPath (η d : ℝ) : Function.Periodic (D.fingerPath η d) 1 :=
  periodic_periodicPatch D.periodic_a

/-- The framing of the finger is periodic. -/
lemma periodic_fingerFraming (η d : ℝ) : Function.Periodic (D.fingerFraming η d) 1 :=
  periodic_periodicPatch D.periodic_va

/-- A straight finger without height is the first curve. -/
lemma fingerPath_zero : D.fingerPath 0 0 = D.a ∧ D.fingerFraming 0 0 = D.va := by
  have h : ∀ t : ℝ, fingerCurve 0 0 (16 * t - 2) = !₂[-1, 16 * t - 2, 0] := fun t => by
    simp [fingerCurve, fingerHeight]
  constructor <;> funext t <;> simp only [fingerPath, fingerFraming, periodicPatch] <;>
    split_ifs with hlt
  · rw [h, ← (D.side_a _ ⟨Int.fract_nonneg t, hlt.le⟩).1, ← Int.self_sub_floor,
      show t - (⌊t⌋ : ℤ) = t - (⌊t⌋ : ℤ) * 1 by rw [mul_one], D.periodic_a.sub_int_mul_eq]
  · rfl
  · rw [h, ← (D.side_a _ ⟨Int.fract_nonneg t, hlt.le⟩).2, ← Int.self_sub_floor,
      show t - (⌊t⌋ : ℤ) = t - (⌊t⌋ : ℤ) * 1 by rw [mul_one], D.periodic_va.sub_int_mul_eq]
  · rfl

variable {η d : ℝ}

/-- The chart coordinates of the finger lie in the cube, in the slab over the band. -/
lemma fingerCurve_mem (hη : η ∈ Icc (0 : ℝ) 2) (hd : d ∈ Icc (0 : ℝ) 1) {y : ℝ} (hy : |y| ≤ 2) :
    fingerCurve η d y ∈ bandCube ∧ 0 ≤ fingerCurve η d y 2 ∧ fingerCurve η d y 2 ≤ η := by
  have hb := fingerBump_mem y
  have hh := fingerHeight_mem hη.1 y
  refine ⟨fun i => ?_, by simpa [fingerCurve] using hh.1, by simpa [fingerCurve] using hh.2⟩
  fin_cases i
  · simp only [fingerCurve]
    rw [abs_le]
    constructor <;> simp <;> nlinarith [hb.1, hb.2, hd.1, hd.2]
  · simpa [fingerCurve] using hy
  · simp only [fingerCurve]
    rw [abs_le]
    constructor <;> simp <;> linarith [hh.1, hh.2, hη.2]

/-- A point of the finger is either one of its chart part or one of the first curve outside. -/
lemma fingerPath_cases (η d t : ℝ) :
    (Int.fract t < 1 / 4 ∧ D.fingerPath η d t = D.φ (fingerCurve η d (16 * Int.fract t - 2))) ∨
      (1 / 4 ≤ Int.fract t ∧ D.fingerPath η d t = D.a t) := by
  rcases lt_or_ge (Int.fract t) (1 / 4) with h | h
  · exact Or.inl ⟨h, if_pos h⟩
  · exact Or.inr ⟨h, if_neg (not_lt.2 h)⟩

/-- A parameter of the first curve at a point of the side lies on the quarter. -/
lemma fract_eq_of_a_side {t y : ℝ} (hy : |y| ≤ 2) (h : D.a t = D.φ !₂[-1, y, 0]) :
    Int.fract t = Int.fract ((y + 2) / 16) := by
  obtain ⟨h₁, h₂⟩ := abs_le.1 hy
  have e := (D.side_a ((y + 2) / 16) ⟨by linarith, by linarith⟩).1
  rw [show 16 * ((y + 2) / 16) - 2 = y by ring] at e
  obtain ⟨k, hk⟩ := D.injective_a t _ (h.trans e.symm)
  rw [hk, Int.fract_add_intCast]

/-- A parameter of the second curve at a point of the side lies on the quarter. -/
lemma fract_eq_of_b_side {t y : ℝ} (hy : |y| ≤ 2) (h : D.b t = D.φ !₂[1, y, 0]) :
    Int.fract t = Int.fract ((2 - y) / 16) := by
  obtain ⟨h₁, h₂⟩ := abs_le.1 hy
  have e := (D.side_b ((2 - y) / 16) ⟨by linarith, by linarith⟩).1
  rw [show 2 - 16 * ((2 - y) / 16) = y by ring] at e
  obtain ⟨-, k, hk⟩ := D.injective_annulus 0 (left_mem_Icc.2 D.width_pos.le) 0
    (left_mem_Icc.2 D.width_pos.le) t ((2 - y) / 16) (by simpa using h.trans e.symm)
  rw [hk, Int.fract_add_intCast]

/-- The finger is embedded. -/
lemma fingerPath_injective (hη : η ∈ Icc (0 : ℝ) 2) (hd : d ∈ Icc (0 : ℝ) 1) {s t : ℝ}
    (h : D.fingerPath η d s = D.fingerPath η d t) : ∃ k : ℤ, t = s + k := by
  have key : ∀ u v : ℝ, Int.fract u < 1 / 4 → 1 / 4 ≤ Int.fract v →
      D.φ (fingerCurve η d (16 * Int.fract u - 2)) ≠ D.a v := by
    intro u v hu hv e
    have h₀ := Int.fract_nonneg u
    have hy : |16 * Int.fract u - 2| ≤ 2 := abs_le.2 ⟨by linarith, by linarith⟩
    obtain ⟨hx, -, hz⟩ := D.cube_a v _ (fingerCurve_mem hη hd hy).1 e
    have hq : fingerCurve η d (16 * Int.fract u - 2) = !₂[-1, 16 * Int.fract u - 2, 0] := by
      refine PiLp.ext fun i => ?_
      fin_cases i
      · simpa using hx
      · simp [fingerCurve]
      · simpa using hz
    rw [hq] at e
    have := D.fract_eq_of_a_side hy e.symm
    rw [show (16 * Int.fract u - 2 + 2) / 16 = Int.fract u by ring, Int.fract_fract] at this
    linarith
  rcases D.fingerPath_cases η d s with ⟨hs, es⟩ | ⟨hs, es⟩ <;>
    rcases D.fingerPath_cases η d t with ⟨ht, et⟩ | ⟨ht, et⟩ <;> rw [es, et] at h
  · have := congrArg (fun q => q 1) (D.injective_chart h)
    simp [fingerCurve] at this
    refine ⟨⌊t⌋ - ⌊s⌋, ?_⟩
    rw [Int.fract, Int.fract] at this
    push_cast; linarith
  · exact absurd h (key s t hs ht)
  · exact absurd h.symm (key t s ht hs)
  · exact D.injective_a s t h

/-- The velocity and the framing of the finger are independent. -/
lemma independent_fingerPath (η d t : ℝ) :
    LinearIndependent ℝ ![deriv (D.fingerPath η d) t, D.fingerFraming η d t] := by
  have hsl : ContDiff ℝ ∞ fun u : ℝ => ((η, d), u) := contDiff_const.prodMk contDiff_id
  by_cases ht : Int.fract t = 0 ∨ 1 / 4 ≤ Int.fract t
  · have hp := periodicPatch_eventuallyEq (g := fun p : ℝ × ℝ => fun u =>
        D.φ (fingerCurve p.1 p.2 (16 * u - 2))) (f := fun _ => D.a) (κ := 1 / 160) (by norm_num)
      (by norm_num) (fun _ => D.periodic_a)
      (fun p u hu h => by rw [fingerCurve_of_ends p.1 p.2 h, (D.side_a u hu).1]) (η, d) ht
    have hv := periodicPatch_eventuallyEq (g := fun p : ℝ × ℝ => fun u =>
        chartVertical D.φ (fingerCurve p.1 p.2 (16 * u - 2))) (f := fun _ => D.va) (κ := 1 / 160)
      (by norm_num) (by norm_num) (fun _ => D.periodic_va)
      (fun p u hu h => by rw [fingerCurve_of_ends p.1 p.2 h, (D.side_a u hu).2]) (η, d) ht
    have hp' : D.fingerPath η d =ᶠ[𝓝 t] D.a := hsl.continuous.continuousAt.eventually hp
    have hv' : D.fingerFraming η d =ᶠ[𝓝 t] D.va := hsl.continuous.continuousAt.eventually hv
    rw [hp'.deriv_eq, hv'.eq_of_nhds]
    exact D.independent_a t
  · simp only [not_or, not_le] at ht
    have h0 := lt_of_le_of_ne (Int.fract_nonneg t) (Ne.symm ht.1)
    have hp' : D.fingerPath η d =ᶠ[𝓝 t]
        fun u => D.φ (fingerCurve η d (16 * (u - ⌊t⌋) - 2)) :=
      hsl.continuous.continuousAt.eventually (periodicPatch_eventuallyEq_new
        (g := fun p : ℝ × ℝ => fun u => D.φ (fingerCurve p.1 p.2 (16 * u - 2)))
        (f := fun _ => D.a) (η, d) h0 ht.2)
    rw [hp'.deriv_eq, show D.fingerFraming η d t =
      chartVertical D.φ (fingerCurve η d (16 * Int.fract t - 2)) from if_pos ht.2]
    set u : ℝ → EuclideanSpace ℝ (Fin 3) := fun u => fingerCurve η d (16 * (u - ⌊t⌋) - 2)
    have hu : DifferentiableAt ℝ u t :=
      ((contDiff_fingerCurve_joint.comp ((contDiff_const (c := (η, d))).prodMk
        (contDiff_id.sub (contDiff_const (c := (⌊t⌋ : ℝ)))))).differentiable (by simp) t)
    have hc : HasDerivAt (fun u' => D.φ (u u')) (fderiv ℝ D.φ (u t) (deriv u t)) t :=
      (D.smooth_chart.differentiable (by simp) (u t)).hasFDerivAt.comp_hasDerivAt t hu.hasDerivAt
    have hy : deriv u t 1 = 16 := by
      have h₁ : HasDerivAt (fun u' => u u' 1) (deriv u t 1) t :=
        (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).hasFDerivAt.comp_hasDerivAt t hu.hasDerivAt
      refine h₁.unique ?_
      have e := (((hasDerivAt_id t).sub_const (⌊t⌋ : ℝ)).const_mul 16).sub_const 2
      simpa [u, fingerCurve] using e
    rw [hc.deriv, chartVertical,
      show fingerCurve η d (16 * Int.fract t - 2) = u t from rfl]
    refine LinearIndependent.pair_iff.2 fun x z hxz => ?_
    rw [← map_smul, ← map_smul, ← map_add] at hxz
    have h := (injective_iff_map_eq_zero _).1 (D.injective_fderiv (u t)) _ hxz
    have hx : x = 0 := by simpa [hy] using congrArg (fun v => v 1) h
    refine ⟨hx, ?_⟩
    simpa [hx] using congrArg (fun v => v 2) h

/-- The raised full finger meets the second curve only at the first crossing. -/
lemma fingerPath_eq_b (hη : η ∈ Ioc (0 : ℝ) 2) {s t : ℝ} (h : D.fingerPath η 1 s = D.b t) :
    Int.fract s = 1 / 16 ∧ Int.fract t = 3 / 16 := by
  rcases D.fingerPath_cases η 1 s with ⟨hs, es⟩ | ⟨hs, es⟩
  · rw [es] at h
    have h₀ := Int.fract_nonneg s
    have hy : |16 * Int.fract s - 2| ≤ 2 := abs_le.2 ⟨by linarith, by linarith⟩
    obtain ⟨hx, -, hz⟩ :=
      D.cube_b t _ (fingerCurve_mem ⟨hη.1.le, hη.2⟩ ⟨zero_le_one, le_rfl⟩ hy).1 h
    have hb : fingerBump (16 * Int.fract s - 2) = 2 := by
      simp [fingerCurve] at hx
      linarith
    rcases (fingerBump_eq_two_iff _).1 hb with e | e
    · rw [e] at hz
      simp [fingerCurve, fingerHeight_one] at hz
      linarith [hη.1]
    · refine ⟨by linarith, ?_⟩
      have hq : fingerCurve η 1 (16 * Int.fract s - 2) = !₂[1, -1, 0] := by
        rw [e]
        refine PiLp.ext fun i => ?_
        fin_cases i <;>
          simp [fingerCurve, (fingerBump_eq_two_iff (-1)).2 (Or.inr rfl),
            fingerHeight_of_nonpos (show (-1 : ℝ) ≤ 0 by norm_num)]
        norm_num
      rw [hq] at h
      rw [D.fract_eq_of_b_side (by norm_num) h.symm,
        Int.fract_eq_self.2 ⟨by norm_num, by norm_num⟩]
      norm_num
  · exact absurd (es.symm.trans h).symm
      (by simpa using D.annulus_ne_a 0 (left_mem_Icc.2 D.width_pos.le) t s)

end SlideData

end Canon.Skein.Slide
