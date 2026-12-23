import Canon.Lemmas.TangleGeneral.SpanTilt
import Canon.TangleGeneral.Higher.Proofs.Birth.ProfileDrop
import Canon.TangleGeneral.Higher.Proofs.Birth.StraightFrame
import Canon.TangleGeneral.Higher.Proofs.Birth.StraightScale
import Canon.TangleGeneral.Higher.Proofs.Birth.StraightStar
import Canon.TangleGeneral.Higher.Proofs.Birth.WindowExtension

/-!
# The choices of a straight move of births

The end of a straight move has weight one and the scale of the slopes.  Its profile is the cubic
with the inflection and the value there of the given one, with a slope of the same sign as the
given slope, so small that the critical values lie between those of the given profile: the third
power of that slope over a bound from it and the second derivatives one step from the inflection.
All are formulas at each parameter, so they commute with maps of vertices.  So is a time beyond
which the profile at the end has risen past given levels: over first times beyond it this profile
is a straight fold, so the straight line to it keeps the star.

## Main definitions

* `TangleGeneral.Higher.modelSlope c A B`: the slope.
* `TangleGeneral.Higher.modelProfile μ`: the profile at the end.
* `TangleGeneral.Higher.modelWindow`: a time beyond which it has risen past given levels.
* `TangleGeneral.Higher.StraightFrame.withChoices`: the fields with these choices.

## Main results

* `TangleGeneral.Higher.contDiff_spanInflection`: the inflection is smooth.
* `TangleGeneral.Higher.modelProfile_critical_mem`: **the critical values stay.**
* `TangleGeneral.Higher.isStraightFold_modelProfile`: **it is a straight fold** between far times.
* `TangleGeneral.Higher.isStraightFrame_withChoices`: **the choices satisfy the hypotheses.**
-/

open Matrix Set HigherBord Canon.Bordism CobordismLow
open CobordismLow.Sites (IsStraightFold)
open TangleGeneral (spanInflection)
open scoped ContDiff

noncomputable section

-- The model forms are valued in spaces of matrices, as in the file of the path.
set_option maxSynthPendingDepth 3

namespace TangleGeneral.Higher

/-- The slope at the end from the slope and the second derivatives on both sides. -/
def modelSlope (c A B : ℝ) : ℝ :=
  c ^ 3 / (2 * (1 + A ^ 2 + B ^ 2 + c ^ 2) ^ 2)

/-- It is not positive where the slope is not positive. -/
theorem modelSlope_nonpos_iff {c A B : ℝ} : modelSlope c A B ≤ 0 ↔ c ≤ 0 := by
  have h : 0 < 2 * (1 + A ^ 2 + B ^ 2 + c ^ 2) ^ 2 := by positivity
  rw [modelSlope, div_le_iff₀ h, zero_mul]
  exact Odd.pow_nonpos_iff ⟨1, rfl⟩

/-- It is negative where the slope is negative, so there the profile at the end has a radius. -/
theorem modelSlope_neg {c A B : ℝ} (hc : c < 0) : modelSlope c A B < 0 :=
  div_neg_of_neg_of_pos (Odd.pow_neg ⟨1, rfl⟩ hc) (by positivity)

/-- **The cube of the half span of the critical points is within the drop of the profile.** -/
theorem modelSlope_drop {c A B u : ℝ} (hc : c ≤ 0) (hA : 0 ≤ A) (hu : 0 ≤ u)
    (hu2 : 3 * u ^ 2 = -(2 * modelSlope c A B)) : u ^ 3 * (2 * (A - c)) ≤ c ^ 2 := by
  set S := 1 + A ^ 2 + B ^ 2 + c ^ 2 with hS
  have hS0 : 0 < S := by positivity
  set a := -c with ha
  have ha0 : 0 ≤ a := neg_nonneg.2 hc
  have he : u ^ 2 = a ^ 3 / (3 * S ^ 2) := by
    have hm : modelSlope c A B = -(a ^ 3 / (2 * S ^ 2)) := by
      rw [modelSlope, ha, hS]
      ring
    rw [hm] at hu2
    field_simp at hu2 ⊢
    linarith
  have haS : a ≤ S := by nlinarith [sq_nonneg (a - 1), sq_nonneg A, sq_nonneg B]
  have hAS : (A - c) ^ 2 ≤ 2 * S := by nlinarith [sq_nonneg (A + c), sq_nonneg B]
  refine (sq_le_sq₀ (by nlinarith [pow_nonneg hu 3]) (sq_nonneg c)).1 ?_
  rw [show (u ^ 3 * (2 * (A - c))) ^ 2 = (u ^ 2) ^ 3 * (4 * (A - c) ^ 2) by ring, he,
    show (c ^ 2) ^ 2 = a ^ 4 by rw [ha]; ring, div_pow, div_mul_eq_mul_div,
    div_le_iff₀ (by positivity)]
  calc (a ^ 3) ^ 3 * (4 * (A - c) ^ 2) ≤ a ^ 4 * S ^ 5 * (4 * (2 * S)) := by
        rw [show (a ^ 3) ^ 3 = a ^ 4 * a ^ 5 by ring]
        gcongr
    _ ≤ a ^ 4 * (3 * S ^ 2) ^ 3 := by
        nlinarith [mul_nonneg (pow_nonneg ha0 4) (pow_nonneg hS0.le 6)]

/-- The slopes of a cubic with an inflection. -/
theorem deriv_inflectionCubic (x₀ e c X : ℝ) :
    deriv (inflectionCubic x₀ e c) X = c + 3 * (X - x₀) ^ 2 / 2 := by
  refine (((((hasDerivAt_id X).sub_const x₀).const_mul c).const_add e).add
    ((((hasDerivAt_id X).sub_const x₀).pow 3).div_const 2)).deriv.trans ?_
  simp

namespace IsInflectedProfile

variable {μ : ℝ → ℝ} {x₀ : ℝ} (h : IsInflectedProfile μ x₀)
include h

/-- The inflection is the only one. -/
theorem spanInflection_eq {P : Type*} {g : ℝ × P → ℝ} {s : P} (hg : (fun X ↦ g (X, s)) = μ) :
    spanInflection g s = x₀ := by
  have e : iteratedDeriv 2 μ = deriv (deriv μ) := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
  rw [spanInflection, hg, e, ← h.inflection]
  exact Function.leftInverse_invFun h.strictMono_deriv_deriv.injective x₀

end IsInflectedProfile

section Profile

variable {P : Type*} {μ : ℝ × P → ℝ}

/-- **The profile at the end of a straight move**, arbitrary where the profile has no inflection. -/
def modelProfile (μ : ℝ × P → ℝ) (z : ℝ × P) : ℝ :=
  let x₀ := spanInflection μ z.2
  let g := fun X ↦ μ (X, z.2)
  inflectionCubic x₀ (g x₀)
    (modelSlope (deriv g x₀) (deriv (deriv g) (x₀ + 1)) (deriv (deriv g) (x₀ - 1))) z.1

variable {s : P} {x₀ : ℝ} (h : IsInflectedProfile (fun X ↦ μ (X, s)) x₀)
include h

/-- It is a cubic with the inflection and the value there, and a small slope. -/
theorem modelProfile_eq : (fun X ↦ modelProfile μ (X, s)) =
    inflectionCubic x₀ (μ (x₀, s)) (modelSlope (deriv (fun X ↦ μ (X, s)) x₀)
      (deriv (deriv fun X ↦ μ (X, s)) (x₀ + 1))
      (deriv (deriv fun X ↦ μ (X, s)) (x₀ - 1))) := by
  funext X
  simp only [modelProfile, h.spanInflection_eq rfl]

/-- **It has the inflection, with a slope there of the same sign.** -/
theorem isInflectedProfile_modelProfile :
    IsInflectedProfile (fun X ↦ modelProfile μ (X, s)) x₀ ∧
      (deriv (fun X ↦ μ (X, s)) x₀ ≤ 0 ↔ deriv (fun X ↦ modelProfile μ (X, s)) x₀ ≤ 0) := by
  rw [modelProfile_eq h]
  exact ⟨(isInflectedProfile_inflectionCubic _ _ _).1, by
    rw [(isInflectedProfile_inflectionCubic _ _ _).2.1, modelSlope_nonpos_iff]⟩

/-- **Its critical values lie in each interval which holds those of the given profile.** -/
theorem modelProfile_critical_mem {lo hi : ℝ}
    (hv : ∀ Y, deriv (fun X ↦ μ (X, s)) Y = 0 → μ (Y, s) ∈ Ioo lo hi) {X : ℝ}
    (hX : deriv (fun X ↦ modelProfile μ (X, s)) X = 0) : modelProfile μ (X, s) ∈ Ioo lo hi := by
  set g := fun X ↦ μ (X, s) with hg
  set A := deriv (deriv g) (x₀ + 1)
  set B := deriv (deriv g) (x₀ - 1)
  set c := deriv g x₀ with hcdef
  set c' := modelSlope c A B with hc'
  rw [modelProfile_eq h] at hX
  rw [deriv_inflectionCubic] at hX
  have hc : c ≤ 0 := modelSlope_nonpos_iff.1 (show c' ≤ 0 by nlinarith [sq_nonneg (X - x₀)])
  obtain ⟨⟨a, ha, hda⟩, b, hb, hdb⟩ := h.exists_critical hc
  set u := |X - x₀| with hudef
  have hu2 : 3 * u ^ 2 = -(2 * c') := by rw [hudef, sq_abs]; linarith
  have hval : modelProfile μ (X, s) = g x₀ - (X - x₀) ^ 3 := by
    rw [congrFun (modelProfile_eq h) X, inflectionCubic]
    show g x₀ + c' * (X - x₀) + (X - x₀) ^ 3 / 2 = _
    rw [show c' = -(3 * (X - x₀) ^ 2 / 2) by linarith]
    ring
  -- the drop after the inflection
  have hA : 0 < A := h.inflection.symm.trans_lt (h.strictMono_deriv_deriv (lt_add_one x₀))
  have hlow : u ^ 3 ≤ g x₀ - g b := by
    have h₁ := modelSlope_drop hc hA.le (abs_nonneg _) hu2
    have h₂ := h.sq_le_drop hc one_pos hb hdb
    rw [mul_one, mul_one] at h₂
    exact le_of_mul_le_mul_right (h₁.trans h₂) (mul_pos two_pos (by linarith))
  -- and the rise before it
  have hB0 : B < 0 := (h.strictMono_deriv_deriv (sub_one_lt x₀)).trans_eq h.inflection
  have hhigh : u ^ 3 ≤ g a - g x₀ := by
    have e₁ : modelSlope c (-B) A = c' := by
      rw [hc', modelSlope, modelSlope, neg_sq]
      ring
    have h₁ := modelSlope_drop (B := A) hc (neg_nonneg.2 hB0.le) (abs_nonneg _) (e₁.symm ▸ hu2)
    have h₂ := h.sq_le_rise hc one_pos ha hda
    rw [mul_one, mul_one] at h₂
    exact le_of_mul_le_mul_right (h₁.trans h₂) (mul_pos two_pos (by linarith))
  obtain ⟨l₁, l₂⟩ := abs_le.1 (show |(X - x₀) ^ 3| ≤ u ^ 3 by rw [hudef, abs_pow])
  rw [hval]
  constructor <;> linarith [(hv b hdb).1, (hv a hda).2]

end Profile

/-- **The inflection of a smooth family of inflected profiles is smooth.** -/
theorem contDiff_spanInflection {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {g : ℝ × E → ℝ} (hg : ContDiff ℝ ∞ g)
    (hi : ∀ w, ∃ x₀, IsInflectedProfile (fun X ↦ g (X, w)) x₀) :
    ContDiff ℝ ∞ (spanInflection g) := by
  refine contDiff_iff_contDiffAt.2 fun w ↦ ?_
  let F : (Fin 1 → ℝ) × E → ℝ := fun q ↦ g (q.1 0, q.2)
  have hF : ContDiff ℝ ∞ F :=
    hg.comp (((contDiff_apply ℝ ℝ (0 : Fin 1)).comp contDiff_fst).prodMk contDiff_snd)
  have e : ∀ t, CobordismGeneral.axisRestriction (fun y ↦ F (y, t)) (0 : Fin 1) =
      fun X ↦ g (X, t) := fun t ↦ funext fun X ↦ by simp [F, CobordismGeneral.axisRestriction]
  have key : ∀ t, iteratedDeriv 2 (fun X ↦ g (X, t)) (spanInflection g t) = 0 := fun t ↦ by
    obtain ⟨x₀, h⟩ := hi t
    rw [h.spanInflection_eq rfl, iteratedDeriv_succ, iteratedDeriv_one, h.inflection]
  obtain ⟨x₀, h⟩ := hi w
  obtain ⟨θ, η, c, -, hη, hc, -, hball, hzero⟩ := exists_inflectionSection (p := (0 : Fin 1))
    isOpen_univ hF.contDiffOn (X := spanInflection g w) (s := w) (mem_univ _)
    (by rw [e]; exact key w) (by rw [e]; exact (h.third _).ne')
  refine (hc.contDiffAt (Metric.ball_mem_nhds w hη)).congr_of_eventuallyEq
    (Filter.eventually_of_mem (Metric.ball_mem_nhds w hη) fun t ht ↦ ?_)
  obtain ⟨x₁, h₁⟩ := hi t
  have h₂ := (hzero t ht _ (hball t ht)).2.2.2 rfl
  rw [e, iteratedDeriv_succ, iteratedDeriv_one] at h₂
  exact (h₁.spanInflection_eq rfl).trans
    (h₁.strictMono_deriv_deriv.injective (h₁.inflection.trans h₂.symm))

/-- **The profile at the end is smooth.** -/
theorem contDiff_modelProfile {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {μ : ℝ × E → ℝ} (hμ : ContDiff ℝ ∞ μ)
    (hi : ∀ w, ∃ x₀, IsInflectedProfile (fun X ↦ μ (X, w)) x₀) :
    ContDiff ℝ ∞ (modelProfile μ) := by
  have hx := contDiff_spanInflection hμ hi
  have hd : ∀ i, ∀ t : ℝ, ContDiff ℝ ∞ fun w : E ↦
      iteratedDeriv i (fun X ↦ μ (X, w)) (spanInflection μ w + t) := fun i t ↦
    (contDiff_iteratedDeriv_slice hμ i).comp ((hx.add contDiff_const).prodMk contDiff_id)
  have h₀ : ContDiff ℝ ∞ fun w : E ↦ μ (spanInflection μ w, w) := hμ.comp (hx.prodMk contDiff_id)
  have h₁ : ContDiff ℝ ∞ fun w : E ↦ deriv (fun X ↦ μ (X, w)) (spanInflection μ w) := by
    simpa [iteratedDeriv_one] using hd 1 0
  have h₂ : ∀ t : ℝ, ContDiff ℝ ∞ fun w : E ↦
      deriv (deriv fun X ↦ μ (X, w)) (spanInflection μ w + t) := fun t ↦ by
    simpa [iteratedDeriv_succ, iteratedDeriv_one] using hd 2 t
  have hs : ContDiff ℝ ∞ fun w : E ↦ modelSlope (deriv (fun X ↦ μ (X, w)) (spanInflection μ w))
      (deriv (deriv fun X ↦ μ (X, w)) (spanInflection μ w + 1))
      (deriv (deriv fun X ↦ μ (X, w)) (spanInflection μ w + -1)) := by
    simp only [modelSlope]
    exact (h₁.pow 3).div (contDiff_const.mul ((((contDiff_const.add ((h₂ 1).pow 2)).add
      ((h₂ (-1)).pow 2)).add (h₁.pow 2)).pow 2)) fun w ↦ by positivity
  exact contDiff_inflectionCubic.comp ((hx.comp contDiff_snd).prodMk
    ((h₀.comp contDiff_snd).prodMk ((hs.comp contDiff_snd).prodMk contDiff_fst)))

section Window

variable {P : Type*} {μ : ℝ × P → ℝ}

/-- A time beyond two given ones, such that before its opposite the profile at the end is below
the first of two levels, and after it above the second. -/
def modelWindow (μ : ℝ × P → ℝ) (a b lo hi : P → ℝ) (s : P) : ℝ :=
  let x₀ := spanInflection μ s
  5 + x₀ ^ 2 + a s ^ 2 + b s ^ 2 + lo s ^ 2 + hi s ^ 2 + modelProfile μ (x₀, s) ^ 2 +
    deriv (fun X ↦ modelProfile μ (X, s)) x₀ ^ 2

/-- It is smooth. -/
theorem contDiff_modelWindow {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {μ : ℝ × E → ℝ} (hμ : ContDiff ℝ ∞ μ)
    (hi : ∀ w, ∃ x₀, IsInflectedProfile (fun X ↦ μ (X, w)) x₀) {a b lo up : E → ℝ}
    (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b) (hlo : ContDiff ℝ ∞ lo) (hup : ContDiff ℝ ∞ up) :
    ContDiff ℝ ∞ (modelWindow μ a b lo up) := by
  have hx := (contDiff_spanInflection hμ hi).prodMk (contDiff_id (𝕜 := ℝ) (E := E))
  have hd : ContDiff ℝ ∞ fun w : E ↦
      deriv (fun X ↦ modelProfile μ (X, w)) (spanInflection μ w) := by
    simpa [iteratedDeriv_one, Function.comp_def] using
      (contDiff_iteratedDeriv_slice (contDiff_modelProfile hμ hi) 1).comp hx
  exact ((((((contDiff_const.add ((contDiff_spanInflection hμ hi).pow 2)).add (ha.pow 2)).add
    (hb.pow 2)).add (hlo.pow 2)).add (hup.pow 2)).add
      (((contDiff_modelProfile hμ hi).comp hx).pow 2)).add (hd.pow 2)

variable {a b lo hi : P → ℝ} {s : P}

/-- It is beyond both times. -/
theorem lt_modelWindow : |a s| < modelWindow μ a b lo hi s ∧
    |b s| < modelWindow μ a b lo hi s := by
  simp only [modelWindow]
  constructor
  · nlinarith [sq_abs (a s), sq_nonneg (|a s| - 1), sq_nonneg (b s), sq_nonneg (lo s),
      sq_nonneg (hi s), sq_nonneg (spanInflection μ s),
      sq_nonneg (modelProfile μ (spanInflection μ s, s)),
      sq_nonneg (deriv (fun X ↦ modelProfile μ (X, s)) (spanInflection μ s))]
  · nlinarith [sq_abs (b s), sq_nonneg (|b s| - 1), sq_nonneg (a s), sq_nonneg (lo s),
      sq_nonneg (hi s), sq_nonneg (spanInflection μ s),
      sq_nonneg (modelProfile μ (spanInflection μ s, s)),
      sq_nonneg (deriv (fun X ↦ modelProfile μ (X, s)) (spanInflection μ s))]

variable {x₀ X : ℝ} (h : IsInflectedProfile (fun X ↦ μ (X, s)) x₀)
include h

/-- **Beyond the window the profile at the end rises past the levels.** -/
theorem modelProfile_beyond :
    (X ≤ -modelWindow μ a b lo hi s →
        modelProfile μ (X, s) ≤ lo s ∧ 0 < deriv (fun X ↦ modelProfile μ (X, s)) X) ∧
      (modelWindow μ a b lo hi s ≤ X →
        hi s ≤ modelProfile μ (X, s) ∧ 0 < deriv (fun X ↦ modelProfile μ (X, s)) X) := by
  obtain ⟨c', hc'⟩ : ∃ c', (fun X ↦ modelProfile μ (X, s)) = inflectionCubic x₀ (μ (x₀, s)) c' :=
    ⟨_, modelProfile_eq h⟩
  set e := μ (x₀, s)
  set L := 4 + e ^ 2 + lo s ^ 2 + hi s ^ 2 + c' ^ 2 with hL
  have hM : modelWindow μ a b lo hi s =
      5 + x₀ ^ 2 + a s ^ 2 + b s ^ 2 + lo s ^ 2 + hi s ^ 2 + e ^ 2 + c' ^ 2 := by
    simp only [modelWindow, h.spanInflection_eq rfl, hc',
      show modelProfile μ (x₀, s) = inflectionCubic x₀ e c' x₀ from congrFun hc' x₀,
      (isInflectedProfile_inflectionCubic x₀ e c').2.1,
      (isInflectedProfile_inflectionCubic x₀ e c').2.2]
  have hL4 : 4 ≤ L := by
    have := sq_nonneg e
    have := sq_nonneg (lo s)
    have := sq_nonneg (hi s)
    have := sq_nonneg c'
    linarith
  -- at a distance at least `L` from the inflection
  have hfar : ∀ u, L ≤ u → L ≤ u * (c' + u ^ 2 / 2) ∧ 0 < c' + 3 * u ^ 2 / 2 := fun u hu ↦ by
    have hu2 : L * L ≤ u ^ 2 := by nlinarith
    have h₁ : L ≤ c' + u ^ 2 / 2 := by
      nlinarith [sq_nonneg (c' + 1), sq_nonneg e, sq_nonneg (lo s), sq_nonneg (hi s)]
    exact ⟨by nlinarith, by nlinarith⟩
  have hx : x₀ ≤ 1 + x₀ ^ 2 ∧ -(1 + x₀ ^ 2) ≤ x₀ := by
    constructor <;> nlinarith [sq_nonneg (x₀ - 1), sq_nonneg (x₀ + 1)]
  rw [hc', deriv_inflectionCubic,
    show modelProfile μ (X, s) = inflectionCubic x₀ e c' X from congrFun hc' X,
    inflectionCubic, hM]
  constructor <;> intro hX
  · obtain ⟨h₁, h₂⟩ := hfar (x₀ - X) (by nlinarith [sq_nonneg (a s), sq_nonneg (b s)])
    exact ⟨by nlinarith [sq_nonneg (lo s + 1), sq_nonneg (e - 1), sq_nonneg (hi s), sq_nonneg c'],
      by linarith [show (X - x₀) ^ 2 = (x₀ - X) ^ 2 by ring]⟩
  · obtain ⟨h₁, h₂⟩ := hfar (X - x₀) (by nlinarith [sq_nonneg (a s), sq_nonneg (b s)])
    exact ⟨by nlinarith [sq_nonneg (hi s - 1), sq_nonneg (e + 1), sq_nonneg (lo s), sq_nonneg c'],
      h₂⟩

end Window

/-- **The profile at the end is a straight fold** between first times beyond the window, when the
critical values of the given profile lie in a common gap of the intervals of the last time. -/
theorem isStraightFold_modelProfile {P : Type} [TopologicalSpace P] {K : Fin 2 → ℕ}
    {D : MovingGrid P K} {μ : ℝ × P → ℝ} {p q : C(P, ℝ)} {g₁ g₂ a b : P → ℝ}
    (hs : IsSmoothAlongFibres (modelProfile μ) univ)
    (hi : ∀ s, ∃ x₀, IsInflectedProfile (fun X ↦ μ (X, s)) x₀)
    (hin : ∀ s, D.lo 0 0 s < p s ∧ p s < q s ∧ q s < D.hi 0 (Fin.last _) s)
    (hfirst : ∀ s j, D.hi 0 j s ≤ p s ∨ q s ≤ D.lo 0 j s)
    (hp : ∀ s, p s ≤ -modelWindow μ a b (D.lo 1 0) (D.hi 1 (Fin.last _)) s)
    (hq : ∀ s, modelWindow μ a b (D.lo 1 0) (D.hi 1 (Fin.last _)) s ≤ q s)
    (hgap : ∀ s j, D.hi 1 j s ≤ g₁ s ∨ g₂ s ≤ D.lo 1 j s)
    (hwin : ∀ s, D.lo 1 0 s ≤ g₁ s ∧ g₂ s ≤ D.hi 1 (Fin.last _) s)
    (hv : ∀ s X, deriv (fun x ↦ μ (x, s)) X = 0 → μ (X, s) ∈ Ioo (g₁ s) (g₂ s)) :
    IsStraightFold D (modelProfile μ) p q := by
  choose x₀ hx₀ using hi
  have hν := fun s ↦ (isInflectedProfile_modelProfile (hx₀ s)).1
  have hν' : ∀ s X, deriv (fun x ↦ modelProfile μ (x, s)) X = 0 →
      modelProfile μ (X, s) ∈ Ioo (g₁ s) (g₂ s) :=
    fun s _ ↦ modelProfile_critical_mem (hx₀ s) (hv s)
  refine ⟨hs, fun s X ↦ (hν s).third X, hin, hfirst,
    fun s X _ hX ↦ (modelProfile_beyond (hx₀ s)).1 (hX.trans (hp s)),
    fun s X hX _ ↦ (modelProfile_beyond (hx₀ s)).2 ((hq s).trans hX), fun s X _ j hj ↦ ?_,
    fun s X _ hX ↦ Ioo_subset_Ioo (hwin s).1 (hwin s).2 (hν' s X hX)⟩
  by_contra hle
  obtain ⟨h₁, h₂⟩ := (hν s).mem_of_deriv_nonpos (hν' s) (not_lt.1 hle)
  obtain ⟨hj₁, hj₂⟩ := hj
  rcases hgap s j with e | e <;> linarith

variable {k n i l m : ℕ} {ι : Type*} [Fintype ι]

/-- **The end of a straight move chosen**, for slopes `R`. -/
def StraightFrame.withChoices (F : StraightFrame k n i l)
    (R : (Fin (l + 1) → ℝ) → ι → Matrix (Fin (i + 1)) (Fin (k + n)) ℝ) : StraightFrame k n i l :=
  { F with
    model := modelProfile F.profile
    scale := fun u ↦ slopeScale (R u) (F.rows u)
    weight := fun _ ↦ 1 }

variable {R : (Fin (l + 1) → ℝ) → ι → Matrix (Fin (i + 1)) (Fin (k + n)) ℝ}
  {F : StraightFrame k n i l}

/-- **The choices commute with maps of vertices.** -/
theorem StraightFrame.withChoices_spatial (f : Fin (m + 1) → Fin (l + 1)) :
    (F.withChoices R).spatial f = (F.spatial f).withChoices (R ∘ ExtSimplex.pushforward f) :=
  rfl

/-- They depend at each parameter on the fields and slopes there alone. -/
theorem StraightFrame.withChoices_fixed (u : Fin (l + 1) → ℝ) :
    (F.withChoices R).fixed u = (F.fixed u).withChoices fun _ ↦ R u :=
  rfl

/-- **With these choices a start satisfies the hypotheses of a straight move.** -/
theorem isStraightFrame_withChoices (hc : ContDiff ℝ ∞ F.centre) (hP : IsPlaneField F.plane)
    (hread : ContDiff ℝ ∞ F.read) (hrl : ∀ u x, F.read u (F.lift u x) = x)
    (hlr : ∀ u y, F.lift u (F.read u y) = y)
    (hrows : ∀ a b, ContDiff ℝ ∞ fun u ↦ F.rows u a b)
    (haxis : ∀ a, ContDiff ℝ ∞ fun u ↦ F.axis u a)
    (hform : ∀ a b, ContDiff ℝ ∞ fun u ↦ F.form u a b) (hprofile : ContDiff ℝ ∞ F.profile)
    (hR : ∀ r a b, ContDiff ℝ ∞ fun u ↦ R u r a b)
    (hspan : ∀ (s : ExtSimplex l) c,
      F.plane s.1 (F.lift s.1 ((F.rows s.1)ᵀ *ᵥ c)) = F.lift s.1 ((F.rows s.1)ᵀ *ᵥ c))
    (hdet : ∀ u, IsUnit (F.rows u * (F.rows u)ᵀ).det)
    (hfix : ∀ u, rowProjection (F.rows u) *ᵥ F.axis u = F.axis u)
    (hdual : ∀ u, 0 < dualRow (F.rows u) (Fin.last i) ⬝ᵥ F.axis u)
    (hrise : ∀ u a, 0 < (R u a *ᵥ F.axis u) (Fin.last i))
    (hH : ∀ u, IsAlignedBirthForm (F.rows u) (F.axis u) (F.form u))
    (hS : ∀ u a, IsSlopeForm (R u a) (F.rows u) (F.form u))
    (hi : ∀ u, ∃ x₀, IsInflectedProfile (fun X ↦ F.profile (X, u)) x₀) :
    IsStraightFrame R (F.withChoices R) where
  contDiff_centre := hc
  isPlaneField := hP
  contDiff_read := hread
  read_lift := hrl
  lift_read := hlr
  contDiff_rows := hrows
  contDiff_axis := haxis
  contDiff_form := hform
  contDiff_profile := hprofile
  contDiff_model := contDiff_modelProfile hprofile hi
  contDiff_scale := contDiff_iff_contDiffAt.2 fun u ↦
    contDiffAt_slopeScale (fun r a b ↦ (hR r a b).contDiffAt) (fun a b ↦ (hrows a b).contDiffAt)
      fun r ↦ (hH u).pairsPositively (hfix u) (fun e ↦ by simpa [e] using hdual u) (hdet u)
        (hS u r)
  contDiff_weight := contDiff_const
  span_mem := hspan
  isUnit_det := hdet
  axis_span := hfix
  axis_dual := hdual
  axis_rise := hrise
  isAligned := hH
  isSlopeForm := hS
  scale_pos _ := slopeScale_pos _ _
  scale_le _ := le_rfl
  weight_pos _ := one_pos
  inflected u :=
    let ⟨x₀, h⟩ := hi u
    ⟨x₀, h, isInflectedProfile_modelProfile h⟩

end TangleGeneral.Higher
