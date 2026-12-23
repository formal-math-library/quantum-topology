import Canon.Other.Proofs.Lemmas.Skein.SpaceBracket.Ambient
import Canon.Other.Proofs.Lemmas.Skein.TraceMap.LocalModels
import Canon.Other.Proofs.Lemmas.Skein.WritheForm.Basic
import Canon.Other.Proofs.Lemmas.Skein.WritheForm.CrossingLinking
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Topology.Order.IntermediateValue

/-!
# Shrinking a local model inside its chart

The models of the skein relations agree with a fixed cone outside a small ball. An isotopy with
support in the ball of radius one makes them as small as wished, with the same rays left outside
the small cube whichever model is shrunk.
-/

noncomputable section

open Set Filter Function Bundle
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace Canon.Skein.SpaceBracket

open FrameParity WritheForm

/-- The pair of horizontal axes. -/
def axes : Set E3 := {q | q 0 * q 1 = 0 ∧ q 2 = 0}

/-- A model with the given horizontal cone as its tail outside a small ball. -/
structure HasTail (S T : Set E3) : Prop where
  iff : ∀ q : E3, 2 / 5 ≤ ‖q‖ ^ 2 → (q ∈ S ↔ q ∈ T)
  horizontal : ∀ q ∈ T, q 2 = 0
  smul_mem : ∀ q ∈ T, ∀ c : ℝ, c • q ∈ T

lemma smul_mem_axes (q : E3) (hq : q ∈ axes) (c : ℝ) : c • q ∈ axes :=
  ⟨by simp only [PiLp.smul_apply, smul_eq_mul]; linear_combination c ^ 2 * hq.1,
    by simp [hq.2]⟩

theorem hasTail_crossing : HasTail crossingModel axes := by
  refine ⟨fun q hq => ?_, fun q hq => hq.2, smul_mem_axes⟩
  rw [FrameParity.sq_norm_eq] at hq
  constructor
  · rintro (⟨h1, h2⟩ | ⟨h0, h2⟩)
    · have hs : 1 / 4 ≤ q 0 ^ 2 := by
        by_contra h
        nlinarith [bend_le (q 0 ^ 2), bend_nonneg (q 0 ^ 2)]
      exact ⟨by simp [h1], h2.trans (bend_eq_zero hs)⟩
    · exact ⟨by simp [h0], h2⟩
  · rintro ⟨h, h2⟩
    rcases mul_eq_zero.1 h with h0 | h1
    · exact .inr ⟨h0, h2⟩
    · exact .inl ⟨h1, h2.trans (bend_eq_zero (by rw [h1, h2] at hq; nlinarith)).symm⟩

theorem hasTail_smoothingA : HasTail smoothingModelA axes := by
  refine ⟨fun q hq => ?_, fun q hq => hq.2, smul_mem_axes⟩
  rw [FrameParity.sq_norm_eq] at hq
  constructor
  · rintro ⟨h, h2⟩
    have hs : 1 / 4 ≤ (q 0 + q 1) ^ 2 := by
      by_contra hlt
      nlinarith [bend_le ((q 0 + q 1) ^ 2)]
    exact ⟨by rw [h, bend_eq_zero hs, neg_zero], h2⟩
  · rintro ⟨h, h2⟩
    exact ⟨by rw [h, bend_eq_zero (by rw [h2] at hq; nlinarith), neg_zero], h2⟩

theorem hasTail_smoothingB : HasTail smoothingModelB axes := by
  refine ⟨fun q hq => ?_, fun q hq => hq.2, smul_mem_axes⟩
  rw [FrameParity.sq_norm_eq] at hq
  constructor
  · rintro ⟨h, h2⟩
    have hs : 1 / 4 ≤ (q 0 - q 1) ^ 2 := by
      by_contra hlt
      nlinarith [bend_le ((q 0 - q 1) ^ 2)]
    exact ⟨by rw [h, bend_eq_zero hs], h2⟩
  · rintro ⟨h, h2⟩
    exact ⟨by rw [h, bend_eq_zero (by rw [h2] at hq; nlinarith)], h2⟩

theorem hasTail_unknot : HasTail unknotModel ∅ := by
  refine ⟨fun q hq => iff_of_false ?_ (notMem_empty q), fun q hq => hq.elim, fun q hq => hq.elim⟩
  rintro ⟨h, h2⟩
  rw [FrameParity.sq_norm_eq, h2] at hq
  linarith

section Shrink

variable {ε : ℝ}

/-- The factor that goes from `ε` up to one between the squared radii `a` and `b`. -/
def shrinkFactor (ε a b s u : ℝ) : ℝ :=
  1 - (1 - ε) * Real.smoothTransition s * Real.smoothTransition ((b - u) / (b - a))

/-- The horizontal factor. -/
def flatFactor (ε s u : ℝ) : ℝ := shrinkFactor ε (2 / 5) (7 / 10) s u

/-- The vertical factor, which keeps the value `ε` for longer. -/
def riseFactor (ε s u : ℝ) : ℝ := shrinkFactor ε (4 / 5) (9 / 10) s u

/-- The shrinking family. -/
def shrink (ε s : ℝ) (q : E3) : E3 :=
  modelPoint (flatFactor ε s (‖q‖ ^ 2) * q 0) (flatFactor ε s (‖q‖ ^ 2) * q 1)
    (riseFactor ε s (‖q‖ ^ 2) * q 2)

lemma le_shrinkFactor (hε : ε ≤ 1) (a b s u : ℝ) : ε ≤ shrinkFactor ε a b s u := by
  have h := mul_le_one₀ (Real.smoothTransition.le_one s) (Real.smoothTransition.nonneg _)
    (Real.smoothTransition.le_one ((b - u) / (b - a)))
  unfold shrinkFactor
  nlinarith

lemma shrinkFactor_of_le {a b u : ℝ} (hab : a < b) (hu : u ≤ a) :
    shrinkFactor ε a b 1 u = ε := by
  rw [shrinkFactor, Real.smoothTransition.one_of_one_le le_rfl,
    Real.smoothTransition.one_of_one_le ((one_le_div (sub_pos.2 hab)).2 (by linarith))]
  ring

lemma shrinkFactor_of_ge {a b u : ℝ} (hab : a < b) (hu : b ≤ u) (s : ℝ) :
    shrinkFactor ε a b s u = 1 := by
  rw [shrinkFactor, Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (by linarith) (sub_pos.2 hab).le)]
  ring

lemma monotone_shrinkFactor (hε : ε ≤ 1) {a b : ℝ} (hab : a < b) (s : ℝ) :
    Monotone (shrinkFactor ε a b s) := fun u v huv => by
  have h := Real.smoothTransition.monotone
    (div_le_div_of_nonneg_right (sub_le_sub_left huv b) (sub_pos.2 hab).le)
  have := Real.smoothTransition.nonneg s
  unfold shrinkFactor
  nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.2 hε) this) (sub_nonneg.2 h)]

lemma contDiff_shrinkFactor (a b : ℝ) :
    ContDiff ℝ ∞ fun p : ℝ × ℝ => shrinkFactor ε a b p.1 p.2 :=
  contDiff_const.sub ((contDiff_const.mul (Real.smoothTransition.contDiff.comp contDiff_fst)).mul
    (Real.smoothTransition.contDiff.comp (by fun_prop)))

lemma contDiff_shrink : ContDiff ℝ ∞ fun p : ℝ × E3 => shrink ε p.1 p.2 := by
  have h : ∀ a b, ContDiff ℝ ∞ fun p : ℝ × E3 => shrinkFactor ε a b p.1 (‖p.2‖ ^ 2) :=
    fun a b => (contDiff_shrinkFactor a b).comp
      (contDiff_fst.prodMk ((contDiff_norm_sq ℝ).comp contDiff_snd))
  have hi : ∀ i, ContDiff ℝ ∞ fun p : ℝ × E3 => p.2 i := fun i =>
    (contDiff_euclidean.1 contDiff_id i).comp contDiff_snd
  exact contDiff_modelPoint ((h _ _).mul (hi 0)) ((h _ _).mul (hi 1)) ((h _ _).mul (hi 2))

lemma shrink_zero (q : E3) : shrink ε 0 q = q := by
  ext i
  fin_cases i <;> simp [shrink, flatFactor, riseFactor, shrinkFactor,
    Real.smoothTransition.zero]

lemma shrink_of_notMem (s : ℝ) {q : E3} (hq : q ∉ {q : E3 | ‖q‖ ^ 2 ≤ 9 / 10}) :
    shrink ε s q = q := by
  rw [mem_ofPred_eq, not_le] at hq
  have h₁ := shrinkFactor_of_ge (ε := ε) (show (2 / 5 : ℝ) < 7 / 10 by norm_num)
    (show 7 / 10 ≤ ‖q‖ ^ 2 by linarith) s
  have h₂ := shrinkFactor_of_ge (ε := ε) (show (4 / 5 : ℝ) < 9 / 10 by norm_num) hq.le s
  ext i
  fin_cases i <;> simp [shrink, flatFactor, riseFactor, h₁, h₂]

lemma injective_shrink (hε0 : 0 < ε) (hε : ε ≤ 1) (s : ℝ) : Injective (shrink ε s) := by
  have hpos : ∀ a b u, 0 < shrinkFactor ε a b s u := fun a b u =>
    hε0.trans_le (le_shrinkFactor hε a b s u)
  have key : ∀ q r, shrink ε s q = shrink ε s r → ‖q‖ ^ 2 ≤ ‖r‖ ^ 2 → q = r := by
    intro q r h hle
    have h0 := congrArg (· 0) h
    have h1 := congrArg (· 1) h
    have h2 := congrArg (· 2) h
    simp only [shrink, modelPoint_zero, modelPoint_one, modelPoint_two] at h0 h1 h2
    have hm : ∀ {a b x y : ℝ}, a < b → shrinkFactor ε a b s (‖q‖ ^ 2) * x =
        shrinkFactor ε a b s (‖r‖ ^ 2) * y → y ^ 2 ≤ x ^ 2 ∧
        (‖q‖ ^ 2 = ‖r‖ ^ 2 → x = y) := by
      intro a b x y hab e
      refine ⟨?_, fun he => mul_left_cancel₀ (hpos a b _).ne' (he ▸ e)⟩
      have hF := monotone_shrinkFactor hε hab s hle
      have : (shrinkFactor ε a b s (‖q‖ ^ 2)) ^ 2 * y ^ 2 ≤
          (shrinkFactor ε a b s (‖q‖ ^ 2)) ^ 2 * x ^ 2 := by
        rw [← mul_pow _ x, e, mul_pow]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (hpos a b _).le hF 2) (sq_nonneg y)
      exact le_of_mul_le_mul_left this (pow_pos (hpos a b _) 2)
    obtain ⟨i0, e0⟩ := hm (by norm_num) h0
    obtain ⟨i1, e1⟩ := hm (by norm_num) h1
    obtain ⟨i2, e2⟩ := hm (by norm_num) h2
    have heq : ‖q‖ ^ 2 = ‖r‖ ^ 2 := le_antisymm hle
        (by rw [FrameParity.sq_norm_eq, FrameParity.sq_norm_eq]; linarith)
    ext i
    fin_cases i
    exacts [e0 heq, e1 heq, e2 heq]
  intro q r h
  rcases le_total (‖q‖ ^ 2) (‖r‖ ^ 2) with hle | hle
  exacts [key q r h hle, (key r q h.symm hle).symm]

/-- The derivative of the shrinking family in space, one coordinate at a time. -/
lemma fderiv_shrink_apply (s : ℝ) (q v : E3) :
    fderiv ℝ (shrink ε s) q v = modelPoint
      (flatFactor ε s (‖q‖ ^ 2) * v 0 + q 0 * (deriv (flatFactor ε s) (‖q‖ ^ 2) * (2 * ⟪q, v⟫)))
      (flatFactor ε s (‖q‖ ^ 2) * v 1 + q 1 * (deriv (flatFactor ε s) (‖q‖ ^ 2) * (2 * ⟪q, v⟫)))
      (riseFactor ε s (‖q‖ ^ 2) * v 2 +
        q 2 * (deriv (riseFactor ε s) (‖q‖ ^ 2) * (2 * ⟪q, v⟫))) := by
  have hs : DifferentiableAt ℝ (shrink ε s) q :=
    ((contDiff_shrink (ε := ε)).comp (contDiff_const.prodMk contDiff_id)).differentiable
      (by simp) q
  have key : ∀ (a b : ℝ) (i : Fin 3),
      fderiv ℝ (fun p : E3 => shrinkFactor ε a b s (‖p‖ ^ 2) * p i) q v =
        shrinkFactor ε a b s (‖q‖ ^ 2) * v i +
          q i * (deriv (shrinkFactor ε a b s) (‖q‖ ^ 2) * (2 * ⟪q, v⟫)) := fun a b i => by
    have hd : DifferentiableAt ℝ (shrinkFactor ε a b s) (‖q‖ ^ 2) :=
      ((contDiff_shrinkFactor (ε := ε) a b).comp (contDiff_const.prodMk contDiff_id)).differentiable
        (by simp) _
    have h1 := hd.hasDerivAt.comp_hasFDerivAt q (hasStrictFDerivAt_norm_sq q).hasFDerivAt
    have h2 := (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt (x := q)
    refine (congrArg (· v) (h1.mul h2).fderiv).trans ?_
    simp
  refine PiLp.ext fun i => ?_
  have hp := congrArg (· v) ((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp q
    hs.hasFDerivAt).fderiv
  fin_cases i <;> exact hp.symm.trans (key _ _ _)

lemma injective_fderiv_shrink (hε0 : 0 < ε) (hε : ε ≤ 1) (s : ℝ) (q : E3) :
    Injective (fderiv ℝ (shrink ε s) q) := by
  rw [← ContinuousLinearMap.coe_coe, ← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro v hv
  rw [ContinuousLinearMap.coe_coe, fderiv_shrink_apply] at hv
  have e0 := congrArg (· 0) hv
  have e1 := congrArg (· 1) hv
  have e2 := congrArg (· 2) hv
  simp only [modelPoint_zero, modelPoint_one, modelPoint_two, PiLp.zero_apply] at e0 e1 e2
  have hip : ⟪q, v⟫ = q 0 * v 0 + q 1 * v 1 + q 2 * v 2 := by
    simp [PiLp.inner_apply, Fin.sum_univ_three, mul_comm]
  have hρ : 0 < flatFactor ε s (‖q‖ ^ 2) := hε0.trans_le (le_shrinkFactor hε ..)
  have hσ : 0 < riseFactor ε s (‖q‖ ^ 2) := hε0.trans_le (le_shrinkFactor hε ..)
  have hρ' : 0 ≤ deriv (flatFactor ε s) (‖q‖ ^ 2) :=
    (monotone_shrinkFactor hε (by norm_num) s).deriv_nonneg
  have hσ' : 0 ≤ deriv (riseFactor ε s) (‖q‖ ^ 2) :=
    (monotone_shrinkFactor hε (by norm_num) s).deriv_nonneg
  set ρ := flatFactor ε s (‖q‖ ^ 2)
  set σ := riseFactor ε s (‖q‖ ^ 2)
  set a := deriv (flatFactor ε s) (‖q‖ ^ 2)
  set b := deriv (riseFactor ε s) (‖q‖ ^ 2)
  set k := ⟪q, v⟫
  have hk : k * (ρ * σ + 2 * (a * σ * (q 0 ^ 2 + q 1 ^ 2) + b * ρ * q 2 ^ 2)) = 0 := by
    linear_combination (ρ * σ) * hip + σ * q 0 * e0 + σ * q 1 * e1 + ρ * q 2 * e2
  have hk0 : k = 0 := (mul_eq_zero.1 hk).resolve_right (ne_of_gt (by positivity))
  rw [hk0] at e0 e1 e2
  simp only [mul_zero, add_zero, mul_eq_zero, hρ.ne', hσ.ne', false_or] at e0 e1 e2
  ext i
  fin_cases i <;> simp [e0, e1, e2]

/-- The vertical framing at a point of a model, shrunk. -/
def shrunkPoint (ε : ℝ) (q : E3) : TangentBundle (𝓡 3) E3 :=
  ⟨shrink ε 1 q, riseFactor ε 1 (‖q‖ ^ 2) • vertical⟩

/-- What shrinking leaves outside the small cube. -/
def shrunkRays (ε : ℝ) (T : Set E3) : Set (TangentBundle (𝓡 3) E3) :=
  shrunkPoint ε '' {q ∈ T ∩ modelBox | shrink ε 1 q ∉ (ε • ·) '' modelBox}

lemma tangentMap_shrink {S T : Set E3} (h : HasTail S T) {q : E3} (hq : q ∈ S) :
    tangentMap (𝓡 3) (𝓡 3) (shrink ε 1) ⟨q, vertical⟩ = shrunkPoint ε q := by
  refine TotalSpace.ext rfl (heq_of_eq ?_)
  show mfderiv (𝓡 3) (𝓡 3) (shrink ε 1) q vertical = riseFactor ε 1 (‖q‖ ^ 2) • vertical
  rw [mfderiv_eq_fderiv]
  refine (fderiv_shrink_apply 1 q vertical).trans ?_
  rcases lt_or_ge (‖q‖ ^ 2) (2 / 5) with hu | hu
  · have hρ : deriv (flatFactor ε 1) (‖q‖ ^ 2) = 0 := by
      have : flatFactor ε 1 =ᶠ[𝓝 (‖q‖ ^ 2)] fun _ => ε :=
        (eventually_lt_nhds hu).mono fun u hu' => shrinkFactor_of_le (by norm_num) hu'.le
      rw [this.deriv_eq, deriv_const]
    have hσ : deriv (riseFactor ε 1) (‖q‖ ^ 2) = 0 := by
      have : riseFactor ε 1 =ᶠ[𝓝 (‖q‖ ^ 2)] fun _ => ε :=
        (eventually_lt_nhds hu).mono fun u hu' =>
          shrinkFactor_of_le (by norm_num) (hu'.le.trans (by norm_num))
      rw [this.deriv_eq, deriv_const]
    ext i
    fin_cases i <;> simp [hρ, hσ, vertical]
  · have h2 := h.horizontal q ((h.iff q hu).1 hq)
    have hip : ⟪q, vertical⟫ = 0 := by simp [vertical, PiLp.inner_apply, h2]
    rw [hip]
    ext i
    fin_cases i <;> simp [vertical]

/-- Shrinking carries a model to the model at the small scale and the rays outside it. -/
theorem shrink_localPiece (hε0 : 0 < ε) (hε : ε ≤ 1 / 2) {S T : Set E3} (h : HasTail S T) :
    shrunkPoint ε '' (S ∩ modelBox) =
      (fun q => (⟨ε • q, ε • vertical⟩ : TangentBundle (𝓡 3) E3)) '' (S ∩ modelBox) ∪
        shrunkRays ε T := by
  have hε1 : ε ≤ 1 := by linarith
  have small : ∀ q : E3, ‖q‖ ^ 2 ≤ 2 / 5 → shrunkPoint ε q = ⟨ε • q, ε • vertical⟩ := fun q hu => by
    have e1 : flatFactor ε 1 (‖q‖ ^ 2) = ε := shrinkFactor_of_le (by norm_num) hu
    have e2 : riseFactor ε 1 (‖q‖ ^ 2) = ε := shrinkFactor_of_le (by norm_num) (by linarith)
    refine TotalSpace.ext ?_ ?_
    · ext i
      fin_cases i <;> simp [shrunkPoint, shrink, e1, e2]
    · simp only [shrunkPoint, e2]; exact HEq.rfl
  have flat : ∀ q : E3, q 2 = 0 → shrink ε 1 q = flatFactor ε 1 (‖q‖ ^ 2) • q := fun q h2 => by
    ext i
    fin_cases i <;> simp [shrink, h2]
  -- over the small cube the vertical factor is still `ε`
  have scaled : ∀ q q' : E3, q 2 = 0 → q' ∈ modelBox →
      shrink ε 1 q = ε • q' → shrunkPoint ε q = ⟨ε • q', ε • vertical⟩ := by
    intro q q' h2 hb e
    have hσ : riseFactor ε 1 (‖q‖ ^ 2) = ε := by
      refine shrinkFactor_of_le (by norm_num) ?_
      by_contra hu
      have h1 : flatFactor ε 1 (‖q‖ ^ 2) = 1 := shrinkFactor_of_ge (by norm_num) (by linarith) 1
      rw [flat q h2, h1, one_smul] at e
      have hb' : ∀ i, (q i) ^ 2 ≤ 1 / 4 := fun i => by
        have : |q i| ≤ 1 / 2 := by
          rw [e, PiLp.smul_apply, smul_eq_mul, abs_mul, abs_of_pos hε0]
          nlinarith [hb i, abs_nonneg (q' i)]
        nlinarith [abs_le.1 this]
      rw [FrameParity.sq_norm_eq] at hu
      nlinarith [hb' 0, hb' 1]
    refine TotalSpace.ext e ?_
    simp only [shrunkPoint, hσ]; exact HEq.rfl
  apply Subset.antisymm
  · rintro _ ⟨q, ⟨hq, hb⟩, rfl⟩
    rcases le_or_gt (‖q‖ ^ 2) (2 / 5) with hu | hu
    · exact .inl ⟨q, ⟨hq, hb⟩, (small q hu).symm⟩
    have hT := (h.iff q hu.le).1 hq
    by_cases hin : shrink ε 1 q ∈ (ε • ·) '' modelBox
    · obtain ⟨q', hb', e⟩ := hin
      refine .inl ⟨q', ⟨?_, hb'⟩, (scaled q q' (h.horizontal q hT) hb' e.symm).symm⟩
      have e' : q' = (flatFactor ε 1 (‖q‖ ^ 2) / ε) • q := by
        rw [div_eq_inv_mul, mul_smul, ← flat q (h.horizontal q hT), ← e, smul_smul,
          inv_mul_cancel₀ hε0.ne', one_smul]
      rw [e']
      refine (h.iff _ ?_).2 (h.smul_mem q hT _)
      rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
      exact hu.le.trans (le_mul_of_one_le_left (sq_nonneg _)
        (one_le_pow₀ ((one_le_div hε0).2 (le_shrinkFactor hε1 ..))))
    · exact .inr ⟨q, ⟨⟨hT, hb⟩, hin⟩, rfl⟩
  · rintro _ (⟨q', ⟨hq', hb'⟩, rfl⟩ | ⟨q, ⟨⟨hT, hb⟩, hout⟩, rfl⟩)
    · rcases le_or_gt (‖q'‖ ^ 2) (2 / 5) with hu | hu
      · exact ⟨q', ⟨hq', hb'⟩, small q' hu⟩
      have hT := (h.iff q' hu.le).1 hq'
      let f : ℝ → ℝ := fun c => flatFactor ε 1 (c ^ 2 * ‖q'‖ ^ 2) * c
      have hf : Continuous f := ((contDiff_shrinkFactor (ε := ε) _ _).continuous.comp
        (by fun_prop : Continuous fun c : ℝ => ((1 : ℝ), c ^ 2 * ‖q'‖ ^ 2))).mul continuous_id
      obtain ⟨c, ⟨hc0, hc1⟩, hc⟩ := intermediate_value_Icc zero_le_one hf.continuousOn
        (show ε ∈ Icc (f 0) (f 1) from ⟨by simp [f, hε0.le], by
          simpa [f, flatFactor] using le_shrinkFactor hε1 _ _ _ _⟩)
      have hu' : ‖c • q'‖ ^ 2 = c ^ 2 * ‖q'‖ ^ 2 := by
        rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
      have hcT := h.smul_mem q' hT c
      have hcu : 2 / 5 ≤ ‖c • q'‖ ^ 2 := by
        by_contra hlt
        rw [not_le, hu'] at hlt
        rw [show f c = ε * c from
          congrArg (· * c) (shrinkFactor_of_le (ε := ε) (by norm_num) hlt.le)] at hc
        have : c = 1 := mul_left_cancel₀ hε0.ne' (hc.trans (mul_one ε).symm)
        rw [this] at hlt
        linarith
      refine ⟨c • q', ⟨(h.iff _ hcu).2 hcT, fun i => ?_⟩, scaled _ q' (h.horizontal _ hcT) hb' ?_⟩
      · rw [PiLp.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg hc0]
        exact (mul_le_of_le_one_left (abs_nonneg _) hc1).trans_lt (hb' i)
      · rw [flat _ (h.horizontal _ hcT), hu', smul_smul]
        exact congrArg (· • q') hc
    · refine ⟨q, ⟨(h.iff q ?_).2 hT, hb⟩, rfl⟩
      by_contra hu
      exact hout ⟨q, hb, (congrArg TotalSpace.proj (small q (not_le.1 hu).le)).symm⟩

/-- An ambient isotopy that rests outside the image of the chart's box carries links that agree with
models in the chart to links that agree with them in the chart scaled down, with one set of framed
points outside for all models with the same tail. -/
theorem exists_shrunk {φ : E3 → E3} (hφ : ContDiff ℝ ∞ φ) (hopen : Topology.IsOpenEmbedding φ)
    (hbij : ∀ q, Bijective (fderiv ℝ φ q)) (hε0 : 0 < ε) (hε : ε ≤ 1 / 2)
    (K : Set (TangentBundle (𝓡 3) E3)) (T : Set E3) {S : Set E3} (hS : HasTail S T)
    {L : FramedLink (𝓡 3) E3} (hL : AgreesWith φ K S L) :
    ∃ H : AmbientIsotopy, (∀ x ∉ φ '' modelBox, H.toFun 1 x = x) ∧ (∀ p ∈ K, push H p = p) ∧
      AgreesWith (φ ∘ (ε • ·)) (K ∪ tangentMap (𝓡 3) (𝓡 3) φ '' shrunkRays ε T) S (moved H L) := by
  have hε1 : ε ≤ 1 := by linarith
  set C : Set E3 := {q | ‖q‖ ^ 2 ≤ 9 / 10}
  have hC : IsCompact C := by
    refine Metric.isCompact_of_isClosed_isBounded (isClosed_le (by fun_prop) continuous_const)
      ((Metric.isBounded_closedBall (x := 0) (r := 1)).subset fun q hq => ?_)
    rw [mem_closedBall_zero_iff]
    have hq' : ‖q‖ ^ 2 ≤ 9 / 10 := hq
    nlinarith [norm_nonneg q]
  have hCbox : C ⊆ modelBox := fun q hq i => by
    have hq' : ‖q‖ ^ 2 ≤ 9 / 10 := hq
    refine (PiLp.norm_apply_le q i).trans_lt ?_
    nlinarith [norm_nonneg q]
  have hbij' : ∀ q, Bijective (mfderiv 𝓘(ℝ, E3) (𝓡 3) φ q) := fun q => by
    rw [mfderiv_eq_fderiv]; exact hbij q
  have hgC : ∀ s q, q ∉ C → shrink ε s q = q := fun s q hq => shrink_of_notMem s hq
  have hinj := injective_shrink (ε := ε) hε0 hε1
  obtain ⟨H, hH⟩ := AmbientIsotopy.exists_of_supported
    (g := fun s => extendById φ (shrink ε s))
    (contMDiff_iff_contDiff.1 (by
      rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
      exact contMDiff_extendById hφ.contMDiff hopen hbij' contDiff_shrink hC hgC))
    (hC.image hφ.continuous) (fun _ _ hq => extendById_of_notMem hopen hgC hq)
    (fun q => by
      by_cases h : q ∈ range φ
      · obtain ⟨y, rfl⟩ := h
        rw [extendById_apply hopen.injective, shrink_zero]
      · exact extendById_of_notMem hopen hgC fun h' => h (image_subset_range φ C h'))
    (injective_extendById hopen hgC hinj) (fun s q => by
      rw [← mfderiv_eq_fderiv]
      exact injective_mfderiv_extendById hφ.contMDiff hopen hbij' contDiff_shrink hC hgC
        (injective_fderiv_shrink hε0 hε1) s q)
  have hfix : ∀ p ∈ K, push H p = p := fun p hp => by
    rw [push, hH]
    exact tangentMap_extendById_of_notMem hopen hC hgC fun h =>
      Set.disjoint_left.1 hL.1 (mem_image_of_mem _ hp) (image_mono hCbox h)
  have hsupp : (moved H L).support = K ∪ tangentMap (𝓡 3) (𝓡 3) φ ''
      (tangentMap (𝓡 3) (𝓡 3) (shrink ε 1) ''
        ((fun q => (⟨q, vertical⟩ : TangentBundle (𝓡 3) E3)) '' (S ∩ modelBox))) := by
    rw [support_moved, hL.2, image_union, localPiece, image_image,
      image_image _ (fun q => (⟨q, vertical⟩ : TangentBundle (𝓡 3) E3)), image_image]
    refine congrArg₂ (· ∪ ·) ((image_congr hfix).trans (image_id' K)) (image_congr fun q _ => ?_)
    rw [push, hH]
    exact tangentMap_extendById hφ.contMDiff hopen hbij' contDiff_shrink hC hgC 1 _
  refine ⟨H, fun x hx => ?_, hfix, ?_, ?_⟩
  · rw [hH]
    exact extendById_of_notMem hopen hgC fun h => hx (image_mono hCbox h)
  · rw [image_comp, Set.disjoint_left]
    rintro _ ⟨p, hp | ⟨_, ⟨q, ⟨-, hout⟩, rfl⟩, rfl⟩, rfl⟩ ⟨y, hy, hyp⟩
    · refine Set.disjoint_left.1 hL.1 (mem_image_of_mem _ hp) ⟨y, ?_, hyp⟩
      obtain ⟨z, hz, rfl⟩ := hy
      intro i
      rw [PiLp.smul_apply, smul_eq_mul, abs_mul, abs_of_pos hε0]
      exact (mul_le_of_le_one_left (abs_nonneg _) hε1).trans_lt (hz i)
    · have e : y = shrink ε 1 q := hopen.injective hyp
      exact hout (e ▸ hy)
  · rw [hsupp, image_image _ (fun q => (⟨q, vertical⟩ : TangentBundle (𝓡 3) E3)),
      image_congr fun q hq => tangentMap_shrink hS hq.1, shrink_localPiece hε0 hε hS, image_union,
      union_left_comm, union_comm _ (K ∪ _)]
    refine congrArg₂ (· ∪ ·) rfl ?_
    rw [localPiece, image_image]
    refine image_congr fun q _ => ?_
    have hsc : tangentMap (𝓡 3) (𝓡 3) (ε • · : E3 → E3) ⟨q, vertical⟩ =
        ⟨ε • q, ε • vertical⟩ := by
      refine TotalSpace.ext rfl (heq_of_eq ?_)
      show mfderiv (𝓡 3) (𝓡 3) (ε • · : E3 → E3) q vertical = _
      rw [mfderiv_eq_fderiv]
      exact congrArg (· vertical) ((hasFDerivAt_id (𝕜 := ℝ) q).fun_const_smul ε).fderiv
    rw [← hsc]
    exact (congrFun (tangentMap_comp (hφ.contMDiff.mdifferentiable (by simp))
      ((contDiff_const_smul (n := (∞ : ℕ∞ω)) ε).contMDiff.mdifferentiable (by simp))) _).symm

end Shrink

end Canon.Skein.SpaceBracket
