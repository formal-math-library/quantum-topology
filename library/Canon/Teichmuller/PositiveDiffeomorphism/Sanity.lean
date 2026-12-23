import Canon.Teichmuller.PositiveDiffeomorphism
import Canon.Lemmas.Teichmuller.PositiveOrthantDimension
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Tests for real-analytic diffeomorphisms between positive orthants

Examples: the identity, inversion, the relabelling of the coordinates, squaring, whose inverse is
not rational, and the Ptolemy map `(r, s) ↦ (r, (r ^ 2 + 1) / s)`.  Inverses and composites of diffeomorphisms are diffeomorphisms,
their differentials are invertible, and so they exist only between orthants of one dimension.
Diffeomorphisms that agree on an open set are equal.
Non-examples: a constant map, the analytic bijection `r ↦ (r - 1) ^ 3 + 1`, whose inverse is not
differentiable at `1`, that inverse, a smooth bijection with smooth inverse that is the identity up
to `1` alone, and the identity for infinitely many coordinates.
-/

namespace Teichmuller.PositiveDiffeomorphismSanity

/-- The positive real numbers. -/
abbrev Pos : Type := {r : ℝ // 0 < r}

variable {σ τ ν : Type*}

/-- The identity of an orthant is a diffeomorphism. -/
theorem isPositiveAnalyticDiffeomorphism_id [Fintype σ] :
    IsPositiveAnalyticDiffeomorphism (id : (σ → Pos) → σ → Pos) :=
  ⟨inferInstance, inferInstance, id, fun _ => rfl, fun _ => rfl,
    ⟨id, analyticOnNhd_id, fun _ => rfl⟩, ⟨id, analyticOnNhd_id, fun _ => rfl⟩⟩

/-- A relabelling of the coordinates is a diffeomorphism. -/
theorem isPositiveAnalyticDiffeomorphism_relabel [Fintype σ] [Fintype τ] (e : σ ≃ τ) :
    IsPositiveAnalyticDiffeomorphism fun (f : σ → Pos) (c : τ) => f (e.symm c) :=
  ⟨inferInstance, inferInstance, fun g c => g (e c), fun f => funext fun c => by simp,
    fun g => funext fun c => by simp,
    ⟨fun u c => u (e.symm c), AnalyticOnNhd.pi fun c =>
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : σ => ℝ) (e.symm c)).analyticOnNhd _,
      fun _ => rfl⟩,
    ⟨fun u c => u (e c), AnalyticOnNhd.pi fun c =>
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : τ => ℝ) (e c)).analyticOnNhd _,
      fun _ => rfl⟩⟩

/-- Inversion of every coordinate is a diffeomorphism. -/
theorem isPositiveAnalyticDiffeomorphism_inv [Fintype σ] :
    IsPositiveAnalyticDiffeomorphism fun (f : σ → Pos) (c : σ) =>
      (⟨(f c : ℝ)⁻¹, inv_pos.2 (f c).2⟩ : Pos) := by
  have h : AnalyticOnNhd ℝ (fun (u : σ → ℝ) (c : σ) => (u c)⁻¹) {u | ∀ c, 0 < u c} :=
    AnalyticOnNhd.pi fun c =>
      AnalyticOnNhd.inv
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : σ => ℝ) c).analyticOnNhd _)
        fun u hu => (hu c).ne'
  exact ⟨inferInstance, inferInstance,
    fun f c => (⟨(f c : ℝ)⁻¹, inv_pos.2 (f c).2⟩ : Pos),
    fun f => funext fun c => Subtype.ext (inv_inv _),
    fun f => funext fun c => Subtype.ext (inv_inv _),
    ⟨_, h, fun _ => rfl⟩, ⟨_, h, fun _ => rfl⟩⟩

/-- Squaring every coordinate is a diffeomorphism; its inverse, the square root, is analytic on the
positive numbers and not rational. -/
theorem isPositiveAnalyticDiffeomorphism_sq [Fintype σ] :
    IsPositiveAnalyticDiffeomorphism fun (f : σ → Pos) (c : σ) =>
      (⟨(f c : ℝ) ^ 2, pow_pos (f c).2 2⟩ : Pos) := by
  have hp : ∀ c : σ, AnalyticOnNhd ℝ (fun u : σ → ℝ => u c) {u | ∀ c, 0 < u c} :=
    fun c => (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : σ => ℝ) c).analyticOnNhd _
  refine ⟨inferInstance, inferInstance,
    fun f c => (⟨Real.exp (Real.log (f c) / 2), Real.exp_pos _⟩ : Pos),
    fun f => funext fun c => Subtype.ext ?_, fun f => funext fun c => Subtype.ext ?_,
    ⟨_, AnalyticOnNhd.pi fun c => (hp c).pow 2, fun _ => rfl⟩,
    ⟨fun u c => Real.exp (Real.log (u c) / 2), AnalyticOnNhd.pi fun c u hu => ?_, fun _ => rfl⟩⟩
  · show Real.exp (Real.log ((f c : ℝ) ^ 2) / 2) = f c
    rw [Real.log_pow, Nat.cast_ofNat, mul_div_cancel_left₀ _ two_ne_zero, Real.exp_log (f c).2]
  · show Real.exp (Real.log (f c) / 2) ^ 2 = f c
    rw [← Real.exp_nat_mul, Nat.cast_ofNat, mul_div_cancel₀ _ two_ne_zero, Real.exp_log (f c).2]
  · have h : AnalyticAt ℝ (fun u : σ → ℝ => Real.log (u c)) u :=
      (analyticAt_log (hu c)).fun_comp_of_eq (hp c u hu) rfl
    exact h.div_const.rexp'

/-- A diffeomorphism is a bijection. -/
theorem bijective_of_isPositiveAnalyticDiffeomorphism {F : (σ → Pos) → τ → Pos}
    (h : IsPositiveAnalyticDiffeomorphism F) : Function.Bijective F :=
  let ⟨_, _, _, hl, hr, _⟩ := h
  ⟨hl.injective, hr.surjective⟩

/-- A constant map is no diffeomorphism. -/
theorem not_isPositiveAnalyticDiffeomorphism_const :
    ¬ IsPositiveAnalyticDiffeomorphism fun (_ : Fin 1 → Pos) (_ : Fin 1) => (⟨1, one_pos⟩ : Pos) :=
  fun h => absurd (congrFun ((bijective_of_isPositiveAnalyticDiffeomorphism h).1
    (a₁ := fun _ => ⟨1, one_pos⟩) (a₂ := fun _ => ⟨2, two_pos⟩) rfl) 0) (by simp)

/-- The map `r ↦ (r - 1) ^ 3 + 1` of the positive numbers. -/
def cubic (f : Fin 1 → Pos) (_ : Fin 1) : Pos :=
  ⟨((f 0 : ℝ) - 1) ^ 3 + 1, by
    have h := (f 0).2
    nlinarith [sq_nonneg ((f 0 : ℝ) - 1), sq_nonneg ((f 0 : ℝ) - 2), mul_pos h h,
      mul_nonneg h.le (sq_nonneg ((f 0 : ℝ) - 3 / 2))]⟩

/-- No map analytic near the orthant undoes the cubic: at `1` its derivative vanishes. -/
theorem not_leftInverse_cubic (G : (Fin 1 → ℝ) → Fin 1 → ℝ)
    (hG : AnalyticOnNhd ℝ G {u | ∀ c, 0 < u c}) :
    ¬ ∀ f : Fin 1 → Pos, G (fun c => (cubic f c : ℝ)) = fun c => (f c : ℝ) := by
  intro h
  have hd : DifferentiableAt ℝ (fun t : ℝ => G (fun _ => t) 0) 1 :=
    differentiableAt_pi.1
      ((hG (fun _ => (1 : ℝ)) fun _ => one_pos).differentiableAt.comp (1 : ℝ)
        (f := fun t : ℝ => fun _ : Fin 1 => t)
        (differentiableAt_pi.2 fun _ => differentiableAt_id)) 0
  have hc : HasDerivAt (fun t : ℝ => (t - 1) ^ 3 + 1) 0 1 := by
    simpa using (((hasDerivAt_id (1 : ℝ)).fun_sub (hasDerivAt_const (1 : ℝ) (1 : ℝ))).fun_pow 3).add_const 1
  have h1 : HasDerivAt (fun t : ℝ => G (fun _ => (t - 1) ^ 3 + 1) 0) 0 1 := by
    have hd' : HasDerivAt (fun t : ℝ => G (fun _ => t) 0)
        (deriv (fun t : ℝ => G (fun _ => t) 0) 1) 1 := hd.hasDerivAt
    simpa [Function.comp_def] using hd'.comp_of_eq 1 hc (by norm_num)
  have h2 : (fun t : ℝ => G (fun _ => (t - 1) ^ 3 + 1) 0) =ᶠ[nhds 1] id := by
    filter_upwards [lt_mem_nhds (zero_lt_one (α := ℝ))] with t ht
    exact congrFun (h fun _ => ⟨t, ht⟩) 0
  exact one_ne_zero ((hasDerivAt_id (1 : ℝ)).unique (h1.congr_of_eventuallyEq h2.symm))

/-- The cubic is an analytic bijection, and neither it nor its inverse is a diffeomorphism. -/
theorem not_isPositiveAnalyticDiffeomorphism_cubic :
    ¬ IsPositiveAnalyticDiffeomorphism cubic ∧
      ∀ F : (Fin 1 → Pos) → Fin 1 → Pos, Function.LeftInverse F cubic →
        ¬ IsPositiveAnalyticDiffeomorphism F := by
  refine ⟨?_, fun F hF h => ?_⟩
  · rintro ⟨i, j, F', hl, -, -, G, hG, hGF⟩
    obtain rfl : i = Fin.fintype 1 := Subsingleton.elim _ _
    obtain rfl : j = Fin.fintype 1 := Subsingleton.elim _ _
    exact not_leftInverse_cubic G hG fun f => by rw [hGF (cubic f), hl f]
  · obtain ⟨i, j, F', -, -, ⟨G, hG, hGF⟩, -⟩ := h
    obtain rfl : i = Fin.fintype 1 := Subsingleton.elim _ _
    obtain rfl : j = Fin.fintype 1 := Subsingleton.elim _ _
    exact not_leftInverse_cubic G hG fun f => by rw [hGF (cubic f), hF f]

/-- **The identity theorem**: two diffeomorphisms that agree on a non-empty open set are equal. -/
theorem eq_of_eqOn_of_isOpen {F H : (σ → Pos) → τ → Pos} (hF : IsPositiveAnalyticDiffeomorphism F)
    (hH : IsPositiveAnalyticDiffeomorphism H) {U : Set (σ → Pos)} (hU : IsOpen U)
    (hne : U.Nonempty) (h : Set.EqOn F H U) : F = H := by
  obtain ⟨i, j, -, -, -, ⟨G, hG, hGF⟩, -⟩ := hF
  obtain ⟨i', j', -, -, -, ⟨G', hG', hGH⟩, -⟩ := hH
  obtain rfl : i = i' := Subsingleton.elim _ _
  obtain rfl : j = j' := Subsingleton.elim _ _
  have hval : ∀ _ : σ, Topology.IsInducing (Subtype.val : Pos → ℝ) := fun _ => .subtypeVal
  obtain ⟨V, hV, rfl⟩ := (Topology.IsInducing.piMap hval).isOpen_iff.1 hU
  obtain ⟨f, hf⟩ := hne
  have hpos : IsOpen {u : σ → ℝ | ∀ c, 0 < u c} := by
    simpa [Set.pi] using! isOpen_set_pi Set.finite_univ fun (_ : σ) _ => isOpen_Ioi (a := (0 : ℝ))
  have hpre : IsPreconnected {u : σ → ℝ | ∀ c, 0 < u c} := by
    simpa [Set.pi] using! isPreconnected_univ_pi fun _ : σ => isPreconnected_Ioi (a := (0 : ℝ))
  have hf0 : (fun c => (f c : ℝ)) ∈ {u : σ → ℝ | ∀ c, 0 < u c} := fun c => (f c).2
  have key := hG.eqOn_of_preconnected_of_eventuallyEq hG' hpre hf0 <| by
    filter_upwards [hV.mem_nhds hf, hpos.mem_nhds hf0] with u hu hu0
    have := h (x := fun c => ⟨u c, hu0 c⟩) hu
    rw [show u = fun c => ((⟨u c, hu0 c⟩ : Pos) : ℝ) from rfl, hGF, hGH, this]
  refine funext fun g => funext fun c => Subtype.ext ?_
  have := congrFun (key fun c => (g c).2) c
  rwa [hGF, hGH] at this

/-- The smooth map `r ↦ r + exp (-1 / (r - 1))` for `r > 1`, continued by the identity. -/
noncomputable def flat (f : Fin 1 → Pos) (_ : Fin 1) : Pos :=
  ⟨(f 0 : ℝ) + expNegInvGlue ((f 0 : ℝ) - 1),
    add_pos_of_pos_of_nonneg (f 0).2 (expNegInvGlue.nonneg _)⟩

/-- A smooth diffeomorphism that is the identity on an open set alone is not analytic. -/
theorem not_isPositiveAnalyticDiffeomorphism_flat : ¬ IsPositiveAnalyticDiffeomorphism flat := by
  intro h
  have hU : IsOpen {f : Fin 1 → Pos | (f 0 : ℝ) < 1} :=
    isOpen_lt (continuous_subtype_val.comp (continuous_apply 0)) continuous_const
  have he := eq_of_eqOn_of_isOpen h isPositiveAnalyticDiffeomorphism_id hU
    ⟨fun _ => ⟨1 / 2, by norm_num⟩, show (1 / 2 : ℝ) < 1 by norm_num⟩ fun f hf =>
      funext fun c => Subtype.ext <| by
        rw [Subsingleton.elim c 0]
        simpa [flat] using hf.le
  have h2 := congrArg (fun f : Fin 1 → Pos => (f 0 : ℝ)) (congrFun he fun _ => ⟨2, two_pos⟩)
  simp only [flat, id_eq, add_eq_left, expNegInvGlue.zero_iff_nonpos] at h2
  norm_num at h2

/-- There is no diffeomorphism in infinitely many coordinates. -/
theorem not_isPositiveAnalyticDiffeomorphism_nat :
    ¬ IsPositiveAnalyticDiffeomorphism (id : (ℕ → Pos) → ℕ → Pos) :=
  fun ⟨i, _⟩ =>
    have : Finite ℕ := @Finite.of_fintype ℕ i
    not_finite ℕ

/-- An inverse of a diffeomorphism is one. -/
theorem isPositiveAnalyticDiffeomorphism_inverse {F : (σ → Pos) → τ → Pos}
    {F' : (τ → Pos) → σ → Pos} (h : IsPositiveAnalyticDiffeomorphism F)
    (hl : Function.LeftInverse F' F) : IsPositiveAnalyticDiffeomorphism F' :=
  h.symm hl

/-- A composite of diffeomorphisms is one. -/
theorem isPositiveAnalyticDiffeomorphism_comp {F : (σ → Pos) → τ → Pos}
    {H : (τ → Pos) → ν → Pos} (hF : IsPositiveAnalyticDiffeomorphism F)
    (hH : IsPositiveAnalyticDiffeomorphism H) : IsPositiveAnalyticDiffeomorphism (H ∘ F) :=
  hH.comp hF

/-- A map analytic on the orthant that undoes another one there undoes its differential. -/
theorem fderiv_comp_eq_id [Fintype σ] [Fintype τ] {G : (σ → ℝ) → τ → ℝ} {G' : (τ → ℝ) → σ → ℝ}
    {F : (σ → Pos) → τ → Pos} (hG : AnalyticOnNhd ℝ G {u | ∀ c, 0 < u c})
    (hG' : AnalyticOnNhd ℝ G' {u | ∀ c, 0 < u c})
    (hGF : ∀ f, G (fun c => (f c : ℝ)) = fun c => (F f c : ℝ))
    (hG'F : ∀ f, G' (fun c => (F f c : ℝ)) = fun c => (f c : ℝ)) {u : σ → ℝ}
    (hu : ∀ c, 0 < u c) (v : σ → ℝ) : fderiv ℝ G' (G u) (fderiv ℝ G u v) = v := by
  have hpos : ∀ (w : σ → ℝ) (hw : ∀ c, 0 < w c),
      G w = fun c => (F (fun c => ⟨w c, hw c⟩) c : ℝ) :=
    fun w hw => hGF fun c => ⟨w c, hw c⟩
  have hd : DifferentiableAt ℝ G' (G u) :=
    (hG' (G u) fun c => hpos u hu ▸ (F _ c).2).differentiableAt
  have he : G' ∘ G =ᶠ[nhds u] id := by
    filter_upwards [Filter.eventually_all.2 fun c =>
      ((continuous_apply c).continuousAt (x := u)).eventually_const_lt (hu c)] with w hw
    rw [Function.comp_apply, hpos w hw, hG'F]
    rfl
  have hcomp := fderiv_comp (x := u) hd (hG u hu).differentiableAt
  rw [he.fderiv_eq, fderiv_id] at hcomp
  exact (DFunLike.congr_fun hcomp v).symm

/-- **The differential of a diffeomorphism is invertible** at every point of the orthant. -/
theorem bijective_fderiv [Fintype σ] [Fintype τ] {F : (σ → Pos) → τ → Pos}
    (h : IsPositiveAnalyticDiffeomorphism F) :
    ∃ G : (σ → ℝ) → τ → ℝ, (∀ f, G (fun c => (f c : ℝ)) = fun c => (F f c : ℝ)) ∧
      ∀ u, (∀ c, 0 < u c) → Function.Bijective (fderiv ℝ G u) := by
  rename_i iσ iτ
  obtain ⟨i, j, F', hl, hr, ⟨G, hG, hGF⟩, G', hG', hG'F⟩ := h
  obtain rfl : i = iσ := Subsingleton.elim _ _
  obtain rfl : j = iτ := Subsingleton.elim _ _
  have hback : ∀ f, G' (fun c => (F f c : ℝ)) = fun c => (f c : ℝ) := fun f => by
    rw [hG'F (F f), hl f]
  have hforth : ∀ f, G (fun c => (F' f c : ℝ)) = fun c => (f c : ℝ) := fun f => by
    rw [hGF (F' f), hr f]
  refine ⟨G, hGF, fun u hu => ⟨Function.LeftInverse.injective
    (g := fderiv ℝ G' (G u)) fun v => fderiv_comp_eq_id hG hG' hGF hback hu v, fun w =>
      ⟨fderiv ℝ G' (G u) w, ?_⟩⟩⟩
  have hu' : ∀ c, 0 < G u c := fun c => by
    rw [show u = fun c => ((⟨u c, hu c⟩ : Pos) : ℝ) from rfl, hGF]
    exact (F _ c).2
  have hGG : G' (G u) = u := by
    rw [show u = fun c => ((⟨u c, hu c⟩ : Pos) : ℝ) from rfl, hGF, hback]
  simpa [hGG] using fderiv_comp_eq_id hG' hG hG'F hforth hu' w

/-- **The source's case**: a diffeomorphism joins orthants of one dimension, so up to a
relabelling it is a diffeomorphism of some `ℝ_{>0}^n` to itself. -/
theorem card_eq_of_isPositiveAnalyticDiffeomorphism [Fintype σ] [Fintype τ]
    {F : (σ → Pos) → τ → Pos} (h : IsPositiveAnalyticDiffeomorphism F) :
    Fintype.card σ = Fintype.card τ := by
  simpa using h.natCard_eq

/-- The Ptolemy map in two coordinates, `(r, s) ↦ (r, (r ^ 2 + 1) / s)`. -/
noncomputable def ptolemy (f : Fin 2 → Pos) : Fin 2 → Pos :=
  ![f 0, ⟨((f 0 : ℝ) ^ 2 + 1) / (f 1 : ℝ), div_pos (by positivity) (f 1).2⟩]

/-- The Ptolemy map is an involutive diffeomorphism; it is neither linear nor monomial. -/
theorem isPositiveAnalyticDiffeomorphism_ptolemy :
    IsPositiveAnalyticDiffeomorphism ptolemy ∧ ∀ f, ptolemy (ptolemy f) = f := by
  have hinv : ∀ f, ptolemy (ptolemy f) = f := fun f => funext fun c => by
    fin_cases c
    · rfl
    · refine Subtype.ext ?_
      have h1 := (f 1).2.ne'
      show ((f 0 : ℝ) ^ 2 + 1) / (((f 0 : ℝ) ^ 2 + 1) / (f 1 : ℝ)) = f 1
      field_simp
  have hp : ∀ c : Fin 2, AnalyticOnNhd ℝ (fun u : Fin 2 → ℝ => u c) {u | ∀ c, 0 < u c} :=
    fun c => (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) c).analyticOnNhd _
  have han : IsPositiveAnalytic ptolemy := by
    refine ⟨fun u => ![u 0, (u 0 ^ 2 + 1) / u 1], AnalyticOnNhd.pi fun c => ?_,
      fun f => funext fun c => by fin_cases c <;> rfl⟩
    fin_cases c
    · exact hp 0
    · exact (((hp 0).pow 2).add analyticOnNhd_const).div (hp 1) fun u hu => (hu 1).ne'
  exact ⟨⟨inferInstance, inferInstance, ptolemy, hinv, hinv, han, han⟩, hinv⟩

end Teichmuller.PositiveDiffeomorphismSanity
