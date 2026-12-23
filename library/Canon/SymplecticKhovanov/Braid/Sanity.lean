/-
Tests for braids as loops of centred configurations.
-/
import Canon.SymplecticKhovanov.Braid
import Canon.Braid.Closure
import Canon.Braid.ExponentSum
import Canon.Braid.PlaneConfiguration.Sanity
import Canon.Lemmas.Braid.ClosedBraid.Closure
import Canon.Lemmas.Braid.ClosedBraid.WellDefined
import Canon.Lemmas.Braid.Perm
import Canon.Lemmas.Braid.PureInclusion
import Canon.Lemmas.ConfigurationSpace.Covering
import Canon.Lemmas.Knot.TrefoilChiral
import Canon.Lemmas.SymplecticKhovanov.BraidLoops
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Canon.Lemmas.Links3.Analysis.MulAbs

/-!
# Tests for braid loops

A path of configurations is traced by one motion from each ordering of its first configuration,
and the motions that trace loops are the tuples of paths which the source calls braids.

At increasing points with sum zero every centred loop represents exactly one braid, every braid has
a loop, and two loops represent the same braid exactly when their paths are homotopic.  The
clockwise half turn of two neighbours represents their generator, and in a product the right factor
runs first.  So three counterclockwise half turns of two points close up to the left trefoil.
-/

namespace SymplecticKhovanov.BraidTest

open Braid Set MulOpposite UnorderedConfigurationSpace
open BraidLoops (segment_injective segmentPath)
open scoped ContDiff unitInterval

noncomputable section

variable {m : ℕ} {a b : UnorderedConfigurationSpace (Fin m) ℂ} {γ γ' γ'' : ℝ → Fin m → ℂ}
  {t : Fin m → ℝ} {β β' : BraidGroup m}

/-! ### The points of a configuration -/

/-- A tuple enumerates at most one configuration. -/
theorem IsConfigurationOf.eq {μ : Fin m → ℂ} {a a' : UnorderedConfigurationSpace (Fin m) ℂ}
    (h : IsConfigurationOf μ a) (h' : IsConfigurationOf μ a') : a = a' := by
  obtain ⟨_, rfl⟩ := h
  obtain ⟨_, rfl⟩ := h'
  rfl

/-- The tuples of a configuration are the enumerations of one set. -/
theorem isConfigurationOf_iff_range {μ ν : Fin m → ℂ}
    {a : UnorderedConfigurationSpace (Fin m) ℂ} (h : IsConfigurationOf μ a) :
    IsConfigurationOf ν a ↔ Function.Injective ν ∧ range ν = range μ := by
  obtain ⟨hμ, rfl⟩ := h
  constructor
  · rintro ⟨hν, e⟩
    obtain ⟨χ, hχ⟩ := mk_eq_mk_iff.1 e
    refine ⟨hν, ?_⟩
    have hχ' : ν = μ ∘ χ := hχ
    rw [hχ', χ.surjective.range_comp]
  · rintro ⟨hν, hr⟩
    refine ⟨hν, mk_eq_mk_iff.2 ⟨(Equiv.ofInjective ν hν).trans
      ((Equiv.setCongr hr).trans (Equiv.ofInjective μ hμ).symm), ?_⟩⟩
    funext k
    exact (Equiv.apply_ofInjective_symm hμ (Equiv.setCongr hr (Equiv.ofInjective ν hν k))).symm

/-- A permutation of the tuple gives the same configuration. -/
theorem isConfigurationOf_comp_perm {μ : Fin m → ℂ} (χ : Equiv.Perm (Fin m))
    {a : UnorderedConfigurationSpace (Fin m) ℂ} (h : IsConfigurationOf μ a) :
    IsConfigurationOf (μ ∘ χ) a :=
  (isConfigurationOf_iff_range h).2 ⟨h.1.comp χ.injective, χ.surjective.range_comp μ⟩

/-- A permuted tuple gives the same configuration and a tuple with a repetition none. -/
theorem configuration_iff (a : UnorderedConfigurationSpace (Fin 2) ℂ) :
    (IsConfigurationOf ![1, 2] a ↔ IsConfigurationOf ![2, 1] a) ∧
      ¬ IsConfigurationOf ![1, 1] a := by
  have hi : Function.Injective ![(1 : ℂ), 2] := by
    intro i j h; fin_cases i <;> fin_cases j <;> first | rfl | norm_num at h
  have hj : Function.Injective ![(2 : ℂ), 1] := by
    intro i j h; fin_cases i <;> fin_cases j <;> first | rfl | norm_num at h
  have he : mk ⟨![(1 : ℂ), 2], hi⟩ = mk ⟨![2, 1], hj⟩ :=
    mk_eq_mk_iff.2 ⟨Equiv.swap 0 1, by funext k; fin_cases k <;> simp⟩
  refine ⟨⟨fun ⟨_, h⟩ => ⟨hj, h.trans he⟩, fun ⟨_, h⟩ => ⟨hi, h.trans he.symm⟩⟩, ?_⟩
  rintro ⟨h, -⟩
  exact absurd (@h 0 1 rfl) (by decide)

/-- Tuples of distinct points give one configuration exactly when they have the same set of
values, and every configuration has such a tuple. -/
theorem configuration_eq_iff {μ μ' : Fin m → ℂ} (hμ : Function.Injective μ)
    (hμ' : Function.Injective μ') :
    (∃ a, IsConfigurationOf μ a ∧ IsConfigurationOf μ' a) ↔ range μ = range μ' := by
  constructor
  · rintro ⟨_, ⟨_, rfl⟩, _, h⟩
    obtain ⟨ρ, hρ⟩ := mk_eq_mk_iff.1 h
    exact ((congrArg range hρ).trans (ρ.surjective.range_comp μ)).symm
  · intro h
    refine ⟨_, ⟨hμ, rfl⟩, hμ', mk_eq_mk_iff.2 ?_⟩
    refine ⟨(Equiv.ofInjective μ' hμ').trans ((Equiv.setCongr h.symm).trans
      (Equiv.ofInjective μ hμ).symm), funext fun k => ?_⟩
    simp [Equiv.apply_ofInjective_symm]

/-- Every configuration comes from a tuple of distinct points. -/
theorem exists_configurationOf (a : UnorderedConfigurationSpace (Fin m) ℂ) :
    ∃ μ, IsConfigurationOf μ a := by
  obtain ⟨⟨μ, h⟩, rfl⟩ := mk_surjective a
  exact ⟨μ, h, rfl⟩

/-! ### The trace of a motion -/

/-- A motion traces at most one path. -/
theorem trace_unique {a b : UnorderedConfigurationSpace (Fin m) ℂ} {γ : ℝ → Fin m → ℂ}
    {p q : Path a b} (hp : IsTraceOf γ p) (hq : IsTraceOf γ q) : p = q :=
  Path.ext (funext fun s => IsConfigurationOf.eq (hp.2 s) (hq.2 s))

/-- The points of a continuous motion as a path of ordered configurations. -/
theorem continuous_ordered (hc : ContinuousOn γ (Icc 0 1))
    (h : ∀ s : I, Function.Injective (γ s)) :
    Continuous fun s : I => (⟨γ s, h s⟩ : TopCat.configurationSpace (Fin m) ℂ) :=
  continuous_tuple fun k => (continuous_apply k).comp (continuousOn_iff_continuous_domRestrict.1 hc)

/-- Every path of configurations is traced by a motion that starts from any given ordering of its
first configuration, and on `[0, 1]` by one such motion only. -/
theorem exists_trace (p : Path a b) {μ : Fin m → ℂ} (hμ : IsConfigurationOf μ a) :
    ∃ γ, γ 0 = μ ∧ IsTraceOf γ p ∧ ∀ γ', γ' 0 = μ → IsTraceOf γ' p → EqOn γ' γ (Icc 0 1) := by
  obtain ⟨hi, rfl⟩ := hμ
  have cov := isCoveringMap_mk (ι := Fin m) (M := ℂ)
  let L := cov.liftPath p ⟨μ, hi⟩ p.source
  let F : I → Fin m → ℂ := fun s => (L s).1
  have hF : Continuous F := continuous_induced_dom.comp L.continuous
  refine ⟨IccExtend zero_le_one F, ?_, ⟨hF.Icc_extend'.continuousOn, fun s => ?_⟩,
    fun γ' h0 hγ' s hs => ?_⟩
  · rw [IccExtend_left]
    exact congrArg Subtype.val (cov.liftPath_zero p ⟨μ, hi⟩ p.source)
  · rw [IccExtend_val]
    exact ⟨(L s).2, (congrFun (cov.liftPath_lifts p ⟨μ, hi⟩ p.source) s).symm⟩
  · rw [IccExtend_of_mem _ _ hs]
    exact congrArg Subtype.val (congrFun ((cov.eq_liftPath_iff p.source).2
      ⟨continuous_ordered hγ'.1 fun s => (hγ'.2 s).1, funext fun s => (hγ'.2 s).2.symm,
        Subtype.ext h0⟩) ⟨s, hs⟩)

/-- The motions that trace a loop of configurations are the braids based at its points: each point
runs along a path, they end where they started, in another order, and they never meet. -/
theorem exists_trace_iff {μ : Fin m → ℂ} (hμ : IsConfigurationOf μ a) (h0 : γ 0 = μ) :
    (∃ p : Path a a, IsTraceOf γ p) ↔ (∀ k, ContinuousOn (fun s => γ s k) (Icc 0 1)) ∧
      (∃ χ : Equiv.Perm (Fin m), ∀ k, γ 1 k = μ (χ k)) ∧
      ∀ s ∈ Icc (0 : ℝ) 1, ∀ k l, k ≠ l → γ s k ≠ γ s l := by
  rw [← continuousOn_pi]
  obtain ⟨hi, rfl⟩ := hμ
  constructor
  · rintro ⟨p, hc, hp⟩
    obtain ⟨h1, e⟩ := hp 1
    rw [p.target] at e
    obtain ⟨χ, hχ⟩ := mk_eq_mk_iff.1 e
    exact ⟨hc, ⟨χ, congrFun hχ⟩, fun s hs k l hkl => (hp ⟨s, hs⟩).1.ne hkl⟩
  · rintro ⟨hc, ⟨χ, hχ⟩, hd⟩
    have hj : ∀ s : I, Function.Injective (γ s) := fun s k l e =>
      by_contra fun hkl => hd s s.2 k l hkl e
    exact ⟨{
      toFun := fun s => mk ⟨γ s, hj s⟩
      continuous_toFun := continuous_mk.comp (continuous_ordered hc hj)
      source' := congrArg mk (Subtype.ext h0)
      target' := (mk_eq_mk_iff.2 ⟨χ, funext hχ⟩).symm }, hc, fun s => ⟨hj s, rfl⟩⟩

/-- The half twist is the trace of the motion of its points. -/
theorem halfTwistLoop_trace (j : Fin (m - 1)) :
    IsTraceOf (fun s => halfTwistPoints j s) (halfTwistLoop j) :=
  ⟨continuousOn_iff_continuous_domRestrict.2
    (continuous_pi fun k => continuous_halfTwistPoints j k),
    fun s => ⟨halfTwistPoints_injective j s, rfl⟩⟩

/-- The resting pair is no trace of their half twist, although it is at both ends. -/
theorem rest_not_trace_halfTwist :
    ¬ IsTraceOf (fun _ => halfTwistPoints (0 : Fin (2 - 1)) 0)
      (halfTwistLoop (0 : Fin (2 - 1))) := by
  intro h
  obtain ⟨_, he⟩ := h.2 ⟨1 / 2, by norm_num, by norm_num⟩
  obtain ⟨χ, hχ⟩ := mk_eq_mk_iff.1 he
  have h1 := congrArg Complex.im (congrFun hχ 0)
  rcases Fin.exists_fin_two.1 ⟨χ 0, rfl⟩ with h0 | h0 <;>
    simp [h0, halfTwistPoints, slot, ← div_eq_mul_inv] at h1

/-- Two points at rest that exchange their names at the time `1/2` have the positions of the
constant path at all times, but they do not trace it. -/
theorem jump_not_trace (γ : ℝ → Fin 2 → ℂ)
    (hγ : ∀ s k, γ s k = if s < 1 / 2 then (orderedBase 2).1 k
      else (orderedBase 2).1 (Equiv.swap 0 1 k)) :
    (∀ s, IsConfigurationOf (γ s) (planeBase 2)) ∧ ¬ IsTraceOf γ (Path.refl (planeBase 2)) := by
  refine ⟨fun s => ?_, fun h => ?_⟩
  · have : γ s = (orderedBase 2).1 ∨ γ s = (orderedBase 2).1 ∘ Equiv.swap 0 1 := by
      by_cases hs : s < 1 / 2
      · exact .inl (funext fun k => by rw [hγ, if_pos hs])
      · exact .inr (funext fun k => by rw [hγ, if_neg hs]; rfl)
    rcases this with e | e <;> rw [e]
    · exact ⟨(orderedBase 2).2, rfl⟩
    · exact ⟨(orderedBase 2).2.comp (Equiv.injective _), mk_eq_mk_iff.2 ⟨Equiv.swap 0 1, rfl⟩⟩
  · have hc : ContinuousOn (fun s => (γ s 0).re) (Icc 0 1) :=
      Complex.continuous_re.comp_continuousOn (continuousOn_pi.1 h.1 0)
    obtain ⟨s, -, hs⟩ := intermediate_value_Icc zero_le_one hc
      (show (3 / 2 : ℝ) ∈ _ by simp [hγ, orderedBase, slot]; norm_num)
    simp only [hγ] at hs
    split_ifs at hs <;> simp [orderedBase, slot] at hs <;> norm_num at hs

/-! ### Centred loops -/

/-- A motion whose centre moves is no centred loop, though it starts and ends with sum zero. -/
theorem drifting_not_centred :
    ¬ IsCentredLoop ![-1, 1] fun s : ℝ =>
      ![((s * (1 - s) - 1 : ℝ) : ℂ), ((s * (1 - s) + 1 : ℝ) : ℂ)] := by
  rintro ⟨-, -, -, h⟩
  have := (h (1 / 2) ⟨by norm_num, by norm_num⟩).2
  norm_num [Fin.sum_univ_two] at this

/-- Two points may not run through each other. -/
theorem colliding_not_centred :
    ¬ IsCentredLoop ![-1, 1] fun s : ℝ => ![((2 * s - 1 : ℝ) : ℂ), ((1 - 2 * s : ℝ) : ℂ)] := by
  rintro ⟨-, -, -, h⟩
  have := @(h (1 / 2) ⟨by norm_num, by norm_num⟩).1 0 1 (by norm_num)
  exact absurd this (by decide)

/-- A motion must come back to the same set of points. -/
theorem open_not_centred :
    ¬ IsCentredLoop ![-1, 1] fun s : ℝ => ![-((1 + s : ℝ) : ℂ), ((1 + s : ℝ) : ℂ)] := by
  rintro ⟨-, -, h, -⟩
  have h2 : (2 : ℂ) ∈ range ![(-1 : ℂ), 1] := h ▸ ⟨1, by norm_num⟩
  obtain ⟨k, hk⟩ := h2
  fin_cases k <;> norm_num at hk

/-- A motion with a corner is not smooth. -/
theorem corner_not_centred :
    ¬ IsCentredLoop ![-1, 1] fun s : ℝ => ![-((|2 * s - 1| + 0 : ℝ) : ℂ) - Complex.I * (s - s * s),
      ((|2 * s - 1| + 0 : ℝ) : ℂ) + Complex.I * (s - s * s)] := by
  rintro ⟨h, -⟩
  have h1 : Differentiable ℝ fun s : ℝ =>
      ((|2 * s - 1| + 0 : ℝ) : ℂ) + Complex.I * ((s : ℂ) - s * s) :=
    (contDiff_pi.1 h 1).differentiable (by simp)
  have h2 : Differentiable ℝ fun s : ℝ => |2 * s - 1| := by
    simpa [Function.comp_def] using Complex.reCLM.differentiable.comp h1
  refine not_differentiableAt_abs_zero ?_
  have h3 : DifferentiableAt ℝ (fun x : ℝ => (x + 1) / 2) 0 := by fun_prop
  have h4 := DifferentiableAt.comp (0 : ℝ) (h2 ((fun x : ℝ => (x + 1) / 2) 0)) h3
  refine h4.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => ?_)
  simp only [Function.comp_apply]
  congr 1
  ring

/-- Only the times in `[0, 1]` count: these two points meet at the time `2`. -/
theorem later_collision_centred :
    IsCentredLoop ![-1, 1] fun s : ℝ =>
      ![-((1 + s * (1 - s) / 2 : ℝ) : ℂ), ((1 + s * (1 - s) / 2 : ℝ) : ℂ)] := by
  have hc : ContDiff ℝ ∞ fun s : ℝ => ((1 + s * (1 - s) / 2 : ℝ) : ℂ) :=
    Complex.ofRealCLM.contDiff.comp (f := fun s : ℝ => 1 + s * (1 - s) / 2) (by fun_prop)
  refine ⟨contDiff_pi.2 fun k => ?_, by simp, by simp, fun s hs => ⟨fun k l h => ?_, by simp⟩⟩
  · fin_cases k
    exacts [hc.neg, hc]
  · have h0 : (0 : ℝ) ≤ s * (1 - s) := mul_nonneg hs.1 (sub_nonneg.2 hs.2)
    fin_cases k <;> fin_cases l <;> try rfl
    all_goals
      have := congrArg Complex.re h
      simp at this
      linarith

/-- A centred loop traces a loop at the configuration of its points. -/
theorem centredLoop_trace {μ : Fin m → ℂ} (h : IsCentredLoop μ γ) (ha : IsConfigurationOf μ a) :
    ∃ p : Path a a, IsTraceOf γ p := by
  have hj : ∀ s : I, Function.Injective (γ s) := fun s => (h.2.2.2 s s.2).1
  have hc := h.1.continuous.continuousOn (s := Icc 0 1)
  exact ⟨{
    toFun := fun s => mk ⟨γ s, hj s⟩
    continuous_toFun := continuous_mk.comp (continuous_ordered hc hj)
    source' := IsConfigurationOf.eq ⟨hj 0, rfl⟩ (h.2.1 ▸ ha)
    target' := IsConfigurationOf.eq ⟨hj 1, rfl⟩ ((isConfigurationOf_iff_range ha).2
      ⟨by simpa using hj 1, h.2.2.1⟩) }, hc, fun s => ⟨hj s, rfl⟩⟩

/-- A piecewise smooth loop of centred configurations has a smooth one in its class: two smooth
motions, the second starting at the set where the first ends, make one smooth loop homotopic to
their concatenation. -/
theorem centredLoop_concat {a b : UnorderedConfigurationSpace (Fin m) ℂ} {μ : Fin m → ℂ}
    (hμ : IsConfigurationOf μ a) (h0 : ∑ k, μ k = 0) {γ γ' : ℝ → Fin m → ℂ} {p : Path a b}
    {p' : Path b a} (hγ : ContDiff ℝ ∞ γ) (hp : IsTraceOf γ p) (hγ' : ContDiff ℝ ∞ γ')
    (hp' : IsTraceOf γ' p') :
    ∃ γ'' q, IsCentredLoop μ γ'' ∧ IsTraceOf γ'' q ∧ (q : Path a a).Homotopic (p.trans p') :=
  ((BraidLoops.HasSmoothRep.of_trace hγ hp).trans
    (BraidLoops.HasSmoothRep.of_trace hγ' hp')).exists_centredLoop hμ h0

/-- A loop that is not centred is homotopic to a centred one. -/
theorem centredLoop_translate {a : UnorderedConfigurationSpace (Fin m) ℂ} {μ : Fin m → ℂ}
    (hμ : IsConfigurationOf μ a) (h0 : ∑ k, μ k = 0) {γ : ℝ → Fin m → ℂ} {p : Path a a}
    (hγ : ContDiff ℝ ∞ γ) (hp : IsTraceOf γ p) :
    ∃ γ' q, IsCentredLoop μ γ' ∧ IsTraceOf γ' q ∧ (q : Path a a).Homotopic p :=
  (BraidLoops.HasSmoothRep.of_trace hγ hp).exists_centredLoop hμ h0

/-! ### The braid of a loop -/

/-- Only at increasing points with sum zero does a motion represent a braid. -/
theorem braidLoop_increasing (h : IsBraidLoop t β γ) : StrictMono t ∧ ∑ k, t k = 0 := by
  obtain ⟨⟨-, h0, -, hs⟩, _, _, seg, -, -, ⟨-, hseg⟩, -⟩ := h
  refine ⟨fun j k hjk => ?_, ?_⟩
  · by_contra hle
    have h1 : 0 ≤ t j - t k := by linarith
    have h2 : (0 : ℝ) < (k.val : ℝ) - j.val := sub_pos.2 (Nat.cast_lt.2 hjk)
    have h3 : t j - t k + ((k.val : ℝ) - j.val) ≠ 0 := by positivity
    let s : I := ⟨(t j - t k) / (t j - t k + ((k.val : ℝ) - j.val)), by positivity,
      (div_le_one (by positivity)).2 (by linarith)⟩
    refine hjk.ne ((hseg s).1 ?_)
    have e : (1 - (s : ℝ)) * t j + s * (j.val + 1) = (1 - (s : ℝ)) * t k + s * (k.val + 1) := by
      simp only [s]
      field_simp
      ring
    simpa using congrArg ((↑) : ℝ → ℂ) e
  · have := (hs 0 ⟨le_rfl, zero_le_one⟩).2
    simp only [h0] at this
    exact_mod_cast this

/-- The loop of a product of words runs through the right factor first. -/
theorem wordLoop_append (w w' : List (Fin (m - 1) × Bool)) :
    (wordLoop (w ++ w')).Homotopic ((wordLoop w').trans (wordLoop w)) := by
  rw [← Path.Homotopic.Quotient.eq]
  induction w with
  | nil => simp [wordLoop]
  | cons x w ih =>
    simp only [List.cons_append, wordLoop, Path.Homotopic.Quotient.mk_trans] at ih ⊢
    rw [ih, Path.Homotopic.Quotient.trans_assoc]

/-- The class of the loop of a word is the inverse of the product, in the order of the word, of
the counterclockwise half twists: generators turn clockwise and the last letter runs first. -/
theorem wordLoop_class (n : ℕ) (Φ : BraidGroup n →* ConfigBraidGroup n)
    (hΦ : ∀ j, Φ (BraidGroup.σ j) = halfTwistClass j) (w : List (Fin (n - 1) × Bool)) :
    op (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (wordLoop w))) =
      (Φ (BraidGroup.mk n (FreeGroup.mk w)))⁻¹ := by
  induction w with
  | nil =>
    rw [show FreeGroup.mk ([] : List (Fin (n - 1) × Bool)) = 1 from rfl, map_one, map_one, inv_one]
    rfl
  | cons x w ih =>
    obtain ⟨j, b⟩ := x
    have hs : op (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
        (if b then (halfTwistLoop j).symm else halfTwistLoop j))) =
        (Φ (BraidGroup.mk n (FreeGroup.mk [(j, b)])))⁻¹ := by
      cases b
      · rw [show FreeGroup.mk [(j, false)] = (FreeGroup.of j)⁻¹ from rfl, map_inv, map_inv, inv_inv,
          BraidGroup.mk_of, hΦ]
        rfl
      · rw [show FreeGroup.mk [(j, true)] = FreeGroup.of j from rfl, BraidGroup.mk_of, hΦ]
        rfl
    rw [show FreeGroup.mk ((j, b) :: w) = FreeGroup.mk [(j, b)] * FreeGroup.mk w from rfl, map_mul,
      map_mul, mul_inv_rev, ← ih, ← hs]
    rfl

/-- The loops of two words are homotopic exactly when the words represent one braid. -/
theorem wordLoop_homotopic_iff {w w' : List (Fin (m - 1) × Bool)} :
    (wordLoop w).Homotopic (wordLoop w') ↔
      BraidGroup.mk m (FreeGroup.mk w) = BraidGroup.mk m (FreeGroup.mk w') := by
  obtain ⟨Φ, hΦ, hσ, -⟩ := PlaneConfigurationSanity.exists_presented m
  rw [← hΦ.1.eq_iff, ← inv_inj, ← wordLoop_class m Φ hσ, ← wordLoop_class m Φ hσ,
    ← Path.Homotopic.Quotient.eq]
  exact ⟨fun h => by rw [h], fun h => op_injective h⟩

/-- The path of the motion of a braid loop, through a given path along the segment. -/
theorem exists_word (h : IsBraidLoop t β γ) {p : Path a a} (hp : IsTraceOf γ p)
    {seg : Path a (planeBase m)}
    (hseg : IsTraceOf (fun s k => (1 - (s : ℂ)) * t k + (s : ℂ) * (k.val + 1)) seg) :
    ∃ w, BraidGroup.mk m (FreeGroup.mk w) = β ∧
      p.Homotopic ((seg.trans (wordLoop w)).trans seg.symm) := by
  obtain ⟨-, a', p', seg', w, hp', hseg', hw, H⟩ := h
  obtain rfl : a' = a := by
    have := IsConfigurationOf.eq (hp'.2 0) (hp.2 0)
    rwa [p.source, p'.source] at this
  obtain rfl := trace_unique hp hp'
  obtain rfl := trace_unique hseg hseg'
  exact ⟨w, hw, H⟩

/-- The loop of a product of braids runs through the loop of the right factor first. -/
theorem braidLoop_mul (h : IsBraidLoop t β γ) (h' : IsBraidLoop t β' γ')
    (h'' : IsCentredLoop (fun k => (t k : ℂ)) γ'') {p p' p'' : Path a a} (hp : IsTraceOf γ p)
    (hp' : IsTraceOf γ' p') (hp'' : IsTraceOf γ'' p'') (H : p''.Homotopic (p'.trans p)) :
    IsBraidLoop t (β * β') γ'' := by
  have hh := h
  obtain ⟨-, a', q, seg, -, hq, hseg, -⟩ := hh
  obtain rfl : a' = a := by
    have := IsConfigurationOf.eq (hq.2 0) (hp.2 0)
    rwa [p.source, q.source] at this
  obtain ⟨w, rfl, hw⟩ := exists_word h hp hseg
  obtain ⟨w', rfl, hw'⟩ := exists_word h' hp' hseg
  refine ⟨h'', _, p'', seg, w ++ w', hp'', hseg, by rw [← map_mul]; rfl, H.trans ?_⟩
  have e := wordLoop_append w w'
  rw [← Path.Homotopic.Quotient.eq] at hw hw' e ⊢
  simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm] at hw hw' e ⊢
  rw [hw, hw', e]
  simp only [Path.Homotopic.Quotient.trans_assoc]
  rw [← Path.Homotopic.Quotient.trans_assoc (Path.Homotopic.Quotient.symm _)]
  simp

/-- Centred loops represent one braid exactly when their paths of configurations are homotopic. -/
theorem braidLoop_iff_homotopic (h : IsBraidLoop t β γ)
    (h' : IsCentredLoop (fun k => (t k : ℂ)) γ') {p p' : Path a a} (hp : IsTraceOf γ p)
    (hp' : IsTraceOf γ' p') : IsBraidLoop t β γ' ↔ p.Homotopic p' := by
  have hh := h
  obtain ⟨-, a', q, seg, -, hq, hseg, -⟩ := hh
  obtain rfl : a' = a := by
    have := IsConfigurationOf.eq (hq.2 0) (hp.2 0)
    rwa [p.source, q.source] at this
  obtain ⟨w, hw, H⟩ := exists_word h hp hseg
  refine ⟨fun hb => ?_, fun e => ⟨h', _, p', seg, w, hp', hseg, hw, e.symm.trans H⟩⟩
  obtain ⟨w', hw', H'⟩ := exists_word hb hp' hseg
  exact H.trans ((((Path.Homotopic.refl _).hcomp
    (wordLoop_homotopic_iff.2 (hw.trans hw'.symm))).hcomp (.refl _)).trans H'.symm)

/-- A motion represents at most one braid. -/
theorem braidLoop_unique (t : Fin m → ℝ) (γ : ℝ → Fin m → ℂ) (β β' : BraidGroup m)
    (h : IsBraidLoop t β γ) (h' : IsBraidLoop t β' γ) : β = β' := by
  have hh := h
  obtain ⟨-, a, p, seg, -, hp, hseg, -⟩ := hh
  obtain ⟨w, rfl, H⟩ := exists_word h hp hseg
  obtain ⟨w', rfl, H'⟩ := exists_word h' hp hseg
  refine wordLoop_homotopic_iff.1 ?_
  have e := H.symm.trans H'
  rw [← Path.Homotopic.Quotient.eq] at e ⊢
  simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm] at e
  have e' := congrArg (fun x => ((Path.Homotopic.Quotient.mk seg).symm.trans
    (x.trans (Path.Homotopic.Quotient.mk seg)))) e
  simp only [Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
    Path.Homotopic.Quotient.trans_refl] at e'
  simpa [← Path.Homotopic.Quotient.trans_assoc] using e'

/-- The segment from increasing points to `1, …, m` traces a path. -/
theorem segment_trace (ht : StrictMono t) :
    IsTraceOf (fun s k => (1 - (s : ℂ)) * t k + (s : ℂ) * (k.val + 1)) (segmentPath ht) :=
  ⟨by fun_prop, fun s => ⟨segment_injective ht s, rfl⟩⟩

/-- Every centred loop at increasing points represents exactly one braid. -/
theorem existsUnique_braid (ht : StrictMono t) (h : IsCentredLoop (fun k => (t k : ℂ)) γ) :
    ∃! β, IsBraidLoop t β γ := by
  obtain ⟨Φ, hΦ, hσ, -⟩ := PlaneConfigurationSanity.exists_presented m
  obtain ⟨p, hp⟩ := centredLoop_trace h ⟨Complex.ofReal_injective.comp ht.injective, rfl⟩
  let X := ((Path.Homotopic.Quotient.mk (segmentPath ht)).symm.trans
    (Path.Homotopic.Quotient.mk p)).trans (Path.Homotopic.Quotient.mk (segmentPath ht))
  obtain ⟨β, hβ⟩ := hΦ.2 (op (FundamentalGroup.fromPath X))⁻¹
  obtain ⟨x, rfl⟩ := PresentedGroup.mk_surjective _ β
  obtain ⟨w, rfl⟩ := Quot.exists_rep x
  have hw : Path.Homotopic.Quotient.mk (wordLoop w) = X := by
    refine op_injective ((wordLoop_class m Φ hσ w).trans ?_)
    exact inv_eq_iff_eq_inv.2 hβ
  refine ⟨_, ⟨h, _, p, segmentPath ht, w, hp, segment_trace ht, rfl, ?_⟩,
    fun β' hβ' => braidLoop_unique t γ _ _ hβ' ⟨h, _, p, segmentPath ht, w, hp, segment_trace ht,
      rfl, ?_⟩⟩ <;>
  · rw [← Path.Homotopic.Quotient.eq, Path.Homotopic.Quotient.mk_trans,
      Path.Homotopic.Quotient.mk_trans, hw, Path.Homotopic.Quotient.mk_symm]
    simp only [X, ← Path.Homotopic.Quotient.trans_assoc]
    simp

/-- Every braid has a loop, at all increasing points with sum zero. -/
theorem exists_loop {t : Fin m → ℝ} (ht : StrictMono t) (h0 : ∑ k, t k = 0) (β : BraidGroup m) :
    ∃ γ, IsBraidLoop t β γ :=
  BraidLoops.exists_isBraidLoop ht h0 β

/-- Points at rest represent the trivial braid. -/
theorem rest_isBraidLoop {t : Fin m → ℝ} (ht : StrictMono t) (h0 : ∑ k, t k = 0) :
    IsBraidLoop t 1 fun _ k => (t k : ℂ) := by
  have hi : Function.Injective fun k => (t k : ℂ) := Complex.ofReal_injective.comp ht.injective
  refine ⟨⟨contDiff_const, rfl, rfl, fun _ _ => ⟨hi, by simp only; exact_mod_cast h0⟩⟩,
    _, Path.refl _, segmentPath ht, [], ⟨continuousOn_const, fun _ => ⟨hi, rfl⟩⟩,
    segment_trace ht, rfl, ?_⟩
  rw [wordLoop, ← Path.Homotopic.Quotient.eq]
  simp

/-! ### The permutation of a braid -/

/-- The path `p` of configurations lifts to one of ordered configurations from `u` to `v`. -/
def Lifts (p : Path a b) (u v : TopCat.configurationSpace (Fin m) ℂ) : Prop :=
  ∃ q : Path u v, ∀ s, mk (q s) = p s

/-- Lifts compose. -/
theorem Lifts.trans {c : UnorderedConfigurationSpace (Fin m) ℂ} {p : Path a b} {q : Path b c}
    {u v w : TopCat.configurationSpace (Fin m) ℂ} (hp : Lifts p u v) (hq : Lifts q v w) :
    Lifts (p.trans q) u w := by
  obtain ⟨P, hP⟩ := hp
  obtain ⟨Q, hQ⟩ := hq
  refine ⟨P.trans Q, fun s => ?_⟩
  simp only [Path.trans_apply]
  split_ifs <;> simp [hP, hQ]

/-- A lift run backwards. -/
theorem Lifts.symm {p : Path a b} {u v : TopCat.configurationSpace (Fin m) ℂ}
    (hp : Lifts p u v) : Lifts p.symm v u :=
  let ⟨P, hP⟩ := hp
  ⟨P.symm, fun _ => hP _⟩

/-- A lift with its points renamed. -/
theorem Lifts.permute {p : Path a b} {u v : TopCat.configurationSpace (Fin m) ℂ}
    (hp : Lifts p u v) (χ : Equiv.Perm (Fin m)) :
    Lifts p (permute χ u) (permute χ v) :=
  let ⟨P, hP⟩ := hp
  ⟨P.map (continuous_permute χ), fun s => (mk_permute χ (P s)).trans (hP s)⟩

/-- Lifts of homotopic paths from one ordering end at one ordering. -/
theorem Lifts.eq {p p' : Path a b} {u v v' : TopCat.configurationSpace (Fin m) ℂ}
    (h : Lifts p u v) (h' : Lifts p' u v') (H : p.Homotopic p') : v = v' := by
  obtain ⟨P, hP⟩ := h
  obtain ⟨P', hP'⟩ := h'
  have cov := isCoveringMap_mk (ι := Fin m) (M := ℂ)
  have h0 : p 0 = mk u := by rw [← hP, P.source]
  have h0' : p' 0 = mk u := by rw [← hP', P'.source]
  have e := cov.liftPath_apply_one_eq_of_homotopicRel H u h0 h0'
  rw [← congrFun ((cov.eq_liftPath_iff h0).2 ⟨P.continuous, funext hP, P.source⟩) 1,
    ← congrFun ((cov.eq_liftPath_iff h0').2 ⟨P'.continuous, funext hP', P'.source⟩) 1] at e
  simpa using e

/-- The half twist exchanges its two points. -/
theorem lifts_halfTwistLoop (j : Fin (m - 1)) :
    Lifts (halfTwistLoop j) (orderedBase m) (permute (BraidGroup.adjSwap m j) (orderedBase m)) := by
  refine ⟨{
    toFun := fun s => ⟨halfTwistPoints j s, halfTwistPoints_injective j s⟩
    continuous_toFun := continuous_tuple fun k => continuous_halfTwistPoints j k
    source' := Subtype.ext (funext fun k => ?_)
    target' := Subtype.ext (funext fun k => ?_) }, fun _ => rfl⟩
  · simp only [orderedBase, halfTwistPoints, Set.Icc.coe_zero, Complex.ofReal_zero, mul_zero,
      zero_mul, Complex.exp_zero, mul_one, slot]
    split_ifs with h h'
    · simp [h]
    · simp [h']
      ring
    · rfl
  · simp only [orderedBase, halfTwistPoints, Set.Icc.coe_one, Complex.ofReal_one, mul_one,
      Complex.exp_pi_mul_I, slot, permute, Function.comp_apply, BraidGroup.adjSwap]
    split_ifs with h h'
    · rw [show k = ⟨j.val, by omega⟩ from Fin.ext h, Equiv.swap_apply_left]
      push_cast; ring
    · rw [show k = ⟨j.val + 1, by omega⟩ from Fin.ext h', Equiv.swap_apply_right]
      ring
    · rw [Equiv.swap_apply_of_ne_of_ne (fun e => h (congrArg Fin.val e))
        (fun e => h' (congrArg Fin.val e))]

/-- The loop of a word permutes the points by the permutation of its braid. -/
theorem lifts_wordLoop (w : List (Fin (m - 1) × Bool)) : Lifts (wordLoop w) (orderedBase m)
    (permute (BraidGroup.toPerm m (BraidGroup.mk m (FreeGroup.mk w))) (orderedBase m)) := by
  induction w with
  | nil =>
    rw [show FreeGroup.mk ([] : List (Fin (m - 1) × Bool)) = 1 from rfl, map_one, map_one]
    exact ⟨Path.refl _, fun _ => rfl⟩
  | cons x w ih =>
    obtain ⟨j, c⟩ := x
    have h : Lifts (if c then (halfTwistLoop j).symm else halfTwistLoop j) (orderedBase m)
        (permute (BraidGroup.toPerm m (BraidGroup.mk m (FreeGroup.mk [(j, c)])))
          (orderedBase m)) := by
      cases c
      · rw [show FreeGroup.mk [(j, false)] = (FreeGroup.of j)⁻¹ from rfl, map_inv,
          BraidGroup.mk_of, BraidGroup.toPerm_σ_inv]
        exact lifts_halfTwistLoop j
      · rw [show FreeGroup.mk [(j, true)] = FreeGroup.of j from rfl, BraidGroup.mk_of,
          BraidGroup.toPerm_σ]
        have := (lifts_halfTwistLoop j).symm.permute (BraidGroup.adjSwap m j)
        rwa [show permute (BraidGroup.adjSwap m j) (permute (BraidGroup.adjSwap m j)
          (orderedBase m)) = orderedBase m from Subtype.ext (funext fun k => by
            simp [permute, BraidGroup.adjSwap])] at this
    rw [show FreeGroup.mk ((j, c) :: w) = FreeGroup.mk [(j, c)] * FreeGroup.mk w from rfl, map_mul,
      map_mul]
    exact ih.trans (h.permute _)

/-- A motion lifts its trace. -/
theorem lifts_trace {p : Path a b} (h : IsTraceOf γ p) :
    Lifts p ⟨γ 0, (h.2 0).1⟩ ⟨γ 1, (h.2 1).1⟩ :=
  ⟨{  toFun := fun s => ⟨γ s, (h.2 s).1⟩
      continuous_toFun := continuous_ordered h.1 _
      source' := rfl
      target' := rfl }, fun s => (h.2 s).2.symm⟩

/-- The point of a braid loop that starts at `t k` ends at `t (π k)`, for the permutation `π` of
the braid. -/
theorem braidLoop_perm (h : IsBraidLoop t β γ) (k : Fin m) :
    γ 1 k = t (BraidGroup.toPerm m β k) := by
  obtain ⟨hγ, a, p, seg, w, hp, hseg, rfl, H⟩ := h
  have hs := lifts_trace hseg
  have h1 : (⟨_, (hseg.2 1).1⟩ : TopCat.configurationSpace (Fin m) ℂ) = orderedBase m :=
    Subtype.ext (funext fun k => by simp [orderedBase, slot])
  have h0 : (⟨_, (hseg.2 0).1⟩ : TopCat.configurationSpace (Fin m) ℂ) = ⟨γ 0, (hp.2 0).1⟩ :=
    Subtype.ext (funext fun k => by simp [hγ.2.1])
  simp only [Set.Icc.coe_one, Set.Icc.coe_zero] at h0 h1
  rw [h0, h1] at hs
  have := (lifts_trace hp).eq ((hs.trans (lifts_wordLoop w)).trans (hs.symm.permute _)) H
  simpa [permute, hγ.2.1] using congrFun (congrArg Subtype.val this) k

/-! ### Half turns -/

/-- Paths that are images of two paths with the same ends in a simply connected space are
homotopic. -/
theorem homotopic_of_map {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [SimplyConnectedSpace Y] {F : Y → X} (hF : Continuous F) {x x' : X} {p q : Path x x'} {y y' : Y}
    (P Q : Path y y') (hp : ∀ s, p s = F (P s)) (hq : ∀ s, q s = F (Q s)) : p.Homotopic q := by
  obtain rfl : F y = x := by rw [← p.source, hp, P.source]
  obtain rfl : F y' = x' := by rw [← p.target, hp, P.target]
  obtain rfl : p = P.map hF := Path.ext (funext hp)
  obtain rfl : q = Q.map hF := Path.ext (funext hq)
  exact (SimplyConnectedSpace.paths_homotopic P Q).map ⟨F, hF⟩

/-- Images of paths compose as the paths do. -/
theorem trans_eq_map {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {F : Y → X}
    {x x' x'' : X} {p : Path x x'} {q : Path x' x''} {y y' y'' : Y} {P : Path y y'}
    {Q : Path y' y''} (hp : ∀ s, p s = F (P s)) (hq : ∀ s, q s = F (Q s)) (s : I) :
    p.trans q s = F (P.trans Q s) := by
  simp only [Path.trans_apply]
  split_ifs
  · exact hp _
  · exact hq _

/-- The left one of two neighbours. -/
def left (j : Fin (m - 1)) : Fin m := ⟨j.val, by omega⟩

/-- The right one of two neighbours. -/
def right (j : Fin (m - 1)) : Fin m := ⟨j.val + 1, by omega⟩

/-- The points `t`, the neighbours `t j` and `t (j + 1)` among them turned counterclockwise about
their midpoint by `θ` half turns. -/
def turned (t : Fin m → ℝ) (j : Fin (m - 1)) (θ : ℝ) (k : Fin m) : ℂ :=
  if k = left j ∨ k = right j then ((t (left j) + t (right j)) / 2 : ℝ) +
    (t k - (t (left j) + t (right j)) / 2 : ℝ) * Complex.exp ((Real.pi * θ : ℝ) * Complex.I)
  else t k

/-- The turned neighbours do not meet the other points. -/
theorem turned_ne (ht : StrictMono t) (j : Fin (m - 1)) (θ : ℝ) {k l : Fin m}
    (hk : k = left j ∨ k = right j) (hl : ¬ (l = left j ∨ l = right j)) :
    turned t j θ k ≠ turned t j θ l := by
  intro h
  rw [turned, turned, if_pos hk, if_neg hl, ← eq_sub_iff_add_eq', ← Complex.ofReal_sub] at h
  have h1 := congrArg norm h
  rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs] at h1
  have h2 : t (left j) < t (right j) := ht (by simp [left, right])
  have h3 : t l < t (left j) ∨ t (right j) < t l := by
    rcases lt_or_gt_of_ne (fun e => hl (.inl e)) with e | e
    · exact .inl (ht e)
    · refine .inr (ht (lt_of_le_of_ne ?_ fun e => hl (.inr e.symm)))
      exact Nat.succ_le_of_lt e
  rcases abs_eq_abs.1 h1 with e | e <;> rcases hk with rfl | rfl <;> rcases h3 with h3 | h3 <;>
    linarith

/-- The turned points are distinct. -/
theorem turned_injective (ht : StrictMono t) (j : Fin (m - 1)) (θ : ℝ) :
    Function.Injective (turned t j θ) := fun k l h => by
  by_cases hk : k = left j ∨ k = right j <;> by_cases hl : l = left j ∨ l = right j
  · rw [turned, turned, if_pos hk, if_pos hl, add_right_inj,
      mul_left_inj' (Complex.exp_ne_zero _)] at h
    exact ht.injective (sub_left_injective (Complex.ofReal_injective h))
  · exact absurd h (turned_ne ht j θ hk hl)
  · exact absurd h.symm (turned_ne ht j θ hl hk)
  · rw [turned, turned, if_neg hk, if_neg hl] at h
    exact ht.injective (Complex.ofReal_injective h)

/-- Turning keeps the sum of the points. -/
theorem sum_turned (t : Fin m → ℝ) (j : Fin (m - 1)) (θ : ℝ) :
    ∑ k, turned t j θ k = ((∑ k, t k : ℝ) : ℂ) := by
  have hne : left j ≠ right j := by simp [left, right]
  have h : ∀ k, turned t j θ k = t k +
      ((if k = left j then ((t (right j) - t (left j)) / 2 : ℝ) *
          (1 - Complex.exp ((Real.pi * θ : ℝ) * Complex.I)) else 0) +
        if k = right j then ((t (left j) - t (right j)) / 2 : ℝ) *
          (1 - Complex.exp ((Real.pi * θ : ℝ) * Complex.I)) else 0) := fun k => by
    rw [turned]
    by_cases hl : k = left j
    · subst hl
      rw [if_pos (.inl rfl), if_pos rfl, if_neg hne]
      push_cast; ring
    · by_cases hr : k = right j
      · subst hr
        rw [if_pos (.inr rfl), if_neg hne.symm, if_pos rfl]
        push_cast; ring
      · rw [if_neg (by tauto), if_neg hl, if_neg hr]
        ring
  simp only [h, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  push_cast
  ring

/-- At the angle `0` the points are `t`. -/
theorem turned_zero (t : Fin m → ℝ) (j : Fin (m - 1)) : turned t j 0 = fun k => (t k : ℂ) :=
  funext fun k => by
    rw [turned]
    split_ifs
    · simp
    · rfl

/-- The points turn smoothly. -/
theorem contDiff_turned (t : Fin m → ℝ) (j : Fin (m - 1)) : ContDiff ℝ ∞ (turned t j) := by
  refine contDiff_pi.2 fun k => ?_
  unfold turned
  split_ifs
  · exact contDiff_const.add (contDiff_const.mul
      ((Complex.ofRealCLM.contDiff.comp (contDiff_const.mul contDiff_id)).mul contDiff_const).cexp)
  · exact contDiff_const

/-- The points between `t` and `1, …, m`. -/
def between (t : Fin m → ℝ) (u : I) (k : Fin m) : ℝ := (1 - u) * t k + u * (k.val + 1)

/-- The points between increasing ones are increasing. -/
theorem between_strictMono (ht : StrictMono t) (u : I) : StrictMono (between t u) := fun k l h => by
  have h1 := ht h
  have h2 : (k.val : ℝ) < l.val := Nat.cast_lt.2 h
  have h3 := u.2.1
  have h4 := u.2.2
  unfold between
  rcases h3.eq_or_lt with h | h
  · rw [← h]; linarith
  · nlinarith

/-- The configuration of turned points between `t` and `1, …, m`. -/
def turnedConfig (ht : StrictMono t) (j : Fin (m - 1)) (q : I × ℝ) :
    UnorderedConfigurationSpace (Fin m) ℂ :=
  mk ⟨_, turned_injective (between_strictMono ht q.1) j q.2⟩

/-- The configuration of turned points depends continuously on the place and the angle. -/
theorem continuous_turnedConfig (ht : StrictMono t) (j : Fin (m - 1)) :
    Continuous (turnedConfig ht j) :=
  continuous_mk.comp (continuous_tuple fun k => by
    show Continuous fun q : I × ℝ => turned (between t q.1) j q.2 k
    unfold turned between
    split_ifs <;> fun_prop)

/-- Whole half turns give back the configuration. -/
theorem turnedConfig_add_int (ht : StrictMono t) (j : Fin (m - 1)) (u : I) (θ : ℝ) (n : ℤ) :
    turnedConfig ht j (u, θ + n) = turnedConfig ht j (u, θ) := by
  have h : Function.Periodic (fun x => turnedConfig ht j (u, x)) 1 := fun θ => by
    refine mk_eq_mk_iff.2 ⟨Equiv.swap (left j) (right j), funext fun k => ?_⟩
    have hne : left j ≠ right j := by simp [left, right]
    have he : Complex.exp ((Real.pi * (θ + 1) : ℝ) * Complex.I) =
        -Complex.exp ((Real.pi * θ : ℝ) * Complex.I) := by
      rw [show ((Real.pi * (θ + 1) : ℝ) * Complex.I : ℂ) =
        (Real.pi * θ : ℝ) * Complex.I + Real.pi * Complex.I by push_cast; ring, Complex.exp_add,
        Complex.exp_pi_mul_I, mul_neg_one]
    show turned _ j θ k = turned _ j (θ + 1) (Equiv.swap (left j) (right j) k)
    simp only [turned, he]
    by_cases hl : k = left j
    · subst hl
      rw [Equiv.swap_apply_left, if_pos (.inl rfl), if_pos (.inr rfl)]
      push_cast; ring
    · by_cases hr : k = right j
      · subst hr
        rw [Equiv.swap_apply_right, if_pos (.inr rfl), if_pos (.inl rfl)]
        push_cast; ring
      · rw [Equiv.swap_apply_of_ne_of_ne hl hr, if_neg (by tauto), if_neg (by tauto)]
  simpa using h.int_mul n θ

/-- Any number of half turns makes a centred loop. -/
theorem turned_centred (ht : StrictMono t) (h0 : ∑ k, t k = 0) (j : Fin (m - 1)) (n : ℤ) :
    IsCentredLoop (fun k => (t k : ℂ)) fun s => turned t j (n * s) := by
  have e : between t 0 = t := funext fun k => by simp [between]
  refine ⟨(contDiff_turned t j).comp (contDiff_const.mul contDiff_id), by simp [turned_zero], ?_,
    fun s _ => ⟨turned_injective ht j _, by rw [sum_turned, h0, Complex.ofReal_zero]⟩⟩
  have h := turnedConfig_add_int ht j 0 0 n
  rw [zero_add] at h
  have h1 := ((isConfigurationOf_iff_range ⟨turned_injective (between_strictMono ht 0) j 0,
    rfl⟩).1 ⟨turned_injective (between_strictMono ht 0) j n, h.symm⟩).2
  simpa [e, turned_zero] using h1

/-- The turned points at `t`. -/
theorem turnedConfig_zero (ht : StrictMono t) (j : Fin (m - 1)) (θ : ℝ) :
    IsConfigurationOf (turned t j θ) (turnedConfig ht j (0, θ)) := by
  have e : between t 0 = t := funext fun k => by simp [between]
  have h : IsConfigurationOf (turned (between t 0) j θ) (turnedConfig ht j (0, θ)) := ⟨_, rfl⟩
  rwa [e] at h

/-- The turned points at `1, …, m` are those of the half twist. -/
theorem turnedConfig_one (ht : StrictMono t) (j : Fin (m - 1)) (θ : ℝ) :
    IsConfigurationOf (halfTwistPoints j θ) (turnedConfig ht j (1, θ)) := by
  have e : halfTwistPoints j θ = turned (between t 1) j θ := funext fun k => by
    rw [halfTwistPoints, turned]
    by_cases hl : k = left j
    · subst hl
      rw [if_pos (show (left j).val = j.val from rfl), if_pos (.inl rfl)]
      simp only [between, left, right, slot, Set.Icc.coe_one]
      push_cast; ring
    · by_cases hr : k = right j
      · subst hr
        rw [if_neg (show (right j).val ≠ j.val from Nat.succ_ne_self _),
          if_pos (show (right j).val = j.val + 1 from rfl), if_pos (.inr rfl)]
        simp only [between, left, right, slot, Set.Icc.coe_one]
        push_cast; ring
      · rw [if_neg (fun h : k.val = j.val => hl (Fin.ext h)),
          if_neg (fun h : k.val = j.val + 1 => hr (Fin.ext h)), if_neg (by tauto)]
        simp [between, slot]
  exact ⟨halfTwistPoints_injective j θ, congrArg mk (Subtype.ext e.symm)⟩

/-- The points that are not turned run along the segment. -/
theorem segment_config (ht : StrictMono t) (j : Fin (m - 1)) (s : I) :
    segmentPath ht s = turnedConfig ht j (s, 0) :=
  congrArg mk (Subtype.ext (funext fun k =>
    (by simp [between] : _ = ((between t s k : ℝ) : ℂ)).trans (congrFun (turned_zero _ j) k).symm))

/-- The clockwise half turn of two neighbours represents the generator. -/
theorem halfTurn_isBraidLoop (ht : StrictMono t) (h0 : ∑ k, t k = 0) (j : Fin (m - 1)) :
    IsBraidLoop t (BraidGroup.σ j) fun s => turned t j (-s) := by
  have hc : IsCentredLoop (fun k => (t k : ℂ)) fun s => turned t j (-s) := by
    simpa using turned_centred ht h0 j (-1)
  obtain ⟨p, hp⟩ := centredLoop_trace hc ⟨Complex.ofReal_injective.comp ht.injective, rfl⟩
  have : ContractibleSpace I := (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, by simp⟩
  have hper : ∀ (u : I) (θ : ℝ), turnedConfig ht j (u, θ) = turnedConfig ht j (u, θ - 1) :=
    fun u θ => by simpa [sub_eq_add_neg] using (turnedConfig_add_int ht j u θ (-1)).symm
  have hone : ∀ s : I, halfTwistLoop j s = turnedConfig ht j (1, s) := fun s =>
    IsConfigurationOf.eq ⟨_, rfl⟩ (turnedConfig_one ht j s)
  let P : Path ((0 : I), (0 : ℝ)) (0, -1) :=
    { toFun := fun s => (0, -s), source' := by simp, target' := by simp }
  let Q₁ : Path ((0 : I), (0 : ℝ)) (1, 0) :=
    { toFun := fun s => (s, 0), source' := by simp, target' := by simp }
  let Q₂ : Path ((1 : I), (0 : ℝ)) (1, -1) :=
    { toFun := fun s => (1, -s), source' := by simp, target' := by simp }
  let Q₃ : Path ((1 : I), (-1 : ℝ)) (0, -1) :=
    { toFun := fun s => (unitInterval.symm s, -1), source' := by simp, target' := by simp }
  refine ⟨hc, _, p, segmentPath ht, [(j, true)], hp, segment_trace ht, rfl,
    homotopic_of_map (continuous_turnedConfig ht j) P ((Q₁.trans ((Path.refl _).trans Q₂)).trans Q₃)
      (fun s => IsConfigurationOf.eq (hp.2 s) (turnedConfig_zero ht j _))
      (trans_eq_map (trans_eq_map (segment_config ht j) (trans_eq_map (fun s => ?_) fun s => ?_))
        fun s => ?_)⟩
  · show planeBase m = turnedConfig ht j (1, 0)
    rw [← (halfTwistLoop j).source, hone]
    simp
  · show halfTwistLoop j (unitInterval.symm s) = turnedConfig ht j (1, -s)
    rw [hone, hper]
    simp
  · show segmentPath ht (unitInterval.symm s) = turnedConfig ht j (unitInterval.symm s, -1)
    rw [segment_config ht j, hper, zero_sub]

/-- Clockwise half turns of two neighbours, `n` times, represent the power `n` of the generator. -/
theorem halfTurns_isBraidLoop (ht : StrictMono t) (h0 : ∑ k, t k = 0) (j : Fin (m - 1)) (n : ℤ) :
    IsBraidLoop t (BraidGroup.σ j ^ n) fun s => turned t j (-(n * s)) := by
  have hc : ∀ n : ℤ, IsCentredLoop (fun k => (t k : ℂ)) fun s => turned t j (-(n * s)) :=
    fun n => by simpa using turned_centred ht h0 j (-n)
  have : ContractibleSpace I := (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, by simp⟩
  choose f hf hu using fun n => existsUnique_braid ht (hc n)
  choose p hp using fun n => centredLoop_trace (hc n)
    ⟨Complex.ofReal_injective.comp ht.injective, rfl⟩
  have hps : ∀ n s, p n s = turnedConfig ht j (0, -(n * s)) := fun n s =>
    IsConfigurationOf.eq ((hp n).2 s) (turnedConfig_zero ht j _)
  have hmul : ∀ k l, f (k + l) = f k * f l := fun k l => by
    refine (hu _ _ (braidLoop_mul (hf k) (hf l) (hc _) (hp k) (hp l) (hp _) ?_)).symm
    let P : Path ((0 : I), (0 : ℝ)) (0, -(k + l)) :=
      { toFun := fun s => (0, -((k + l : ℤ) * s)), source' := by simp, target' := by simp }
    let Q₁ : Path ((0 : I), (0 : ℝ)) (0, -l) :=
      { toFun := fun s => (0, -(l * s)), source' := by simp, target' := by simp }
    let Q₂ : Path ((0 : I), (-l : ℝ)) (0, -(k + l)) :=
      { toFun := fun s => (0, -(k * s) - l), source' := by simp, target' := by simp; ring }
    refine homotopic_of_map (continuous_turnedConfig ht j) P (Q₁.trans Q₂) (hps _)
      (trans_eq_map (hps l) fun s => (hps k s).trans ?_)
    simpa [Q₂, sub_eq_add_neg] using (turnedConfig_add_int ht j 0 (-(k * s)) (-l)).symm
  let F : Multiplicative ℤ →* BraidGroup m := MonoidHom.mk' (fun n => f n.toAdd) hmul
  have h1 : f 1 = BraidGroup.σ j := (hu 1 _ (by simpa using halfTurn_isBraidLoop ht h0 j)).symm
  have : f n = f 1 ^ n := MonoidHom.apply_mint _ F (Multiplicative.ofAdd n)
  exact h1 ▸ this ▸ hf n

/-- The clockwise half turn about `0` of the points `-1/2` and `1/2`. -/
def turn (s : ℝ) (k : Fin 2) : ℂ :=
  (![-1 / 2, 1 / 2] : Fin 2 → ℂ) k * Complex.exp (-(Real.pi * s) * Complex.I)

/-- Clockwise half turns of two points, `n` times, represent the power `n` of the generator. -/
theorem turns_isBraidLoop (n : ℤ) :
    IsBraidLoop ![-1 / 2, 1 / 2] (BraidGroup.σ 0 ^ n) fun s => turn (n * s) := by
  have ht : StrictMono ![(-1 / 2 : ℝ), 1 / 2] := by
    intro i j h; fin_cases i <;> fin_cases j <;> first | exact absurd h (by decide) | norm_num
  have := halfTurns_isBraidLoop ht (by simp [Fin.sum_univ_two]; ring) 0 n
  convert this using 3 with s
  refine funext fun k => ?_
  fin_cases k <;> simp [turn, turned, left, right] <;> ring_nf

/-- The clockwise half turn represents the generator of the braids on two strands. -/
theorem turn_isBraidLoop : IsBraidLoop ![-1 / 2, 1 / 2] (BraidGroup.σ 0) turn := by
  simpa using turns_isBraidLoop 1

/-- It does not represent the inverse of the generator. -/
theorem turn_not_inverse : ¬ IsBraidLoop ![-1 / 2, 1 / 2] (BraidGroup.σ 0)⁻¹ turn := by
  intro h
  have := congrArg (fun b => Multiplicative.toAdd (BraidGroup.exponentSum 2 b))
    (braidLoop_unique _ _ _ _ turn_isBraidLoop h)
  simp [BraidGroup.exponentSum] at this

/-- Three counterclockwise half turns of two points close up to the left trefoil and not to the
right one. -/
theorem leftTrefoil_isBraidLoop : ∃ β, IsBraidLoop ![-1 / 2, 1 / 2] β (fun s => turn (-3 * s)) ∧
    IsClosure β Knot.leftTrefoil ∧ ¬ IsClosure β Knot.rightTrefoil := by
  refine ⟨_, by simpa using turns_isBraidLoop (-3), ?_⟩
  have h : IsClosure ((BraidGroup.σ 0 : BraidGroup 2) ^ (-3 : ℤ)) Knot.leftTrefoil := by
    simpa [inv_pow] using ClosedBraid.isClosure_leftTrefoil
  exact ⟨h, fun h' => Knot.not_isotopic_leftTrefoil_rightTrefoil
    (Knot.Link.equivalent_iff_isotopic.1 (h.equivalent h'))⟩

/-! ### Trivial strands -/

/-- The added strands stay: generators keep their index. -/
theorem addTrivialStrands_σ (n : ℕ) (i : Fin (n - 1)) :
    addTrivialStrands n (BraidGroup.σ i) = BraidGroup.σ ⟨i.val, by omega⟩ :=
  BraidGroup.lift_σ _ _ _ i

/-- The added strands are not permuted. -/
theorem addTrivialStrands_perm :
    BraidGroup.toPerm 4 (addTrivialStrands 2 (BraidGroup.σ 0)) = Equiv.swap 0 1 := by
  rw [addTrivialStrands_σ, BraidGroup.toPerm, BraidGroup.lift_σ]
  decide

/-- The braid of a word keeps its word. -/
theorem addTrivialStrands_mk (n : ℕ) (w : FreeGroup (Fin (n - 1))) :
    addTrivialStrands n (BraidGroup.mk n w) =
      BraidGroup.mk (2 * n) (FreeGroup.map (Fin.castLE (by omega)) w) := by
  refine DFunLike.congr_fun (f := (addTrivialStrands n).comp (BraidGroup.mk n))
    (g := (BraidGroup.mk (2 * n)).comp (FreeGroup.map (Fin.castLE (by omega))))
    (FreeGroup.ext_hom _ _ fun i => ?_) w
  simp only [MonoidHom.comp_apply, FreeGroup.map.of, BraidGroup.mk_of]
  exact addTrivialStrands_σ n i

/-- The first strands are permuted as before. -/
theorem toPerm_addTrivialStrands (n : ℕ) (b : BraidGroup n) (k : Fin n) :
    BraidGroup.toPerm (2 * n) (addTrivialStrands n b) (Fin.castLE (by omega) k) =
      Fin.castLE (by omega) (BraidGroup.toPerm n b k) := by
  obtain ⟨w, rfl⟩ := BraidGroup.mk_surjective n b
  induction w using FreeGroup.induction_on generalizing k with
  | C1 => simp
  | of i =>
    rw [BraidGroup.mk_of, addTrivialStrands_σ, BraidGroup.toPerm, BraidGroup.toPerm,
      BraidGroup.lift_σ, BraidGroup.lift_σ]
    exact ((Fin.castLE_injective (by omega)).map_swap ⟨i.val, by omega⟩
      ⟨i.val + 1, by omega⟩ k).symm
  | inv_of i hi => rw [map_inv, map_inv, map_inv, map_inv, Equiv.Perm.inv_eq_iff_eq, hi]; simp
  | mul v w hv hw => simp only [map_mul, Equiv.Perm.mul_apply, hw, hv]

/-- Different braids remain different with trivial strands beside them. -/
theorem addTrivialStrands_injective (n : ℕ) : Function.Injective (addTrivialStrands n) := by
  refine (injective_iff_map_eq_one _).2 fun b hb => ?_
  have hp : b ∈ PureBraidGroup n := (PureBraidGroup.mem_iff ..).2 <| Equiv.ext fun k =>
    Fin.castLE_injective (show n ≤ 2 * n by omega) <| by
      rw [← toPerm_addTrivialStrands, hb, map_one]; rfl
  obtain ⟨w, rfl⟩ := BraidGroup.mk_surjective n b
  have h := (PureBraidGroup.coe_inclLE_mk (N := 2 * n) (by omega) w hp).trans
    ((addTrivialStrands_mk n w).symm.trans hb)
  exact congrArg Subtype.val
    ((injective_iff_map_eq_one _).1 (PureBraidGroup.inclLE_injective _) _ (Subtype.ext h))

/-- Adding trivial strands keeps the exponent sum. -/
theorem addTrivialStrands_exponentSum (n : ℕ) (b : BraidGroup n) :
    BraidGroup.exponentSum (2 * n) (addTrivialStrands n b) = BraidGroup.exponentSum n b := by
  have : (BraidGroup.exponentSum (2 * n)).comp (addTrivialStrands n) = BraidGroup.exponentSum n :=
    BraidGroup.hom_ext fun i => by
      simp [addTrivialStrands_σ, BraidGroup.exponentSum]
  exact DFunLike.congr_fun this b

/-- Braids on the first strands commute with the generators of the added ones. -/
theorem commute_addTrivialStrands {n : ℕ} (b : BraidGroup n) {j : Fin (2 * n - 1)} (hj : n ≤ j) :
    Commute (addTrivialStrands n b) (BraidGroup.σ j) := by
  obtain ⟨w, rfl⟩ := BraidGroup.mk_surjective n b
  induction w using FreeGroup.induction_on with
  | C1 => simp
  | of i =>
    rw [BraidGroup.mk_of, addTrivialStrands_σ]
    exact BraidGroup.σ_comm (by simp; omega)
  | inv_of i hi => simpa using hi
  | mul v w hv hw => simpa using hv.mul_left hw

end

end SymplecticKhovanov.BraidTest
