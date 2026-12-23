import Canon.Other.Proofs.Lemmas.Skein.FramedLinkSupport
import Canon.Other.Proofs.Skein.CurveLift
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Isotopy of simple closed curves is an equivalence relation

Two simple closed curves with the same points in a Hausdorff manifold differ by a smooth change of
parameter of degree `±1`. So the isotopies of `SimpleClosedCurve.IsIsotopic`, which fix the first
curve with its parameter and the last one only as a set, can be reversed and composed.
-/

noncomputable section

open scoped Manifold ContDiff Topology

namespace Canon.SimpleClosedCurve

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F] [ChartedSpace H F]

/-- A change of parameter of degree `±1`. -/
structure IsParameterChange (u : ℝ → ℝ) : Prop where
  contDiff : ContDiff ℝ ∞ u
  deriv_ne_zero : ∀ t, deriv u t ≠ 0
  exists_shift : ∃ d : ℤ, (d = 1 ∨ d = -1) ∧ ∀ t, u (t + 1) = u t + d

namespace IsParameterChange

variable {u : ℝ → ℝ}

lemma injective (hu : IsParameterChange u) : Function.Injective u := fun a b hab => by
  by_contra hne
  rcases lt_or_gt_of_ne hne with h | h
  · obtain ⟨c, -, hc⟩ := exists_deriv_eq_zero h hu.contDiff.continuous.continuousOn hab
    exact hu.deriv_ne_zero c hc
  · obtain ⟨c, -, hc⟩ := exists_deriv_eq_zero h hu.contDiff.continuous.continuousOn hab.symm
    exact hu.deriv_ne_zero c hc

lemma apply_add_int (hu : IsParameterChange u) :
    ∃ d : ℤ, (d = 1 ∨ d = -1) ∧ ∀ t (k : ℤ), u (t + k) = u t + (k * d : ℤ) := by
  obtain ⟨d, hd, hud⟩ := hu.exists_shift
  refine ⟨d, hd, fun t k => ?_⟩
  induction k using Int.induction_on with
  | zero => simp
  | succ q ih => push_cast at ih ⊢; rw [← add_assoc, hud, ih]; ring
  | pred q ih =>
    push_cast at ih ⊢
    have := hud (t + (-(q : ℝ) - 1))
    rw [show t + (-(q : ℝ) - 1) + 1 = t + -(q : ℝ) by ring, ih] at this
    linear_combination -this

/-- A change of parameter reaches every parameter up to an integer. -/
lemma exists_eq_add_int (hu : IsParameterChange u) (w : ℝ) :
    ∃ t, ∃ n : ℤ, w = u t + n := by
  obtain ⟨d, hd, hud⟩ := hu.exists_shift
  have h1 := hud 0
  rw [zero_add] at h1
  refine (intermediate_value_uIcc hu.contDiff.continuous.continuousOn
    (show u 0 + Int.fract (w - u 0) * d ∈ Set.uIcc (u 0) (u 1) from ?_)).elim fun t ht => ?_
  · have h0 := Int.fract_nonneg (w - u 0)
    have h2 := (Int.fract_lt_one (w - u 0)).le
    rcases hd with rfl | rfl <;> rw [h1] <;> push_cast
    · exact Set.mem_uIcc_of_le (by linarith) (by linarith)
    · exact Set.mem_uIcc_of_ge (by linarith) (by linarith)
  · rcases hd with rfl | rfl
    · exact ⟨t, ⌊w - u 0⌋, by rw [ht.2, Int.fract]; push_cast; ring⟩
    · obtain ⟨t', ht'⟩ : ∃ t', u t' = u 0 + (Int.fract (w - u 0) - 1) := by
        refine (intermediate_value_uIcc hu.contDiff.continuous.continuousOn
          (show u 0 + (Int.fract (w - u 0) - 1) ∈ Set.uIcc (u 0) (u 1) from ?_)).elim
            fun s hs => ⟨s, hs.2⟩
        have h0 := Int.fract_nonneg (w - u 0)
        have h2 := (Int.fract_lt_one (w - u 0)).le
        rw [h1]; push_cast
        exact Set.mem_uIcc_of_ge (by linarith) (by linarith)
      exact ⟨t', ⌊w - u 0⌋ + 1, by rw [ht', Int.fract]; push_cast; ring⟩

end IsParameterChange

/-- The curve with its parameter changed. -/
def reparam (γ : SimpleClosedCurve I F) (u : ℝ → ℝ) (hu : IsParameterChange u) :
    SimpleClosedCurve I F where
  toFun t := γ (u t)
  contMDiff_toFun := γ.contMDiff_toFun.comp hu.contDiff.contMDiff
  periodic t := by
    obtain ⟨d, hd, hud⟩ := hu.exists_shift
    show γ.toFun (u (t + 1)) = γ.toFun (u t)
    rw [hud t]
    simpa using γ.periodic.int_mul d (u t)
  injective_mod s t h := by
    obtain ⟨k, hk⟩ := γ.injective_mod _ _ h
    obtain ⟨d, hd, hint⟩ := hu.apply_add_int
    refine ⟨k * d, hu.injective ?_⟩
    rw [hint, hk]
    rcases hd with rfl | rfl <;> push_cast <;> ring
  immersion t h := by
    have hv := curveVelocity_comp (I := I) (γ := γ.toFun) (h := u) (t := t)
      (γ.contMDiff_toFun.mdifferentiableAt (by simp)) (hu.contDiff.differentiable (by simp) t)
    have h' : curveVelocity I (γ.toFun ∘ u) t = 0 := h
    rw [h'] at hv
    exact γ.immersion (u t) ((smul_eq_zero.1 hv.symm).resolve_left (hu.deriv_ne_zero t))

lemma range_reparam (γ : SimpleClosedCurve I F) {u : ℝ → ℝ} (hu : IsParameterChange u) :
    (γ.reparam u hu).range = γ.range := by
  refine subset_antisymm (Set.range_subset_iff.2 fun t => ⟨u t, rfl⟩) ?_
  rintro _ ⟨w, rfl⟩
  obtain ⟨t, n, rfl⟩ := hu.exists_eq_add_int w
  exact ⟨t, by simpa [reparam] using (γ.periodic.int_mul n (u t)).symm⟩

variable [IsManifold I ∞ F] [T2Space F]

/-- A curve with points on another one is that curve with another parameter. -/
lemma exists_eq_reparam {γ δ : SimpleClosedCurve I F} (h : γ.range ⊆ δ.range) :
    ∃ (u : ℝ → ℝ) (hu : IsParameterChange u), (δ.reparam u hu).toFun = γ.toFun := by
  let z : Fin 1 := 0
  obtain ⟨u, d, hu, husm, hd, hud⟩ := γ.flatLift.exists_reparam (L' := δ.flatLift) z z (by
    rintro _ ⟨t, rfl⟩
    obtain ⟨s, hs⟩ := h ⟨t, rfl⟩
    exact ⟨s, Prod.ext hs rfl⟩)
  refine ⟨u, ⟨husm, ?_, ?_⟩, funext fun t => congrArg Prod.fst (hu t)⟩
  · rcases hd with ⟨-, h⟩ | ⟨-, h⟩
    exacts [fun t => (h t).ne', fun t => (h t).ne]
  · rcases hd with ⟨rfl, -⟩ | ⟨rfl, -⟩
    exacts [⟨1, .inl rfl, fun t => by rw [hud]; norm_num⟩,
      ⟨-1, .inr rfl, fun t => by rw [hud]; norm_num⟩]

omit [IsManifold I ∞ F] [T2Space F] in
lemma IsIsotopic.refl (γ : SimpleClosedCurve I F) : γ.IsIsotopic γ :=
  ⟨fun _ => γ, γ.contMDiff_toFun.comp contMDiff_snd, rfl, rfl⟩

omit [IsManifold I ∞ F] [T2Space F] in
lemma IsIsotopic.contMDiff_reparam {Φ : ℝ → SimpleClosedCurve I F}
    (hΦ : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) I ∞ fun p : ℝ × ℝ => Φ p.1 p.2) {a u : ℝ → ℝ}
    (ha : ContDiff ℝ ∞ a) (hu : IsParameterChange u) :
    ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) I ∞ fun p : ℝ × ℝ => (Φ (a p.1)).reparam u hu p.2 :=
  hΦ.comp ((ha.contMDiff.comp contMDiff_fst).prodMk (hu.contDiff.contMDiff.comp contMDiff_snd))

lemma IsIsotopic.symm {γ δ : SimpleClosedCurve I F} (h : γ.IsIsotopic δ) : δ.IsIsotopic γ := by
  obtain ⟨Φ, hΦ, h0, h1⟩ := h
  obtain ⟨u, hu, hδ⟩ := exists_eq_reparam h1.symm.subset
  refine ⟨fun s => (Φ (1 - s)).reparam u hu,
    contMDiff_reparam hΦ (contDiff_const.sub contDiff_id) hu, ?_, ?_⟩
  · show ((Φ (1 - 0)).reparam u hu).toFun = δ.toFun
    rw [sub_zero, hδ]
  · show ((Φ (1 - 1)).reparam u hu).range = γ.range
    rw [range_reparam, sub_self]
    exact congrArg Set.range h0

/-- One isotopy followed by another, with a pause in between: `Ψ 0`, with its parameter changed
by `u`, is `Φ 1`. -/
def IsIsotopic.concat (Φ Ψ : ℝ → SimpleClosedCurve I F) {u : ℝ → ℝ} (hu : IsParameterChange u)
    (s : ℝ) : SimpleClosedCurve I F :=
  if s ≤ 1 / 2 then Φ (Real.smoothTransition (3 * s))
  else (Ψ (Real.smoothTransition (3 * s - 2))).reparam u hu

omit [IsManifold I ∞ F] [T2Space F] in
lemma IsIsotopic.contMDiff_concat {Φ Ψ : ℝ → SimpleClosedCurve I F} {u : ℝ → ℝ}
    (hu : IsParameterChange u)
    (hΦ : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) I ∞ fun p : ℝ × ℝ => Φ p.1 p.2)
    (hΨ : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) I ∞ fun p : ℝ × ℝ => Ψ p.1 p.2)
    (h : (Φ 1).toFun = ((Ψ 0).reparam u hu).toFun) :
    ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) I ∞ fun p : ℝ × ℝ => concat Φ Ψ hu p.1 p.2 := by
  let a : ℝ → ℝ := fun s => Real.smoothTransition (3 * s)
  let b : ℝ → ℝ := fun s => Real.smoothTransition (3 * s - 2)
  have ha : ContDiff ℝ ∞ a := Real.smoothTransition.contDiff.comp (by fun_prop)
  have hb : ContDiff ℝ ∞ b := Real.smoothTransition.contDiff.comp (by fun_prop)
  have hmid : ∀ s : ℝ, 1 / 3 ≤ s → s ≤ 2 / 3 → ∀ t,
      (Φ (a s)).toFun t = ((Ψ (b s)).reparam u hu).toFun t := fun s h2 h3 t => by
    rw [show a s = 1 from Real.smoothTransition.one_of_one_le (by linarith),
      show b s = 0 from Real.smoothTransition.zero_of_nonpos (by linarith), h]
  intro p
  rcases lt_or_ge (1 / 3 : ℝ) p.1 with hp | hp
  · refine (contMDiff_reparam hΨ hb hu p).congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_lt continuous_const continuous_fst).mem_nhds hp] with q hq
    by_cases hq' : q.1 ≤ 1 / 2
    · simp only [concat, if_pos hq']; exact hmid _ hq.le (by linarith) _
    · simp only [concat, if_neg hq']; rfl
  · have hp' : p.1 < 1 / 2 := by linarith
    refine ((hΦ.comp ((ha.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd)) p
      ).congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_lt continuous_fst continuous_const).mem_nhds hp'] with q hq
    simp only [concat, if_pos hq.le]
    rfl

omit [IsManifold I ∞ F] [T2Space F] in
lemma IsIsotopic.concat_zero (Φ Ψ : ℝ → SimpleClosedCurve I F) {u : ℝ → ℝ}
    (hu : IsParameterChange u) : concat Φ Ψ hu 0 = Φ 0 := by
  rw [concat, if_pos (by norm_num), Real.smoothTransition.zero_of_nonpos (by norm_num)]

omit [IsManifold I ∞ F] [T2Space F] in
lemma IsIsotopic.range_concat_one (Φ Ψ : ℝ → SimpleClosedCurve I F) {u : ℝ → ℝ}
    (hu : IsParameterChange u) : (concat Φ Ψ hu 1).range = (Ψ 1).range := by
  rw [concat, if_neg (by norm_num), range_reparam,
    Real.smoothTransition.one_of_one_le (by norm_num)]

lemma IsIsotopic.trans {γ δ ε : SimpleClosedCurve I F} (h : γ.IsIsotopic δ)
    (h' : δ.IsIsotopic ε) : γ.IsIsotopic ε := by
  obtain ⟨Φ, hΦ, h0, h1⟩ := h
  obtain ⟨Ψ, hΨ, h0', h1'⟩ := h'
  obtain ⟨u, hu, hδ⟩ := exists_eq_reparam h1.subset
  refine ⟨concat Φ Ψ hu, contMDiff_concat hu hΦ hΨ ?_, ?_, ?_⟩
  · rw [← hδ]
    exact funext fun t => (congrFun h0' (u t)).symm
  · rw [concat_zero, h0]
  · rw [range_concat_one, h1']

/-- Isotopy of simple closed curves is an equivalence relation. -/
theorem isIsotopic_equivalence : Equivalence (IsIsotopic (I := I) (F := F)) :=
  ⟨IsIsotopic.refl, IsIsotopic.symm, IsIsotopic.trans⟩

end Canon.SimpleClosedCurve
