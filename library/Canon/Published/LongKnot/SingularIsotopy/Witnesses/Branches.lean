/-
The double points of a smooth family of singular long knots move continuously.
-/
import Canon.Lemmas.Topology.SelfLinkingOrder.LocalInjective
import Canon.Published.LongKnot.SingularIsotopy
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Topology.Order.IntermediateValue

/-!
# Double points in a family of singular long knots

In a smooth family of singular long knots with a fixed number of double points the parameters over
the double points move continuously. So their order on the line, the chord diagram, is the same for
isotopic singular long knots.

* `Published.LongKnot.continuous_branch`: the parameters move continuously.
* `Published.LongKnot.SingularIsotopic.branch_lt_iff`: their order is preserved.
-/

open Filter Knot Set Topology

open scoped ContDiff

namespace Published.LongKnot

variable {k : ℕ}

/-- The two parameters over a double point have the same image. -/
theorem apply_branch (K : SingularLongKnot k) (j : Fin k) :
    K.toFun (K.branch j true) = K.toFun (K.branch j false) :=
  (K.eq_iff' _ _).2 (Or.inr ⟨j, true, rfl, rfl⟩)

/-- In a smooth family of singular long knots with a common compact support the parameters over the
double points stay bounded while the parameter of the family does. -/
theorem exists_abs_branch_le {F : ℝ → SingularLongKnot k}
    (hF : ContDiff ℝ ∞ fun p : ℝ × ℝ => (F p.1).toFun p.2)
    (hR : ∃ R : ℝ, ∀ u t, R ≤ |t| → (F u).toFun t = LongKnot.line t) (a : ℝ) :
    ∃ M : ℝ, ∀ u ∈ Icc (a - 1) (a + 1), ∀ j b, |(F u).branch j b| ≤ M := by
  obtain ⟨R, hR⟩ := hR
  have hc : Continuous fun p : ℝ × ℝ => (F p.1).toFun p.2 0 :=
    (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 0).comp hF.continuous
  obtain ⟨M, hM⟩ := ((isCompact_Icc (a := a - 1) (b := a + 1)).prod
    (isCompact_Icc (a := -R) (b := R))).exists_bound_of_continuousOn hc.continuousOn
  refine ⟨max R M, fun u hu j b => ?_⟩
  by_contra! hs
  have hs' := (max_lt_iff.1 hs)
  have he : (F u).toFun ((F u).branch j b) = (F u).toFun ((F u).branch j !b) :=
    ((F u).eq_iff' _ _).2 (Or.inr ⟨j, b, rfl, rfl⟩)
  rw [hR u _ hs'.1.le] at he
  rcases le_or_gt R |(F u).branch j !b| with ht | ht
  · rw [hR u _ ht] at he
    have h0 : (F u).branch j b = (F u).branch j !b := by
      simpa [LongKnot.line] using congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) he
    have := ((F u).branch_injective' _ _ _ _ h0).2
    cases b <;> simp at this
  · have h0 : (F u).branch j b = (F u).toFun ((F u).branch j !b) 0 := by
      rw [← he]
      simp [LongKnot.line]
    have := hM (u, (F u).branch j !b) ⟨hu, abs_le.1 ht.le⟩
    rw [Real.norm_eq_abs] at this
    dsimp only at this
    rw [← h0] at this
    exact absurd this (not_le.2 hs'.2)

/-- The velocity of a member of a smooth family, from the derivative of the family. -/
theorem deriv_eq_fderiv {F : ℝ → SingularLongKnot k}
    (hF : ContDiff ℝ ∞ fun p : ℝ × ℝ => (F p.1).toFun p.2) (u t : ℝ) :
    deriv (F u).toFun t = fderiv ℝ (fun p : ℝ × ℝ => (F p.1).toFun p.2) (u, t) (0, 1) :=
  HasDerivAt.deriv ((hF.differentiable (by simp) (u, t)).hasFDerivAt.comp_hasDerivAt t
    ((hasDerivAt_const t u).prodMk (hasDerivAt_id t)))

/-- Near a parameter a smooth family of singular long knots has no double point with both of its
parameters there. -/
theorem eventually_eq_of_apply_eq {F : ℝ → SingularLongKnot k}
    (hF : ContDiff ℝ ∞ fun p : ℝ × ℝ => (F p.1).toFun p.2) (a c : ℝ) :
    ∃ U ∈ 𝓝 (a, c), ∀ u s t, (u, s) ∈ U → (u, t) ∈ U →
      (F u).toFun s = (F u).toFun t → s = t := by
  have hd := (hF.contDiffAt (x := (a, c))).hasStrictFDerivAt (by simp)
  obtain ⟨U, hU, hinj⟩ := SelfLinkingOrder.exists_injOn_of_hasStrictFDerivAt
    ((hasStrictFDerivAt_fst (𝕜 := ℝ) (p := (a, c))).prodMk hd) (by
      rw [injective_iff_map_eq_zero]
      rintro ⟨x, y⟩ h
      obtain ⟨rfl, h⟩ := Prod.ext_iff.1 h
      have h' : y • deriv (F a).toFun c = 0 := by
        rw [deriv_eq_fderiv hF, ← map_smul]
        simpa using h
      rw [(smul_eq_zero.1 h').resolve_right ((F a).deriv_ne_zero' c)]
      rfl)
  exact ⟨U, hU, fun u s t hs ht h => congrArg Prod.snd (hinj hs ht (Prod.ext rfl h))⟩

/-- Near a transversal double point a smooth family of singular long knots has at most one double
point. -/
theorem eventually_eq_of_transversal {F : ℝ → SingularLongKnot k}
    (hF : ContDiff ℝ ∞ fun p : ℝ × ℝ => (F p.1).toFun p.2) {a c d : ℝ}
    (h : LinearIndependent ℝ ![deriv (F a).toFun c, deriv (F a).toFun d]) :
    ∃ U ∈ 𝓝 (a, c, d), ∀ u s t s' t', (u, s, t) ∈ U → (u, s', t') ∈ U →
      (F u).toFun s = (F u).toFun t → (F u).toFun s' = (F u).toFun t' → s = s' := by
  let L₁ : ℝ × ℝ × ℝ →L[ℝ] ℝ × ℝ := (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))
  let L₂ : ℝ × ℝ × ℝ →L[ℝ] ℝ × ℝ := (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod
    ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))
  have h₁ := ((hF.contDiffAt (x := L₁ (a, c, d))).hasStrictFDerivAt (by simp)).comp (a, c, d)
    L₁.hasStrictFDerivAt
  have h₂ := ((hF.contDiffAt (x := L₂ (a, c, d))).hasStrictFDerivAt (by simp)).comp (a, c, d)
    L₂.hasStrictFDerivAt
  obtain ⟨U, hU, hinj⟩ := SelfLinkingOrder.exists_injOn_of_hasStrictFDerivAt
    ((hasStrictFDerivAt_fst (𝕜 := ℝ) (p := (a, c, d))).prodMk (h₁.sub h₂)) (by
      rw [injective_iff_map_eq_zero]
      rintro ⟨x, y, z⟩ h'
      obtain ⟨rfl, h'⟩ := Prod.ext_iff.1 h'
      have e : y • deriv (F a).toFun c + (-z) • deriv (F a).toFun d = 0 := by
        rw [deriv_eq_fderiv hF, deriv_eq_fderiv hF, neg_smul, ← map_smul, ← map_smul,
          ← sub_eq_add_neg]
        simpa [L₁, L₂] using h'
      obtain ⟨rfl, hz⟩ := LinearIndependent.pair_iff.1 h _ _ e
      rw [neg_eq_zero.1 hz]
      rfl)
  exact ⟨U, hU, fun u s t s' t' hs hs' e e' =>
    congrArg (fun p => p.2.1) (hinj hs hs' (Prod.ext rfl
      ((sub_eq_zero.2 e).trans (sub_eq_zero.2 e').symm)))⟩

/-- In a smooth family of singular long knots with a common compact support the parameters over the
double points move continuously. -/
theorem continuous_branch {F : ℝ → SingularLongKnot k}
    (hF : ContDiff ℝ ∞ fun p : ℝ × ℝ => (F p.1).toFun p.2)
    (hR : ∃ R : ℝ, ∀ u t, R ≤ |t| → (F u).toFun t = LongKnot.line t) (j : Fin k) (b : Bool) :
    Continuous fun u => (F u).branch j b := by
  rw [continuous_iff_ultrafilter]
  intro a g hg
  obtain ⟨M, hM⟩ := exists_abs_branch_le hF hR a
  have hlim (j : Fin k) (b : Bool) : ∃ β, Tendsto (fun u => (F u).branch j b) g (𝓝 β) := by
    obtain ⟨β, -, hβ⟩ := (isCompact_Icc (a := -M) (b := M)).ultrafilter_le_nhds
      (g.map fun u => (F u).branch j b) (by
        rw [le_principal_iff, Ultrafilter.mem_coe, Ultrafilter.mem_map]
        filter_upwards [hg (Icc_mem_nhds (sub_one_lt a) (lt_add_one a))] with u hu
        exact abs_le.1 (hM u hu j b))
    exact ⟨β, hβ⟩
  choose β hβ using hlim
  have hid : Tendsto (fun u : ℝ => u) g (𝓝 a) := hg
  -- the limits of the two parameters over a double point have the same image
  have h₁ (j : Fin k) : (F a).toFun (β j true) = (F a).toFun (β j false) := by
    have ht (b : Bool) := (hF.continuous.tendsto (a, β j b)).comp (hid.prodMk_nhds (hβ j b))
    exact tendsto_nhds_unique (ht true) ((ht false).congr fun u => (apply_branch (F u) j).symm)
  -- they are different
  have h₂ (j : Fin k) : β j true ≠ β j false := fun e => by
    obtain ⟨U, hU, hinj⟩ := eventually_eq_of_apply_eq hF a (β j true)
    obtain ⟨u, hu, hu'⟩ := (((hid.prodMk_nhds (hβ j true)).eventually hU).and
      ((hid.prodMk_nhds (e ▸ hβ j false)).eventually hU)).exists
    exact ((F u).branch_lt' j).ne (hinj u _ _ hu hu' (apply_branch (F u) j))
  -- so they lie over a double point of the limit, in the same order
  have h₃ (j : Fin k) : ∃ i, ∀ b, β j b = (F a).branch i b := by
    have hle : β j true ≤ β j false :=
      le_of_tendsto_of_tendsto' (hβ j true) (hβ j false) fun u => ((F u).branch_lt' j).le
    obtain ⟨i, b, hi, hi'⟩ := (((F a).eq_iff' _ _).1 (h₁ j)).resolve_left (h₂ j)
    cases b
    · rw [hi, hi'] at hle
      exact absurd hle (not_le.2 ((F a).branch_lt' i))
    · exact ⟨i, fun b => by cases b <;> assumption⟩
  choose π hπ using h₃
  -- different double points have different limits
  have hinj : Function.Injective π := fun i j hij => by
    by_contra hne
    obtain ⟨U, hU, h⟩ := eventually_eq_of_transversal hF ((F a).transversal' (π i))
    have hi := hid.prodMk_nhds ((hβ i true).prodMk_nhds (hβ i false))
    have hj := hid.prodMk_nhds ((hβ j true).prodMk_nhds (hβ j false))
    rw [hπ, hπ] at hi hj
    rw [← hij] at hj
    obtain ⟨u, hu, hu'⟩ := ((hi.eventually hU).and (hj.eventually hU)).exists
    exact hne ((F u).branch_injective' _ _ _ _
      (h u _ _ _ _ hu hu' (apply_branch (F u) i) (apply_branch (F u) j))).1
  have hmono : StrictMono π := by
    refine Monotone.strictMono_of_injective (fun i j hij => ?_) hinj
    rw [← (F a).branch_strictMono'.le_iff_le, ← hπ, ← hπ]
    exact le_of_tendsto_of_tendsto' (hβ i true) (hβ j true)
      fun u => (F u).branch_strictMono'.monotone hij
  rw [← le_antisymm (hmono.apply_le (x := j)) hmono.le_apply, ← hπ, le_antisymm
    (hmono.apply_le (x := j)) hmono.le_apply]
  exact hβ j b

/-- Isotopic singular long knots have the same chord diagram: the parameters over their double
points are met in the same order. -/
theorem SingularIsotopic.branch_lt_iff {K K' : SingularLongKnot k} (h : SingularIsotopic K K')
    (i j : Fin k) (b c : Bool) : K.branch i b < K.branch j c ↔ K'.branch i b < K'.branch j c := by
  obtain ⟨F, hF, hR, rfl, rfl⟩ := h
  by_cases he : i = j ∧ b = c
  · obtain ⟨rfl, rfl⟩ := he
    simp
  have hne (u : ℝ) : (F u).branch j c - (F u).branch i b ≠ 0 := fun h =>
    he ((F u).branch_injective' _ _ _ _ (sub_eq_zero.1 h).symm)
  have hc : Continuous fun u => (F u).branch j c - (F u).branch i b :=
    (continuous_branch hF hR j c).sub (continuous_branch hF hR i b)
  rw [← sub_pos, ← sub_pos (b := (F 1).branch i b)]
  constructor <;> intro h <;> by_contra h'
  · obtain ⟨u, hu⟩ := mem_range_of_exists_le_of_exists_ge hc ⟨1, not_lt.1 h'⟩ ⟨0, h.le⟩
    exact hne u hu
  · obtain ⟨u, hu⟩ := mem_range_of_exists_le_of_exists_ge hc ⟨0, not_lt.1 h'⟩ ⟨1, h.le⟩
    exact hne u hu

end Published.LongKnot
