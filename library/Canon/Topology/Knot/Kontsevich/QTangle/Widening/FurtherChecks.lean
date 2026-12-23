import Canon.Topology.Knot.Kontsevich.QTangle

namespace QTangleFurtherChecks

open Set Function
open scoped ContDiff

/-- The straight-line interpolation between the identity and a map `f` of the kind that
`TangleDiagram.Equivalent` asks for (continuous, with each `f(·, t)` strictly increasing and onto)
stays of that kind: for `s ∈ [0, 1]` and every `t`, `x ↦ (1 - s) x + s f(x, t)` is strictly
increasing and onto `ℝ`.
Catalogue: qt-def-equivalence-of-tangle-diagrams. -/
theorem interpolation_strictMono_surjective (f : ℝ × ℝ → ℝ) (hf : Continuous f)
    (hmono : ∀ t, StrictMono fun x => f (x, t)) (hsurj : ∀ t, Surjective fun x => f (x, t)) :
    ∀ s ∈ Icc (0 : ℝ) 1, ∀ t,
      StrictMono (fun x => (1 - s) * x + s * f (x, t)) ∧
        Surjective (fun x => (1 - s) * x + s * f (x, t)) := by
  intro s hs t
  obtain ⟨hs0, hs1⟩ := hs
  have hmono' : StrictMono (fun x => (1 - s) * x + s * f (x, t)) := by
    intro x y hxy
    have hf' : f (x, t) < f (y, t) := hmono t hxy
    rcases lt_or_eq_of_le hs1 with h | h
    · have h1 : (1 - s) * x < (1 - s) * y := mul_lt_mul_of_pos_left hxy (by linarith)
      have h2 : s * f (x, t) ≤ s * f (y, t) := mul_le_mul_of_nonneg_left hf'.le hs0
      exact add_lt_add_of_lt_of_le h1 h2
    · subst h
      simpa using hf'
  refine ⟨hmono', fun y => ?_⟩
  have hc : Continuous (fun x => (1 - s) * x + s * f (x, t)) := by fun_prop
  obtain ⟨a, ha⟩ := hsurj t y
  have ha' : f (a, t) = y := ha
  have hlo : (1 - s) * min a y + s * f (min a y, t) ≤ y := by
    have e1 : f (min a y, t) ≤ y := by
      have := (hmono t).monotone (min_le_left a y)
      rw [ha'] at this
      exact this
    have e2 : (1 - s) * min a y ≤ (1 - s) * y :=
      mul_le_mul_of_nonneg_left (min_le_right a y) (by linarith)
    have e3 : s * f (min a y, t) ≤ s * y := mul_le_mul_of_nonneg_left e1 hs0
    linarith
  have hhi : y ≤ (1 - s) * max a y + s * f (max a y, t) := by
    have e1 : y ≤ f (max a y, t) := by
      have := (hmono t).monotone (le_max_left a y)
      rw [ha'] at this
      exact this
    have e2 : (1 - s) * y ≤ (1 - s) * max a y :=
      mul_le_mul_of_nonneg_left (le_max_right a y) (by linarith)
    have e3 : s * y ≤ s * f (max a y, t) := mul_le_mul_of_nonneg_left e1 hs0
    linarith
  exact intermediate_value_univ (min a y) (max a y) hc ⟨hlo, hhi⟩

/-- The interpolation lemma read on `TangleDiagram.Equivalent`: the horizontal map `f` of an
equivalence is joined to the identity by the segment `f_s = (1 - s) x + s f`, and every `f_s` has
positive `x`-derivative and is onto on each line, so the equivalence comes from an isotopy of the
plane keeping each horizontal line, followed by the rescaling `t ↦ b t`.
Catalogue: qt-def-equivalence-of-tangle-diagrams. -/
theorem TangleDiagram.Equivalent.exists_interpolation {X : TangleSkeleton}
    {D D' : TangleDiagram X} (h : D.Equivalent D') :
    ∃ (T T' : {T : Tangle X // T.IsInGeneralPosition}) (σ : X.Reparam) (f : ℝ × ℝ → ℝ) (b : ℝ),
      TangleDiagram.mk T = D ∧ TangleDiagram.mk T' = D' ∧ 0 < b ∧
        T'.1.height = b * T.1.height ∧ ContDiff ℝ ∞ f ∧
        (∀ p q, T'.1.projection (σ.toFun p) = (f (T.1.projection p), b * (T.1.projection p).2) ∧
          (T'.1.PassesOver (σ.toFun p) (σ.toFun q) ↔ T.1.PassesOver p q)) ∧
        ∀ s ∈ Icc (0 : ℝ) 1, ∀ t,
          (∀ x, 0 < deriv (fun x => (1 - s) * x + s * f (x, t)) x) ∧
            Surjective (fun x => (1 - s) * x + s * f (x, t)) := by
  obtain ⟨T, T', σ, f, b, hT, hT', hb, hh, hf, hd, hs, hp⟩ := h
  refine ⟨T, T', σ, f, b, hT, hT', hb, hh, hf, hp, fun s hs' t => ⟨fun x => ?_,
    (interpolation_strictMono_surjective f hf.continuous
      (fun t => strictMono_of_deriv_pos (hd · t)) hs s hs' t).2⟩⟩
  have hx : HasDerivAt (fun x => f (x, t)) (deriv (fun x => f (x, t)) x) x :=
    (((hf.comp (contDiff_id.prodMk contDiff_const)).differentiable (by simp)) x).hasDerivAt
  have h1 : HasDerivAt (fun x => (1 - s) * x + s * f (x, t))
      ((1 - s) * 1 + s * deriv (fun x => f (x, t)) x) x :=
    ((hasDerivAt_id x).const_mul (1 - s)).add (hx.const_mul s)
  rw [h1.deriv]
  rcases hs'.2.lt_or_eq with h | rfl
  · have := mul_nonneg hs'.1 (hd x t).le
    linarith
  · simpa using hd x t

end QTangleFurtherChecks
