/-
The points of a plumbed link on the arcs and the branches of crossings from them.
-/
import Canon.Trisection.Proofs.Evaluation.CrossingBranches
import Canon.Trisection.Proofs.Evaluation.DotRoots
import Canon.Trisection.Proofs.Evaluation.PlumbingCoords

/-!
# Crossings from the points on the arcs

When the squeeze is near its end every crossing of a plumbed link with circles of dots comes from
a point below on the first axis of a square together with a point above on its second axis, or
together with one of the two places of a circle over it.  The crossings are simple zeros of
equations in the coordinates, so each pair gives one branch.

## Main definitions

* `HandleCalculus.IsArcPoints`: the points of a plumbed link on the arcs.
* `HandleCalculus.IsArcPoints.pairEquation`, `HandleCalculus.IsArcPoints.dotEquation`.

## Main results

* `HandleCalculus.IsArcPoints.exists_pairBranch`, `HandleCalculus.IsArcPoints.exists_dotBranch`.
-/

noncomputable section

open Set Function Filter
open scoped ContDiff Topology Real

namespace HandleCalculus

/-- The points of a plumbed link below on the first axes of the unit squares and above on the
second ones, one parameter in the period for each, the link transversal to the axes there. -/
structure IsArcPoints {n : ℕ} (P : PlumbingCharts n) (M : Canon.Link) {A B : Type*}
    (pa : A → Fin M.numComponents × ℝ) (ha : A → Fin n)
    (pb : B → Fin M.numComponents × ℝ) (hb : B → Fin n) : Prop where
  isPlumbed : IsPlumbed P M
  mem_below : ∀ a, M.curve (pa a).1 (pa a).2 ∈ P.alphaArc (ha a)
  mem_above : ∀ b, M.curve (pb b).1 (pb b).2 ∈ P.betaArc (hb b)
  exists_below : ∀ j t i, M.curve j t ∈ P.alphaArc i →
    ∃ a, (pa a).1 = j ∧ ∃ z : ℤ, t = (pa a).2 + z
  exists_above : ∀ j t i, M.curve j t ∈ P.betaArc i →
    ∃ b, (pb b).1 = j ∧ ∃ z : ℤ, t = (pb b).2 + z
  mem_Ico : ∀ x, (Sum.elim pa pb x).2 ∈ Ico (0 : ℝ) 1
  injective : Injective (Sum.elim pa pb)
  transverse_below : ∀ a,
    (deriv (fun t => P.coord (ha a) (M.curve (pa a).1 t)) (pa a).2).2 ≠ 0
  transverse_above : ∀ b,
    (deriv (fun t => P.coord (hb b) (M.curve (pb b).1 t)) (pb b).2).1 ≠ 0

/-- The derivative of a map with a first real argument in the others, from a model of it. -/
theorem fderiv_apply_zero_prod {G : ℝ × ℝ × ℝ → ℝ × ℝ} {p₀ : ℝ × ℝ}
    (hG : DifferentiableAt ℝ G (0, p₀)) {H : ℝ × ℝ → ℝ × ℝ} {H' : ℝ × ℝ →L[ℝ] ℝ × ℝ}
    (hH : HasFDerivAt H H' p₀) (he : ∀ v, G (0, v) = H v) (v : ℝ × ℝ) :
    fderiv ℝ G (0, p₀) (0, v) = H' v := by
  have h1 : HasFDerivAt (fun w : ℝ × ℝ => ((0 : ℝ), w)) (ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ)) p₀ :=
    (ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ)).hasFDerivAt
  have h2 := (hG.hasFDerivAt.comp p₀ h1).congr_of_eventuallyEq
    (Eventually.of_forall fun w => (he w).symm)
  exact DFunLike.congr_fun (h2.unique hH) v

/-- The slope of the offset of a circle is positive where the cosine is, at offsets below one. -/
theorem exists_hasDerivAt_dotOffset {t : ℝ} (h : |dotOffset (2 * π * t)| < 1) :
    ∃ d, HasDerivAt (fun s => dotOffset (2 * π * s)) (Real.cos (2 * π * t) * d) t ∧ 0 < d := by
  have hθ : HasDerivAt (fun s => 2 * π * s) (2 * π) t := by
    simpa using (hasDerivAt_id t).const_mul (2 * π)
  refine ⟨(6 * Real.cos (2 * π * t) ^ 2 - 3) * (2 * π), ?_, ?_⟩
  · refine (hθ.sin.mul (((hθ.cos.pow 2).const_mul 2).const_add 1)).congr_deriv ?_
    simp
    linear_combination (-(8 * π * Real.cos (2 * π * t))) * Real.sin_sq_add_cos_sq (2 * π * t)
  · have hs := abs_sin_lt_of_abs_dotOffset_lt h
    refine mul_pos ?_ Real.two_pi_pos
    rw [Real.cos_sq']
    nlinarith [sq_abs (Real.sin (2 * π * t)), abs_nonneg (Real.sin (2 * π * t))]

namespace IsArcPoints

variable {n : ℕ} {P : PlumbingCharts n} {M : Canon.Link} {A B : Type*}
  {pa : A → Fin M.numComponents × ℝ} {ha : A → Fin n}
  {pb : B → Fin M.numComponents × ℝ} {hb : B → Fin n}

variable (P M pa ha) in
/-- The coordinates near a point below. -/
def belowCoord (a : A) (t : ℝ) : ℝ × ℝ := P.coord (ha a) (M.curve (pa a).1 t)

variable (P M pb hb) in
/-- The coordinates near a point above. -/
def aboveCoord (b : B) (s : ℝ) : ℝ × ℝ := P.coord (hb b) (M.curve (pb b).1 s)

variable (P M pa ha pb hb) in
/-- The equations of a crossing of a strand below with one above, at the rest `e` of the squeeze. -/
def pairEquation (a : A) (b : B) (w : ℝ × ℝ × ℝ) : ℝ × ℝ :=
  ((belowCoord P M pa ha a w.2.1).2 - w.1 * (aboveCoord P M pb hb b w.2.2).2,
    (aboveCoord P M pb hb b w.2.2).1 - w.1 * (belowCoord P M pa ha a w.2.1).1)

variable (P M pa ha) in
/-- The equations of a crossing of a strand below with a circle of a dot. -/
def dotEquation (a : A) (w : ℝ × ℝ × ℝ) : ℝ × ℝ :=
  ((belowCoord P M pa ha a w.2.1).2 - (dotShape (1 - w.1) w.2.2).2,
    (belowCoord P M pa ha a w.2.1).1 - dotOffset (2 * π * w.2.2))

variable (h : IsArcPoints P M pa ha pb hb)
include h

/-- A point below is over its square, below the level, on the first axis inside. -/
theorem below_spec (a : A) : M.curve (pa a).1 (pa a).2 ∈ P.over (ha a) 2 ∧
    M.curve (pa a).1 (pa a).2 2 < P.level (ha a) ∧ (belowCoord P M pa ha a (pa a).2).2 = 0 ∧
      |(belowCoord P M pa ha a (pa a).2).1| < 1 := by
  obtain ⟨h1, h2, h3⟩ := h.mem_below a
  have h2' : M.curve (pa a).1 (pa a).2 ∈ P.over (ha a) 2 :=
    image_mono (prod_mono (Icc_subset_Icc (by norm_num) one_le_two)
      (Icc_subset_Icc (by norm_num) one_le_two)) h1
  exact ⟨h2', h3, h2, h.isPlumbed.below_strip _ _ _ h2' h3 (by rw [h2, abs_zero]; norm_num)⟩

/-- A point above is over its square, above the level, on the second axis inside. -/
theorem above_spec (b : B) : M.curve (pb b).1 (pb b).2 ∈ P.over (hb b) 2 ∧
    P.level (hb b) < M.curve (pb b).1 (pb b).2 2 ∧ (aboveCoord P M pb hb b (pb b).2).1 = 0 ∧
      |(aboveCoord P M pb hb b (pb b).2).2| < 1 := by
  obtain ⟨h1, h2, h3⟩ := h.mem_above b
  have h2' : M.curve (pb b).1 (pb b).2 ∈ P.over (hb b) 2 :=
    image_mono (prod_mono (Icc_subset_Icc (by norm_num) one_le_two)
      (Icc_subset_Icc (by norm_num) one_le_two)) h1
  exact ⟨h2', h3, h2, h.isPlumbed.above_strip _ _ _ h2' h3 (by rw [h2, abs_zero]; norm_num)⟩

/-- A point below and a point above give one branch of crossings. -/
theorem exists_pairBranch (a : A) (b : B) :
    ∃ φ : ℝ → ℝ × ℝ, φ 0 = ((pa a).2, (pb b).2) ∧ Tendsto φ (𝓝 0) (𝓝 ((pa a).2, (pb b).2)) ∧
      (∀ᶠ e in 𝓝 0, pairEquation P M pa ha pb hb a b (e, φ e) = 0) ∧
      ∀ᶠ w in 𝓝 (0, (pa a).2, (pb b).2),
        pairEquation P M pa ha pb hb a b w = 0 → φ w.1 = w.2 := by
  obtain ⟨ha1, -, ha3, -⟩ := h.below_spec a
  obtain ⟨hb1, -, hb3, -⟩ := h.above_spec b
  have cA : ContDiffAt ℝ ∞ (belowCoord P M pa ha a) (pa a).2 := IsPlumbed.contDiffAt_coord ha1
  have cB : ContDiffAt ℝ ∞ (aboveCoord P M pb hb b) (pb b).2 := IsPlumbed.contDiffAt_coord hb1
  have cA' : ContDiffAt ℝ ∞ (fun w : ℝ × ℝ × ℝ => belowCoord P M pa ha a w.2.1)
      (0, (pa a).2, (pb b).2) :=
    ContDiffAt.comp (g := belowCoord P M pa ha a) (f := fun w : ℝ × ℝ × ℝ => w.2.1) _ cA
      (contDiff_fst.comp contDiff_snd).contDiffAt
  have cB' : ContDiffAt ℝ ∞ (fun w : ℝ × ℝ × ℝ => aboveCoord P M pb hb b w.2.2)
      (0, (pa a).2, (pb b).2) :=
    ContDiffAt.comp (g := aboveCoord P M pb hb b) (f := fun w : ℝ × ℝ × ℝ => w.2.2) _ cB
      (contDiff_snd.comp contDiff_snd).contDiffAt
  have hG : ContDiffAt ℝ ∞ (pairEquation P M pa ha pb hb a b) (0, (pa a).2, (pb b).2) :=
    (cA'.snd.sub (contDiffAt_fst.mul cB'.snd)).prodMk (cB'.fst.sub (contDiffAt_fst.mul cA'.fst))
  refine exists_branch hG (by simp [pairEquation, ha3, hb3]) fun v hv => ?_
  have hA := HasFDerivAt.comp (g := belowCoord P M pa ha a) (f := fun w : ℝ × ℝ => w.1)
    ((pa a).2, (pb b).2) (cA.differentiableAt (by simp)).hasDerivAt.hasFDerivAt hasFDerivAt_fst
  have hB := HasFDerivAt.comp (g := aboveCoord P M pb hb b) (f := fun w : ℝ × ℝ => w.2)
    ((pa a).2, (pb b).2) (cB.differentiableAt (by simp)).hasDerivAt.hasFDerivAt hasFDerivAt_snd
  have hH : HasFDerivAt
      (fun w : ℝ × ℝ => ((belowCoord P M pa ha a w.1).2, (aboveCoord P M pb hb b w.2).1)) _
      ((pa a).2, (pb b).2) := hA.snd.prodMk hB.fst
  rw [fderiv_apply_zero_prod (hG.differentiableAt (by simp)) hH
    (fun w => by simp [pairEquation])] at hv
  simp at hv
  exact Prod.ext (hv.1.resolve_right (h.transverse_below a))
    (hv.2.resolve_right (h.transverse_above b))

/-- A point below and a place of a circle at its offset give one branch of crossings. -/
theorem exists_dotBranch (a : A) {θ : ℝ}
    (hθ : dotOffset (2 * π * θ) = (belowCoord P M pa ha a (pa a).2).1) :
    ∃ φ : ℝ → ℝ × ℝ, φ 0 = ((pa a).2, θ) ∧ Tendsto φ (𝓝 0) (𝓝 ((pa a).2, θ)) ∧
      (∀ᶠ e in 𝓝 0, dotEquation P M pa ha a (e, φ e) = 0) ∧
      ∀ᶠ w in 𝓝 (0, (pa a).2, θ), dotEquation P M pa ha a w = 0 → φ w.1 = w.2 := by
  obtain ⟨ha1, -, ha3, ha4⟩ := h.below_spec a
  have cA : ContDiffAt ℝ ∞ (belowCoord P M pa ha a) (pa a).2 := IsPlumbed.contDiffAt_coord ha1
  have cA' : ContDiffAt ℝ ∞ (fun w : ℝ × ℝ × ℝ => belowCoord P M pa ha a w.2.1)
      (0, (pa a).2, θ) :=
    ContDiffAt.comp (g := belowCoord P M pa ha a) (f := fun w : ℝ × ℝ × ℝ => w.2.1) _ cA
      (contDiff_fst.comp contDiff_snd).contDiffAt
  have cD : ContDiff ℝ ∞ fun w : ℝ × ℝ × ℝ => dotShape (1 - w.1) w.2.2 :=
    contDiff_dotShape.comp ((contDiff_const.sub contDiff_fst).prodMk
      (contDiff_snd.comp contDiff_snd))
  have cO : ContDiff ℝ ∞ fun w : ℝ × ℝ × ℝ => dotOffset (2 * π * w.2.2) := by
    unfold dotOffset; fun_prop
  have hG : ContDiffAt ℝ ∞ (dotEquation P M pa ha a) (0, (pa a).2, θ) :=
    (cA'.snd.sub cD.contDiffAt.snd).prodMk (cA'.fst.sub cO.contDiffAt)
  refine exists_branch hG (by simp [dotEquation, dotShape, ha3, hθ]) fun v hv => ?_
  obtain ⟨d, hd, hd0⟩ := exists_hasDerivAt_dotOffset (t := θ) (hθ ▸ ha4)
  have hA := HasFDerivAt.comp (g := belowCoord P M pa ha a) (f := fun w : ℝ × ℝ => w.1)
    ((pa a).2, θ) (cA.differentiableAt (by simp)).hasDerivAt.hasFDerivAt hasFDerivAt_fst
  have hO := HasFDerivAt.comp (g := fun s : ℝ => dotOffset (2 * π * s))
    (f := fun w : ℝ × ℝ => w.2) ((pa a).2, θ) hd.hasFDerivAt hasFDerivAt_snd
  have hH : HasFDerivAt (fun w : ℝ × ℝ => ((belowCoord P M pa ha a w.1).2,
      (belowCoord P M pa ha a w.1).1 - dotOffset (2 * π * w.2))) _ ((pa a).2, θ) :=
    hA.snd.prodMk (hA.fst.sub hO)
  rw [fderiv_apply_zero_prod (hG.differentiableAt (by simp)) hH
    (fun w => by simp [dotEquation, dotShape])] at hv
  simp at hv
  have h1 : v.1 = 0 := hv.1.resolve_right (h.transverse_below a)
  have hc : Real.cos (2 * π * θ) ≠ 0 := fun hc => by
    have := half_lt_abs_cos_of_abs_dotOffset_lt (hθ ▸ ha4)
    rw [hc, abs_zero] at this
    linarith
  refine Prod.ext h1 ?_
  have h2 := hv.2
  simp [h1, hc, hd0.ne'] at h2
  exact h2

end IsArcPoints

end HandleCalculus
