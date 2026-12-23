import Canon.Lemmas.TangleGeneral.AxisFamily
import Canon.TangleGeneral.Higher.Proofs.Birth.StandardBoxes.PathNatural

/-!
# The second derivatives of profiles over windows

Over a compact span of the axis, moving continuously, the size of the second derivative of smooth
profiles has a continuous greatest value.  It bounds that of every blend of two profiles, and for
windows and profiles natural in the simplices it is a natural function.  So the moves of framings
have a natural bound of their second derivatives where their axes are in the windows.

## Main definitions

* `TangleGeneral.Higher.secondBound`: the greatest size over a moving span.
* `TangleGeneral.Higher.windowSecondBound`: **the natural bound of two profiles over windows.**

## Main results

* `TangleGeneral.Higher.abs_deriv_deriv_blend_le_windowSecondBound`: **it bounds their blends.**
-/

open CategoryTheory Opposite Set HigherBord
open scoped ContDiff

noncomputable section

-- The second derivative is valued in a space of linear maps, as in Mathlib's default.
set_option maxSynthPendingDepth 3

namespace TangleGeneral.Higher

section Span

variable {l : ℕ} {P : ℝ × (Fin (l + 1) → ℝ) → ℝ}

/-- The second derivative of smooth profiles is continuous in point and parameter. -/
theorem continuous_deriv_deriv_profile (hP : ContDiff ℝ ∞ P) :
    Continuous fun z : ℝ × (Fin (l + 1) → ℝ) ↦ deriv (deriv fun X ↦ P (X, z.2)) z.1 := by
  have hF : ContDiff ℝ ∞ fun q : (Fin 1 → ℝ) × (Fin (l + 1) → ℝ) ↦ P (q.1 0, q.2) :=
    hP.comp (((contDiff_apply ℝ ℝ (0 : Fin 1)).comp contDiff_fst).prodMk contDiff_snd)
  have h : ContDiff ℝ ∞ fun z : ℝ × (Fin (l + 1) → ℝ) ↦
      iteratedDeriv 2 (fun X ↦ P (X, z.2)) z.1 := by
    refine contDiffOn_univ.1 ((contDiffOn_iteratedDeriv_axisRestriction (p := (0 : Fin 1))
      isOpen_univ hF.contDiffOn 2).congr_mono (fun z _ ↦ ?_) fun z _ ↦ mem_univ _)
    exact congrArg (fun f : ℝ → ℝ ↦ iteratedDeriv 2 f z.1)
      (funext fun X ↦ by simp [CobordismGeneral.axisRestriction])
  simpa [iteratedDeriv_succ, iteratedDeriv_one] using h.continuous

/-- **The greatest size of the second derivative** over a moving span. -/
def secondBound (hP : ContDiff ℝ ∞ P) (a b : C(ExtSimplex l, ℝ)) : C(ExtSimplex l, ℝ) :=
  ⟨fun s ↦ sSup ((fun θ : ℝ ↦
      |deriv (deriv fun X ↦ P (X, s.1)) ((1 - θ) * a s + θ * b s)|) '' Icc 0 1),
    isCompact_Icc.continuous_sSup (show Continuous fun q : ExtSimplex l × ℝ ↦
        |deriv (deriv fun X ↦ P (X, q.1.1)) ((1 - q.2) * a q.1 + q.2 * b q.1)| by
      have hz : Continuous fun q : ExtSimplex l × ℝ ↦
          ((1 - q.2) * a q.1 + q.2 * b q.1, (q.1.1 : Fin (l + 1) → ℝ)) :=
        .prodMk (by fun_prop) (continuous_subtype_val.comp continuous_fst)
      exact ((continuous_deriv_deriv_profile hP).comp hz).abs)⟩

/-- **It bounds the second derivatives** over the span. -/
theorem abs_deriv_deriv_le_secondBound (hP : ContDiff ℝ ∞ P) {a b : C(ExtSimplex l, ℝ)}
    {s : ExtSimplex l} {Y : ℝ} (hY : Y ∈ Icc (a s) (b s)) :
    |deriv (deriv fun X ↦ P (X, s.1)) Y| ≤ secondBound hP a b s := by
  have h : Y ∈ segment ℝ (a s) (b s) := segment_eq_Icc (hY.1.trans hY.2) ▸ hY
  rw [segment_eq_image] at h
  obtain ⟨θ, hθ, rfl⟩ := h
  have hc : Continuous fun θ : ℝ ↦
      |deriv (deriv fun X ↦ P (X, s.1)) ((1 - θ) * a s + θ * b s)| := by
    have hz : Continuous fun θ : ℝ ↦
        ((1 - θ) * a s + θ * b s, (s.1 : Fin (l + 1) → ℝ)) := by fun_prop
    exact ((continuous_deriv_deriv_profile hP).comp hz).abs
  exact le_csSup (isCompact_Icc.image hc).bddAbove
    ⟨θ, hθ, by simp only [smul_eq_mul]⟩

end Span

variable {k n : ℕ} {X : SSet.{0}} {S : SimplexData X}
  {P₀ P₁ : ∀ {L}, S.Data L → ℝ × (Fin (L.unop.len + 1) → ℝ) → ℝ}
  (W : ∀ {L}, S.Data L → AxisWindow (ExtSimplex L.unop.len))
  (hWc : ∀ {L} {D D' : S.Data L}, S.toSimplex D = S.toSimplex D' → W D = W D')
  (hWn : ∀ {L L'} (f : L ⟶ L') (D : S.Data L),
    W (S.comap f D) = (W D).comap (simplexParameter f))
  (h₀ : ∀ {L} (D : S.Data L), ContDiff ℝ ∞ (P₀ D)) (h₁ : ∀ {L} (D : S.Data L), ContDiff ℝ ∞ (P₁ D))
  (hc : ∀ {L} {D D' : S.Data L}, S.toSimplex D = S.toSimplex D' →
    ∀ (s : ExtSimplex L.unop.len) Y, P₀ D (Y, s.1) = P₀ D' (Y, s.1) ∧
      P₁ D (Y, s.1) = P₁ D' (Y, s.1))
  (hn : ∀ {L L'} (f : L ⟶ L') (D : S.Data L) (s : ExtSimplex L'.unop.len) Y,
    P₀ (S.comap f D) (Y, s.1) = P₀ D (Y, (ExtSimplex.map f.unop.toOrderHom s).1) ∧
      P₁ (S.comap f D) (Y, s.1) = P₁ D (Y, (ExtSimplex.map f.unop.toOrderHom s).1))

/-- **The natural bound of the second derivatives of two profiles over windows.** -/
def windowSecondBound : NaturalFunction X :=
  NaturalFunction.ofData S
    (fun D ↦ secondBound (h₀ D) (W D).left (W D).right ⊔ secondBound (h₁ D) (W D).left (W D).right)
    (fun {L} {D D'} h ↦ ContinuousMap.ext fun s ↦ by
      simp only [ContinuousMap.sup_apply, secondBound, ContinuousMap.coe_mk, hWc h,
        fun Y ↦ (hc h s Y).1, fun Y ↦ (hc h s Y).2])
    fun f D ↦ ContinuousMap.ext fun s ↦ by
      simp only [ContinuousMap.sup_apply, ContinuousMap.comp_apply, secondBound,
        ContinuousMap.coe_mk, hWn, AxisWindow.comap, simplexParameter]
      rw [funext fun Y ↦ (hn f D s Y).1, funext fun Y ↦ (hn f D s Y).2]

/-- **It bounds the second derivatives of blends** where the axis is in the window. -/
theorem abs_deriv_deriv_blend_le_windowSecondBound {L : SimplexCategoryᵒᵖ} (D : S.Data L)
    (s : ExtSimplex L.unop.len) {θ Y : ℝ} (hθ : θ ∈ Icc (0 : ℝ) 1)
    (hY : Y ∈ Icc ((W D).left s) ((W D).right s)) :
    |deriv (deriv fun Z ↦ (1 - θ) * P₀ D (Z, s.1) + θ * P₁ D (Z, s.1)) Y| ≤
      (windowSecondBound W hWc hWn h₀ h₁ hc hn).value (S.toSimplex D) s := by
  have hs : ∀ {Q : ℝ × (Fin (L.unop.len + 1) → ℝ) → ℝ}, ContDiff ℝ ∞ Q →
      ContDiff ℝ 2 fun Z ↦ Q (Z, s.1) := fun hQ ↦
    (hQ.comp (contDiff_id.prodMk contDiff_const)).of_le (WithTop.coe_le_coe.2 le_top)
  have e : deriv (deriv fun Z ↦ (1 - θ) * P₀ D (Z, s.1) + θ * P₁ D (Z, s.1)) Y =
      (1 - θ) * deriv (deriv fun Z ↦ P₀ D (Z, s.1)) Y +
        θ * deriv (deriv fun Z ↦ P₁ D (Z, s.1)) Y := by
    have e₂ : ∀ f : ℝ → ℝ, deriv (deriv f) = iteratedDeriv 2 f := fun f ↦ by
      rw [iteratedDeriv_succ, iteratedDeriv_one]
    simp only [e₂]
    rw [iteratedDeriv_fun_add (contDiff_const.mul (hs (h₀ D))).contDiffAt
      (contDiff_const.mul (hs (h₁ D))).contDiffAt, iteratedDeriv_const_mul_field,
      iteratedDeriv_const_mul_field]
  set M := (windowSecondBound W hWc hWn h₀ h₁ hc hn).value (S.toSimplex D) s with hM
  have hv : M = max (secondBound (h₀ D) (W D).left (W D).right s)
      (secondBound (h₁ D) (W D).left (W D).right s) := by
    rw [hM]
    have h := S.toSimplex_choose (S.toSimplex D)
    simp only [windowSecondBound, NaturalFunction.ofData, ContinuousMap.sup_apply, secondBound,
      ContinuousMap.coe_mk, hWc h, fun Y ↦ (hc h s Y).1, fun Y ↦ (hc h s Y).2]
  have hM₀ : |deriv (deriv fun Z ↦ P₀ D (Z, s.1)) Y| ≤ M :=
    (abs_deriv_deriv_le_secondBound (h₀ D) hY).trans ((le_max_left _ _).trans hv.ge)
  have hM₁ : |deriv (deriv fun Z ↦ P₁ D (Z, s.1)) Y| ≤ M :=
    (abs_deriv_deriv_le_secondBound (h₁ D) hY).trans ((le_max_right _ _).trans hv.ge)
  rw [e]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.2 hθ.2), abs_of_nonneg hθ.1]
  nlinarith [mul_le_mul_of_nonneg_left hM₀ (sub_nonneg.2 hθ.2),
    mul_le_mul_of_nonneg_left hM₁ hθ.1]

end TangleGeneral.Higher
