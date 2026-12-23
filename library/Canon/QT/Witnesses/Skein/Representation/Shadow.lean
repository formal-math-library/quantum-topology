import Canon.Skein.Representation.Shadow
import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

noncomputable section

open CategoryTheory Bundle ArcMarkedSurface
open scoped Manifold

namespace QT.Witnesses.Skein.Representation.Shadow

/-- The punctured plane `ℂ*`. -/
abbrev Punctured : Type := {z : ℂ // z ≠ 0}

/-- The squaring map of `ℂ*`. -/
def sq (z : Punctured) : Punctured := ⟨z.1 ^ 2, pow_ne_zero 2 z.2⟩

theorem isCoveringMap_sq : IsCoveringMap sq := isCoveringMap_npow (𝕜 := ℂ) 2 (by norm_num)

/-- Negation on `ℂ*`, the deck transformation of `sq`. -/
def negP (z : Punctured) : Punctured := ⟨-z.1, neg_ne_zero.2 z.2⟩

theorem sq_negP (z : Punctured) : sq (negP z) = sq z := Subtype.ext (by simp [sq, negP])

theorem negP_ne (z : Punctured) : negP z ≠ z := fun h => z.2 (by
  have := congrArg Subtype.val h
  simp only [negP] at this
  linear_combination -this / 2)

/-- The principal square root on `ℂ*`. -/
def root (y : Punctured) : Punctured :=
  ⟨y.1 ^ ((2 : ℂ)⁻¹), by rw [Ne, Complex.cpow_eq_zero_iff]; exact fun h => y.2 h.1⟩

theorem sq_root (y : Punctured) : sq (root y) = y :=
  Subtype.ext (by simp [sq, root])

theorem eq_root_or (y e : Punctured) (he : sq e = y) : e = root y ∨ e = negP (root y) := by
  have h := congrArg Subtype.val (he.trans (sq_root y).symm)
  simp only [sq] at h
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 h with h | h
  · exact .inl (Subtype.ext h)
  · exact .inr (Subtype.ext h)

theorem negP_negP (z : Punctured) : negP (negP z) = z := Subtype.ext (by simp [negP])

/-- `negP` as a continuous map. -/
def negPMap : C(Punctured, Punctured) :=
  ⟨negP, (continuous_neg.comp continuous_subtype_val).subtype_mk _⟩

@[simp] theorem negPMap_apply (z : Punctured) : negPMap z = negP z := rfl

/-- The sign of a square root `e` of `y`: `+1` at the principal root, `-1` at the other. -/
def sgn (y e : Punctured) : ℤˣ := if e = root y then 1 else -1

theorem sgn_root (y : Punctured) : sgn y (root y) = 1 := if_pos rfl

theorem sgn_negP_root (y : Punctured) : sgn y (negP (root y)) = -1 := if_neg (negP_ne _)

theorem sgn_negP (y e : Punctured) (he : sq e = y) : sgn y (negP e) = -sgn y e := by
  rcases eq_root_or y e he with rfl | rfl
  · rw [sgn_root, sgn_negP_root]
  · rw [negP_negP, sgn_root, sgn_negP_root, neg_neg]

/-- Monodromy through `sq` commutes with the deck transformation `negP`. -/
theorem monodromy_negP {a b : Punctured} (δ : Path.Homotopic.Quotient a b) (e : sq ⁻¹' {a}) :
    (isCoveringMap_sq.monodromy δ ⟨negP e, (sq_negP e.1).trans e.2⟩ : Punctured) =
      negP (isCoveringMap_sq.monodromy δ e) := by
  obtain ⟨δ⟩ := δ
  change isCoveringMap_sq.liftPath δ (negP e) _ 1 = negP (isCoveringMap_sq.liftPath δ e _ 1)
  have h0 : δ 0 = sq e := δ.source.trans e.2.symm
  have key : negPMap.comp (isCoveringMap_sq.liftPath δ e h0) =
      isCoveringMap_sq.liftPath δ (negP e) (h0.trans (sq_negP e.1).symm) :=
    (isCoveringMap_sq.eq_liftPath_iff' _).2 ⟨funext fun t => by
      simpa [sq_negP] using congrFun (isCoveringMap_sq.liftPath_lifts δ e h0) t,
      by simp [isCoveringMap_sq.liftPath_zero]⟩
  exact (DFunLike.congr_fun key 1).symm

/-- The monodromy of a path read off an explicit lift. -/
theorem monodromy_eq_of_lift {a b : Punctured} (P : Path a b) (Γ : C(unitInterval, Punctured))
    (hΓ : sq ∘ Γ = P) (e : sq ⁻¹' {a}) (h0 : Γ 0 = e) :
    (isCoveringMap_sq.monodromy (Path.Homotopic.Quotient.mk P) e : Punctured) = Γ 1 := by
  change isCoveringMap_sq.liftPath P e _ 1 = Γ 1
  have key : Γ = isCoveringMap_sq.liftPath P e (P.source.trans e.2.symm) :=
    (isCoveringMap_sq.eq_liftPath_iff' _).2 ⟨hΓ, h0⟩
  exact (DFunLike.congr_fun key 1).symm

/-- A loop whose lift through `sq` ends at the other square root has sign `-1`. -/
theorem sgn_monodromy_of_lift {a : Punctured} (P : Path a a) (Γ : C(unitInterval, Punctured))
    (hΓ : sq ∘ Γ = P) (h1 : Γ 1 = negP (Γ 0)) :
    sgn a (isCoveringMap_sq.monodromy (Path.Homotopic.Quotient.mk P) ⟨root a, sq_root a⟩) = -1 := by
  have hsq : sq (Γ 0) = a := (congrFun hΓ 0).trans P.source
  rcases eq_root_or a _ hsq with h | h
  · rw [monodromy_eq_of_lift P Γ hΓ _ h, h1, h, sgn_negP_root]
  · rw [monodromy_eq_of_lift P (negPMap.comp Γ) (by
      funext t; simpa [sq_negP] using congrFun hΓ t) _ (by simp [h, negP_negP])]
    simp [h1, h, negP_negP, sgn_negP_root]

section Lift

open Complex
open scoped Real

/-- `cos θ • u + sin θ • u' = α e^{iθ} + β e^{-iθ}`, `α = (u - iu')/2`, `β = (u + iu')/2`. -/
theorem cos_smul_add_sin_smul (u u' : ℂ) (θ : ℝ) :
    Real.cos θ • u + Real.sin θ • u' =
      (u - I * u') / 2 * exp (θ * I) + (u + I * u') / 2 * exp (-(θ * I)) := by
  rw [← neg_mul, exp_mul_I, exp_mul_I, cos_neg, sin_neg, Complex.real_smul, Complex.real_smul,
    ofReal_cos, ofReal_sin]
  linear_combination (sin (θ : ℂ) * u') * I_sq

/-- An explicit square root of `α e^{2πist} + β e^{-2πist}` (`s = ±1`, `|β| < |α|`) along
`t ∈ ℝ`, changing sign from `t = 0` to `t = 1`. -/
theorem exists_sqrt_lift_aux (α β : ℂ) (s : ℝ) (hs : s = 1 ∨ s = -1) (h : ‖β‖ < ‖α‖) :
    ∃ L : ℝ → ℂ, Continuous L ∧
      (∀ t : ℝ, L t ^ 2 = α * exp (↑(2 * π * s * t) * I) + β * exp (-(↑(2 * π * s * t) * I))) ∧
      L 1 = -L 0 := by
  have hα : α ≠ 0 := by rintro rfl; simp at h; linarith [norm_nonneg β]
  set r := β / α
  have hr : ‖r‖ < 1 := by
    rw [norm_div, div_lt_one (norm_pos_iff.2 hα)]; exact h
  let z : ℝ → ℂ := fun t => 1 + r * exp (-(↑(4 * π * s * t) * I))
  have hz (t : ℝ) : 0 < (z t).re := by
    have h1 : ‖r * exp (-(↑(4 * π * s * t) * I))‖ = ‖r‖ := by
      rw [norm_mul, ← neg_mul, ← ofReal_neg, norm_exp_ofReal_mul_I, mul_one]
    have h2 := neg_abs_le (r * exp (-(↑(4 * π * s * t) * I))).re
    have h3 := abs_re_le_norm (r * exp (-(↑(4 * π * s * t) * I)))
    simp only [z, add_re, one_re]
    linarith
  refine ⟨fun t => α ^ ((2 : ℂ)⁻¹) * exp (↑(π * s * t) * I) * z t ^ ((2 : ℂ)⁻¹), ?_, ?_, ?_⟩
  · refine continuous_iff_continuousAt.2 fun t => ?_
    refine ContinuousAt.mul (by fun_prop) ?_
    exact (continuousAt_cpow_const (Or.inl (hz t))).comp (f := z) (by fun_prop)
  · intro t
    have hsq (w : ℂ) : (w ^ ((2 : ℂ)⁻¹)) ^ 2 = w := by
      simp
    rw [mul_pow, mul_pow, hsq, hsq, ← exp_nat_mul]
    have e1 : exp (↑(2 : ℕ) * (↑(π * s * t) * I)) = exp (↑(2 * π * s * t) * I) := by
      congr 1; push_cast; ring
    have e2 : exp (↑(2 * π * s * t) * I) * exp (-(↑(4 * π * s * t) * I)) =
        exp (-(↑(2 * π * s * t) * I)) := by
      rw [← exp_add]; congr 1; push_cast; ring
    rw [e1]
    simp only [z, r]
    rw [mul_add, mul_one, ← e2]
    field_simp
  · have hpi : exp (↑(π * s * 1) * I) = -1 := by
      rcases hs with rfl | rfl <;> push_cast
      · simp
      · simp
    have h4 : exp (-(↑(4 * π * s * 1) * I)) = exp (-(↑(4 * π * s * 0) * I)) := by
      rw [exp_eq_exp_iff_exists_int]
      rcases hs with rfl | rfl
      · exact ⟨-2, by push_cast; ring⟩
      · exact ⟨2, by push_cast; ring⟩
    simp only [z, hpi, h4]
    push_cast
    simp

/-- For `u, u'` linearly independent over `ℝ`, `|u - iu'| ≠ |u + iu'|`. -/
theorem norm_ne_of_linearIndependent (u u' : ℂ) (hu : LinearIndependent ℝ ![u, u']) :
    ‖(u - I * u') / 2‖ ≠ ‖(u + I * u') / 2‖ := by
  intro h
  have h2 : normSq ((u - I * u') / 2) = normSq ((u + I * u') / 2) := by
    rw [normSq_eq_norm_sq, normSq_eq_norm_sq, h]
  have hdet : u.re * u'.im - u.im * u'.re = 0 := by
    simp only [normSq_apply, div_re, div_im, sub_re, sub_im, add_re, add_im, mul_re, mul_im,
      I_re, I_im] at h2
    norm_num at h2
    nlinarith [h2]
  rw [LinearIndependent.pair_iff] at hu
  have key (a b : ℝ) (hab : a • u + b • u' = 0) (hne : a ≠ 0 ∨ b ≠ 0) : False := by
    obtain ⟨ha, hb⟩ := hu a b hab
    rcases hne with hne | hne <;> contradiction
  by_cases hb : u.im = 0 ∧ u'.im = 0
  · by_cases ha : u.re = 0 ∧ u'.re = 0
    · exact key 1 0 (by apply Complex.ext <;> simp [ha.1, hb.1]) (.inl one_ne_zero)
    · refine key u'.re (-u.re) (by apply Complex.ext <;> simp [hb.1, hb.2]; ring) ?_
      by_contra! hc; exact ha ⟨neg_eq_zero.1 hc.2, hc.1⟩
  · refine key u'.im (-u.im) (by
      apply Complex.ext <;> simp
      all_goals first | ring1 | linear_combination hdet) ?_
    by_contra! hc; exact hb ⟨neg_eq_zero.1 hc.2, hc.1⟩

/-- The fibre loop `t ↦ cos(2πt) u + sin(2πt) u'` has a continuous square root that changes sign
from `t = 0` to `t = 1`: it winds an odd number of times around `0`. -/
theorem exists_sqrt_lift (u u' : ℂ) (hu : LinearIndependent ℝ ![u, u']) :
    ∃ L : ℝ → ℂ, Continuous L ∧
      (∀ t : ℝ, L t ^ 2 = Real.cos (2 * π * t) • u + Real.sin (2 * π * t) • u') ∧
      L 1 = -L 0 := by
  rcases lt_or_gt_of_ne (norm_ne_of_linearIndependent u u' hu) with h | h
  · obtain ⟨L, hL, hsq, h1⟩ := exists_sqrt_lift_aux _ _ (-1) (.inr rfl) h
    refine ⟨L, hL, fun t => ?_, h1⟩
    rw [hsq, cos_smul_add_sin_smul, add_comm]
    congr 3 <;> push_cast <;> ring
  · obtain ⟨L, hL, hsq, h1⟩ := exists_sqrt_lift_aux _ _ 1 (.inl rfl) h
    refine ⟨L, hL, fun t => ?_, h1⟩
    rw [hsq, cos_smul_add_sin_smul]
    congr 3 <;> push_cast <;> ring

end Lift

section Cocycle

open scoped Real

/-- The fibre coordinate `Uℂ → ℂ*`, `(x, v) ↦ v`. -/
def fibreMap : C(TangentBundle.nonzero 𝓘(ℝ, ℂ) ℂ, Punctured) :=
  ⟨fun v => ⟨v.1.2, v.2⟩, ((continuous_snd.comp
    (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, ℂ)).continuous).comp
      continuous_subtype_val).subtype_mk _⟩

/-- The sign of a class of paths `γ : v ⟶ w` of `Uℂ`: `+1` if the lift of its fibre coordinate
through `z ↦ z²` from the principal root of `v` ends at the principal root of `w`, else `-1`. -/
def planeSign {x y : FundamentalGroupoid (TangentBundle.nonzero 𝓘(ℝ, ℂ) ℂ)} (γ : x ⟶ y) : ℤˣ :=
  sgn (fibreMap y.as)
    (isCoveringMap_sq.monodromy (γ.map fibreMap) ⟨root (fibreMap x.as), sq_root _⟩)

theorem planeSign_comp {x y z : FundamentalGroupoid (TangentBundle.nonzero 𝓘(ℝ, ℂ) ℂ)}
    (γ : x ⟶ y) (δ : y ⟶ z) : planeSign (γ ≫ δ) = planeSign γ * planeSign δ := by
  have hm : (γ ≫ δ).map fibreMap = (γ.map fibreMap).trans (δ.map fibreMap) :=
    (FundamentalGroupoid.map fibreMap).map_comp γ δ
  simp only [planeSign, hm, IsCoveringMap.monodromy_trans_apply]
  obtain ⟨e, he⟩ : ∃ e, isCoveringMap_sq.monodromy (γ.map fibreMap)
      ⟨root (fibreMap x.as), sq_root _⟩ = e := ⟨_, rfl⟩
  rw [he]
  rcases eq_root_or _ e.1 e.2 with h | h
  · obtain rfl : e = ⟨root _, sq_root _⟩ := Subtype.ext h
    rw [sgn_root, one_mul]
  · obtain rfl : e = ⟨negP (root _), (sq_negP _).trans (sq_root _)⟩ := Subtype.ext h
    rw [monodromy_negP _ ⟨root _, sq_root _⟩, sgn_negP _ _ (IsCoveringMap.monodromy _ _ _).2,
      sgn_negP_root, neg_one_mul]

theorem planeSign_fibre (x : ℂ) (u u' : ℂ) (hu : LinearIndependent ℝ ![u, u'])
    (v : TangentBundle.nonzero 𝓘(ℝ, ℂ) ℂ) (c : Path v v)
    (hc : ∀ t : unitInterval, (c t : TangentBundle 𝓘(ℝ, ℂ) ℂ) =
      ⟨x, Real.cos (2 * π * t) • u + Real.sin (2 * π * t) • u'⟩) :
    planeSign (FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk c)) = -1 := by
  obtain ⟨L, hLc, hL2, hL1⟩ := exists_sqrt_lift u u' hu
  have hw (t : unitInterval) :
      (c t).1.2 = Real.cos (2 * π * t) • u + Real.sin (2 * π * t) • u' := by
    rw [hc t]
  have hne (t : unitInterval) : L t ≠ 0 := fun h0 => (c t).2 (by
    have h : L t ^ 2 = 0 := by rw [h0]; exact zero_pow two_ne_zero
    exact (hw t).trans ((hL2 t).symm.trans h))
  let Γ : C(unitInterval, Punctured) :=
    ⟨fun t => ⟨L t, hne t⟩, (hLc.comp continuous_subtype_val).subtype_mk _⟩
  exact sgn_monodromy_of_lift (c.map fibreMap.continuous) Γ
    (funext fun t => Subtype.ext (by
      exact (hL2 t).trans (hw t).symm))
    (Subtype.ext (by simp [Γ, negP, hL1]))

/-- The spin structure of the plane `ℂ = ℝ²` (Johnson's, unique since `H¹(Uℂ; ℤ/2) = ℤ/2`):
the sign of a class of paths of `Uℂ = ℂ × ℂ*` is the monodromy of its fibre coordinate through the
square-root double cover of `ℂ*`, so a loop winding `n` times in a fibre has sign `(-1)^n`.
See more: korinman-stated-skein-survey, §4.5 (the case `A = ∅`: Johnson's spin structures). -/
def planeSpin : RelativeSpinCocycle 𝓘(ℝ, ℂ) ℂ where
  sign := planeSign
  sign_comp := planeSign_comp
  sign_fibre := planeSign_fibre

end Cocycle

end QT.Witnesses.Skein.Representation.Shadow
