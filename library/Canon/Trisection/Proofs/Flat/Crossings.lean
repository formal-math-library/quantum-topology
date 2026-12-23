/-
Signs of crossings seen from above.
-/
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.DoubledDomain.LevelSign
import Canon.Trisection.Proofs.Flat.Charts
import Canon.Trisection.Proofs.Loose.Basic

/-!
# Crossings seen from above

Let the surface followed by the decrease of its function be positive.  Where the function
decreases upwards two curves make a positive pair exactly when their shadows do, and where it
increases upwards exactly when the shadows make a negative one.  In the chart of a handle the
shadows may be replaced by the coordinates.

## Main results

* `HandleCalculus.Flat.isPositivePair_iff_of_down`, `HandleCalculus.Flat.isPositivePair_iff_of_up`.
* `HandleCalculus.Flat.isPositivePair_iff_coord`, `HandleCalculus.Flat.coord_cross_ne_zero`.
-/

open Set Function Filter Module
open scoped Manifold ContDiff Topology

noncomputable section

namespace HandleCalculus.Flat

open Canon Canon.SurgeryDiagram
open Canon.RegularFunction (incl)
open Canon.Link (planeCross)

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The shadow of a curve in space. -/
def curveShadow (c : ℝ → E3) (t : ℝ) : ℝ × ℝ := (c t 0, c t 1)

theorem hasDerivAt_curveShadow {c : ℝ → E3} {d : E3} {t : ℝ} (h : HasDerivAt c d t) :
    HasDerivAt (curveShadow c) (d 0, d 1) t :=
  ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).hasFDerivAt.comp_hasDerivAt t h).prodMk
    ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).hasFDerivAt.comp_hasDerivAt t h)

variable {f : RegularFunction} {o : ManifoldOrientation (𝓡 2) f.ZeroSet} (C : f.LevelCollar)
  (ho : IsOrientationPreserving (o.prod ManifoldOrientation.real) (standardOrientation 3) C.toFun)
  {γ δ : SimpleClosedCurve (𝓡 2) f.ZeroSet} {t s : ℝ}

theorem hasDerivAt_incl_curve (γ : SimpleClosedCurve (𝓡 2) f.ZeroSet) (t : ℝ) :
    HasDerivAt (fun u => incl (γ u)) (deriv (fun u => incl (γ u)) t) t :=
  (((RegularFunction.contMDiff_incl.comp γ.contMDiff_toFun).contDiff).differentiable
    (by simp) t).hasDerivAt

include ho in
/-- A pair is positive for the opposite orientation when the pair in the other order, with a
vector along which the function increases, is a positive frame of space. -/
theorem isPositivePair_neg_iff (he : γ t = δ s) {N : E3}
    (hN : 0 < fderiv ℝ f.toFun (incl (γ t)) N) :
    IsPositivePair (-o) (γ t) (γ.velocity t) (δ.velocity s) ↔
      0 < (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det
        ![deriv (fun u => incl (δ u)) s, deriv (fun u => incl (γ u)) t, N] := by
  have hswap : IsPositiveFrame (-o.orient (γ t))
      (![γ.velocity t, δ.velocity s] ∘ Fin.cast finrank_euclideanSpace_fin) ↔
      IsPositiveFrame (o.orient (γ t))
        (![δ.velocity s, γ.velocity t] ∘ Fin.cast finrank_euclideanSpace_fin) := by
    generalize o.orient (γ t) = x
    induction x using Module.Ray.ind with | h φ hφ =>
    rw [isPositiveFrame_neg_rayOfNeZero, isPositiveFrame_rayOfNeZero]
    set e := finCongr (finrank_euclideanSpace_fin (n := 2) (𝕜 := ℝ))
    have hne : e.symm 0 ≠ e.symm 1 := by simp [e.symm.injective.eq_iff]
    rw [show (![δ.velocity s, γ.velocity t] ∘ Fin.cast finrank_euclideanSpace_fin) =
      (![γ.velocity t, δ.velocity s] ∘ Fin.cast finrank_euclideanSpace_fin) ∘
        Equiv.swap (e.symm 0) (e.symm 1) from funext fun i => ?_,
      AlternatingMap.map_swap _ _ hne, Left.neg_pos_iff]
    obtain ⟨j, rfl⟩ := e.symm.surjective i
    fin_cases j
    · simp [e, Function.comp_apply]
    · simp [e, Function.comp_apply]
  show IsPositiveFrame ((-o).orient (γ t)) _ ↔ _
  rw [ManifoldOrientation.neg_orient, hswap, C.isPositiveFrame_iff ho (γ t) _ _ hN,
    RegularFunction.differential_incl_velocity, he, RegularFunction.differential_incl_velocity]

theorem det_vertical (a b : E3) (ε : ℝ) :
    (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det
      ![b, a, ε • EuclideanSpace.single 2 1] = -ε * planeCross (a 0, a 1) (b 0, b 1) := by
  rw [Basis.det_apply, Matrix.det_fin_three]
  simp [Basis.toMatrix_apply, planeCross]
  ring

include ho in
/-- Where the function decreases upwards a pair is positive exactly when its shadow is. -/
theorem isPositivePair_iff_of_down (he : γ t = δ s)
    (hd : fderiv ℝ f.toFun (incl (γ t)) (EuclideanSpace.single 2 1) < 0) :
    IsPositivePair (-o) (γ t) (γ.velocity t) (δ.velocity s) ↔
      0 < planeCross (deriv (curveShadow fun u => incl (γ u)) t)
        (deriv (curveShadow fun u => incl (δ u)) s) := by
  rw [isPositivePair_neg_iff C ho he (N := (-1 : ℝ) • EuclideanSpace.single 2 1)
      (by simpa using hd),
    det_vertical, (hasDerivAt_curveShadow (hasDerivAt_incl_curve γ t)).deriv,
    (hasDerivAt_curveShadow (hasDerivAt_incl_curve δ s)).deriv, neg_neg, one_mul]

include ho in
/-- Where the function increases upwards a pair is positive exactly when its shadow is negative. -/
theorem isPositivePair_iff_of_up (he : γ t = δ s)
    (hd : 0 < fderiv ℝ f.toFun (incl (γ t)) (EuclideanSpace.single 2 1)) :
    IsPositivePair (-o) (γ t) (γ.velocity t) (δ.velocity s) ↔
      planeCross (deriv (curveShadow fun u => incl (γ u)) t)
        (deriv (curveShadow fun u => incl (δ u)) s) < 0 := by
  rw [isPositivePair_neg_iff C ho he (N := (1 : ℝ) • EuclideanSpace.single 2 1) (by simpa using hd),
    det_vertical, (hasDerivAt_curveShadow (hasDerivAt_incl_curve γ t)).deriv,
    (hasDerivAt_curveShadow (hasDerivAt_incl_curve δ s)).deriv, neg_one_mul, Left.neg_pos_iff]

/-- Where the surface is not vertical, transverse curves have shadows across one another. -/
theorem shadow_cross_ne_zero (ht : γ.IsTransverse δ) (he : γ t = δ s)
    (hd : fderiv ℝ f.toFun (incl (γ t)) (EuclideanSpace.single 2 1) ≠ 0) :
    planeCross (deriv (curveShadow fun u => incl (γ u)) t)
      (deriv (curveShadow fun u => incl (δ u)) s) ≠ 0 := by
  rw [(hasDerivAt_curveShadow (hasDerivAt_incl_curve γ t)).deriv,
    (hasDerivAt_curveShadow (hasDerivAt_incl_curve δ s)).deriv]
  set a := deriv (fun u => incl (γ u)) t with ha
  set b := deriv (fun u => incl (δ u)) s with hb
  intro h0
  have hker : ∀ (ε : SimpleClosedCurve (𝓡 2) f.ZeroSet) (u : ℝ),
      fderiv ℝ f.toFun (incl (ε u)) (deriv (fun v => incl (ε v)) u) = 0 := fun ε u =>
    ((f.contDiff.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt u
      (hasDerivAt_incl_curve ε u)).unique ((hasDerivAt_const u (0 : ℝ)).congr_of_eventuallyEq
        (.of_forall fun v => RegularFunction.toFun_incl (ε v)))
  -- a combination without shadow is tangent and vertical, so it is zero
  have key : ∀ v : E3, fderiv ℝ f.toFun (incl (γ t)) v = 0 → v 0 = 0 → v 1 = 0 → v = 0 := by
    intro v hv h0 h1
    have e : v = v 2 • EuclideanSpace.single (2 : Fin 3) (1 : ℝ) := by
      ext l; fin_cases l <;> simp [h0, h1]
    rw [e, map_smul, smul_eq_mul] at hv
    rw [e, (mul_eq_zero.1 hv).resolve_right hd, zero_smul]
  have hla : fderiv ℝ f.toFun (incl (γ t)) a = 0 := hker γ t
  have hlb : fderiv ℝ f.toFun (incl (γ t)) b = 0 := he ▸ hker δ s
  simp only [planeCross] at h0
  have hv0 : b 1 • a - a 1 • b = 0 := key _ (by simp [hla, hlb]) (by simp; linarith)
    (by simp; ring)
  have hv1 : b 0 • a - a 0 • b = 0 := key _ (by simp [hla, hlb]) (by simp; ring)
    (by simp; linarith)
  have hli : LinearIndependent ℝ ![a, b] := by
    have hsp := ht t s he
    rw [← RegularFunction.differential_incl_velocity] at ha hb
    rw [← he] at hb
    have h2 : LinearIndependent ℝ ![γ.velocity t, δ.velocity s] := by
      refine linearIndependent_of_top_le_span_of_card_eq_finrank ?_ (by simp)
      rw [Matrix.range_cons, Matrix.range_cons, Matrix.range_empty, union_empty,
        singleton_union]
      exact hsp.ge
    have h3 := h2.map' (differential (𝓡 2) (𝓡 3) (incl (f := f)) (γ t)).toLinearMap
      (LinearMap.ker_eq_bot.2 (RegularFunction.injective_differential_incl _))
    rw [show (differential (𝓡 2) (𝓡 3) (incl (f := f)) (γ t)).toLinearMap ∘
      ![γ.velocity t, δ.velocity s] = _ from (FinVec.map_eq _ _).symm] at h3
    rw [ha, hb]
    exact h3
  have hl := LinearIndependent.pair_iff.1 hli
  have e0 := hl (b 1) (-a 1) (by simpa [sub_eq_add_neg] using hv0)
  have e1 := hl (b 0) (-a 0) (by simpa [sub_eq_add_neg] using hv1)
  refine hli.ne_zero 0 (key a hla ?_ ?_)
  · simpa using e1.2
  · simpa using e0.2

variable {n : ℕ} {w : BraidWord (n + 1)} {N : ℕ} {σ : Fin N → Fin (codeWord w).length}
  {hσ : Injective σ}

/-- Over a square the shadow of a curve is the chart of its coordinates. -/
theorem deriv_curveShadow_eq {i : Fin N} {c : ℝ → E3} {t : ℝ} (hc : DifferentiableAt ℝ c t)
    (ht : c t ∈ (charts w σ hσ).over i 2) :
    deriv (curveShadow c) t = fderiv ℝ ((charts w σ hσ).map i) ((charts w σ hσ).coord i (c t))
      (deriv (fun u => (charts w σ hσ).coord i (c u)) t) := by
  set P := charts w σ hσ
  obtain ⟨z, hz, hzc⟩ := ht
  have hz3 : z ∈ openSquare 3 := by
    obtain ⟨h1, h2⟩ := hz
    exact ⟨⟨by linarith [h1.1], by linarith [h1.2]⟩, by linarith [h2.1], by linarith [h2.2]⟩
  have hmem : curveShadow c t ∈ P.map i '' openSquare 3 := ⟨z, hz3, hzc⟩
  have hinv : DifferentiableAt ℝ (P.inv i) (curveShadow c t) :=
    ((P.contDiffOn_inv i).contDiffAt ((P.isOpen_image i).mem_nhds hmem)).differentiableAt
      (by simp)
  have hs := hasDerivAt_curveShadow hc.hasDerivAt
  have hq : HasDerivAt (fun u => P.coord i (c u)) _ t :=
    hinv.hasFDerivAt.comp_hasDerivAt t hs
  have hm := ((P.contDiff_map i).differentiable (by simp)
    (P.coord i (c t))).hasFDerivAt.comp_hasDerivAt t hq
  rw [hq.deriv]
  refine HasDerivAt.deriv (hm.congr_of_eventuallyEq ?_)
  filter_upwards [hs.continuousAt.eventually ((P.isOpen_image i).mem_nhds hmem)] with u hu
  obtain ⟨q, hq', he⟩ := hu
  show curveShadow c u = P.map i (P.inv i (curveShadow c u))
  rw [← he, P.inv_map i q hq']

variable {i : Fin N} {γ δ : SimpleClosedCurve (𝓡 2) (surfaceFunction w).ZeroSet} {t s : ℝ}

theorem cross_eq_mul (he : γ t = δ s) (hm : incl (γ t) ∈ (charts w σ hσ).over i 2) :
    ∃ D > 0, planeCross (deriv (curveShadow fun u => incl (γ u)) t)
        (deriv (curveShadow fun u => incl (δ u)) s) =
      D * planeCross (deriv (fun u => (charts w σ hσ).coord i (incl (γ u))) t)
        (deriv (fun u => (charts w σ hσ).coord i (incl (δ u))) s) := by
  have hm' : incl (δ s) ∈ (charts w σ hσ).over i 2 := he ▸ hm
  obtain ⟨z, hz, hzc⟩ := hm
  have hz3 : z ∈ openSquare 3 := by
    obtain ⟨h1, h2⟩ := hz
    exact ⟨⟨by linarith [h1.1], by linarith [h1.2]⟩, by linarith [h2.1], by linarith [h2.2]⟩
  have hcoord : (charts w σ hσ).coord i (incl (γ t)) = z := by
    show (charts w σ hσ).inv i _ = z
    rw [← hzc, (charts w σ hσ).inv_map i z hz3]
  refine ⟨_, (charts w σ hσ).det_pos i z hz3, ?_⟩
  rw [deriv_curveShadow_eq (hasDerivAt_incl_curve γ t).differentiableAt ⟨z, hz, hzc⟩,
    deriv_curveShadow_eq (hasDerivAt_incl_curve δ s).differentiableAt hm', ← he, hcoord,
    planeCross_map]

/-- Over a square of what is seen, a pair is positive exactly when it is in the coordinates. -/
theorem isPositivePair_iff_coord {o : ManifoldOrientation (𝓡 2) (surfaceFunction w).ZeroSet}
    (C : (surfaceFunction w).LevelCollar)
    (ho : IsOrientationPreserving (o.prod ManifoldOrientation.real) (standardOrientation 3)
      C.toFun) (he : γ t = δ s) (hv : IsVisible w (incl (γ t)))
    (hm : incl (γ t) ∈ (charts w σ hσ).over i 2) :
    IsPositivePair (-o) (γ t) (γ.velocity t) (δ.velocity s) ↔
      0 < planeCross (deriv (fun u => (charts w σ hσ).coord i (incl (γ u))) t)
        (deriv (fun u => (charts w σ hσ).coord i (incl (δ u))) s) := by
  obtain ⟨D, hD, hc⟩ := cross_eq_mul he hm
  rw [isPositivePair_iff_of_down C ho he hv.fderiv_up_neg, hc, mul_pos_iff_of_pos_left hD]

/-- Over a square of what is seen, transverse curves have coordinates across one another. -/
theorem coord_cross_ne_zero (ht : γ.IsTransverse δ) (he : γ t = δ s)
    (hv : IsVisible w (incl (γ t))) (hm : incl (γ t) ∈ (charts w σ hσ).over i 2) :
    planeCross (deriv (fun u => (charts w σ hσ).coord i (incl (γ u))) t)
      (deriv (fun u => (charts w σ hσ).coord i (incl (δ u))) s) ≠ 0 := by
  obtain ⟨D, -, hc⟩ := cross_eq_mul he hm
  exact right_ne_zero_of_mul (hc ▸ shadow_cross_ne_zero ht he hv.fderiv_up_neg.ne)

end HandleCalculus.Flat

end
