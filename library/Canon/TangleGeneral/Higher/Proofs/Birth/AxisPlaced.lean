import Canon.TangleGeneral.Higher.Proofs.Birth.AlongAxis
import Canon.TangleGeneral.Higher.Proofs.Birth.Data

/-!
# The placement of sheets over an axis

Over an interval of a row a sheet over an axis is submersive to the coordinates from this row on
unless its height is stationary across the rows from it on; there the height is at most the profile
plus the form of the rows before the axis, as the form is positive after it.  So a sheet is placed
when its other coordinates avoid their intervals, when this bound is below the box over the
intervals of the rows before the axis, when on the axis the profile avoids the box over the
intervals of its coordinate, and when the critical values avoid the intervals of the last time.

## Main results

* `TangleGeneral.Higher.axisQuadratic_le_of_stationary`: the bound.
* `TangleGeneral.Higher.IsAxisSheet.placed`: **the placement.**
-/

open Set Function HigherBord
open CobordismGeneral (IsAxisFunction axisRestriction)
open CobordismGeneral.Generation (axisCross axisCross_self axisCross_apply axisCross_eq_self)
open scoped ContDiff

noncomputable section

-- The Hessians are valued in a space of linear maps, as in Mathlib's default.
set_option maxSynthPendingDepth 3

namespace TangleGeneral.Higher

variable {N : ℕ} {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {q : Fin N}
  {F : (Fin N → ℝ) × P → ℝ}

/-- **Where the height is stationary along the coordinates after the axis** it is at most the
profile plus the form of the coordinates before the axis. -/
theorem axisQuadratic_le_of_stationary (hF : ContDiff ℝ ∞ F) {s : P}
    (h : IsAxisFunction (fun y ↦ F (y, s)) q) {x : Fin N → ℝ}
    (hst : ∀ v, (∀ i, i ≤ q → v i = 0) →
      fderiv ℝ (fun y ↦ axisQuadratic q F (y, s)) x v = 0) :
    axisQuadratic q F (x, s) ≤ F (Pi.single q (x q), s) +
      axisForm q F (x q, s) (fun i ↦ if i < q then x i else 0)
        (fun i ↦ if i < q then x i else 0) := by
  set n : Fin N → ℝ := fun i ↦ if i < q then x i else 0 with hn
  set u : Fin N → ℝ := fun i ↦ if q < i then x i else 0 with hu
  have hnq : n q = 0 := by simp [hn]
  have huq : u q = 0 := by simp [hu]
  have hsum : axisCross q x = n + u := funext fun i ↦ by
    rw [axisCross_apply]
    rcases lt_trichotomy i q with hi | rfl | hi
    · simp [hn, hu, hi, hi.not_gt, hi.ne]
    · simp [hn, hu]
    · simp [hn, hu, hi, hi.not_gt, hi.ne']
  set A := fderiv ℝ (fderiv ℝ fun y ↦ F (y, s)) (Pi.single q (x q))
  have hsymm : ∀ v w, A v w = A w v := fun v w ↦
    ((contDiff_height_slice hF s).contDiffAt (x := Pi.single q (x q))).isSymmSndFDerivAt
      (by simp only [minSmoothness_of_isRCLikeNormedField]; exact WithTop.coe_le_coe.2 le_top) v w
  have h₀ : A (n + u) u = 0 := by
    rw [← hsum, ← (fderiv_axisQuadratic hF s x huq huq).1]
    exact hst u fun i hi ↦ by simp [hu, hi.not_gt]
  have hpos : 0 ≤ A u u := by
    rcases eq_or_ne u 0 with h0 | h0
    · simp [h0]
    · exact (h.pos _ u h0 fun i hi ↦ by simp [hu, hi.not_gt]).le
  simp only [map_add, _root_.add_apply] at h₀
  simp only [axisQuadratic, axisForm, _root_.smul_apply, ContinuousLinearMap.bilinearComp_apply,
    axisCross_eq_self q hnq, hsum, map_add, _root_.add_apply, smul_eq_mul]
  rw [show fderiv ℝ (fderiv ℝ fun y ↦ F (y, s)) (Pi.single q (x q)) = A from rfl, hsymm u n]
  linarith

namespace IsAxisSheet

variable {k n l : ℕ} {p : Fin (n + 1)} {kk : Fin (k + (n + 1)) → ℕ}
  {a : ℝ × (Fin (l + 1) → ℝ) → Fin (k + n) → ℝ}
  {L : ℝ × (Fin (l + 1) → ℝ) → (Fin (n + 1) → ℝ) →L[ℝ] (Fin (k + n) → ℝ)}
  {F : (Fin (n + 1) → ℝ) × (Fin (l + 1) → ℝ) → ℝ}
  {sh : ℝ × (Fin (l + 1) → ℝ) → Fin (n + 1) → ℝ} (h : IsAxisSheet p a L F sh)
include h

omit h in
/-- The last coordinate of a point is the height. -/
theorem axisSheet_last (q : (Fin (n + 1) → ℝ) × (Fin (l + 1) → ℝ)) :
    axisSheet p a L F q (Fin.last (k + n)) = axisQuadratic p F q :=
  Fin.snoc_last _ _

/-- The last coordinate of the velocity is the differential of the height. -/
theorem sheetVelocity_last (x : Fin (n + 1) → ℝ) (w : Fin (l + 1) → ℝ) (v : Fin (n + 1) → ℝ) :
    sheetVelocity (axisSheet p a L F) (x, w) v (Fin.last (k + n)) =
      fderiv ℝ (fun y ↦ axisQuadratic p F (y, w)) x v := by
  have hd : HasFDerivAt (fun y ↦ axisSheet p a L F (y, w))
      (sheetVelocity (axisSheet p a L F) (x, w)) x :=
    HasFDerivAt.comp (g := axisSheet p a L F) (f := fun y : Fin (n + 1) → ℝ ↦ (y, w)) x
      ((h.contDiff_axisSheet.differentiable (by simp) (x, w)).hasFDerivAt :
        HasFDerivAt (axisSheet p a L F) (fderiv ℝ (axisSheet p a L F) (x, w)) (x, w))
      (hasFDerivAt_prodMk_left (𝕜 := ℝ) x w)
  have hl := (hasFDerivAt_pi'.1 hd (Fin.last (k + n))).fderiv
  simp only [axisSheet_last] at hl
  rw [hl]
  rfl

/-- The coordinates of the rows along a velocity are those of the vector, moved along the axis. -/
theorem exists_sheetVelocity_row (x : Fin (n + 1) → ℝ) (w : Fin (l + 1) → ℝ) :
    ∃ d : Fin (n + 1) → ℝ, d p = 0 ∧ ∀ (v : Fin (n + 1) → ℝ) (i : Fin (n + 1)), i ≤ p →
      ∀ (r : Fin (k + n)), (r : ℕ) = k + n + i - ((p : ℕ) + 1) → (p : ℕ) + 1 ≤ n + i →
        sheetVelocity (axisSheet p a L F) (x, w) v r.castSucc = v i + v p * d i := by
  have hs : ContDiff ℝ ∞ fun X : ℝ ↦ sh (X, w) :=
    h.contDiff_shift.comp (contDiff_id.prodMk contDiff_const)
  refine ⟨deriv (fun X ↦ sh (X, w)) (x p), ?_, fun v i hi r hr hi' ↦ ?_⟩
  · have e := hasDerivAt_pi.1 ((hs.differentiable (by simp) (x p)).hasDerivAt) p
    exact e.unique ((hasDerivAt_const (x p) (0 : ℝ)).congr_of_eventuallyEq
      (.of_forall fun X ↦ h.shift_axis (X, w)))
  have hd : HasFDerivAt (fun y ↦ axisSheet p a L F (y, w))
      (sheetVelocity (axisSheet p a L F) (x, w)) x :=
    HasFDerivAt.comp (g := axisSheet p a L F) (f := fun y : Fin (n + 1) → ℝ ↦ (y, w)) x
      ((h.contDiff_axisSheet.differentiable (by simp) (x, w)).hasFDerivAt :
        HasFDerivAt (axisSheet p a L F) (fderiv ℝ (axisSheet p a L F) (x, w)) (x, w))
      (hasFDerivAt_prodMk_left (𝕜 := ℝ) x w)
  have hl := hasFDerivAt_pi'.1 hd r.castSucc
  have heq : (fun y ↦ axisSheet p a L F (y, w) r.castSucc) = fun y ↦ y i + sh (y p, w) i :=
    funext fun y ↦ by
      have := h.row_axisSheet (y, w) i hi hi'
      rwa [show (⟨k + n + i - ((p : ℕ) + 1), by omega⟩ : Fin (k + (n + 1))) = r.castSucc from
        Fin.ext hr.symm] at this
  rw [heq] at hl
  have hx : HasDerivAt (fun X ↦ sh (X, w) i) (deriv (fun X ↦ sh (X, w)) (x p) i) (x p) :=
    hasDerivAt_pi.1 ((hs.differentiable (by simp) (x p)).hasDerivAt) i
  have h₂ := (hasFDerivAt_apply (𝕜 := ℝ) i x).fun_add
    (hx.comp_hasFDerivAt x (hasFDerivAt_apply (𝕜 := ℝ) p x))
  refine (DFunLike.congr_fun (hl.unique h₂) v).trans ?_
  simp [mul_comm]

/-- **The placement of a sheet over an axis.** -/
theorem placed (I : ∀ i, IntSimplex (kk i) l)
    (avoid : ∀ x (s : ExtSimplex l), (axisSheet p a L F (x, s.1), s) ∈ boxFamily I →
      ∀ r : Fin (k + n), ((r : ℕ) < k ∨ (r : ℕ) + p + 1 < k + n) → ∀ j,
        axisSheet p a L F (x, s.1) r.castSucc < (I r.castSucc).a j s ∨
          (I r.castSucc).b j s < axisSheet p a L F (x, s.1) r.castSucc)
    (row : ∀ x (s : ExtSimplex l), (axisSheet p a L F (x, s.1), s) ∈ boxFamily I →
      ∀ i : Fin (n + 1), i < p → ∀ r : Fin (k + n), (r : ℕ) = k + n + i - ((p : ℕ) + 1) →
        (p : ℕ) + 1 ≤ n + i → k ≤ (r : ℕ) → ∀ j,
          (I r.castSucc).a j s ≤ axisSheet p a L F (x, s.1) r.castSucc →
            axisSheet p a L F (x, s.1) r.castSucc ≤ (I r.castSucc).b j s →
              F (Pi.single p (x p), s.1) + axisForm p F (x p, s.1)
                  (fun i ↦ if i < p then x i else 0) (fun i ↦ if i < p then x i else 0) ≤
                (I (Fin.last (k + n))).a 0 s)
    (first : ∀ X (s : ExtSimplex l),
      (axisSheet p a L F (Pi.single p X, s.1), s) ∈ boxFamily I →
        ∀ r : Fin (k + n), (r : ℕ) + 1 = k + n → k ≤ (r : ℕ) → ∀ j,
          axisSheet p a L F (Pi.single p X, s.1) r.castSucc < (I r.castSucc).a j s ∨
            (I r.castSucc).b j s < axisSheet p a L F (Pi.single p X, s.1) r.castSucc)
    (last : ∀ X (s : ExtSimplex l), deriv (axisRestriction (fun y ↦ F (y, s.1)) p) X = 0 →
      (axisSheet p a L F (Pi.single p X, s.1), s) ∈ boxFamily I → ∀ j,
        F (Pi.single p X, s.1) < (I (Fin.last (k + n))).a j s ∨
          (I (Fin.last (k + n))).b j s < F (Pi.single p X, s.1))
    (x : Fin (n + 1) → ℝ) (s : ExtSimplex l) (hbox : (axisSheet p a L F (x, s.1), s) ∈ boxFamily I)
    (i : Fin (k + (n + 1))) (j : Fin (kk i + 1)) (h₁ : (I i).a j s ≤ axisSheet p a L F (x, s.1) i)
    (h₂ : axisSheet p a L F (x, s.1) i ≤ (I i).b j s) :
    Surjective fun v (r : {r : Fin (k + (n + 1)) // i ≤ r}) ↦
      sheetVelocity (axisSheet p a L F) (x, s.1) v r.1 := by
  set Q := fun y ↦ axisQuadratic p F (y, s.1)
  have hQ₂ : ContDiff ℝ 2 Q := (contDiff_height_slice (contDiff_axisQuadratic h.contDiff_height p)
    s.1).of_le (WithTop.coe_le_coe.2 le_top)
  have hfold := isAxisFunction_axisQuadratic h.contDiff_height (h.isAxisFunction s.1)
  induction i using Fin.lastCases with
  | last =>
    obtain ⟨e, he⟩ : ∃ e, fderiv ℝ Q x e ≠ 0 := by
      by_contra hc
      push Not at hc
      obtain ⟨hax, hd⟩ := (hfold.fderiv_eq_zero_iff hQ₂).1 (ContinuousLinearMap.ext hc)
      rw [axisRestriction_axisQuadratic] at hd
      have hlast : axisSheet p a L F (x, s.1) (Fin.last (k + n)) = F (Pi.single p (x p), s.1) := by
        rw [axisSheet_last, hax]
        simp [axisQuadratic, axisForm, CobordismGeneral.Generation.axisCross_single]
      rcases last (x p) s hd (hax ▸ hbox) j with e | e
      · exact absurd (hlast ▸ h₁) (not_le.2 e)
      · exact absurd (hlast ▸ h₂) (not_le.2 e)
    intro c
    refine ⟨(c ⟨_, le_rfl⟩ / fderiv ℝ Q x e) • e, funext fun ⟨r, hr⟩ ↦ ?_⟩
    obtain rfl : r = Fin.last (k + n) := Fin.last_le_iff.1 hr
    show sheetVelocity _ _ _ _ = _
    rw [h.sheetVelocity_last, map_smul, smul_eq_mul]
    exact div_mul_cancel₀ _ he
  | cast r₀ =>
    have hkn : k.add n = k + n := rfl
    have hk : k ≤ (r₀ : ℕ) := not_lt.1 fun hr ↦ by
      rcases avoid x s hbox r₀ (Or.inl hr) j with e | e
      · exact absurd h₁ (not_le.2 e)
      · exact absurd h₂ (not_le.2 e)
    have hp : k + n ≤ (r₀ : ℕ) + p + 1 := not_lt.1 fun hr ↦ by
      rcases avoid x s hbox r₀ (Or.inr hr) j with e | e
      · exact absurd h₁ (not_le.2 e)
      · exact absurd h₂ (not_le.2 e)
    let i₀ : Fin (n + 1) := ⟨(r₀ : ℕ) + p + 1 - (k + n), by omega⟩
    have hi₀ : i₀ ≤ p := Fin.le_def.2 (by simp [i₀]; omega)
    have hi₀' : (p : ℕ) + 1 ≤ n + i₀ := by simp [i₀]; omega
    have hr₀ : (r₀ : ℕ) = k + n + i₀ - ((p : ℕ) + 1) := by simp [i₀]; omega
    obtain ⟨d, hdp, hd⟩ := h.exists_sheetVelocity_row x s.1
    obtain ⟨e, he₀, he⟩ : ∃ e, (∀ b, i₀ ≤ b → b ≤ p → e b = 0) ∧ fderiv ℝ Q x e ≠ 0 := by
      by_contra hc
      push Not at hc
      rcases hi₀.eq_or_lt with heq | hlt
      · have hax : x = Pi.single p (x p) := by
          set z : Fin (n + 1) → ℝ := Pi.single p (x p)
          have hz : x - z = axisCross p x := funext fun b ↦ by
            rw [axisCross_apply]
            rcases eq_or_ne b p with rfl | hb <;> simp [z, *]
          have hneg : ∀ v : Fin (n + 1) → ℝ, (∀ b, p ≤ b → v b = 0) → fderiv ℝ Q x v = 0 :=
            fun v hv ↦ hc v fun b hb _ ↦ hv b (heq ▸ hb)
          have hposd : ∀ v : Fin (n + 1) → ℝ, (∀ b, b ≤ p → v b = 0) → fderiv ℝ Q x v = 0 :=
            fun v hv ↦ hc v fun b _ hb ↦ hv b hb
          set u : Fin (n + 1) → ℝ := fun b ↦ if b < p then x b else 0
          set w : Fin (n + 1) → ℝ := fun b ↦ if p < b then x b else 0
          have hsum : z + (u + w) = x := funext fun b ↦ by
            rcases lt_trichotomy b p with hb | rfl | hb
            · simp [z, u, w, hb, hb.not_gt, hb.ne]
            · simp [z, u, w]
            · simp [z, u, w, hb, hb.not_gt, hb.ne']
          obtain ⟨hu0, hw0⟩ := CobordismGeneral.eq_zero_of_saddle hQ₂ (c := z) (u := u) (w := w)
            (fun hu y ↦ hfold.neg y u hu fun b hb ↦ by simp [u, hb.not_gt])
            (fun hw y ↦ hfold.pos y w hw fun b hb ↦ by simp [w, hb.not_gt])
            (hfold.axis _ u (by simp [u])) (hfold.axis _ w (by simp [w]))
            (by rw [hsum]; exact hneg u fun b hb ↦ by simp [u, hb.not_gt])
            (by rw [hsum]; exact hposd w fun b hb ↦ by simp [w, hb.not_gt])
          rw [← hsum, hu0, hw0, add_zero, add_zero]
        have hr : (r₀ : ℕ) + 1 = k + n := by
          have := congrArg Fin.val heq
          simp [i₀] at this
          omega
        rcases first (x p) s (hax ▸ hbox) r₀ hr hk j with e | e <;> rw [← hax] at e
        · exact absurd h₁ (not_le.2 e)
        · exact absurd h₂ (not_le.2 e)
      · have hle := axisQuadratic_le_of_stationary h.contDiff_height (h.isAxisFunction s.1)
          fun v hv ↦ hc v fun b _ hb ↦ hv b hb
        have hlow := row x s hbox i₀ hlt r₀ hr₀ hi₀' hk j h₁ h₂
        have hb := (hbox (Fin.last (k + n))).1
        dsimp only at hb
        rw [axisSheet_last] at hb
        linarith
    intro c
    let b : Fin (n + 1) → ℝ := fun b ↦ if hb : i₀ ≤ b ∧ b ≤ p then
      c ⟨(⟨k + n + b - ((p : ℕ) + 1), by omega⟩ : Fin (k + n)).castSucc, Fin.le_def.2 (by
        have h₁ := Fin.le_def.1 hb.1
        simp [i₀] at h₁ ⊢
        omega)⟩ else 0
    let v₀ : Fin (n + 1) → ℝ := fun q ↦ if q = p then b p else b q - b p * d q
    let v := v₀ + ((c ⟨Fin.last (k + n), Fin.le_last _⟩ - fderiv ℝ Q x v₀) / fderiv ℝ Q x e) • e
    refine ⟨v, funext fun ⟨r, hr⟩ ↦ ?_⟩
    show sheetVelocity _ _ _ r = _
    induction r using Fin.lastCases with
    | last =>
      refine (h.sheetVelocity_last x s.1 v).trans ?_
      rw [map_add, map_smul, smul_eq_mul, div_mul_cancel₀ _ he]
      exact add_sub_cancel _ _
    | cast r =>
      have hle : (r₀ : ℕ) ≤ r := Fin.le_def.1 (Fin.castSucc_le_castSucc_iff.1 hr)
      let q : Fin (n + 1) := ⟨(r : ℕ) + p + 1 - (k + n), by omega⟩
      have hq : i₀ ≤ q ∧ q ≤ p :=
        ⟨Fin.le_def.2 (by simp [q, i₀]; omega), Fin.le_def.2 (by simp [q]; omega)⟩
      have hrq : (r : ℕ) = k + n + q - ((p : ℕ) + 1) := by simp [q]; omega
      rw [hd v q hq.2 r hrq (by simp [q]; omega)]
      simp only [v, Pi.add_apply, Pi.smul_apply, he₀ q hq.1 hq.2, he₀ p hi₀ le_rfl, smul_zero,
        add_zero]
      have hbq : b q = c ⟨r.castSucc, hr⟩ := by
        simp only [b, dif_pos hq]
        congr 1
        exact Subtype.ext (Fin.ext (by simp; omega))
      rcases eq_or_ne q p with hqp | hqp
      · rw [hqp] at hbq ⊢
        simp only [v₀, if_true, hdp, mul_zero, add_zero]
        exact hbq
      · simp only [v₀, if_true, if_neg hqp, sub_add_cancel]
        exact hbq

end IsAxisSheet

end TangleGeneral.Higher
