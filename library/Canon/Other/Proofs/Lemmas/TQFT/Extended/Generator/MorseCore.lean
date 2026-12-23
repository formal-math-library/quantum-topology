import Canon.Other.Proofs.Lemmas.TQFT.Extended.Generator.Monotone

/-!
# The core of the Morse cancellations

An elbow moved in time, on which two births then act in succession, interpolates with the elbow
moved back in time. So the cell of these functions, and the same one upside down, is a sweep.

## Main definitions

* `Bord2.SurfaceProfile.ofSheet`: surface profiles of bands.
* `Bord2.ElbowMotion`: the data of the cancellation.

## Main results

* `Bord2.ElbowMotion.isSweep`.
-/

open Set Filter Topology CategoryTheory
open scoped ContDiff

noncomputable section

namespace Canon.Bord2

open Real (smoothTransition)

/-- A band of a bounded function of height and time with the values of the ends, as a surface
profile. -/
def SurfaceProfile.ofSheet {p q : ℝ → ℝ} {γ γ' : CurveProfile p q} (G : ℝ × ℝ → ℝ)
    (hG : IsRegularFunction G) {B : ℝ} (hB : ∀ x, G x ≤ B)
    (hbot : ∃ c, ∀ s t y, s < c → sheet G (s, t, y) = γ.fn (t, y))
    (htop : ∃ c, ∀ s t y, c < s → sheet G (s, t, y) = γ'.fn (t, y))
    (hleft : ∃ δ > 0, ∀ s t y, t < δ → sheet G (s, t, y) = p y)
    (hright : ∃ R, ∀ s t y, R < t → sheet G (s, t, y) = q y) : SurfaceProfile γ γ' where
  fn := sheet G
  regular := isRegularFunction_sheet hG
  exists_bound := ⟨|B| + 1, fun x hx ↦ by
    have := hB (x.1, x.2.1)
    unfold sheet at hx
    rw [abs_le]
    constructor <;> nlinarith [le_abs_self B, abs_nonneg B]⟩
  exists_bottom := hbot.imp fun _ h s t y hs ↦ by rw [h s t y hs]
  exists_top := htop.imp fun _ h s t y hs ↦ by rw [h s t y hs]
  exists_left := hleft.imp fun _ h ↦ ⟨h.1, fun s t y ht ↦ by rw [h.2 s t y ht]⟩
  exists_right := hright.imp fun _ h s t y hs ↦ by rw [h s t y hs]

/-- An elbow `f` moved in time by `start`, after which births of shapes `P` and `Q` act in
succession, with the shift `step` by which they move the elbow. The number `offset` is the height
of the births at which the elbow stands in its place. -/
structure ElbowMotion where
  /-- The elbow. -/
  f : ℝ → ℝ
  /-- The first shape. -/
  P : ℝ → ℝ
  /-- The second shape. -/
  Q : ℝ → ℝ
  /-- The amount by which the elbow is moved, depending on the height. -/
  start : ℝ → ℝ
  /-- The amount by which the births move the elbow. -/
  step : ℝ
  /-- The height of the births at which the elbow stands in its place. -/
  offset : ℝ
  /-- The amount by which the elbow is moved during the births. -/
  start₀ : ℝ
  contDiff_f : ContDiff ℝ ∞ f
  contDiff_P : ContDiff ℝ ∞ P
  contDiff_Q : ContDiff ℝ ∞ Q
  contDiff_start : ContDiff ℝ ∞ start
  start_eq : ∀ s ∈ Icc (0 : ℝ) 3, start s = start₀
  mem_f : ∀ t, f t ∈ Icc (-1 : ℝ) 1
  regular_f : ∀ t, f t = 0 → deriv f t ≠ 0
  f_low : ∀ t ≤ 1 / 4, f t = f 0
  f_high : ∀ t, 3 / 4 ≤ t → f t = f 1
  P_nonneg : ∀ t, 0 ≤ P t
  Q_nonneg : ∀ t, 0 ≤ Q t
  P_support : ∀ t, t < 1 / 4 ∨ 5 < t → P t = 0
  Q_support : ∀ t, t < 1 / 4 ∨ 5 < t → Q t = 0
  monotone_f : ∀ t, 0 ≤ deriv f t * -step
  before : ∀ s ≤ 0, ∀ t, f (t - (start s - step * offset)) = f (t - start s) - offset * (P t + Q t)
  after : ∀ s, 3 ≤ s → ∀ t,
    f (t - (start s + step * (1 - offset))) = f (t - start s) + (1 - offset) * (P t + Q t)
  path_mem : ∀ s, start s + step * (smoothTransition (s / 3) - offset) ∈ Icc (0 : ℝ) 4
  start_mem : ∀ s, start s ∈ Icc (0 : ℝ) 4
  path_eq_zero : ∀ s, s < -3 ∨ 6 < s → start s + step * (smoothTransition (s / 3) - offset) = 0

namespace ElbowMotion

variable (M : ElbowMotion)

/-- The motion of the elbow which replaces the births. -/
def path (s : ℝ) : ℝ := M.start s + M.step * (smoothTransition (s / 3) - M.offset)

/-- The function of the two births. -/
def births (x : ℝ × ℝ) : ℝ := M.f (x.2 - M.start x.1) +
  (smoothTransition x.1 - M.offset) * M.P x.2 +
  (smoothTransition (x.1 - 2) - M.offset) * M.Q x.2

/-- The band between the start and the result of the births. -/
def between (x : ℝ × ℝ) : ℝ := M.f (x.2 - M.start x.1) +
  (smoothTransition (x.1 / 3) - M.offset) * (M.P x.2 + M.Q x.2)

/-- The moved elbow. -/
def moved (x : ℝ × ℝ) : ℝ := M.f (x.2 - M.path x.1)

theorem contDiff_path : ContDiff ℝ ∞ M.path :=
  M.contDiff_start.add (contDiff_const.mul
    ((smoothTransition.contDiff.comp (contDiff_id.div_const 3)).sub contDiff_const))

theorem contDiff_moving {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ fun x : ℝ × ℝ ↦ M.f (x.2 - g x.1) :=
  M.contDiff_f.comp (contDiff_snd.sub (hg.comp contDiff_fst))

theorem contDiff_births : ContDiff ℝ ∞ M.births :=
  ((M.contDiff_moving M.contDiff_start).add
    (((smoothTransition.contDiff.comp contDiff_fst).sub contDiff_const).mul
      (M.contDiff_P.comp contDiff_snd))).add
    (((smoothTransition.contDiff.comp (contDiff_fst.sub contDiff_const)).sub contDiff_const).mul
      (M.contDiff_Q.comp contDiff_snd))

theorem contDiff_between : ContDiff ℝ ∞ M.between :=
  (M.contDiff_moving M.contDiff_start).add
    (((smoothTransition.contDiff.comp (contDiff_fst.div_const 3)).sub contDiff_const).mul
      ((M.contDiff_P.comp contDiff_snd).add (M.contDiff_Q.comp contDiff_snd)))

theorem isRegularFunction_moved : IsRegularFunction M.moved := by
  refine ⟨M.contDiff_moving M.contDiff_path, fun ⟨s, t⟩ hx h0 ↦ ?_⟩
  have h := (hasDerivAt_slices (M.contDiff_moving M.contDiff_path) s t).2
  rw [show fderiv ℝ (fun x : ℝ × ℝ ↦ M.f (x.2 - M.path x.1)) (s, t) = 0 from h0] at h
  have e := h.unique (((M.contDiff_f.differentiable (by simp) _).hasDerivAt).comp t
    ((hasDerivAt_id t).sub_const (M.path s)))
  simp only [zero_apply, mul_one] at e
  exact M.regular_f _ hx e.symm

theorem eq_of_not_mem {x : ℝ × ℝ} (h : x.1 ∉ Ioo (0 : ℝ) 3) :
    M.births x = M.between x ∧ M.moved x = M.between x := by
  rcases not_and_or.1 h with h | h <;> rw [not_lt] at h
  · have h₁ := smoothTransition.zero_of_nonpos h
    have h₂ := smoothTransition.zero_of_nonpos (show x.1 - 2 ≤ 0 by linarith)
    have h₃ := smoothTransition.zero_of_nonpos (show x.1 / 3 ≤ 0 by linarith)
    refine ⟨by simp only [births, between, h₁, h₂, h₃]; ring, ?_⟩
    simp only [moved, between, path, h₃]
    rw [show M.start x.1 + M.step * (0 - M.offset) = M.start x.1 - M.step * M.offset by ring,
      M.before x.1 h x.2]
    ring
  · have h₁ := smoothTransition.one_of_one_le (show 1 ≤ x.1 by linarith)
    have h₂ := smoothTransition.one_of_one_le (show 1 ≤ x.1 - 2 by linarith)
    have h₃ := smoothTransition.one_of_one_le (show 1 ≤ x.1 / 3 by linarith)
    refine ⟨by simp only [births, between, h₁, h₂, h₃]; ring, ?_⟩
    simp only [moved, between, path, h₃]
    exact M.after x.1 h x.2

theorem eq_of_far {x : ℝ × ℝ} (h : x.2 < -6 ∨ 6 < x.2) :
    M.births x = M.between x ∧ M.moved x = M.between x := by
  have hP := M.P_support x.2 (h.imp (fun h ↦ by linarith) fun h ↦ by linarith)
  have hQ := M.Q_support x.2 (h.imp (fun h ↦ by linarith) fun h ↦ by linarith)
  refine ⟨by simp [births, between, hP, hQ], ?_⟩
  have h₁ := M.path_mem x.1
  have h₂ := M.start_mem x.1
  simp only [moved, between, path, hP, hQ, add_zero, mul_zero]
  rcases h with h | h
  · rw [M.f_low _ (by linarith [h₁.1]), M.f_low (x.2 - M.start x.1) (by linarith [h₂.1])]
  · rw [M.f_high _ (by linarith [h₁.2]), M.f_high (x.2 - M.start x.1) (by linarith [h₂.2])]

theorem isRegularFunction_combination {F : ℝ × ℝ → ℝ} (hF : IsRegularFunction F)
    (hout : ∀ x : ℝ × ℝ, x.1 ∉ Ioo (0 : ℝ) 3 → F x = M.between x)
    (hmono : ∀ s ∈ Ioo (0 : ℝ) 3, ∀ t, 0 ≤ fderiv ℝ F (s, t) (1, 0)) {c : ℝ}
    (hc : c ∈ Icc (0 : ℝ) 1) :
    IsRegularFunction fun x ↦ (1 - c) * F x + c * M.between x := by
  have hsh : ∀ r, ContDiff ℝ ∞ fun t ↦ M.f (t - r) := fun r ↦
    M.contDiff_f.comp (contDiff_id.sub contDiff_const)
  have hr : ∀ r t, M.f (t - r) = 0 → deriv (fun t ↦ M.f (t - r)) t ≠ 0 := fun r t h ↦ by
    rw [deriv_comp_sub_const]
    exact M.regular_f _ h
  refine isRegularFunction_combination_band hF M.contDiff_between
    (g₀ := fun t ↦ M.f (t - (M.start₀ - M.step * M.offset)))
    (g₁ := fun t ↦ M.f (t - (M.start₀ + M.step * (1 - M.offset)))) (hsh _) (hsh _)
    (show (0 : ℝ) < 3 by norm_num) (fun s hs t ↦ ?_) (fun s hs t ↦ hout (s, t) hs) one_ne_zero
    (fun s hs t ↦ by rw [one_mul]; exact hmono s hs t) (hr _) (hr _) hc
  have e₀ := M.before 0 le_rfl t
  have e₁ := M.after 3 le_rfl t
  rw [M.start_eq 0 (by norm_num)] at e₀
  rw [M.start_eq 3 (by norm_num)] at e₁
  simp only [between, M.start_eq s hs, sub_zero]
  linear_combination (-1 + smoothTransition (s / 3)) * e₀ - smoothTransition (s / 3) * e₁

theorem monotone_moved {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 3) (t : ℝ) :
    0 ≤ fderiv ℝ M.moved (s, t) (1, 0) := by
  have h := (hasDerivAt_slices (M.contDiff_moving M.contDiff_path) s t).1
  have hw := (((smoothTransition.contDiff (n := ⊤)).differentiable (by simp) _).hasDerivAt).comp s
    ((hasDerivAt_id s).div_const 3)
  have hp : HasDerivAt M.path (M.step * (deriv smoothTransition (s / 3) * (1 / 3))) s := by
    refine ((hasDerivAt_const s M.start₀).add ((hw.sub_const M.offset).const_mul M.step)
      ).congr_of_eventuallyEq ?_ |>.congr_deriv (by simp only [id]; ring)
    filter_upwards [Ioo_mem_nhds hs.1 hs.2] with s' hs'
    simp [path, M.start_eq s' ⟨hs'.1.le, hs'.2.le⟩]
  have e := h.unique (((M.contDiff_f.differentiable (by simp) _).hasDerivAt).comp s
    (hp.const_sub t))
  show 0 ≤ fderiv ℝ (fun x : ℝ × ℝ ↦ M.f (x.2 - M.path x.1)) (s, t) (1, 0)
  rw [e]
  have := mul_nonneg (M.monotone_f (t - M.path s))
    (mul_nonneg (deriv_smoothTransition_nonneg (s / 3)) (show (0 : ℝ) ≤ 1 / 3 by norm_num))
  linarith

theorem isRegularFunction_between : IsRegularFunction M.between := by
  simpa using M.isRegularFunction_combination M.isRegularFunction_moved
    (fun x hx ↦ (M.eq_of_not_mem hx).2) (fun s hs t ↦ M.monotone_moved hs t) (c := 1)
    ⟨zero_le_one, le_rfl⟩

theorem monotone_births {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 3) (t : ℝ) :
    0 ≤ fderiv ℝ M.births (s, t) (1, 0) := by
  have h := (hasDerivAt_slices M.contDiff_births s t).1
  have hσ := fun r ↦ ((smoothTransition.contDiff (n := ⊤)).differentiable (by simp) r).hasDerivAt
  have hb : HasDerivAt (fun s' ↦ M.births (s', t))
      (deriv smoothTransition s * M.P t + deriv smoothTransition (s - 2) * M.Q t) s := by
    refine ((((hσ s).sub_const M.offset).mul_const (M.P t)).const_add
      (M.f (t - M.start₀)) |>.add ((((hσ (s - 2)).comp s ((hasDerivAt_id s).sub_const 2)).sub_const
        M.offset).mul_const (M.Q t))).congr_of_eventuallyEq ?_ |>.congr_deriv (by ring)
    filter_upwards [Ioo_mem_nhds hs.1 hs.2] with s' hs'
    simp [births, M.start_eq s' ⟨hs'.1.le, hs'.2.le⟩]
  rw [h.unique hb]
  exact add_nonneg (mul_nonneg (deriv_smoothTransition_nonneg _) (M.P_nonneg t))
    (mul_nonneg (deriv_smoothTransition_nonneg _) (M.Q_nonneg t))

theorem between_le (x : ℝ × ℝ) :
    M.between x ≤ |M.offset| * (M.P x.2 + M.Q x.2) + M.P x.2 + M.Q x.2 + 1 := by
  have h₁ := (M.mem_f (x.2 - M.start x.1)).2
  have h₂ := smoothTransition.le_one (x.1 / 3)
  have h₃ := add_nonneg (M.P_nonneg x.2) (M.Q_nonneg x.2)
  unfold between
  nlinarith [neg_abs_le M.offset, mul_nonneg (sub_nonneg.2 h₂) h₃]

theorem exists_le : ∃ B, ∀ x, M.between x ≤ B := by
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 5)).exists_bound_of_continuousOn
    (M.contDiff_P.continuous.add M.contDiff_Q.continuous).continuousOn
  refine ⟨|M.offset| * |C| + |C| + 1, fun x ↦ (M.between_le x).trans ?_⟩
  have h : M.P x.2 + M.Q x.2 ≤ |C| := by
    by_cases hx : x.2 ∈ Icc (0 : ℝ) 5
    · exact (le_abs_self _).trans ((hC x.2 hx).trans (le_abs_self C))
    · have hx' : x.2 < 1 / 4 ∨ 5 < x.2 := by
        rcases not_and_or.1 hx with h | h <;> rw [not_le] at h
        exacts [Or.inl (by linarith), Or.inr h]
      rw [M.P_support x.2 hx', M.Q_support x.2 hx', add_zero]
      exact abs_nonneg C
  nlinarith [abs_nonneg M.offset]

section Sweep

universe u

variable {ε : Type u} [InvolutiveNeg ε] {X Y : BordismPoints ε} {a : ε} {p q : ℝ → ℝ}
  {γ : CurveProfile p q} (S : SurfaceProfile γ γ) (hX : IsLineEnd X p a) (hY : IsLineEnd Y q a)
  (hγ : γ.fn = band M.f) (hS : S.fn = sheet M.births)
  (hp : ∀ t y, t ≤ 1 / 4 → band M.f (t, y) = p y)
  (hq : ∀ t y, 3 / 4 ≤ t → band M.f (t, y) = q y)

include hγ hS hp hq in
/-- The cell of two births on a moved elbow, and the same upside down, are sweeps. -/
theorem isSweep :
    TwoCell.IsSweep (X := X) (Y := Y) (K := γ.bordism hX hY) (K' := γ.bordism hX hY)
        (TwoCell.mk (S.bordism hX hY)) ∧
      TwoCell.IsSweep (X := X) (Y := Y) (K := γ.bordism hX hY) (K' := γ.bordism hX hY)
        (TwoCell.mk ((S.reverse 3).bordism hX hY)) := by
  have hend : ∀ x : ℝ × ℝ, x.1 < -3 ∨ 6 < x.1 → M.between x = M.f x.2 := fun x hx ↦ by
    rw [← (M.eq_of_not_mem (x := x) (fun h ↦ by rcases hx with hx | hx <;> linarith [h.1, h.2])).2]
    simp [moved, path, M.path_eq_zero x.1 hx]
  obtain ⟨B, hB⟩ := M.exists_le
  let T : SurfaceProfile γ γ := .ofSheet M.between M.isRegularFunction_between hB
    ⟨-3, fun s t y hs ↦ by rw [hγ]; simp [sheet, band, hend (s, t) (Or.inl hs)]⟩
    ⟨6, fun s t y hs ↦ by rw [hγ]; simp [sheet, band, hend (s, t) (Or.inr hs)]⟩
    ⟨1 / 4, by norm_num, fun s t y ht ↦ by
      rw [← hp (t - M.start s) y (by linarith [(M.start_mem s).1])]
      simp [sheet, band, between, M.P_support t (Or.inl ht), M.Q_support t (Or.inl ht)]⟩
    ⟨6, fun s t y ht ↦ by
      rw [← hq (t - M.start s) y (by linarith [(M.start_mem s).2])]
      simp [sheet, band, between, M.P_support t (Or.inr (by linarith)),
        M.Q_support t (Or.inr (by linarith))]⟩
  let U : SurfaceProfile γ γ := .ofSheet M.moved M.isRegularFunction_moved (B := 1)
    (fun x ↦ (M.mem_f _).2)
    ⟨-3, fun s t y hs ↦ by rw [hγ]; simp [sheet, band, moved, path, M.path_eq_zero s (Or.inl hs)]⟩
    ⟨6, fun s t y hs ↦ by rw [hγ]; simp [sheet, band, moved, path, M.path_eq_zero s (Or.inr hs)]⟩
    ⟨1 / 4, by norm_num, fun s t y ht ↦ by
      rw [← hp (t - M.path s) y (show t - M.path s ≤ _ by
        unfold path; linarith [(M.path_mem s).1])]
      simp [sheet, band, moved]⟩
    ⟨6, fun s t y ht ↦ by
      rw [← hq (t - M.path s) y (show _ ≤ t - M.path s by
        unfold path; linarith [(M.path_mem s).2])]
      simp [sheet, band, moved]⟩
  have hT : T.fn = sheet M.between := rfl
  have hU : U.fn = sheet M.moved := rfl
  set R := |B| + 8
  have hsign : ∀ F : ℝ × ℝ → ℝ,
      (∀ x : ℝ × ℝ, x.1 ∉ Ioo (0 : ℝ) 3 ∨ x.2 < -6 ∨ 6 < x.2 → F x = M.between x) →
      (∀ x, F x ≤ R) → ∀ x : ℝ × ℝ × ℝ, R < |x.1| ∨ R < |x.2.1| ∨ R < |x.2.2| →
        SignType.sign (sheet F x) = SignType.sign (sheet M.between x) := by
    intro F hF hFB x hx
    have hR : 8 ≤ R := le_add_of_nonneg_left (abs_nonneg B)
    rcases hx with hx | hx | hx
    · rw [sheet, sheet, hF (x.1, x.2.1) (Or.inl fun h ↦ by
        rcases lt_abs.1 hx with h' | h' <;> linarith [h.1, h.2])]
    · rw [sheet, sheet, hF (x.1, x.2.1) (Or.inr (by
        rcases lt_abs.1 hx with h' | h'
        exacts [Or.inr (by simp only; linarith), Or.inl (by simp only; linarith)]))]
    · have h₁ : R < (2 * x.2.2 - 1) ^ 2 := by rcases lt_abs.1 hx with h' | h' <;> nlinarith
      rw [sign_pos (by rw [sheet]; linarith [hFB (x.1, x.2.1)]),
        sign_pos (by rw [sheet]; linarith [hB (x.1, x.2.1), le_abs_self B])]
  have houtS : ∀ x : ℝ × ℝ, x.1 ∉ Ioo (0 : ℝ) 3 ∨ x.2 < -6 ∨ 6 < x.2 →
      M.births x = M.between x :=
    fun x hx ↦ hx.elim (fun h ↦ (M.eq_of_not_mem h).1) fun h ↦ (M.eq_of_far h).1
  have houtU : ∀ x : ℝ × ℝ, x.1 ∉ Ioo (0 : ℝ) 3 ∨ x.2 < -6 ∨ 6 < x.2 →
      M.moved x = M.between x :=
    fun x hx ↦ hx.elim (fun h ↦ (M.eq_of_not_mem h).2) fun h ↦ (M.eq_of_far h).2
  have hbS : ∀ x, M.births x ≤ R := fun x ↦ by
    have hs := M.mem_f (x.2 - M.start x.1)
    by_cases hx : x.1 ∈ Ioo (0 : ℝ) 3
    · have hm : MonotoneOn (fun s' ↦ M.births (s', x.2)) (Icc 0 3) :=
        monotoneOn_of_deriv_nonneg (convex_Icc _ _)
          (fun s' _ ↦
            (hasDerivAt_slices M.contDiff_births s' x.2).1.continuousAt.continuousWithinAt)
          (fun s' _ ↦ (hasDerivAt_slices M.contDiff_births s'
            x.2).1.differentiableAt.differentiableWithinAt)
          fun s' hs' ↦ by
            rw [interior_Icc] at hs'
            rw [(hasDerivAt_slices M.contDiff_births s' x.2).1.deriv]
            exact M.monotone_births hs' x.2
      have := hm ⟨hx.1.le, hx.2.le⟩ (right_mem_Icc.2 (by norm_num)) hx.2.le
      simp only [houtS (3, x.2) (Or.inl fun h ↦ h.2.false)] at this
      linarith [hB (3, x.2), le_abs_self B]
    · rw [houtS x (Or.inl hx)]
      linarith [hB x, le_abs_self B]
  have hrS : ∀ k ∈ Icc (0 : ℝ) 1,
      IsRegularFunction fun x ↦ (1 - k) * S.fn x + k * T.fn x := fun k hk ↦ by
    rw [hS, hT, sheet_combination]
    have hreg : IsRegularFunction M.births := by
      refine ⟨M.contDiff_births, fun x hx h0 ↦ ?_⟩
      have := (hS ▸ S.regular).fderiv_ne_zero (x.1, x.2, 1 / 2) (by simp [sheet, hx])
      refine this ?_
      rw [(hasFDerivAt_sheet M.contDiff_births _).fderiv, h0]
      norm_num
    exact isRegularFunction_sheet (M.isRegularFunction_combination hreg
      (fun x hx ↦ houtS x (Or.inl hx)) (fun s hs t ↦ M.monotone_births hs t) hk)
  have hrU : ∀ k ∈ Icc (0 : ℝ) 1,
      IsRegularFunction fun x ↦ (1 - k) * U.fn x + k * T.fn x := fun k hk ↦ by
    rw [hU, hT, sheet_combination]
    exact isRegularFunction_sheet (M.isRegularFunction_combination M.isRegularFunction_moved
      (fun x hx ↦ houtU x (Or.inl hx)) (fun s hs t ↦ M.monotone_moved hs t) hk)
  have hsS : ∃ R : ℝ, ∀ x : ℝ × ℝ × ℝ, R < |x.1| ∨ R < |x.2.1| ∨ R < |x.2.2| →
      SignType.sign (S.fn x) = SignType.sign (T.fn x) :=
    ⟨R, fun x hx ↦ by rw [hS, hT]; exact hsign _ houtS hbS x hx⟩
  have hsU : ∃ R : ℝ, ∀ x : ℝ × ℝ × ℝ, R < |x.1| ∨ R < |x.2.1| ∨ R < |x.2.2| →
      SignType.sign (U.fn x) = SignType.sign (T.fn x) :=
    ⟨R, fun x hx ↦ by
      rw [hU, hT]
      exact hsign _ houtU (fun x ↦ (M.mem_f _).2.trans (by simp only [R]; linarith [abs_nonneg B]))
        x hx⟩
  have hbound : ∀ s, |M.path s| ≤ 4 := fun s ↦
    abs_le.2 ⟨by unfold path; linarith [(M.path_mem s).1], (M.path_mem s).2⟩
  have e₁ : TwoCell.mk (S.bordism hX hY) = TwoCell.mk (U.bordism hX hY) :=
    (TwoCell.mk_eq_mk_iff.2 (S.isEquivalent_of_interpolation T hX hY hsS hrS)).trans
      (TwoCell.mk_eq_mk_iff.2 (U.isEquivalent_of_interpolation T hX hY hsU hrU)).symm
  have e₂ : TwoCell.mk ((S.reverse 3).bordism hX hY) = TwoCell.mk ((U.reverse 3).bordism hX hY) :=
    (S.mk_reverse_eq T hX hY 3 hsS hrS).trans (U.mk_reverse_eq T hX hY 3 hsU hrU).symm
  constructor
  · rw [e₁]
    exact U.isSweep_of_shear hX hY M.contDiff_path
      (fun s t y ↦ by rw [hγ, hU]; simp [sheet, band, moved])
      ⟨6, 0, fun s hs ↦ M.path_eq_zero s (Or.inl (by linarith)),
        fun s hs ↦ M.path_eq_zero s (Or.inr hs)⟩ ⟨4, hbound⟩
  · rw [e₂]
    exact (U.reverse 3).isSweep_of_shear hX hY (ℓ := fun s ↦ M.path (3 - s))
      (M.contDiff_path.comp (contDiff_const.sub contDiff_id))
      (fun s t y ↦ by rw [hγ]; simp [SurfaceProfile.reverse, hU, sheet, band, moved])
      ⟨6, 0, fun s hs ↦ M.path_eq_zero _ (Or.inr (by linarith)),
        fun s hs ↦ M.path_eq_zero _ (Or.inl (by linarith))⟩ ⟨4, fun s ↦ hbound _⟩

end Sweep

end ElbowMotion

end Canon.Bord2
