import Canon.Lemmas.Bordism.Higher.Box
import Canon.Lemmas.CobordismGeneral.Sites.AxisBilin
import Canon.Lemmas.Tangle.Higher.TangSimplex
import Canon.Lemmas.TangleGeneral.BoxFamily
import Canon.TangleGeneral.Higher.Proofs.Birth.StepClass
import Canon.TangleGeneral.Higher.Proofs.Pairs.BendProfile
import Canon.TangleGeneral.Higher.Proofs.Pairs.FlatAxisData
import Canon.TangleGeneral.Higher.Proofs.SheetPatch

/-!
# The charts of the members of the moving long boxes

An aligned member whose height has a fold along the axis is, at a parameter, a birth chart of all
its points.  A birth height has such a fold when the profile has positive third derivative.  Over a
cell off the boundary of the long box the selected intervals have the box of the long box, and the
standard cubic takes each value near zero once, rising.

## Main definitions

* `TangleGeneral.Higher.Member.boxedCoords`: the coordinates of a member in the boxes.

## Main results

* `TangleGeneral.Higher.isAxisFunction_birthHeight`: birth heights have a fold.
* `TangleGeneral.Higher.Member.isBirthChart_sheet`: the chart of all points of aligned members.
* `TangleGeneral.Higher.exists_pairProfile_eq`: one rising point of the cubic at each value.
-/

open CategoryTheory Simplicial Opposite Set Function Canon Canon.Bordism HigherBord
open CobordismGeneral (IsAxisFunction CriticalData)
open CobordismGeneral.Generation (Coord cubeIndex)
open CobordismLow.Sites (pairProfile iteratedDeriv_pairProfile pairProfile_left pairProfile_right)
open TangleGeneral.Generation (chirality)
open TangleGeneral.Continuous
open TangleGeneral.Labels (LabelledSimplex pathStart baseMap)
open scoped ContDiff

attribute [local instance] RealGrassmannian.topology

noncomputable section

-- The third derivative is valued in a space of iterated linear maps, as in Mathlib's default.
set_option maxSynthPendingDepth 3

namespace TangleGeneral.Higher

variable {k n l : ℕ}

/-- **A birth height has a fold along the axis** where the third derivative of the profile is
positive. -/
theorem isAxisFunction_birthHeight {p : Fin (n + 1)} {μ : ℝ × (Fin (l + 1) → ℝ) → ℝ}
    (hμ : ContDiff ℝ ∞ μ) (σ : Fin (l + 1) → ℝ)
    (h₃ : ∀ X, 0 < iteratedDeriv 3 (fun x ↦ μ (x, σ)) X) :
    IsAxisFunction (fun τ ↦ birthHeight p μ (τ, σ)) p := by
  let π : Fin (n + 1) → (Fin (n + 1) → ℝ) →L[ℝ] ℝ := fun i ↦
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + 1) ↦ ℝ) i
  let A : (Fin (n + 1) → ℝ) →L[ℝ] (Fin (n + 1) → ℝ) →L[ℝ] ℝ :=
    ∑ i, (axisSign p i • π i).smulRight (π i)
  have hA : ∀ u v, A u v = ∑ i, axisSign p i * u i * v i := fun u v ↦ by
    simp [A, π]
  have h0 : ∀ i, axisSign p i * (Pi.single p (1 : ℝ) : Fin (n + 1) → ℝ) i = 0 := fun i ↦ by
    rcases eq_or_ne i p with rfl | h
    · simp [axisSign_self]
    · simp [h]
  have e : (fun τ ↦ birthHeight p μ (τ, σ)) = fun τ ↦ μ (τ p, σ) + A τ τ := funext fun τ ↦ by
    simp only [birthHeight, hA]
    exact congrArg _ (Finset.sum_congr rfl fun i _ ↦ by ring)
  rw [e]
  refine CobordismGeneral.Sites.isAxisFunction_axisBilin (g := fun x ↦ μ (x, σ))
    ((hμ.comp (contDiff_id.prodMk contDiff_const)).of_le (WithTop.coe_le_coe.2 le_top)) h₃
    (fun v ↦ by simp [hA, h0]) (fun v ↦ ?_) (fun v hv h ↦ ?_) fun v hv h ↦ ?_
  · rw [hA]
    exact Finset.sum_eq_zero fun i _ ↦ by rw [mul_right_comm, h0, zero_mul]
  all_goals
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hv
    rw [hA]
  · refine Finset.sum_neg' (fun a _ ↦ ?_) ⟨i, Finset.mem_univ _, ?_⟩
    · rcases lt_or_ge a p with ha | ha
      · simp [axisSign, ha, ← sq, sq_nonneg]
      · simp [h a ha]
    · have hip : i < p := not_le.1 fun e' ↦ hi (h i e')
      simp only [axisSign, hip, if_true]
      have := mul_self_pos.2 hi
      linarith
  · refine Finset.sum_pos' (fun a _ ↦ ?_) ⟨i, Finset.mem_univ _, ?_⟩
    · rcases le_or_gt a p with ha | ha
      · simp [h a ha]
      · simp [axisSign, ha.not_gt, ha.ne', ← sq, sq_nonneg]
    · have hip : p < i := not_le.1 fun e' ↦ hi (h i e')
      simp only [axisSign, hip.not_gt, hip.ne', if_false]
      have := mul_self_pos.2 hi
      linarith

namespace Member

variable (M : Member k n l) {kk : Fin (k + (n + 1)) → ℕ}

/-- The coordinates of the plane at a parameter whose points are in the boxes. -/
def boxedCoords (I : ∀ i, IntSimplex (kk i) l) (s : ExtSimplex l) : Set (Fin (n + 1) → ℝ) :=
  {τ | (M.sheet.path (τ, s.1), s) ∈ boxFamily I}

/-- The boxed coordinates are open. -/
theorem isOpen_boxedCoords (I : ∀ i, IntSimplex (kk i) l) (s : ExtSimplex l) :
    IsOpen (M.boxedCoords I s) :=
  (isOpen_boxes I).preimage
    ((M.sheet.smooth_path.continuous.comp (Continuous.prodMk_left s.1)).prodMk continuous_const)

/-- The parametrisation at a parameter is an immersion. -/
theorem injective_fderiv_sheet_path (τ : Fin (n + 1) → ℝ) (s : ExtSimplex l) :
    Injective (fderiv ℝ (fun x ↦ M.sheet.path (x, s.1)) τ) := by
  have e : fderiv ℝ (fun x ↦ M.sheet.path (x, s.1)) τ = (fderiv ℝ M.sheet.path (τ, s.1)).comp
      ((ContinuousLinearMap.id ℝ (Fin (n + 1) → ℝ)).prod 0) :=
    ((M.sheet.smooth_path.differentiable (by simp) _).hasFDerivAt.comp τ
      ((hasFDerivAt_id τ).prodMk (hasFDerivAt_const s.1 τ))).fderiv
  refine (injective_iff_map_eq_zero _).2 fun v hv ↦
    (injective_iff_map_eq_zero _).1
      (injective_of_horizontalIncl (M.turn_zero s ▸ M.injective_turn (s, 0))) v ?_
  rw [e] at hv
  have hv' : horizontalIncl k n (M.dir s.1 v) + M.slope (τ, s.1) v • lastUnit k n = 0 :=
    (M.fderiv_sheet_path τ v s.1).symm.trans hv
  funext r
  simpa [horizontalIncl, lastUnit, Fin.castSucc_ne_last] using congrFun hv' r.castSucc

variable {M} {p : Fin (n + 1)} (hp : M.IsAligned p)
  {s : ExtSimplex l} (hfold : IsAxisFunction (fun τ ↦ M.height (τ, s.1)) p)

include hp

/-- The last horizontal coordinates with a time read the coordinates up to the axis. -/
theorem sheet_path_row (τ : Fin (n + 1) → ℝ) {i : Fin (n + 1)} (hi : i ≤ p)
    (hi' : (p : ℕ) + 1 ≤ n + i) {r : Fin (k + (n + 1))}
    (hr : (r : ℕ) + (p + 1) = k + n + i) : M.sheet.path (τ, s.1) r = τ i := by
  have h := Fin.le_def.1 hi
  obtain ⟨r, rfl⟩ : ∃ r' : Fin (k + n), r'.castSucc = r :=
    Fin.exists_castSucc_eq.2 fun e ↦ by simp [e] at hr; omega
  simp only [Fin.val_castSucc] at hr
  rw [M.sheet_path_castSucc]
  exact hp s τ i hi r (by omega) (by omega)

include hfold

/-- **The chart of all points of an aligned member at a parameter.** -/
theorem isBirthChart_sheet :
    IsBirthChart (l := 0) p {y | ∃ τ, y.2.1 = M.sheet.path (τ, s.1)} univ
      (fun q ↦ M.sheet.path (q.1, s.1)) (fun q ↦ M.height (q.1, s.1)) 0 where
  isOpen := isOpen_univ
  contDiffOn := (M.sheet.smooth_path.comp (contDiff_fst.prodMk contDiff_const)).contDiffOn
  injective_fderiv q _ := M.injective_fderiv_sheet_path q.1 s
  injOn q _ q' _ e := by
    obtain ⟨he, hs⟩ := Prod.mk.inj e
    refine Prod.ext ?_ hs
    exact (M.sheet.coord_path q.1 s).symm.trans
      ((congrArg (fun y ↦ M.sheet.coord (y, s.1)) he).trans (M.sheet.coord_path q'.1 s))
  mem_iff y _ := ⟨fun ⟨τ, h⟩ ↦ ⟨τ, trivial, h.symm⟩, fun ⟨τ, _, h⟩ ↦ ⟨τ, h.symm⟩⟩
  contDiff_height := M.smooth_height.comp (contDiff_fst.prodMk contDiff_const)
  isAxisFunction _ := hfold
  contDiff_shift := contDiff_const
  shift_axis _ := rfl
  last_eq q _ := M.sheet_path_last _
  row_eq q _ i hi hi' := (sheet_path_row hp q.1 hi hi' (by
    have := Fin.le_def.1 hi
    simp
    omega)).trans (add_zero _).symm

end Member

/-! ### The levels of the standard cubic -/

/-- The standard cubic takes a value beyond two once, rising, within three of the origin. -/
theorem exists_pairProfile_eq {t v : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (hv : v ∈ Ioo (-3 : ℝ) 3)
    (hv' : v < -2 ∨ 2 < v) :
    ∃ X ∈ Ioo (-3 : ℝ) 3, pairProfile t X = v ∧ 0 < deriv (pairProfile t) X ∧
      ∀ Y, pairProfile t Y = v → Y = X := by
  have hc : ContinuousOn (pairProfile t) (Icc (-3) 3) := by
    unfold pairProfile
    fun_prop
  obtain ⟨X, hX, hXv⟩ := intermediate_value_Icc (by norm_num) hc
    (show v ∈ Icc (pairProfile t (-3)) (pairProfile t 3) from
      ⟨(pairProfile_left ht.1 le_rfl).trans hv.1.le, hv.2.le.trans (pairProfile_right ht.1 le_rfl)⟩)
  -- the solutions are beyond one, on the side of the value
  have hfar : ∀ Y, pairProfile t Y = v → 1 < Y ^ 2 ∧ 0 < Y * v := fun Y hY ↦ by
    rw [pairProfile] at hY
    obtain ⟨h₀, h₁⟩ := ht
    constructor
    · by_contra hn
      obtain ⟨h₂, h₃⟩ := abs_le.1 (abs_le_one_iff_mul_self_le_one.2
        (show Y * Y ≤ 1 by rw [← sq]; exact not_lt.1 hn))
      have h₄ : abs (Y ^ 3) ≤ 1 := (abs_pow Y 3).trans_le
        (pow_le_one₀ (abs_nonneg Y) (abs_le.2 ⟨h₂, h₃⟩))
      have h₅ : abs ((1 - 2 * t) * Y) ≤ 1 := (abs_mul _ Y).trans_le
        (mul_le_one₀ (abs_le.2 ⟨by linarith, by linarith⟩) (abs_nonneg Y) (abs_le.2 ⟨h₂, h₃⟩))
      obtain ⟨a₁, a₂⟩ := abs_le.1 h₄
      obtain ⟨b₁, b₂⟩ := abs_le.1 h₅
      rcases hv' with hv' | hv' <;> linarith
    · by_contra hn
      rcases hv' with hv' | hv'
      · have hY0 : 0 ≤ Y := by nlinarith
        nlinarith [mul_nonneg (mul_nonneg h₀ hY0) zero_le_three, sq_nonneg (Y - 1),
          mul_nonneg hY0 (sq_nonneg (Y - 1))]
      · have hY0 : Y ≤ 0 := by nlinarith
        nlinarith [mul_nonneg (mul_nonneg h₀ (neg_nonneg.2 hY0)) zero_le_three,
          sq_nonneg (Y + 1), mul_nonneg (neg_nonneg.2 hY0) (sq_nonneg (Y + 1))]
  refine ⟨X, ⟨lt_of_le_of_ne hX.1 fun e ↦ ?_, lt_of_le_of_ne hX.2 fun e ↦ ?_⟩, hXv, ?_,
    fun Y hY ↦ ?_⟩
  · linarith [pairProfile_left ht.1 (e ▸ le_rfl : X ≤ -3), hv.1]
  · linarith [pairProfile_right ht.1 (e ▸ le_rfl : 3 ≤ X), hv.2]
  · rw [(iteratedDeriv_pairProfile t X).1]
    linarith [(hfar X hXv).1, ht.1]
  · obtain ⟨h₁, h₂⟩ := hfar Y hY
    obtain ⟨h₃, h₄⟩ := hfar X hXv
    by_contra hne
    have h : Y ^ 2 + Y * X + X ^ 2 = 3 * (1 - 2 * t) := by
      rw [pairProfile] at hY hXv
      refine mul_left_cancel₀ (sub_ne_zero.2 hne) ?_
      linear_combination 2 * hY - 2 * hXv
    have hYX : 0 < Y * X := pos_of_mul_pos_left
      (show 0 < Y * X * v ^ 2 by nlinarith [mul_pos h₂ h₄]) (sq_nonneg v)
    nlinarith [ht.1, sq_nonneg (Y - X), sq_nonneg (Y * X - 1),
      mul_lt_mul'' h₁ h₃ zero_le_one zero_le_one]

namespace Member

variable {m : ℕ} {M : Member k (m + 1) l} {p : Fin (m + 2)} {T : (Fin (l + 1) → ℝ) → ℝ}
  {K : Fin (k + m + 2) → SimplexCategory} (g : K ⟶ cubeIndex (k + m + 2))
  (hg : ∀ i, Surjective (g i).toOrderHom)

include hg

/-- Off the boundary the selected intervals have the box of the long box. -/
theorem mem_boxFamily_longIntervals_reindex_iff {y : Fin (k + m + 2) → ℝ} {s : ExtSimplex l} :
    (y, s) ∈ boxFamily (fun i ↦ (longIntervals (k + m) l i).reindex (g i).toOrderHom) ↔
      (y, s) ∈ boxFamily (longIntervals (k + m) l) := by
  have h0 : ∀ i, (g i).toOrderHom 0 = 0 := fun i ↦ by
    obtain ⟨x, hx⟩ := hg i 0
    exact le_antisymm (hx ▸ (g i).toOrderHom.monotone (Fin.zero_le x)) (Fin.zero_le _)
  have h1 : ∀ i, (g i).toOrderHom (Fin.last _) = Fin.last _ := fun i ↦ by
    obtain ⟨x, hx⟩ := hg i (Fin.last _)
    exact le_antisymm (Fin.le_last _) (hx ▸ (g i).toOrderHom.monotone (Fin.le_last x))
  refine forall_congr' fun i ↦ ?_
  show _ ∧ _ ↔ _ ∧ _
  simp only [IntSimplex.reindex, h0, h1]

end Member

/-- The whole member is one of its trimmings. -/
theorem hasBirthFormNear_simplexMembers {X : Type} [TopologicalSpace X]
    {π : C(X, Plane k (n + 1))} {p : Fin (n + 1)}
    {Q : CriticalData (n + 1) (FramedLabel (k + n) n) → Prop} {kk : Fin (k + (n + 1)) → ℕ}
    (σ : LabelledSimplex (r := 0) (pathStart (markProj π (Mark k n))) kk l) {s : ExtSimplex l}
    (h : HasBirthForm p Q (simplexMembers σ s)) :
    HasBirthFormNear p Q (simplexMembers σ s) :=
  (hasBirthFormNear_simplexMembers_iff σ s).2 ⟨1, ⟨zero_lt_one, le_rfl⟩, h.regrid _ _⟩

end TangleGeneral.Higher
