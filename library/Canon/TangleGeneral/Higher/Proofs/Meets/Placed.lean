import Canon.TangleGeneral.Higher.Proofs.Pairs.Flattened

/-!
# Birth members over squeezed planes are placed

Let a member have, in the coordinates of its plane, the height of a birth over a plane through the
axes of the rows, while the plane itself is squeezed: along the axis it reads the same coordinate,
it reads no row where the flat plane reads none, and the other rows and the coordinates off the
rows are small on the bounded part of the height.  Then its cuts are those of the flat member:
at a cut of a row a point without a motion lies below the box, the cuts off the rows are not met,
and along the axis nothing changes.  So it is placed on the intervals of a pair, and its critical
points lie on the graph of the profile.

## Main definitions

* `TangleGeneral.Higher.Member.IsSqueezedBirth p μ D`: birth heights read in squeezed planes.

## Main results

* `TangleGeneral.Higher.Member.IsSqueezedBirth.isPlaced_sheet`: **they are placed.**
* `TangleGeneral.Higher.Member.IsSqueezedBirth.slope_eq_zero_iff`,
  `IsSqueezedBirth.graphInBox_of_slope_eq_zero`: the critical points.
-/

open Set HigherBord
open TangleGeneral.Generation (GraphInBox)
open scoped ContDiff

noncomputable section

namespace TangleGeneral.Higher.Member

variable {k n l : ℕ} {p : Fin (n + 2)} {μ : ℝ × (Fin (l + 1) → ℝ) → ℝ}
  {D : ExtSimplex l → (Fin (n + 2) → ℝ) →L[ℝ] (Fin (k + (n + 1)) → ℝ)}
  {M : Member k (n + 1) l}

/-- **A member of birth height over a squeezed plane**: in the coordinates of its plane its height
is that over the frames `D`, whose planes contain the axes of the rows. -/
structure IsSqueezedBirth (M : Member k (n + 1) l) (p : Fin (n + 2))
    (μ : ℝ × (Fin (l + 1) → ℝ) → ℝ)
    (D : ExtSimplex l → (Fin (n + 2) → ℝ) →L[ℝ] (Fin (k + (n + 1)) → ℝ)) : Prop where
  /-- The flat planes contain the axes of the rows. -/
  hasRowAxes : ∀ s, HasRowAxes p (D s)
  /-- The height is that of a birth over them. -/
  height_eq : ∀ τ (s : ExtSimplex l), M.height (τ, s.1) = flatHeight p μ (D s τ, s.1)
  /-- The squeezed planes are onto the rows. -/
  onto : ∀ (s : ExtSimplex l) (w : Fin (k + (n + 1)) → ℝ),
    ∃ v, ∀ r, IsRow p r → M.dir s.1 v r = w r
  /-- Along the axis they read the same. -/
  axis : ∀ (s : ExtSimplex l) τ,
    M.dir s.1 τ (Fin.last (k + n)) = D s τ (Fin.last (k + n))
  /-- They read no row where the flat planes read none. -/
  offRows : ∀ (s : ExtSimplex l) τ, (∀ r, IsRow p r → D s τ r = 0) →
    ∀ r, IsRow p r → M.dir s.1 τ r = 0
  /-- Without coordinates off the rows and within the bounds the other rows are small. -/
  small_rows : ∀ (s : ExtSimplex l) τ, (∀ r, ¬ IsRow p r → D s τ r = 0) →
    |D s τ (Fin.last (k + n))| ≤ 4 →
      (∀ r, IsRow p r → r ≠ Fin.last (k + n) → |D s τ r| < 8) →
        ∀ r, IsRow p r → r ≠ Fin.last (k + n) → |M.dir s.1 τ r| < 8
  /-- At the heights of the box the coordinates off the rows are small. -/
  small_off : ∀ (s : ExtSimplex l) τ, |D s τ (Fin.last (k + n))| ≤ 4 →
    (∀ r, IsRow p r → |M.dir s.1 τ r| ≤ 9) →
      (∑ r, if IsRow p r then 0 else 3 * ((n : ℝ) + 2) * D s τ r ^ 2) ≤
          64 + (∑ r, if IsRow p r then (if r = Fin.last (k + n) then 0 else D s τ r ^ 2) else 0) →
        ∀ r, ¬ IsRow p r → |M.dir s.1 τ r| < 8

namespace IsSqueezedBirth

variable (h : M.IsSqueezedBirth p μ D) (hμ : ContDiff ℝ ∞ μ)
include h

/-- The height, split into the profile, the rows and the other coordinates. -/
theorem height_split (τ : Fin (n + 2) → ℝ) (s : ExtSimplex l) :
    M.height (τ, s.1) = μ (D s τ (Fin.last (k + n)), s.1) -
      (∑ r, if IsRow p r then (if r = Fin.last (k + n) then 0 else D s τ r ^ 2) else 0) +
      restSign p * ∑ r, if IsRow p r then 0 else 3 * ((n : ℝ) + 2) * D s τ r ^ 2 := by
  rw [h.height_eq, flatHeight, sub_eq_add_neg, add_assoc, ← Finset.sum_neg_distrib, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine congrArg _ (Finset.sum_congr rfl fun r _ ↦ ?_)
  unfold flatWeight
  split_ifs <;> ring

include hμ in
/-- The differential of the height along the plane. -/
theorem slope_eq (τ v : Fin (n + 2) → ℝ) (s : ExtSimplex l) :
    M.slope (τ, s.1) v =
      deriv (fun X ↦ μ (X, s.1)) (D s τ (Fin.last (k + n))) * D s v (Fin.last (k + n)) +
        2 * ∑ r, flatWeight p r * (D s τ r * D s v r) := by
  have hp : HasFDerivAt (fun τ : Fin (n + 2) → ℝ => (τ, s.1))
      (ContinuousLinearMap.inl ℝ (Fin (n + 2) → ℝ) (Fin (l + 1) → ℝ)) τ :=
    (hasFDerivAt_id τ).prodMk (hasFDerivAt_const s.1 τ)
  have h₁ : HasFDerivAt (fun τ ↦ M.height (τ, s.1)) (M.slope (τ, s.1)) τ :=
    HasFDerivAt.comp (g := M.height) τ
      ((M.smooth_height.differentiable (by simp) (τ, s.1)).hasFDerivAt :
        HasFDerivAt M.height (fderiv ℝ M.height (τ, s.1)) (τ, s.1)) hp
  let P := fun r ↦ (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (k + (n + 1)) ↦ ℝ) r).comp
    (D s)
  have hd : HasDerivAt (fun X ↦ μ (X, s.1))
      (deriv (fun X ↦ μ (X, s.1)) (D s τ (Fin.last (k + n)))) (D s τ (Fin.last (k + n))) :=
    ((hμ.comp (contDiff_id.prodMk contDiff_const)).differentiable (by simp) _).hasDerivAt
  have h₂ := (hd.comp_hasFDerivAt τ (P (Fin.last (k + n))).hasFDerivAt).add
    (HasFDerivAt.fun_sum (u := Finset.univ) fun r _ ↦
      ((P r).hasFDerivAt (x := τ).pow 2).const_mul (flatWeight (k := k) p r))
  rw [show (fun τ ↦ M.height (τ, s.1)) = fun τ ↦ flatHeight p μ (D s τ, s.1) from
    funext fun τ ↦ h.height_eq τ s] at h₁
  rw [h₁.unique h₂]
  simp [P, Finset.mul_sum]
  exact Finset.sum_congr rfl fun r _ ↦ by ring

/-- A vector of the plane on the axes of the rows. -/
theorem exists_rows_eq (s : ExtSimplex l) (w : Fin (k + (n + 1)) → ℝ) :
    ∃ v, D s v = fun r ↦ if IsRow p r then w r else 0 := by
  choose e he using fun r : {r // IsRow (k := k) p r} ↦ h.hasRowAxes s r.1 r.2
  refine ⟨∑ r : {r // IsRow (k := k) p r}, w r.1 • e r, funext fun r ↦ ?_⟩
  simp only [map_sum, map_smul, he, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    Pi.single_apply, mul_ite, mul_one, mul_zero]
  split_ifs with hr
  · rw [Finset.sum_eq_single ⟨r, hr⟩
      (fun b _ hb ↦ if_neg fun (e' : r = b.1) ↦ hb (Subtype.ext e'.symm)) (by simp)]
    simp
  · exact Finset.sum_eq_zero fun b _ ↦ if_neg fun (e' : r = b.1) ↦ hr (e' ▸ b.2)

include hμ in
/-- A point whose differential kills the vectors off the rows has no coordinate off the rows. -/
theorem eq_zero_of_not_isRow {τ : Fin (n + 2) → ℝ} {s : ExtSimplex l}
    (hc : ∀ e, (∀ r, IsRow p r → D s e r = 0) → M.slope (τ, s.1) e = 0)
    (r : Fin (k + (n + 1))) (hr : ¬ IsRow p r) : D s τ r = 0 := by
  obtain ⟨v, hv⟩ := h.exists_rows_eq s (D s τ)
  have hd : ∀ r, D s (τ - v) r = if IsRow p r then 0 else D s τ r := fun r ↦ by
    rw [map_sub, Pi.sub_apply, congrFun hv r]
    split_ifs <;> simp
  have h0 := hc (τ - v) fun r hr ↦ by rw [hd, if_pos hr]
  rw [h.slope_eq hμ, hd, if_pos (isRow_last p), mul_zero, zero_add] at h0
  have hsum : ∑ r, (if IsRow p r then 0 else 3 * ((n : ℝ) + 2) * D s τ r ^ 2) = 0 := by
    refine (mul_eq_zero.1 (?_ : restSign p * _ = 0)).resolve_left
      (by unfold restSign; split_ifs <;> norm_num)
    refine (Finset.mul_sum ..).trans (Eq.trans (Finset.sum_congr rfl fun r _ ↦ ?_)
      ((mul_eq_zero.1 h0).resolve_left two_ne_zero))
    rw [hd]
    unfold flatWeight
    split_ifs <;> ring
  have := (Finset.sum_eq_zero_iff_of_nonneg fun r _ ↦ by split_ifs <;> positivity).1 hsum r
    (Finset.mem_univ r)
  simpa [hr, show (n : ℝ) + 2 ≠ 0 by positivity] using this

include hμ in
/-- A point whose differential kills the vectors without coordinate along the axis is on it. -/
theorem eq_zero_of_ne_last {τ : Fin (n + 2) → ℝ} {s : ExtSimplex l}
    (hc : ∀ e, D s e (Fin.last (k + n)) = 0 → M.slope (τ, s.1) e = 0)
    (r : Fin (k + (n + 1))) (hr : r ≠ Fin.last (k + n)) : D s τ r = 0 := by
  by_cases hrow : IsRow p r
  · obtain ⟨v, hv⟩ := h.hasRowAxes s r hrow
    have h0 := hc v (by rw [hv, Pi.single_eq_of_ne hr.symm])
    rw [h.slope_eq hμ, hv, Pi.single_eq_of_ne hr.symm, mul_zero, zero_add] at h0
    simpa [Pi.single_apply, flatWeight, if_pos hrow, hr] using h0
  · exact h.eq_zero_of_not_isRow hμ (fun e he ↦ hc e (he _ (isRow_last p))) r hrow

include hμ in
/-- **The critical points** are those on the axis at the critical points of the profile. -/
theorem slope_eq_zero_iff (τ : Fin (n + 2) → ℝ) (s : ExtSimplex l) :
    M.slope (τ, s.1) = 0 ↔ (∀ r, r ≠ Fin.last (k + n) → D s τ r = 0) ∧
      deriv (fun X ↦ μ (X, s.1)) (D s τ (Fin.last (k + n))) = 0 := by
  refine ⟨fun h0 ↦ ?_, fun ⟨hz, hd⟩ ↦ ContinuousLinearMap.ext fun v ↦ ?_⟩
  · have hz := h.eq_zero_of_ne_last hμ (τ := τ) (s := s) fun e _ ↦ by simp [h0]
    refine ⟨hz, ?_⟩
    obtain ⟨v, hv⟩ := h.hasRowAxes s _ (isRow_last p)
    have e := h.slope_eq hμ τ v s
    simpa [h0, hv, Pi.single_apply, flatWeight, if_pos (isRow_last (k := k) p)] using e.symm
  · rw [h.slope_eq hμ, hd, zero_mul, zero_add, zero_apply]
    refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun r _ ↦ ?_)
    by_cases hr : r = Fin.last (k + n)
    · simp [hr, flatWeight, if_pos (isRow_last (k := k) p)]
    · simp [hz r hr]

/-- On the axis the height is that of the profile. -/
theorem height_of_axis {τ : Fin (n + 2) → ℝ} {s : ExtSimplex l}
    (hz : ∀ r, r ≠ Fin.last (k + n) → D s τ r = 0) :
    M.height (τ, s.1) = μ (D s τ (Fin.last (k + n)), s.1) := by
  rw [h.height_eq, flatHeight]
  refine add_eq_left.2 (Finset.sum_eq_zero fun r _ ↦ ?_)
  by_cases hr : r = Fin.last (k + n)
  · simp [hr, flatWeight, if_pos (isRow_last (k := k) p)]
  · simp [hz r hr]

variable {kk : Fin (k + n + 2) → ℕ} {I : ∀ i, IntSimplex (kk i) l} (hI : IsPairPlaced I μ)
  {τ : Fin (n + 2) → ℝ} {s : ExtSimplex l}
  (hbox : (M.sheet.path (τ, s.1), s) ∈ boxFamily I)
include hI hbox

omit h hI in
/-- In the box the horizontal coordinates are in their intervals. -/
theorem dir_mem_Ioo (r : Fin (k + (n + 1))) :
    M.dir s.1 τ r ∈ Ioo ((I r.castSucc).a 0 s) ((I r.castSucc).b (Fin.last _) s) :=
  M.sheet_path_castSucc (τ, s.1) r ▸ hbox r.castSucc

omit hI in
/-- In the box the axis is in its interval and the height in the last. -/
theorem axis_mem_Ioo :
    D s τ (Fin.last (k + n)) ∈ Ioo ((I (Fin.last (k + n)).castSucc).a 0 s)
        ((I (Fin.last (k + n)).castSucc).b (Fin.last _) s) ∧
      M.height (τ, s.1) ∈ Ioo ((I (Fin.last (k + (n + 1)))).a 0 s)
        ((I (Fin.last (k + (n + 1)))).b (Fin.last _) s) :=
  ⟨h.axis s τ ▸ dir_mem_Ioo hbox _, M.sheet_path_last (τ, s.1) ▸ hbox _⟩

/-- In the box the axis is within four and the height within three. -/
theorem abs_axis_le : |D s τ (Fin.last (k + n))| ≤ 4 ∧ |M.height (τ, s.1)| ≤ 3 := by
  obtain ⟨h₁, h₂⟩ := h.axis_mem_Ioo hbox
  exact ⟨abs_le.2 ⟨((hI.within_last 0 0 s).1.1.trans_lt h₁.1).le,
      (h₁.2.trans_le (hI.within_last _ 0 s).1.2).le⟩,
    abs_le.2 ⟨((hI.within_last 0 0 s).2.1.trans_lt h₂.1).le,
      (h₂.2.trans_le (hI.within_last 0 _ s).2.2).le⟩⟩

/-- The coordinates off the rows are small in the box. -/
theorem abs_dir_lt_eight {r : Fin (k + (n + 1))} (hr : ¬ IsRow p r) : |M.dir s.1 τ r| < 8 := by
  obtain ⟨hX, hH⟩ := h.abs_axis_le hI hbox
  refine h.small_off s τ hX (fun i hi ↦ ?_) ?_ r hr
  · by_cases hlast : i = Fin.last (k + n)
    · subst hlast
      rw [h.axis]
      linarith
    · have hlt : (i.castSucc : ℕ) < k + n :=
        (Fin.val_castSucc i).le.trans_lt (Fin.val_lt_last hlast)
      have e := dir_mem_Ioo hbox i
      exact abs_le.2 ⟨((hI.within _ hlt 0 s).1.trans_lt e.1).le,
        (e.2.trans_le (hI.within _ hlt _ s).2).le⟩
  · obtain ⟨hμ₁, hμ₂⟩ := hI.bound s _ ⟨(abs_le.1 hX).1, (abs_le.1 hX).2⟩
    obtain ⟨hh₁, hh₂⟩ := abs_le.1 hH
    have hnn : 0 ≤ ∑ r, if IsRow p r then
        (if r = Fin.last (k + n) then 0 else D s τ r ^ 2) else 0 :=
      Finset.sum_nonneg fun r _ ↦ by split_ifs <;> positivity
    rw [h.height_split] at hh₁ hh₂
    unfold restSign at hh₁ hh₂
    split_ifs at hh₁ hh₂ <;> linarith

include hμ in
/-- **A point on a cut of a horizontal direction moves along it**: some vector of the plane keeps
the coordinates from the cut on and moves the height. -/
theorem exists_slope_ne_zero {i : Fin (k + (n + 1))} {j : Fin (kk i.castSucc + 1)}
    (ha : (I i.castSucc).a j s ≤ M.dir s.1 τ i) (hb : M.dir s.1 τ i ≤ (I i.castSucc).b j s) :
    (∀ r, i ≤ r → IsRow p r) ∧
      ∃ e, (∀ r, i ≤ r → M.dir s.1 e r = 0) ∧ M.slope (τ, s.1) e ≠ 0 := by
  obtain ⟨hX, hH⟩ := h.abs_axis_le hI hbox
  have hbig : i ≠ Fin.last (k + n) → 8 ≤ |M.dir s.1 τ i| := fun hi ↦ by
    rcases hI.outside i.castSucc ((Fin.val_castSucc i).le.trans_lt
      (Fin.val_lt_last hi)) j s with e | e
    · exact le_abs.2 (Or.inr (by linarith))
    · exact le_abs.2 (Or.inl (by linarith))
  by_cases hrow : IsRow p i
  swap
  · exact absurd (hbig fun e ↦ hrow (e ▸ isRow_last p)) (h.abs_dir_lt_eight hI hbox hrow).not_ge
  have hup : ∀ r, i ≤ r → IsRow p r := fun r hr ↦ by
    obtain ⟨h₁, h₂⟩ := hrow
    have := Fin.le_def.1 hr
    exact ⟨by omega, by omega⟩
  refine ⟨hup, ?_⟩
  by_contra hc
  push Not at hc
  by_cases hi : i = Fin.last (k + n)
  · subst hi
    have hz := h.eq_zero_of_ne_last hμ (τ := τ) (s := s) fun e he ↦ hc e fun r hr ↦ by
      rw [Fin.last_le_iff.1 hr, h.axis, he]
    obtain ⟨h₁, h₂⟩ := h.axis_mem_Ioo hbox
    rw [h.height_of_axis hz] at h₂
    rw [h.axis] at ha hb
    rcases hI.first s _ h₁ h₂ j with e | e <;> linarith
  · have hz := h.eq_zero_of_not_isRow hμ (τ := τ) (s := s) fun e he ↦
      hc e fun r hr ↦ h.offRows s e he r (hup r hr)
    obtain ⟨r, hr, hne, hr8⟩ : ∃ r, IsRow p r ∧ r ≠ Fin.last (k + n) ∧ 8 ≤ |D s τ r| := by
      by_contra hno
      push Not at hno
      exact absurd (hbig hi) (h.small_rows s τ hz hX hno i hrow hi).not_ge
    have hμle := (hI.bound s _ ⟨(abs_le.1 hX).1, (abs_le.1 hX).2⟩).2
    have hsq : (64 : ℝ) ≤ D s τ r ^ 2 := by nlinarith [sq_abs (D s τ r)]
    have hle := Finset.single_le_sum
      (f := fun r ↦ if IsRow p r then (if r = Fin.last (k + n) then 0 else D s τ r ^ 2) else 0)
      (fun r _ ↦ by split_ifs <;> positivity) (Finset.mem_univ r)
    simp only [if_pos hr, if_neg hne] at hle
    have hoff : (∑ r, if IsRow p r then 0 else 3 * ((n : ℝ) + 2) * D s τ r ^ 2) = 0 :=
      Finset.sum_eq_zero fun r _ ↦ by
        split_ifs with hr'
        · rfl
        · simp [hz r hr']
    have h₂ := (h.axis_mem_Ioo hbox).2.1
    have hlo : -3 ≤ (I (Fin.last (k + (n + 1)))).a 0 s := (hI.within_last 0 0 s).2.1
    rw [h.height_split, hoff] at h₂
    linarith

include hμ in
/-- **The critical points in the box lie on the graph of the profile there.** -/
theorem graphInBox_of_slope_eq_zero (hs : M.slope (τ, s.1) = 0) :
    GraphInBox (m := k + n) I s (D s τ (Fin.last (k + n)))
      (μ (D s τ (Fin.last (k + n)), s.1)) := by
  obtain ⟨hz, -⟩ := (h.slope_eq_zero_iff hμ τ s).1 hs
  obtain ⟨hX, -⟩ := h.abs_axis_le hI hbox
  obtain ⟨h₁, h₂⟩ := h.axis_mem_Ioo hbox
  refine ⟨fun i hi ↦ ?_, h₁, ?_⟩
  · obtain ⟨r, rfl⟩ : ∃ r : Fin (k + (n + 1)), r.castSucc = i :=
      Fin.exists_castSucc_eq.2 fun e ↦ by rw [e] at hi; simp at hi
    have hne : r ≠ Fin.last (k + n) := fun e ↦ by simp [e] at hi
    have hlt : |M.dir s.1 τ r| < 8 := by
      by_cases hr : IsRow p r
      · exact h.small_rows s τ (fun a ha ↦ hz a fun e ↦ ha (e ▸ isRow_last p)) hX
          (fun a _ ha ↦ by rw [hz a ha, abs_zero]; norm_num) r hr hne
      · exact h.abs_dir_lt_eight hI hbox hr
    obtain ⟨e₁, e₂⟩ := abs_lt.1 hlt
    obtain ⟨e₃, e₄⟩ := dir_mem_Ioo hbox r
    constructor
    · rcases hI.outside r.castSucc hi 0 s with e | e
      · linarith [(I r.castSucc).lt 0 s]
      · linarith
    · rcases hI.outside r.castSucc hi (Fin.last _) s with e | e
      · linarith
      · linarith [(I r.castSucc).lt (Fin.last _) s]
  · exact h.height_of_axis hz ▸ h₂

omit hbox in
include hμ in
/-- **They are placed on intervals of a pair.** -/
theorem isPlaced_sheet : M.sheet.IsPlaced I := by
  refine Member.isPlaced_sheet_of_moving _ (fun τ s hbox i j ha hb ↦ ?_) fun τ s hbox hs j ↦ ?_
  · obtain ⟨hup, e, he, hne⟩ := h.exists_slope_ne_zero hμ hI hbox ha hb
    refine ⟨fun w ↦ ?_, e, he, hne⟩
    obtain ⟨v, hv⟩ := h.onto s w
    exact ⟨v, fun r hr ↦ hv r (hup r hr)⟩
  · obtain ⟨hz, hd⟩ := (h.slope_eq_zero_iff hμ τ s).1 hs
    have hg := h.graphInBox_of_slope_eq_zero hμ hI hbox hs
    rw [h.height_of_axis hz]
    exact hI.last s _ hg.2.1 hg.2.2 hd j

end IsSqueezedBirth

end TangleGeneral.Higher.Member
