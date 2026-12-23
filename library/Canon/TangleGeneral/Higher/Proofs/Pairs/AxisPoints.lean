import Canon.TangleGeneral.Higher.Proofs.Classes.Middle
import Canon.TangleGeneral.Higher.Proofs.Morse.Centred
import Canon.TangleGeneral.Higher.Proofs.Morse.OffHorizontal
import Canon.TangleGeneral.Higher.Proofs.Pairs.Bend
import Canon.TangleGeneral.Higher.Proofs.Pairs.FlatMarks

/-!
# The new points of flat birth members

In any basis of its planes a flat birth member passes over the critical points of its profile at
the points with these abscissae and values and the other coordinates zero, and these are its
horizontal points.  Over the step after the index of the axis those at which the profile is convex
are old and those at which it is concave are new, so with one concave point the member is in the
middle of this step with one new point.

## Main definitions

* `TangleGeneral.Higher.axisPoint`: the point over an abscissa and a value.

## Main results

* `TangleGeneral.Higher.Member.IsFlatBirth.isPoint_horizontal_iff`: the horizontal points.
* `TangleGeneral.Higher.Member.IsFlatBirth.isPoint_newMarking_iff`: **the new points.**
* `TangleGeneral.Higher.Member.IsFlatBirth.mem_oneNewSub`: **one new point.**
-/

open CategoryTheory Opposite Set Function HigherBord HigherTangle CobordismGeneral
open TangleGeneral.Continuous
open TangleGeneral.Labels (LabelledSimplex baseMap pathStart ofTang)
open scoped ContDiff

noncomputable section

namespace TangleGeneral.Higher

/-- The point with the abscissa and the height given and the other coordinates zero. -/
def axisPoint (j : ℕ) (X h : ℝ) : Fin (j + 2) → ℝ :=
  Fin.snoc (Fin.snoc (0 : Fin j → ℝ) X : Fin (j + 1) → ℝ) h

/-- The abscissa of the point. -/
theorem axisPoint_axis (j : ℕ) (X h : ℝ) : axisPoint j X h (Fin.last j).castSucc = X := by
  simp [axisPoint]

/-- **The point lies in a box as the graph through it does.** -/
theorem axisPoint_mem_boxFamily_iff {j l : ℕ} {kk : Fin (j + 2) → ℕ}
    {I : ∀ i, IntSimplex (kk i) l} {X h : ℝ} {s : ExtSimplex l} :
    (axisPoint j X h, s) ∈ boxFamily I ↔ Generation.GraphInBox (m := j) I s X h := by
  refine ⟨fun hb ↦ ⟨fun i hi ↦ ?_, ?_, ?_⟩, fun ⟨h₀, hX, hh⟩ i ↦ ?_⟩
  · obtain ⟨r, rfl⟩ : ∃ r : Fin j, r.castSucc.castSucc = i := ⟨⟨i, hi⟩, rfl⟩
    simpa [axisPoint] using hb r.castSucc.castSucc
  · simpa [axisPoint] using hb (Fin.last j).castSucc
  · simpa [axisPoint] using hb (Fin.last (j + 1))
  · induction i using Fin.lastCases with
    | last => simpa [axisPoint] using hh
    | cast i =>
      induction i using Fin.lastCases with
      | last => simpa [axisPoint] using hX
      | cast r => simpa [axisPoint] using h₀ r.castSucc.castSucc r.2

namespace Member

variable {k n l : ℕ} {M : Member k (n + 1) l} {p : Fin (n + 2)}
  {μ : ℝ × (Fin (l + 1) → ℝ) → ℝ}

/-- A flat aligned birth member passes over an axis point at the value of the profile. -/
theorem sheet_path_axis (hp : M.IsAligned p) (hf : M.IsFlat p)
    (hheight : M.height = birthHeight p μ) (X : ℝ) (s : ExtSimplex l) :
    M.sheet.path (Pi.single p X, s.1) = axisPoint (k + n) X (μ (X, s.1)) := by
  funext i
  induction i using Fin.lastCases with
  | last =>
    exact (Member.sheet_path_axis_last hheight X s.1).trans
      (Fin.snoc_last (α := fun _ : Fin (k + n + 2) ↦ ℝ) _ _).symm
  | cast i =>
    refine (M.sheet_path_castSucc (Pi.single p X, s.1) i).trans
      (Eq.trans ?_ (Fin.snoc_castSucc (α := fun _ : Fin (k + n + 2) ↦ ℝ) _ _ _).symm)
    induction i using Fin.lastCases with
    | last =>
      exact ((hp.dir_axis s _).trans (Pi.single_eq_same (M := fun _ : Fin (n + 2) ↦ ℝ) p X)).trans
        (Fin.snoc_last (α := fun _ : Fin (k + n + 1) ↦ ℝ) _ _).symm
    | cast r =>
      exact (hf.dir_single hp s X (r := r.castSucc) r.2).trans
        (Fin.snoc_castSucc (α := fun _ : Fin (k + n + 1) ↦ ℝ) X (0 : Fin (k + n) → ℝ) r).symm

namespace IsFlatBirth

variable (h : M.IsFlatBirth p μ) (hμ : ContDiff ℝ ∞ μ)

include h hμ

/-- The slope vanishes only over the critical points of the profile. -/
theorem exists_axisPoint_of_slope_eq_zero {τ : Fin (n + 2) → ℝ} {s : ExtSimplex l}
    (h0 : M.slope (τ, s.1) = 0) :
    ∃ X, deriv (fun t ↦ μ (t, s.1)) X = 0 ∧
      M.sheet.path (τ, s.1) = axisPoint (k + n) X (μ (X, s.1)) := by
  obtain ⟨M', A, hA, hp, hf, hh, hpath⟩ := h.exists_aligned hμ s
  obtain ⟨τ, rfl⟩ := hA τ
  obtain ⟨hτ, hd⟩ := (M'.slope_eq_zero_iff_axis hμ hh τ s.1).1
    ((Member.slope_basis_eq_zero_iff hpath hA τ).1 h0)
  exact ⟨τ p, hd, by rw [hpath, hτ, sheet_path_axis hp hf hh, ← hτ]⟩

/-- Over each critical point of the profile the slope vanishes. -/
theorem exists_slope_eq_zero {s : ExtSimplex l} {X : ℝ} (hd : deriv (fun t ↦ μ (t, s.1)) X = 0) :
    ∃ τ, M.sheet.path (τ, s.1) = axisPoint (k + n) X (μ (X, s.1)) ∧ M.slope (τ, s.1) = 0 := by
  obtain ⟨M', A, hA, hp, hf, hh, hpath⟩ := h.exists_aligned hμ s
  exact ⟨A (Pi.single p X), by rw [hpath, sheet_path_axis hp hf hh],
    (Member.slope_basis_eq_zero_iff hpath hA _).2 ((M'.slope_eq_zero_iff_axis hμ hh _ _).2
      ⟨by rw [Pi.single_eq_same], by rwa [Pi.single_eq_same]⟩)⟩

/-- **The data at a point of the member** with a mark reading a basis there. -/
theorem hasFrameData {v : Mark k (n + 1)} {s : ExtSimplex l} (hv : ReadsBasis p v (M.dir s.1))
    {U : Set (Canon.Bordism.Ambient (k + (n + 2)))}
    {e : Canon.Bordism.Ambient (k + (n + 2))}
    (hU : ∀ q ∈ U, ∃ τ, q.2 = M.sheet.path (τ, s.1)) {Q : CriticalData (n + 2) → Prop}
    (hQs : ∀ X, deriv (fun t ↦ μ (t, s.1)) X = 0 → e.2 = axisPoint (k + n) X (μ (X, s.1)) →
      ∀ J : CriticalData (n + 2),
        (deriv (deriv fun t ↦ μ (t, s.1)) X < 0 → J.IsMorse ((p : ℕ) + 1)) →
        (0 < deriv (deriv fun t ↦ μ (t, s.1)) X → J.IsMorse p) →
        (deriv (deriv fun t ↦ μ (t, s.1)) X = 0 → 0 < iteratedDeriv 3 (fun t ↦ μ (t, s.1)) X →
          J.IsBirth p) → Q J) : HasFrameData Q U e v := by
  obtain ⟨M', A, hA, halign, hflat, hh, hpath, hread⟩ := h.exists_aligned_read hμ hv
  refine Member.hasFrameData_of_axis hμ hh (hread s) (fun q hq ↦ ?_)
    fun X hd he J ↦ hQs X hd (he.trans (sheet_path_axis halign hflat hh X s)) J
  obtain ⟨τ, hτ⟩ := hU q hq
  obtain ⟨τ, rfl⟩ := hA τ
  exact ⟨τ, hτ.trans (hpath τ)⟩

end IsFlatBirth

/-! ### The points of the tangles -/

variable {d : (Fin (k + (n + 2)) → SimplexCategory)ᵒᵖ} {L : SimplexCategoryᵒᵖ}
  {M : Member k (n + 1) L.unop.len} {μ : ℝ × (Fin (L.unop.len + 1) → ℝ) → ℝ}
  {I : ∀ i, IntSimplex (d.unop i).len L.unop.len}

namespace IsFlatBirth

variable (h : M.IsFlatBirth p μ) (hμ : ContDiff ℝ ∞ μ) (hI : M.sheet.IsPlaced I)
  (v : Mark k (n + 1))

include h hμ

/-- **The horizontal points** are those over the critical points of the profile, in the box. -/
theorem isPoint_horizontal_iff {y : Fin (k + (n + 2)) → ℝ} {s : ExtSimplex L.unop.len} :
    (horizontalMarking (pathStart (markProj (baseMap 0 k (n + 2)) (Mark k (n + 1))))).IsPoint
      (((constMark k (n + 2) v).app d).app L (M.sheet.tangle hI)) y s ↔
      ∃ X, deriv (fun t ↦ μ (t, s.1)) X = 0 ∧ y = axisPoint (k + n) X (μ (X, s.1)) ∧
        (y, s) ∈ boxFamily I := by
  constructor
  · rintro ⟨hy, hh⟩
    obtain ⟨hbox, τ, hτ⟩ := M.sheet.mem_carrier_iff.1 hy
    obtain rfl : y = M.sheet.path (τ, s.1) := hτ
    obtain ⟨X, hd, e⟩ := h.exists_axisPoint_of_slope_eq_zero hμ
      ((M.verticalSpace_horizontal_iff hI hbox).1 hh)
    exact ⟨X, hd, e, hbox⟩
  · rintro ⟨X, hd, rfl, hbox⟩
    obtain ⟨τ, hτ, h0⟩ := h.exists_slope_eq_zero hμ hd
    rw [← hτ] at hbox ⊢
    exact ⟨M.sheet.mem_carrier_iff.2 ⟨hbox, τ, rfl⟩,
      (M.verticalSpace_horizontal_iff hI hbox).2 h0⟩

variable (g : C(ExtSimplex L.unop.len, Mark k (n + 1)))

/-- **Over a concave critical point the value is bad** for a class within the step after the index
of the axis, with any marks. -/
theorem isBadAt_of_concave {Q : CriticalData (n + 2) → Prop} {hQ : IsScaleInvariant Q}
    (hQp : ∀ J, Q J → J.IsInFiltration ((p : ℕ) + 1)) {s : ExtSimplex L.unop.len} {X : ℝ}
    (hd : deriv (fun t ↦ μ (t, s.1)) X = 0) (hd' : deriv (deriv fun t ↦ μ (t, s.1)) X < 0)
    (hbox : (axisPoint (k + n) X (μ (X, s.1)), s) ∈ boxFamily I) :
    IsBadAt (classCondition k Q hQ)
      (simplexMembers (movingValue g (((ofTang 0 k (n + 2)).app d).app L (M.sheet.tangle hI))) s)
      ((0 : ℕ → ℝ), axisPoint (k + n) X (μ (X, s.1))) := by
  intro lab hlab hgood
  obtain ⟨M', A, hA, hp, hf, hh, hpath⟩ := h.exists_aligned hμ s
  have e := sheet_path_axis hp hf hh X s
  obtain ⟨J, T, -, hJ, hH⟩ := Member.exists_axis_data_of_good hI
    g Q hμ hh hA hpath
    (X := X) (by rwa [e]) hd fun z hz ↦ by
      rw [e] at hz ⊢
      obtain rfl : lab = z := Option.some_injective _ (hlab.symm.trans hz)
      exact hgood
  refine CriticalData.not_isInFiltration_of_neg (f := T.symm.toLinearMap ∘ₗ upToAxis p)
    (T.symm.injective.comp injective_upToAxis) (fun x hx ↦ ?_) (hQp J hJ)
  rw [hH]
  simpa using (axisHessian_upToAxis hd'.le x).2 hd' hx

/-- **The new points over the step after the index of the axis**, for a profile with nondegenerate
critical points: those over its concave ones. -/
theorem isPoint_newMarking_iff (hg : ∀ s, ReadsBasis p (g s) (M.dir s.1))
    (hne : ∀ (s : ExtSimplex L.unop.len) X, deriv (fun t ↦ μ (t, s.1)) X = 0 →
      deriv (deriv fun t ↦ μ (t, s.1)) X ≠ 0)
    {y : Fin (k + (n + 2)) → ℝ} {s : ExtSimplex L.unop.len} :
    (newMarking (baseMap 0 k (n + 2)) (filtrationCondition k (n + 1) ((p : ℕ) + 1))).IsPoint
      (K := d) (L := L)
      (movingValue g (((ofTang 0 k (n + 2)).app d).app L (M.sheet.tangle hI))) y s ↔
      ∃ X, deriv (fun t ↦ μ (t, s.1)) X = 0 ∧ deriv (deriv fun t ↦ μ (t, s.1)) X < 0 ∧
        y = axisPoint (k + n) X (μ (X, s.1)) ∧ (y, s) ∈ boxFamily I := by
  constructor
  · rintro ⟨hh, hbad⟩
    obtain ⟨X, hd, rfl, hbox⟩ := (h.isPoint_horizontal_iff hμ hI (g s)).1 hh
    refine ⟨X, hd, (hne s X hd).lt_or_gt.resolve_right fun hpos ↦ ?_, rfl, hbox⟩
    have he := mem_union_simplexMembers
      (movingValue g (((ofTang 0 k (n + 2)).app d).app L (M.sheet.tangle hI))) hh.1
    refine hbad _ (label_simplexMembers_of_mem _ he) (h.hasFrameData hμ (hg s)
      (fun q hq ↦ ((Sheet.mem_carrier_iff _).1 (mem_union_stableTuple.1 hq).2).2)
      fun X' _ heq J _ hpos' _ ↦ ?_)
    obtain rfl : X = X' := by
      simpa only [axisPoint_axis] using congrFun heq (Fin.last (k + n)).castSucc
    exact J.isInFiltration_succ.2 (Or.inl ⟨_, le_rfl, hpos' hpos⟩)
  · rintro ⟨X, hd, hd', rfl, hbox⟩
    exact ⟨(h.isPoint_horizontal_iff hμ hI (g s)).2 ⟨X, hd, rfl, hbox⟩,
      h.isBadAt_of_concave hμ hI g (fun _ hJ ↦ hJ) hd hd' hbox⟩

omit hI in
/-- **A member with one concave point is in the middle with one new point**, when the point does
not move and the box does not see the parameter there. -/
theorem mem_oneNewSub (hI : M.sheet.IsPlaced I) (hP : IsPairPlaced (j := k + n) I μ)
    (hg : ∀ s, ReadsBasis p (g s) (M.dir s.1))
    (hne : ∀ (s : ExtSimplex L.unop.len) X, deriv (fun t ↦ μ (t, s.1)) X = 0 →
      deriv (deriv fun t ↦ μ (t, s.1)) X ≠ 0)
    {X₀ h₀ : ℝ}
    (hX₀ : ∀ s : ExtSimplex L.unop.len, deriv (fun t ↦ μ (t, s.1)) X₀ = 0 ∧
      deriv (deriv fun t ↦ μ (t, s.1)) X₀ < 0 ∧ μ (X₀, s.1) = h₀ ∧
        ∀ X, deriv (fun t ↦ μ (t, s.1)) X = 0 → deriv (deriv fun t ↦ μ (t, s.1)) X < 0 → X = X₀)
    (hbox : ∀ s s', (axisPoint (k + n) X₀ h₀, s) ∈ boxFamily I →
      (axisPoint (k + n) X₀ h₀, s') ∈ boxFamily I)
    {R : ∀ {K : (Fin (k + (n + 2)) → SimplexCategory)ᵒᵖ} {L : SimplexCategoryᵒᵖ},
      ((markedTangles (baseMap 0 k (n + 2)) (Mark k (n + 1))).obj K).obj L → Prop}
    (hR : (newMarking (baseMap 0 k (n + 2))
      (filtrationCondition k (n + 1) ((p : ℕ) + 1))).IsCentreCondition R)
    (hRv : R (K := d) (L := L)
      (movingValue g (((ofTang 0 k (n + 2)).app d).app L (M.sheet.tangle hI)))) :
    (oneNewSub (baseMap 0 k (n + 2)) (middleCondition k (n + 1) ((p : ℕ) + 1)) hR).Mem
      (K := d) (l := L)
      (movingValue g (((ofTang 0 k (n + 2)).app d).app L (M.sheet.tangle hI))) := by
  refine ⟨tangle_movingMark_mem_of_reads h hμ hP hI g hg fun s X hd _ J hneg hpos _ ↦ ?_, ?_⟩
  · exact isBeforeBirths_iff.2 ((hne s X hd).lt_or_gt.elim (fun e ↦ Or.inr (hneg e))
      fun e ↦ Or.inl (J.isInFiltration_succ.2 (Or.inl ⟨_, le_rfl, hpos e⟩)))
  · have hiff := fun y s ↦ h.isPoint_newMarking_iff hμ hI g hg hne (y := y) (s := s)
    by_cases hin : ∃ s, (axisPoint (k + n) X₀ h₀, s) ∈ boxFamily I
    · obtain ⟨s₀, hs₀⟩ := hin
      refine Or.inr ⟨⟨fun _ ↦ axisPoint (k + n) X₀ h₀, continuous_const, fun y s ↦
        (hiff y s).trans ⟨?_, ?_⟩⟩, hRv⟩
      · rintro ⟨X, hd, hd', rfl, -⟩
        obtain ⟨-, -, hv₀, huniq⟩ := hX₀ s
        rw [huniq X hd hd', hv₀]
      · rintro rfl
        obtain ⟨hd, hd', hv₀, -⟩ := hX₀ s
        exact ⟨X₀, hd, hd', by rw [hv₀], hbox s₀ s hs₀⟩
    · refine Or.inl fun y s hy ↦ hin ⟨s, ?_⟩
      obtain ⟨X, hd, hd', rfl, hb⟩ := (hiff y s).1 hy
      obtain ⟨-, -, hv₀, huniq⟩ := hX₀ s
      rwa [huniq X hd hd', hv₀] at hb

end IsFlatBirth

end Member

end TangleGeneral.Higher
