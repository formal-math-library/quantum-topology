import Canon.CobordismGeneral.Values.Proofs.CapBoundary.TriangleFace
import Canon.TangleGeneral.DimensionOne.Proofs.BaseValues.AlignedOld
import Canon.TangleGeneral.Higher.Proofs.Classes.FrameGenerators
import Canon.TangleGeneral.Higher.Proofs.Members.Marks
import Canon.TangleGeneral.Higher.Proofs.Pairs.Models
import Canon.TangleGeneral.Values.Proofs.Pointed.Sides

/-!
# Caps cut once more along the axis of the rows

Over a plane through the axis of the rows the bowl may be cut at the middle of that axis, above
its bottom.  With one more short interval there, between the two of the cell, it is placed on the
faces of the corner of a pair, which have this cut only at the upper time, and these are the cube
over the corner: the cap with the triangle on its top.  Away from the square there are no critical
points.

## Main definitions

* `TangleGeneral.Higher.cutIntervals j`: the intervals of the cell with the middle cut.
* `TangleGeneral.Higher.cutBowlFamily`: the bowls over the sheared planes.

## Main results

* `TangleGeneral.Higher.isPlacedOver_cutBowlFamily`: **they are placed on the corner.**
* `TangleGeneral.Higher.cutBowl_constMark_mem`: with any mark they are in the step of index zero.
-/

open CategoryTheory Simplicial Opposite Set Function HigherBord HigherTangle HigherCat
open CobordismGeneral.Generation (cubePairIndex cubeFaces lastFace prefixIndex)
open CobordismLow.Local (pairIndex pairCorner cornerBoundary)
open CobordismGeneral (CriticalData)
open Canon.Bordism (prependTimesEquiv)
open TangleGeneral.Continuous
open TangleGeneral.Labels (baseMap)
open TangleGeneral.Values (labelledFace shape corepToRepresentable mem_labelledFace_iff
  zero_mem_labelledFace)
open scoped ContDiff

noncomputable section

namespace TangleGeneral.Higher

/-! ### The intervals -/

/-- The lower ends of the cuts of the axis. -/
def cutLo (y : ℕ) : ℝ :=
  match y with
  | 0 => -7
  | 1 => -3
  | 2 => -(1 / 32)
  | x + 3 => 4 * x + 1

/-- Their upper ends. -/
def cutHi (y : ℕ) : ℝ :=
  match y with
  | 0 => -5
  | 1 => -1
  | 2 => -(1 / 64)
  | x + 3 => 4 * x + 3

/-- The ends increase. -/
theorem monotone_cutLo : Monotone cutLo := monotone_nat_of_le_succ fun x ↦ by
  rcases x with _ | _ | _ | x
  all_goals norm_num [cutLo]

/-- So do the upper ends. -/
theorem monotone_cutHi : Monotone cutHi := monotone_nat_of_le_succ fun x ↦ by
  rcases x with _ | _ | _ | x
  all_goals norm_num [cutHi]

/-- A cut is not degenerate. -/
theorem cutLo_lt_cutHi (x : ℕ) : cutLo x < cutHi x := by
  rcases x with _ | _ | _ | x
  all_goals norm_num [cutLo, cutHi]

variable {j : ℕ}

/-- **The intervals of the cell with a middle cut along the axis.** -/
def cutIntervals (j l : ℕ) (i : Fin (j + 2)) : IntSimplex (cubePairIndex j i).len l where
  a x _ := if (i : ℕ) = j then cutLo x else 4 * (x : ℕ) - 3
  b x _ := if (i : ℕ) = j then cutHi x else 4 * (x : ℕ) - 1
  smooth_a _ := ExtSimplex.isSmooth_const _
  smooth_b _ := ExtSimplex.isSmooth_const _
  lt x _ := by
    split_ifs
    exacts [cutLo_lt_cutHi _, by linarith]
  a_mono x y h _ := by
    split_ifs
    exacts [monotone_cutLo h, by gcongr; exact h]
  b_mono x y h _ := by
    split_ifs
    exacts [monotone_cutHi h, by gcongr; exact h]

/-- They do not see the parameters. -/
theorem cutIntervals_spatial {l m : ℕ} (f : Fin (m + 1) → Fin (l + 1)) (i : Fin (j + 2)) :
    (cutIntervals j l i).spatial f = cutIntervals j m i :=
  rfl

/-! ### The faces of the corner -/

variable {K : Fin (j + 2) → SimplexCategory} {g : K ⟶ cubePairIndex j}
  (hg : labelledFace g.op ∈ cubeFaces j pairCorner)
include hg

/-- On the corner the selected positions are the middle and the two ends along the axis, and
below the top in the other directions. -/
theorem cut_values (i : Fin (j + 2)) (x : Fin ((K i).len + 1)) :
    ((i : ℕ) ≠ j → ((g i).toOrderHom x : ℕ) ≤ 1) ∧
      ((i : ℕ) = j → 1 ≤ ((g i).toOrderHom x : ℕ) ∧ ((g i).toOrderHom x : ℕ) ≤ 3) := by
  have hx : (g i).toOrderHom x ∈ (labelledFace g.op).1 i :=
    (mem_labelledFace_iff g.op i _).2 ⟨x, rfl⟩
  refine ⟨fun hi ↦ ?_, fun hi ↦ ?_⟩
  · rcases lt_or_gt_of_ne hi with h | h
    · have h₁ := ((g i).toOrderHom x).isLt
      have h₂ := CobordismGeneral.Values.prefixIndex_len_of_lt (p := pairIndex) j i h
      simp only [cubePairIndex] at h₁
      omega
    · obtain ⟨y, hy, e⟩ :=
        DimensionOne.exists_mem_lastFace j _ i 1 (by have := i.isLt; simp; omega) _ hx
      have hy' := hg.1.2 hy
      rw [← e]
      rcases Finset.mem_insert.1 hy' with rfl | hy''
      · simp
      · simp [Finset.mem_singleton.1 hy'']
  · obtain ⟨y, hy, e⟩ := DimensionOne.exists_mem_lastFace j _ i 0 (by simpa using hi) _ hx
    have hy' := hg.1.1 hy
    rw [← e]
    rcases Finset.mem_insert.1 hy' with rfl | hy''
    · simp
    rcases Finset.mem_insert.1 hy'' with rfl | hy''
    · simp
    · simp [Finset.mem_singleton.1 hy'']

/-- The middle cut is selected only away from the bottom. -/
theorem cut_middle {i i' : Fin (j + 2)} (hi : (i : ℕ) = j) (hi' : (i' : ℕ) = j + 1)
    {x : Fin ((K i).len + 1)} (h : ((g i).toOrderHom x : ℕ) = 2) (y : Fin ((K i').len + 1)) :
    ((g i').toOrderHom y : ℕ) = 1 := by
  have hx : (g i).toOrderHom x ∈ (labelledFace g.op).1 i :=
    (mem_labelledFace_iff g.op i _).2 ⟨x, rfl⟩
  have hy : (g i').toOrderHom y ∈ (labelledFace g.op).1 i' :=
    (mem_labelledFace_iff g.op i' _).2 ⟨y, rfl⟩
  obtain ⟨a, ha, ea⟩ := DimensionOne.exists_mem_lastFace j _ i 0 (by simpa using hi) _ hx
  obtain ⟨b, hb, eb⟩ := DimensionOne.exists_mem_lastFace j _ i' 1 (by simpa using hi') _ hy
  have h₁ := (cut_values hg i' y).1 (by omega)
  refine le_antisymm h₁ (Nat.one_le_iff_ne_zero.2 fun h₀ ↦ hg.2 ⟨?_, ?_, ?_⟩)
  · rw [CobordismGeneral.Generation.lastFace_snd]
    exact zero_mem_labelledFace g.op
  · exact Finset.singleton_subset_iff.2 ((Fin.ext (ea.trans h) : a = 2) ▸ ha)
  · exact Finset.singleton_subset_iff.2 ((Fin.ext (eb.trans h₀) : b = 0) ▸ hb)

omit hg

/-! ### The bowls -/

variable {k n l : ℕ} {p : Fin (n + 2)}

namespace Member

variable {dir : (Fin (l + 1) → ℝ) → (Fin (n + 2) → ℝ) →L[ℝ] (Fin (k + (n + 1)) → ℝ)}
  (hdir : ContDiff ℝ ∞ dir)
  (turn : C(ExtSimplex l × unitInterval, (Fin (n + 2) → ℝ) →L[ℝ] (Fin (k + (n + 2)) → ℝ)))
  (hinj : ∀ q, Function.Injective (turn q))
  (h0 : ∀ s : ExtSimplex l, turn (s, 0) = (horizontalIncl k (n + 1)).comp (dir s.1))
  (h1 : ∀ s : ExtSimplex l, turn (s, 1) = lastFrame k (n + 1))
  (hax : ∀ s : ExtSimplex l, HasRowAxes p (dir s.1))
  {K : Fin (k + n + 2) → SimplexCategory} {g : K ⟶ cubePairIndex (k + n)}

include hax in
/-- **A bowl over planes through the axis is placed on the corner with the middle cut.** -/
theorem isPlaced_bowl_cutIntervals (hg : labelledFace g.op ∈ cubeFaces (k + n) pairCorner) :
    (bowl hdir turn hinj h0 h1).sheet.IsPlaced
      fun i ↦ (cutIntervals (k + n) l i).reindex (g i).toOrderHom := by
  let M := bowl hdir turn hinj h0 h1
  intro τ s hbox i x h h' w
  have hd : ∀ v, (fderiv ℝ M.point (τ, s.1)).comp (ContinuousLinearMap.inl ℝ _ _) v =
      horizontalIncl k (n + 1) (dir s.1 v) +
        (8 * ∑ c, dir s.1 τ c * dir s.1 v c) • lastUnit k (n + 1) := fun v ↦ by
    rw [M.fderiv_point_inl, add_apply, ContinuousLinearMap.smulRight_apply, slope_bowl]
    rfl
  have hhor : ∀ v (c : Fin (k + (n + 1))),
      fderiv ℝ M.sheet.path (τ, s.1) (v, 0) c.castSucc = dir s.1 v c := fun v c ↦
    (congrFun (hd v) c.castSucc).trans (by simp [horizontalIncl, lastUnit])
  have hver : ∀ v, fderiv ℝ M.sheet.path (τ, s.1) (v, 0) (Fin.last (k + (n + 1))) =
      8 * ∑ c, dir s.1 τ c * dir s.1 v c := fun v ↦
    (congrFun (hd v) (Fin.last (k + (n + 1)))).trans (by simp [horizontalIncl, lastUnit])
  let time : Fin (k + n + 2) := Fin.last (k + n + 1)
  have hh : M.sheet.path (τ, s.1) time = 4 * ∑ c, dir s.1 τ c ^ 2 := M.sheet_path_last _
  change (M.sheet.path (τ, s.1), s) ∈ _ at hbox
  change _ ≤ M.sheet.path (τ, s.1) i at h
  change M.sheet.path (τ, s.1) i ≤ _ at h'
  have hlt : 4 * ∑ c, dir s.1 τ c ^ 2 < 3 := by
    have e : M.sheet.path (τ, s.1) time < _ := (hbox time).2
    rw [hh] at e
    refine e.trans_le ?_
    have hv := (cut_values hg time (Fin.last _)).1 (by simp [time])
    show (if (time : ℕ) = k + n then cutHi _ else 4 * ((_ : ℕ) : ℝ) - 1) ≤ 3
    rw [if_neg (by simp [time])]
    have : (((g time).toOrderHom (Fin.last _) : ℕ) : ℝ) ≤ 1 := by exact_mod_cast hv
    linarith
  have hsmall : ∀ c, |dir s.1 τ c| < 1 := fun c ↦ by
    rw [← sq_lt_one_iff_abs_lt_one]
    have := Finset.single_le_sum (f := fun c ↦ dir s.1 τ c ^ 2) (fun _ _ ↦ sq_nonneg _)
      (Finset.mem_univ c)
    linarith
  induction i using Fin.lastCases with
  | last =>
    replace h := h.trans_eq hh
    replace h' := hh.ge.trans h'
    have hτ : 0 < ∑ c, dir s.1 τ c ^ 2 := by
      have hv := (cut_values hg time x).1 (by simp [time])
      change (if (time : ℕ) = k + n then _ else 4 * ((((g time).toOrderHom x) : ℕ) : ℝ) - 3) ≤ _
        at h
      change _ ≤ (if (time : ℕ) = k + n then _ else 4 * ((((g time).toOrderHom x) : ℕ) : ℝ) - 1)
        at h'
      rw [if_neg (by simp [time])] at h h'
      have hnn : (0 : ℝ) ≤ ∑ c, dir s.1 τ c ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hv with e | e <;> rw [e] at h h' <;>
        norm_num at h h' <;> linarith
    refine ⟨(w ⟨_, le_rfl⟩ / (8 * ∑ c, dir s.1 τ c ^ 2)) • τ, funext fun ⟨r, hr⟩ ↦ ?_⟩
    obtain rfl : r = Fin.last (k + (n + 1)) := Fin.last_le_iff.1 hr
    refine (hver _).trans ?_
    simp only [map_smul, Pi.smul_apply, smul_eq_mul, mul_left_comm (dir s.1 τ _), ← sq,
      ← Finset.mul_sum]
    field_simp
    rfl
  | cast i =>
    rw [sheet_path_castSucc] at h h'
    change (if (i : ℕ) = k + n then _ else _) ≤ dir s.1 τ i at h
    change dir s.1 τ i ≤ (if (i : ℕ) = k + n then _ else _) at h'
    obtain ⟨hi₁, hi₂⟩ := abs_lt.1 (hsmall i)
    by_cases hi : (i : ℕ) = k + n
    swap
    · exfalso
      rw [if_neg hi] at h h'
      rcases Nat.le_one_iff_eq_zero_or_eq_one.1 ((cut_values hg i.castSucc x).1 hi) with e | e <;>
        simp only [e] at h h' <;> norm_num at h h' <;> linarith
    rw [if_pos hi] at h h'
    obtain rfl : i = Fin.last (k + n) := Fin.ext hi
    obtain ⟨hv₁, hv₃⟩ := (cut_values hg (Fin.last (k + n)).castSucc x).2 hi
    have h2 : ((g (Fin.last (k + n)).castSucc).toOrderHom x : ℕ) = 2 := by
      by_contra hne
      rcases (show ((g (Fin.last (k + n)).castSucc).toOrderHom x : ℕ) = 1 ∨
        ((g (Fin.last (k + n)).castSucc).toOrderHom x : ℕ) = 3 by omega) with e | e <;>
        simp only [e] at h h' <;> norm_num [cutLo, cutHi] at h h' <;> linarith
    simp only [h2] at h h'
    norm_num [cutLo, cutHi] at h h'
    obtain ⟨e, he⟩ := hax s (Fin.last (k + n)) (isRow_last p)
    have htop : 1 < 4 * ∑ c, dir s.1 τ c ^ 2 := by
      have hb : _ < M.sheet.path (τ, s.1) time := (hbox time).1
      rw [hh] at hb
      change (if (time : ℕ) = k + n then _ else 4 * ((((g time).toOrderHom 0) : ℕ) : ℝ) - 3) < _
        at hb
      rw [if_neg (by simp [time]), cut_middle hg hi rfl h2 0] at hb
      norm_num at hb
      linarith
    have hsq : dir s.1 τ (Fin.last (k + n)) ^ 2 ≤ 1 / 1024 := by nlinarith
    let X := dir s.1 τ (Fin.last (k + n))
    let u := τ - X • e
    let S := (∑ c, dir s.1 τ c ^ 2) - X ^ 2
    have hS : S ≠ 0 := fun h₀ ↦ by simp only [S, X] at h₀; linarith
    have hu : ∀ c, dir s.1 u c =
        dir s.1 τ c - X * (Pi.single (Fin.last (k + n)) 1 : Fin _ → ℝ) c := fun c ↦ by
      simp [u, he]
    have hue : ∑ c, dir s.1 τ c * dir s.1 u c = S := by
      simp [hu, S, X, mul_sub, Finset.sum_sub_distrib, Pi.single_apply, sq]
    refine ⟨w ⟨(Fin.last (k + n)).castSucc, le_rfl⟩ • e + ((w ⟨Fin.last _, Fin.le_last _⟩ -
      8 * X * w ⟨(Fin.last (k + n)).castSucc, le_rfl⟩) / (8 * S)) • u, funext fun ⟨r, hr⟩ ↦ ?_⟩
    induction r using Fin.lastCases with
    | last =>
      refine (hver _).trans ?_
      simp only [map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add,
        Finset.sum_add_distrib, mul_left_comm (dir s.1 τ _), ← Finset.mul_sum, hue, he]
      simp [Pi.single_apply, X]
      field_simp
      ring
    | cast r =>
      obtain rfl : r = (Fin.last (k + n)) := Fin.ext (by
        have h₁ := Fin.le_def.1 hr
        have h₂ := r.isLt
        simp at h₁ h₂ ⊢
        omega)
      refine (hhor _ _).trans ?_
      simp [hu, he, X]

end Member

variable {S : SSet.{0}} (ι : S ⟶ (rowFrameSet k (n + 1) p : SSet.{0}))

/-- **The bowls over the sheared planes.** -/
def cutBowlFamily : MemberFamily k (n + 1) S :=
  MemberFamily.ofFrames (ι ≫ shearedFrames p)
    (fun z ↦ bowlHeight (frameDir ((ι ≫ shearedFrames p).app _ z).1))
    (fun z ↦ contDiff_bowlHeight (contDiff_frameDir ((ι ≫ shearedFrames p).app _ z)))
    fun {L L'} φ z τ s ↦ by
      have hd : frameDir ((ι ≫ shearedFrames p).app L' (S.map φ z)).1 s.1 =
          frameDir ((ι ≫ shearedFrames p).app L z).1
            (ExtSimplex.map φ.unop.toOrderHom s).1 := by
        rw [NatTrans.naturality_apply (ι ≫ shearedFrames p) φ z]
        exact frameDir_map _ φ.unop.toOrderHom s
      simp only [bowlHeight, hd]

/-- **They are placed on the corner.** -/
theorem isPlacedOver_cutBowlFamily :
    (cutBowlFamily ι).IsPlacedOver (cutIntervals (k + n))
      ((shape (cubeFaces (k + n) pairCorner)).ι ≫ corepToRepresentable _) :=
  fun x z ↦ Member.isPlaced_bowl_cutIntervals (contDiff_frameDir ((ι ≫ shearedFrames p).app _ z))
    (frameTurn ((ι ≫ shearedFrames p).app _ z).1) (injective_frameTurn _) (frameTurn_zero _)
    (frameTurn_one _) (fun s ↦ hasRowAxes_shearedFrames (ι.app _ z) s) x.2

variable (v : Mark k (n + 1)) {d : (Fin (k + (n + 2)) → SimplexCategory)ᵒᵖ}
  {L : SimplexCategoryᵒᵖ} (z : S.obj L) {I : ∀ i, IntSimplex (d.unop i).len L.unop.len}
  (hI : ((cutBowlFamily ι).member z).sheet.IsPlaced I)

/-- **With any mark they are in the step of index zero.** -/
theorem cutBowl_constMark_mem :
    (markedSub (filtrationCondition k (n + 1) 1) (baseMap 0 k (n + 2))).Mem
      (((constMark k (n + 2) v).app d).app L (((cutBowlFamily ι).member z).sheet.tangle hI)) := by
  intro s e w _ f hf c hc hcrit
  refine (CriticalData.isInFiltration_succ _).2 (Or.inl ⟨0, le_rfl,
    (Member.isMorse_zero_criticalData_bowl
      (contDiff_frameDir ((ι ≫ shearedFrames p).app L z))
      (frameTurn ((ι ≫ shearedFrames p).app L z).1) (injective_frameTurn _) (frameTurn_zero _)
      (frameTurn_one _) s ?_ hf hc hcrit _).2⟩)
  rintro _ ⟨q, hq, rfl⟩
  obtain ⟨-, τ, hτ⟩ := (Sheet.mem_carrier_iff _).1 (mem_union_stableTuple.1 hq).2
  exact ⟨τ, (congrArg Prod.snd ((prependTimesEquiv k (n + 1 + 1)).symm_apply_apply q)).trans hτ⟩

/-- **Where the origin is outside the box they are in the step without critical points.** -/
theorem cutBowl_constMark_mem_zero
    (h0 : ∀ s : ExtSimplex L.unop.len, ((0 : Fin (k + (n + 2)) → ℝ), s) ∉ boxFamily I) :
    (markedSub (filtrationCondition k (n + 1) 0) (baseMap 0 k (n + 2))).Mem
      (((constMark k (n + 2) v).app d).app L (((cutBowlFamily ι).member z).sheet.tangle hI)) := by
  intro s e w hw f hf c hc hcrit
  have hU := (mem_union_stableTuple.1 ((isTangFamily_simplexMembers _).mem_union hw)).2
  obtain ⟨hbox, -⟩ := (Sheet.mem_carrier_iff _).1 hU
  have hzero : coordVector (k := k) (prependTimesEquiv k (n + 1 + 1) e) = 0 := by
    refine (Member.isMorse_zero_criticalData_bowl
      (contDiff_frameDir ((ι ≫ shearedFrames p).app L z))
      (frameTurn ((ι ≫ shearedFrames p).app L z).1) (injective_frameTurn _) (frameTurn_zero _)
      (frameTurn_one _) s ?_ hf hc hcrit (readLabels w.1.1.2 f)).1
    rintro _ ⟨q, hq, rfl⟩
    obtain ⟨-, τ', hτ'⟩ := (Sheet.mem_carrier_iff _).1 (mem_union_stableTuple.1 hq).2
    exact ⟨τ', (congrArg Prod.snd ((prependTimesEquiv k (n + 1 + 1)).symm_apply_apply q)).trans hτ'⟩
  rw [coordVector, ContinuousLinearEquiv.symm_apply_apply] at hzero
  exact absurd (hzero ▸ hbox) (h0 s)

end TangleGeneral.Higher
