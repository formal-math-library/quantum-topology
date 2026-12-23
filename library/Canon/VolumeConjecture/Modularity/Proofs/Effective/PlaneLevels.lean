import Canon.VolumeConjecture.Modularity.Proofs.Effective.PlaneCertificate
import Canon.VolumeConjecture.Modularity.Proofs.Effective.PlaneSound

/-!
# The tests of a plane certificate give the levels

When the tests of a certificate pass, the potential is below its levels: the real value on the
torus off the inner region, the potential on vertical lines over the region, on sides and segments
over the shell, and on the plane off the ellipsoid.  The value at the saddle is above its bound.

## Main results

* `PlaneCertificate.realValue_le_of_outerCheck`: the level on the torus.
* `PlaneCertificate.line_le`, `side_le`, `segment_le`, `far_le`, `value_le`: the levels of the
  potential; `re_potential_le_of_below`: the one of a single box.
* `PlaneCertificate.mem_regionSet_of_dist_le`: the inner region keeps a step from the edge.
-/

open Finset Matrix VolumeConjecture.Expansion
open VolumeConjecture.Expansion.GridTable (unit)
open scoped Real

namespace VolumeConjecture.ModularityAux

theorem GridBox.mem_of_insideCoords {n : ℕ} {x : Fin n → ℝ} {b outer : GridBox} (hn : b.length = n)
    (h : GridBox.insideCoords b outer = true) (hx : b.Mem x) : outer.Mem x := by
  have key : ∀ (b outer : GridBox), GridBox.insideCoords b outer = true → ∀ i < b.length,
      outer.lo i ≤ b.lo i ∧ b.hi i ≤ outer.hi i := by
    intro b
    induction b with
    | nil => intro _ _ i hi; simp at hi
    | cons I rest ih =>
      intro outer h i hi
      rcases outer with _ | ⟨J, rs⟩
      · simp [GridBox.insideCoords] at h
      · simp only [GridBox.insideCoords, Bool.and_eq_true, Nat.ble_eq] at h
        obtain ⟨h1, h2, h3⟩ := h
        rcases i with _ | i
        · exact ⟨h1, h2⟩
        · exact ih rs h3 i (by simpa using hi)
  intro i
  obtain ⟨h1, h2⟩ := key b outer h i (hn.symm ▸ i.isLt)
  exact ⟨le_trans (Nat.cast_le.2 h1) (hx i).1, (hx i).2.trans (Nat.cast_le.2 h2)⟩

namespace PlaneProgram

variable {n : ℕ} {D : DilogData n} {P : PlaneData n} {R b coords args : GridBox} {x : Fin n → ℝ}

/-- The ranges of the arguments that the test reads lie in the given ones. -/
theorem digits_of_insideArgs {loP loN hiP hiN : ℕ} : ∀ (args : GridBox) (m : ℕ),
    insideArgs args loP loN hiP hiN (96 * m) = true → ∀ i < args.length,
      args.lo i + digitAt (96 * (m + i)) loN ≤ digitAt (96 * (m + i)) loP ∧
        digitAt (96 * (m + i)) hiP ≤ args.hi i + digitAt (96 * (m + i)) hiN
  | [], _, _, i, hi => by simp at hi
  | J :: rest, m, h, i, hi => by
    simp only [insideArgs, natForce_eq, Bool.and_eq_true, Nat.ble_eq] at h
    obtain ⟨h1, h2, h3⟩ := h
    rcases i with _ | i
    · exact ⟨h1, h2⟩
    · have := digits_of_insideArgs rest (m + 1) h3 i (by simpa using hi)
      rw [add_assoc, add_comm 1 i] at this
      exact this

/-- A box that passes the test of containment lies in the given boxes. -/
theorem mem_boxSet_of_inside (hfit : fits D P = true) (hn : b.length = n)
    (hw : ∀ I ∈ b, I.2 ≤ 256) (hlo : ∀ i, b.lo i ≤ 256) (hargs : args.length = D.numTerms)
    (h : (compile D P R).inside coords args b = true) (hx : b.Mem x) :
    x ∈ boxSet D coords args := by
  simp only [inside, Bool.and_eq_true] at h
  refine ⟨GridBox.mem_of_insideCoords hn h.1 hx, fun j => ?_⟩
  have h2 := h.2
  simp only [compile, scanColumns_ofFn _ b hn, sum_mul_packWide, ← packWide_add] at h2
  have hd := digits_of_insideArgs args 0 h2 j (hargs.symm ▸ j.isLt)
  have hdig : ∀ f : Fin D.numTerms → ℕ, (∀ j, f j ≤ 20480) →
      digitAt (96 * (0 + j)) (packWide f) = f j := fun f hf => by
    rw [zero_add]
    exact digitAt_packWide (fun i => (hf i).trans_lt (by norm_num)) j
  have hlohi := fun i => And.intro (argDigit_lt (D := D) hfit hlo i)
    (argDigit_lt (D := D) hfit (GridBox.hi_le hw) i)
  obtain ⟨e1, e2⟩ := arg_mem_digits (D := D) hx j
  simp only [argDigitPos, argDigitNeg] at hlohi e1 e2
  rw [hdig _ fun i => (hlohi i).2.2, hdig _ fun i => (hlohi i).1.1,
    hdig _ fun i => (hlohi i).2.1, hdig _ fun i => (hlohi i).1.2] at hd
  have d1 := (Nat.cast_le (α := ℝ)).2 hd.1
  have d2 := (Nat.cast_le (α := ℝ)).2 hd.2
  push_cast at d1 d2 e1 e2
  simp only [GridBox.lo, GridBox.hi] at d1 d2 e1 e2 ⊢
  constructor <;> linarith

end PlaneProgram

namespace PlaneCertificate

variable {n : ℕ} {C : PlaneCertificate n} {D : DilogData n} {Q : PlaneProgram}
  {x x₀ v : Fin n → ℝ}

theorem lo_le_of_mem {b : GridBox} (hw : ∀ I ∈ b, I.2 ≤ 256) (hn : b.length = n) (hb : b.Mem x)
    (i : ℕ) : b.lo i ≤ 256 := by
  rcases lt_or_ge i n with hi | hi
  · exact (Nat.cast_le (α := ℝ)).1 (((hb ⟨i, hi⟩).1.trans (hb ⟨i, hi⟩).2).trans
      (Nat.cast_le.2 (GridBox.hi_le hw i)))
  · simp [GridBox.lo, List.getElem?_eq_none (hn.trans_le hi)]

theorem valid_spec (hC : C.valid D = true) :
    C.region.length = n ∧ C.argRegion.length = D.numTerms ∧ (∀ I ∈ C.region, I.2 ≤ 256) ∧
      (∀ I ∈ C.argRegion, 1 ≤ I.1 ∧ I.2 ≤ 255) ∧ PlaneProgram.fits D C.plane = true ∧
      ∀ j up, PlaneProgram.fits D (C.linePlane j up) = true := by
  simp only [valid, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hC
  refine ⟨hC.1.1.1.1.1, hC.1.1.1.1.2, hC.1.1.1.2, hC.1.1.2, hC.1.2, fun j up => ?_⟩
  have := hC.2 j (List.mem_finRange j)
  cases up
  exacts [this.2, this.1]

theorem realArg_mem_Ioo (hC : C.valid D = true) (hx : x ∈ C.regionSet D) (j : Fin D.numTerms) :
    (D.term j).realArg x ∈ Set.Ioo (0 : ℝ) 1 := by
  obtain ⟨-, hl, -, hA, -⟩ := valid_spec hC
  obtain ⟨h1, h2⟩ := hx.2 j
  have hm := hA (C.argRegion.getD j (0, 0)) (by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (hl.symm ▸ j.isLt)]
    exact List.getElem_mem _)
  have m1 := (Nat.cast_le (α := ℝ)).2 hm.1
  have m2 := (Nat.cast_le (α := ℝ)).2 hm.2
  push_cast at m1 m2
  constructor <;> linarith

theorem mem_Icc_of_regionSet (hC : C.valid D = true) (hx : x ∈ C.regionSet D) :
    x ∈ Set.Icc (0 : Fin n → ℝ) 1 := by
  obtain ⟨-, -, hB, -⟩ := valid_spec hC
  refine ⟨fun i => ?_, fun i => ?_⟩
  · have := (hx.1 i).1
    have h0 : (0 : ℝ) ≤ (C.region.getD i (0, 0)).1 := Nat.cast_nonneg _
    simp only [Pi.zero_apply]
    linarith
  · have := (hx.1 i).2
    have h0 : ((C.region.getD i (0, 0)).2 : ℝ) ≤ 256 := mod_cast GridBox.hi_le hB i
    simp only [Pi.one_apply]
    linarith

/-- The level on the torus off the points with coordinates and arguments in given boxes. -/
theorem realValue_le_of_outerCheck (hC : C.valid D = true) (hQ : C.program D = Q)
    {coords args : GridBox} (hargs : args.length = D.numTerms) {level : ℕ}
    (h : PlaneProgram.outerCheck n Q coords args level = true) (hx : x ∈ Set.Icc 0 1)
    (hx' : x ∉ boxSet D coords args) : D.realValue x ≤ level / 2 ^ 30 := by
  obtain ⟨-, -, -, -, hfit, -⟩ := valid_spec hC
  subst hQ
  obtain ⟨b, hb, hn, hw, hbx⟩ := GridBox.exists_of_covers 64 _ h (List.length_replicate ..)
    (fun I hI => by rw [List.eq_of_mem_replicate hI]) fun i => by
      simp only [List.getD_eq_getElem?_getD, List.getElem?_replicate, i.isLt, if_true,
        Option.getD_some, Nat.cast_zero]
      have h0 := hx.1 i
      have h1 := hx.2 i
      simp only [Pi.zero_apply, Pi.one_apply] at h0 h1
      constructor <;> push_cast <;> linarith
  rw [Bool.or_eq_true] at hb
  rcases hb with hb | hb
  · exact absurd (PlaneProgram.mem_boxSet_of_inside hfit hn hw (lo_le_of_mem hw hn hbx) hargs hb
      hbx) hx'
  · have := PlaneProgram.realValue_le_of_below hfit hbx hn hw hb
    rw [le_div_iff₀ (by positivity)]
    simp only [Nat.mul_eq, Nat.cast_mul, Nat.cast_ofNat] at this
    norm_num at this ⊢
    linarith

/-- The majorant on the lines over a point of the region. -/
theorem majorRate_line_le (hC : C.valid D = true) (h : C.lineCheck D = true)
    (hx : x ∈ C.regionSet D) (j : Fin n) {y : ℝ} (hy : |y| = C.height / 2 ^ 20) :
    majorRate D x (Pi.single j y) ≤ C.level / 2 ^ 30 + 2 * π * (C.height / 2 ^ 20) := by
  obtain ⟨hl, -, hB, -, -, hfit⟩ := valid_spec hC
  obtain ⟨b, hb, hn, hw, hbx⟩ := GridBox.exists_of_covers 64 _ h hl hB hx.1
  simp only [List.all_eq_true] at hb
  have main : ∀ up : Bool, y = (bif up then (C.height : ℝ) / 2 ^ 20 else -((C.height : ℝ) / 2 ^ 20)) →
      majorRate D x (Pi.single j y) ≤ C.level / 2 ^ 30 + 2 * π * (C.height / 2 ^ 20) := by
    intro up hup
    have hbel := hb j (List.mem_finRange j) up (by cases up <;> simp)
    have hP : (C.linePlane j up).Fits 0 (Pi.single j y) := by
      refine ⟨fun i => by simp [linePlane, IntBox.range], fun i => ?_⟩
      by_cases hij : i = j
      · subst hij
        cases up <;> simp [linePlane, IntBox.range, hup]
      · simp [linePlane, IntBox.range, hij]
    have := PlaneProgram.majorRate_le_of_below (hfit j up) hP hbx hn hw hx.2 hbel
    have hh : (C.linePlane j up).height 0 (Pi.single j y) x = Pi.single j y := by
      funext l
      simp [PlaneData.height, PlaneData.slantMatrix, linePlane, Matrix.mulVec, dotProduct]
    rw [hh] at this
    simp only [Nat.add_eq, Nat.mul_eq, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at this
    have hπ : (421657428 : ℝ) ≤ π * 2 ^ 27 := by
      have := Real.pi_gt_d20
      norm_num at this ⊢
      linarith
    have := mul_le_mul_of_nonneg_left hπ (Nat.cast_nonneg C.height (α := ℝ))
    norm_num at this ⊢
    linarith
  rcases abs_choice y with h' | h'
  · exact main true (by rw [cond_true, ← hy, h'])
  · exact main false (by rw [cond_false, ← hy, h', neg_neg])

/-- The level on the lines. -/
theorem line_le (hC : C.valid D = true) (h : C.lineCheck D = true) (hx : x ∈ C.regionSet D)
    (j : Fin n) {y : ℝ} (hy : |y| = C.height / 2 ^ 20) :
    (D.potential (complexPoint x (Pi.single j y))).re - 2 * π * (C.height / 2 ^ 20) ≤
      C.level / 2 ^ 30 := by
  have hm := majorRate_line_le hC h hx j hy
  have := re_potential_smul_sub_le_max (y := Pi.single j y) (realArg_mem_Ioo hC hx)
    (s := 1) ⟨zero_le_one, le_rfl⟩ (majorRate D x (Pi.single j y) - D.realValue x)
  rw [one_smul, one_mul, sub_sub_cancel, max_self] at this
  linarith

/-- The level on the sides over the shell. -/
theorem side_le (hC : C.valid D = true) (h : C.lineCheck D = true)
    {outer : ℕ} (houter : outer ≤ C.level)
    (ho : ∀ y ∈ Set.Icc (0 : Fin n → ℝ) 1, y ∉ C.innerSet D → D.realValue y ≤ outer / 2 ^ 30)
    (hx : x ∈ C.regionSet D) (hx' : x ∉ C.innerSet D) (j : Fin n) {y : ℝ}
    (hy : |y| ≤ C.height / 2 ^ 20) :
    (D.potential (complexPoint x (Pi.single j y))).re - 2 * π * |y| ≤ C.level / 2 ^ 30 := by
  have hreal : D.realValue x ≤ C.level / 2 ^ 30 :=
    (ho x (mem_Icc_of_regionSet hC hx) hx').trans (by gcongr)
  set Y : ℝ := C.height / 2 ^ 20
  obtain ⟨Y', hY', s, hs, hys⟩ :
      ∃ Y' : ℝ, |Y'| = Y ∧ ∃ s ∈ Set.Icc (0 : ℝ) 1, y = s * Y' ∧ |y| = s * Y := by
    have hY0 : 0 ≤ Y := by positivity
    rcases hY0.eq_or_lt with h0 | h0
    · have : y = 0 := abs_eq_zero.1 (le_antisymm (h0 ▸ hy) (abs_nonneg y))
      exact ⟨Y, abs_of_nonneg hY0, 0, ⟨le_rfl, zero_le_one⟩, by simp [this]⟩
    · refine ⟨if 0 ≤ y then Y else -Y, by split_ifs <;> simp [abs_of_nonneg hY0],
        |y| / Y, ⟨by positivity, (div_le_one h0).2 hy⟩, ?_, (div_mul_cancel₀ _ h0.ne').symm⟩
      split_ifs with h' <;> field_simp
      · rw [abs_of_nonneg h']
      · rw [abs_of_neg (not_le.1 h'), neg_neg]
  have := re_potential_smul_sub_le_max (y := Pi.single j Y') (realArg_mem_Ioo hC hx) hs (2 * π * Y)
  rw [← Pi.single_smul, smul_eq_mul, ← hys.1] at this
  have hm := majorRate_line_le hC h hx j hY'
  rw [hys.2]
  have hmax : max (D.realValue x) (majorRate D x (Pi.single j Y') - 2 * π * Y) ≤
      C.level / 2 ^ 30 := max_le hreal (by simp only [Y]; linarith)
  linarith

/-- The level on the segments over the shell. -/
theorem segment_le (hC : C.valid D = true) (hQ : C.program D = Q) (hP : C.plane.Fits x₀ v)
    (h : C.segmentCheck D Q = true) {outer : ℕ} (houter : outer ≤ C.level)
    (ho : ∀ y ∈ Set.Icc (0 : Fin n → ℝ) 1, y ∉ C.innerSet D → D.realValue y ≤ outer / 2 ^ 30)
    (hx : x ∈ C.regionSet D) (hx' : x ∉ C.innerSet D) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    (D.potential (complexPoint x (s • (v + C.plane.slantMatrix.mulVec (x - x₀))))).re ≤
      C.level / 2 ^ 30 := by
  obtain ⟨hl, -, hB, -, hfit, -⟩ := valid_spec hC
  have hreal : D.realValue x ≤ C.level / 2 ^ 30 :=
    (ho x (mem_Icc_of_regionSet hC hx) hx').trans (by gcongr)
  subst hQ
  obtain ⟨b, hb, hn, hw, hbx⟩ := GridBox.exists_of_covers 64 _ h hl hB hx.1
  rw [Bool.or_eq_true] at hb
  rcases hb with hb | hb
  · exact absurd (PlaneProgram.mem_boxSet_of_inside hfit hn hw (lo_le_of_mem hw hn hbx)
      (List.length_ofFn ..) hb hbx) hx'
  · have hm := PlaneProgram.majorRate_le_of_below hfit hP hbx hn hw hx.2 hb
    simp only [Nat.mul_eq, Nat.cast_mul, Nat.cast_ofNat] at hm
    refine (re_potential_smul_le_max (realArg_mem_Ioo hC hx) hs).trans (max_le hreal ?_)
    rw [le_div_iff₀ (by positivity)]
    simp only [PlaneData.height] at hm
    norm_num at hm ⊢
    linarith

/-- The scan of a row bounds its value at a difference of two points of the boxes. -/
theorem rowScan_spec (k : ℕ → ℕ → ℕ → ℕ → ℕ) : ∀ (row b s : List (ℕ × ℕ)),
    b.length = row.length → s.length = row.length → ∀ (A B A' B' : ℕ) (f g : ℕ → ℝ),
      (∀ i < row.length, 512 * (GridBox.lo b i : ℝ) ≤ f i ∧ f i ≤ 512 * GridBox.hi b i ∧
        (GridBox.lo s i : ℝ) ≤ g i ∧ g i ≤ GridBox.hi s i) →
      ∃ A₁ B₁ A₁' B₁' : ℕ, rowScan row k b s A B A' B' = k A₁ B₁ A₁' B₁' ∧
        (A : ℝ) - B + ∑ i ∈ range row.length,
          (((row.getD i (0, 0)).1 : ℝ) - (row.getD i (0, 0)).2) * (f i - g i) ≤ A₁ - B₁ ∧
        (A₁' : ℝ) - B₁' ≤ A' - B' + ∑ i ∈ range row.length,
          (((row.getD i (0, 0)).1 : ℝ) - (row.getD i (0, 0)).2) * (f i - g i)
  | [], _, _, _, _, A, B, A', B', _, _, _ => ⟨A, B, A', B', rfl, by simp, by simp⟩
  | e :: row, I :: b, S :: s, hb, hs, A, B, A', B', f, g, hfg => by
    obtain ⟨A₁, B₁, A₁', B₁', hk, h1, h2⟩ := rowScan_spec k row b s (by simpa using hb)
      (by simpa using hs) (A + (e.1 * (I.2 * 512) + e.2 * S.2))
      (B + (e.1 * S.1 + e.2 * (I.1 * 512))) (A' + (e.1 * (I.1 * 512) + e.2 * S.1))
      (B' + (e.1 * S.2 + e.2 * (I.2 * 512))) (fun i => f (i + 1)) (fun i => g (i + 1))
      fun i hi => hfg (i + 1) (by simpa using hi)
    refine ⟨A₁, B₁, A₁', B₁', ?_, ?_⟩
    · rw [← hk]
      simp only [rowScan]
      rfl
    obtain ⟨f1, f2, g1, g2⟩ := hfg 0 (by simp)
    simp only [GridBox.lo, GridBox.hi, List.getD_cons_zero] at f1 f2 g1 g2
    have e1 : (0 : ℝ) ≤ e.1 := Nat.cast_nonneg _
    have e2 : (0 : ℝ) ≤ e.2 := Nat.cast_nonneg _
    have a1 := mul_le_mul_of_nonneg_left f1 e1
    have a2 := mul_le_mul_of_nonneg_left f2 e1
    have a3 := mul_le_mul_of_nonneg_left g1 e1
    have a4 := mul_le_mul_of_nonneg_left g2 e1
    have b1 := mul_le_mul_of_nonneg_left f1 e2
    have b2 := mul_le_mul_of_nonneg_left f2 e2
    have b3 := mul_le_mul_of_nonneg_left g1 e2
    have b4 := mul_le_mul_of_nonneg_left g2 e2
    simp only [List.length_cons, sum_range_succ', List.getD_cons_succ, List.getD_cons_zero]
    push_cast at h1 h2
    constructor <;> linarith

/-- The squares of the rows of the norm are bounded by the test's value. -/
theorem sum_sq_le_rowBounds {b : GridBox} (hn : b.length = n)
    (hS : ∀ i : Fin n, 0 ≤ (C.plane.saddleRe.range i).1 ∧ 0 ≤ (C.plane.saddleRe.range i).2)
    (hb : b.Mem x) (hx₀ : C.plane.saddleRe.Mem (2 ^ 17) x₀) :
    ∀ rows : List (List (ℕ × ℕ)), (∀ row ∈ rows, row.length = n) →
      (rows.map fun row => (∑ i : Fin n, (((row.getD i (0, 0)).1 : ℝ) - (row.getD i (0, 0)).2) *
        ((x i - x₀ i) * 2 ^ 17)) ^ 2).sum ≤ (C.rowBounds b rows : ℝ)
  | [], _ => by simp [rowBounds]
  | row :: rows, h => by
    rw [List.forall_mem_cons] at h
    set s : GridBox := List.ofFn fun i : Fin n =>
      ((C.plane.saddleRe.range i).1.toNat, (C.plane.saddleRe.range i).2.toNat)
    obtain ⟨A₁, B₁, A₁', B₁', hk, h1, h2⟩ := rowScan_spec (fun A B A' B' =>
        natForce A fun A => natForce B fun B => natForce A' fun A' => natForce B' fun B' =>
        natForce (natMax (natMax (Nat.sub A B) (Nat.sub B A))
          (natMax (Nat.sub A' B') (Nat.sub B' A'))) fun M => Nat.add (Nat.mul M M) (C.rowBounds b rows))
      row b s (hn.trans h.1.symm) ((List.length_ofFn ..).trans h.1.symm) 0 0 0 0
      (fun i => if hi : i < n then x ⟨i, hi⟩ * 2 ^ 17 else 0)
      (fun i => if hi : i < n then x₀ ⟨i, hi⟩ * 2 ^ 17 else 0) fun i hi => by
        have hi' : i < n := h.1 ▸ hi
        obtain ⟨u1, u2⟩ := hb ⟨i, hi'⟩
        obtain ⟨w1, w2⟩ := hx₀ ⟨i, hi'⟩
        obtain ⟨p1, p2⟩ := hS ⟨i, hi'⟩
        have q1 : ((C.plane.saddleRe.range i).1 : ℝ) = ((C.plane.saddleRe.range i).1.toNat : ℕ) :=
          mod_cast (Int.toNat_of_nonneg p1).symm
        have q2 : ((C.plane.saddleRe.range i).2 : ℝ) = ((C.plane.saddleRe.range i).2.toNat : ℕ) :=
          mod_cast (Int.toNat_of_nonneg p2).symm
        simp only [GridBox.lo, GridBox.hi, s, List.getD_eq_getElem?_getD, List.getElem?_ofFn, hi',
          dif_pos, Option.getD_some] at u1 u2 w1 w2 ⊢
        refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
    have hsum : ∑ i ∈ range row.length,
        (((row.getD i (0, 0)).1 : ℝ) - (row.getD i (0, 0)).2) *
          ((fun i => if hi : i < n then x ⟨i, hi⟩ * 2 ^ 17 else 0) i -
            (fun i => if hi : i < n then x₀ ⟨i, hi⟩ * 2 ^ 17 else 0) i) =
        ∑ i : Fin n, (((row.getD i (0, 0)).1 : ℝ) - (row.getD i (0, 0)).2) *
          ((x i - x₀ i) * 2 ^ 17) := by
      rw [h.1, Finset.sum_range]
      exact sum_congr rfl fun i _ => by simp only [i.isLt, dif_pos, sub_mul]
    rw [hsum] at h1 h2
    set V := ∑ i : Fin n, (((row.getD i (0, 0)).1 : ℝ) - (row.getD i (0, 0)).2) *
      ((x i - x₀ i) * 2 ^ 17)
    simp only [Nat.cast_zero, sub_zero, zero_add] at h1 h2
    set M := natMax (natMax (A₁ - B₁) (B₁ - A₁)) (natMax (A₁' - B₁') (B₁' - A₁'))
    have hrow : C.rowBounds b (row :: rows) = M * M + C.rowBounds b rows := by
      refine hk.trans ?_
      simp only [natForce_eq]
      rfl
    have hmax : ∀ a c : ℕ, natMax a c = max a c := fun a c => by
      rcases hac : Nat.ble a c with _ | _
      · rw [max_eq_left]
        · simp [natMax, hac]
        · exact (not_le.1 fun h => by simp [Nat.ble_eq_true_of_le h] at hac).le
      · simp [natMax, hac, max_eq_right (Nat.le_of_ble_eq_true hac)]
    have hM : |V| ≤ M := by
      have k1 : (A₁ : ℝ) - B₁ ≤ ((A₁ - B₁ : ℕ) : ℝ) := by
        rw [sub_le_iff_le_add]; exact_mod_cast le_tsub_add
      have k2 : (B₁' : ℝ) - A₁' ≤ ((B₁' - A₁' : ℕ) : ℝ) := by
        rw [sub_le_iff_le_add]; exact_mod_cast le_tsub_add
      have m1 : A₁ - B₁ ≤ M := by simp only [M, hmax]; omega
      have m2 : B₁' - A₁' ≤ M := by simp only [M, hmax]; omega
      have m1' := (Nat.cast_le (α := ℝ)).2 m1
      have m2' := (Nat.cast_le (α := ℝ)).2 m2
      rw [abs_le]
      constructor <;> linarith
    have ih := sum_sq_le_rowBounds hn hS hb hx₀ rows h.2
    rw [List.map_cons, List.sum_cons, hrow, Nat.cast_add, Nat.cast_mul]
    nlinarith [pow_le_pow_left₀ (abs_nonneg V) hM 2, sq_abs V]

/-- A box that passes the test lies in the ellipsoid. -/
theorem mem_core_of_inCore {b : GridBox} (hn : b.length = n) (hN : C.norm.length = n)
    (hrows : ∀ row ∈ C.norm, row.length = n)
    (hS : ∀ i : Fin n, 0 ≤ (C.plane.saddleRe.range i).1 ∧ 0 ≤ (C.plane.saddleRe.range i).2)
    (hb : b.Mem x) (hx₀ : C.plane.saddleRe.Mem (2 ^ 17) x₀) (h : C.inCore b = true) :
    x ∈ C.core x₀ := by
  simp only [inCore, Nat.ble_eq] at h
  have h' := (sum_sq_le_rowBounds hn hS hb hx₀ C.norm hrows).trans (Nat.cast_le.2 h)
  obtain ⟨rows, hrows'⟩ : ∃ r : Fin n → List (ℕ × ℕ), C.norm = List.ofFn r :=
    ⟨fun i => C.norm.getD i [], List.ext_getElem (by simp [hN]) fun i h1 _ => by simp [h1]⟩
  rw [hrows', List.map_ofFn, List.sum_ofFn] at h'
  simp only [core, Set.mem_ofPred_eq]
  have e : ∀ i, C.normMatrix.mulVec (x - x₀) i * 2 ^ 23 = ∑ k : Fin n,
      ((((rows i).getD k (0, 0)).1 : ℝ) - ((rows i).getD k (0, 0)).2) *
        ((x k - x₀ k) * 2 ^ 17) := fun i => by
    simp only [Matrix.mulVec, dotProduct, normMatrix, Matrix.of_apply, sum_mul, hrows',
      List.getD_eq_getElem?_getD, List.getElem?_ofFn, i.isLt, dif_pos, Option.getD_some,
      Pi.sub_apply]
    exact sum_congr rfl fun k _ => by ring
  simp only [Function.comp_def, ← e, mul_pow, ← sum_mul] at h'
  simp only [Nat.mul_eq, Nat.cast_mul, Nat.cast_ofNat] at h'
  norm_num at h' ⊢
  linarith

/-- The level on the plane over a box that the evaluation passes. -/
theorem re_potential_le_of_below (hC : C.valid D = true) (hQ : C.program D = Q)
    (hP : C.plane.Fits x₀ v) {b : GridBox} (hbx : b.Mem x) (hn : b.length = n)
    (hw : ∀ I ∈ b, I.2 ≤ 256) (hx : x ∈ C.regionSet D) {level : ℕ}
    (hb : Q.below false false b (Nat.mul level 65536) = true) :
    (D.potential (complexPoint x (v + C.plane.slantMatrix.mulVec (x - x₀)))).re ≤
      level / 2 ^ 30 := by
  obtain ⟨-, -, -, -, hfit, -⟩ := valid_spec hC
  subst hQ
  have hm := PlaneProgram.upperRate_le_of_below hfit hP hbx hn hw hx.2 hb
  rw [D.upperRate_eq_re_potential (D.complexPoint_mem_domain (realArg_mem_Ioo hC hx) _)] at hm
  simp only [Nat.mul_eq, Nat.cast_mul, Nat.cast_ofNat, PlaneData.height] at hm
  rw [le_div_iff₀ (by positivity)]
  norm_num at hm ⊢
  linarith

/-- The level on the plane off the ellipsoid. -/
theorem far_le (hC : C.valid D = true) (hQ : C.program D = Q) (hP : C.plane.Fits x₀ v)
    (h : C.farCheck Q = true) (hx : x ∈ C.regionSet D) (hx' : x ∉ C.core x₀) :
    (D.potential (complexPoint x (v + C.plane.slantMatrix.mulVec (x - x₀)))).re ≤
      C.planeLevel / 2 ^ 30 := by
  obtain ⟨hl, -, hB, -, hfit, -⟩ := valid_spec hC
  simp only [farCheck, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨hN, hrows⟩, hS⟩, hc⟩ := h
  subst hQ
  obtain ⟨b, hb, hn, hw, hbx⟩ := GridBox.exists_of_covers 64 _ hc hl hB hx.1
  rw [Bool.or_eq_true] at hb
  rcases hb with hb | hb
  · exact absurd (mem_core_of_inCore hn hN hrows (fun i => hS i (List.mem_finRange i)) hbx hP.1
      hb) hx'
  · exact re_potential_le_of_below hC rfl hP hbx hn hw hx hb

/-- The value at the saddle. -/
theorem value_le (hC : C.valid D = true) (hP : C.plane.Fits x₀ v) {pieces : ℕ}
    (h : C.valueCheck D pieces = true) :
    (C.saddleLevel : ℝ) / 2 ^ 30 ≤ (D.potential (complexPoint x₀ v)).re := by
  obtain ⟨-, -, -, -, hfit, -⟩ := valid_spec hC
  simp only [valueCheck, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨hS, hj⟩, h⟩ := h
  split at h
  swap
  · simp at h
  rename_i B hB
  rw [decide_eq_true_eq] at h
  have hx0 : ∀ i, 0 ≤ x₀ i := fun i => by
    have := (Int.cast_nonneg (R := ℝ) (hS i (List.mem_finRange i))).trans (hP.1 i).1
    exact nonneg_of_mul_nonneg_left this (by positivity)
  have harg : ∀ j, (D.term j).realArg x₀ ∈ Set.Ioo (0 : ℝ) 1 := fun j => by
    obtain ⟨j1, j2⟩ := hj j (List.mem_finRange j)
    obtain ⟨g1, g2⟩ := linearForm_mem (c := (D.term j).coeff) hP.1
    rw [D.sum_coeff_mul] at g1 g2
    have j1' := (Int.cast_lt (R := ℝ)).2 j1
    have j2' := (Int.cast_lt (R := ℝ)).2 j2
    push_cast at j1' j2'
    constructor <;> nlinarith
  have hbox : IntBox.Mem (List.ofFn fun i : Fin n =>
      ((C.plane.saddleRe.range i).1 / 512, (C.plane.saddleRe.range i).2 / 512 + 1)) 256 x₀ := by
    intro i
    simp only [IntBox.range, List.getD_eq_getElem?_getD, List.getElem?_ofFn, i.isLt, dif_pos,
      Option.getD_some]
    obtain ⟨g1, g2⟩ := hP.1 i
    simp only [IntBox.range, List.getD_eq_getElem?_getD] at g1 g2
    have r1 := (Int.cast_le (R := ℝ)).2 (Int.ediv_mul_le
      ((C.plane.saddleRe[(i : ℕ)]?).getD (0, 0)).1 (show (512 : ℤ) ≠ 0 by norm_num))
    have r2 := (Int.cast_lt (R := ℝ)).2 (Int.lt_ediv_add_one_mul_self
      ((C.plane.saddleRe[(i : ℕ)]?).getD (0, 0)).2 (show (0 : ℤ) < 512 by norm_num))
    push_cast at r1 r2 ⊢
    norm_num at g1 g2
    constructor <;> linarith
  have := D.le_potential hB (PlaneProgram.fits_dim hfit).2.2 hbox
    (by have := hP.1; norm_num at this ⊢; exact this :
      C.plane.saddleRe.Mem (256 * 2 ^ 9) x₀) hP.2 hx0 harg
  have h' := (Int.cast_le (R := ℝ)).2 h
  push_cast at h'
  rw [div_le_iff₀ (by positivity)]
  norm_num [unit] at this h' ⊢
  linarith

/-- A point of a side shrunk by `m` steps, moved by at most `m` steps, is in the side. -/
theorem mem_side_of_abs_sub_le {I : ℕ × ℕ} {m : ℕ} {a c : ℝ}
    (h1 : ((I.1 + m : ℕ) : ℝ) ≤ a) (h2 : a ≤ ((I.2 - m : ℕ) : ℝ)) (hd : |c - a| ≤ m) :
    (I.1 : ℝ) ≤ c ∧ c ≤ I.2 := by
  obtain ⟨d1, d2⟩ := abs_le.1 hd
  rcases le_or_gt m I.2 with h | h
  · rw [Nat.cast_sub h] at h2
    push_cast at h1
    constructor <;> linarith
  · rw [Nat.sub_eq_zero_of_le h.le, Nat.cast_zero] at h2
    have := (Nat.cast_le (α := ℝ)).2 (show 1 ≤ I.1 + m by omega)
    push_cast at this h1
    linarith

/-- The inner region keeps a step from the edge of the region. -/
theorem mem_regionSet_of_dist_le (hx : x ∈ C.innerSet D) {y : Fin n → ℝ}
    (hy : dist y x ≤ 1 / 256) : y ∈ C.regionSet D := by
  have hd : ∀ i, |y i * 256 - x i * 256| ≤ 1 := fun i => by
    have := (dist_le_pi_dist y x i).trans hy
    rw [Real.dist_eq] at this
    rw [← sub_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 256)]
    linarith
  refine ⟨fun i => ?_, fun j => ?_⟩
  · obtain ⟨h1, h2⟩ := hx.1 i
    simp only [innerRegion, GridBox.shrink, List.getD_eq_getElem?_getD, List.getElem?_ofFn, i.isLt,
      dif_pos, Option.getD_some] at h1 h2
    simpa [List.getD_eq_getElem?_getD] using
      mem_side_of_abs_sub_le h1 h2 (c := y i * 256) (by simpa using hd i)
  · obtain ⟨h1, h2⟩ := hx.2 j
    simp only [innerArgRegion, GridBox.shrink, List.getD_eq_getElem?_getD, List.getElem?_ofFn,
      j.isLt, dif_pos, Option.getD_some, Fin.eta] at h1 h2
    simp only [List.getD_eq_getElem?_getD]
    refine mem_side_of_abs_sub_le h1 h2 (c := (D.term j).realArg y * 256) ?_
    rw [show (D.term j).realArg y * 256 - (D.term j).realArg x * 256 =
      ∑ i, ((D.term j).coeff i : ℝ) * (y i * 256 - x i * 256) by
        simp only [DilogTerm.realArg, mul_sub, sum_sub_distrib, add_mul, sum_mul, mul_assoc]
        ring, Nat.cast_sum]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
    rw [abs_mul, Nat.cast_natAbs, Int.cast_abs]
    exact mul_le_of_le_one_right (abs_nonneg _) (hd i)

end PlaneCertificate

end VolumeConjecture.ModularityAux
