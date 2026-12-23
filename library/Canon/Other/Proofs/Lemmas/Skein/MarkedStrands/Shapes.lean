import Canon.Other.Proofs.Lemmas.Skein.MarkedDisc.Crossing

/-!
# The three shapes in a resolution window

The crossing and its two smoothings are each two paths that join the ends of the axes in the
square in one of the three possible ways and run along the axes near those ends.
-/

noncomputable section

open Set
open scoped ContDiff Topology

namespace Canon.MarkedSurface

open discSurface SmoothDisc

/-- The four unit vectors along the axes, anticlockwise from the first. -/
def axisDirection : Fin 4 → EuclideanSpace ℝ (Fin 2) :=
  ![planePoint 1 0, planePoint 0 1, planePoint (-1) 0, planePoint 0 (-1)]

/-- A shape in the model square made of two paths between ends of the axes. -/
structure PairShape where
  /-- The points of the shape. -/
  shape : Set (EuclideanSpace ℝ (Fin 2))
  /-- The paths, over `(-1, 1)`. -/
  piece : Fin 2 → ℝ → EuclideanSpace ℝ (Fin 2)
  /-- The axis on which a path starts. -/
  start : Fin 2 → Fin 4
  /-- The axis on which a path stops. -/
  stop : Fin 2 → Fin 4
  contDiff : ∀ m, ContDiff ℝ ∞ (piece m)
  deriv_ne_zero : ∀ m s, deriv (piece m) s ≠ 0
  piece_mem : ∀ m, ∀ s ∈ Ioo (-1 : ℝ) 1, piece m s ∈ shape ∩ modelSquare
  exists_piece : ∀ p ∈ shape ∩ modelSquare, ∃ m, ∃ s ∈ Ioo (-1 : ℝ) 1, piece m s = p
  piece_stop : ∀ m s, 1 / 2 ≤ s → piece m s = s • axisDirection (stop m)
  piece_start : ∀ m s, s ≤ -(1 / 2) → piece m s = -s • axisDirection (start m)
  outer : ∀ m s, ∀ i, 7 / 10 < |piece m s i| → 1 / 2 < |s|
  separated : ∀ m m' s s' (r : ℝ), piece m s = piece m' s' →
    deriv (piece m) s = r • deriv (piece m') s' → m = m' ∧ 0 < r
  surjective : ∀ e, ∃ m, start m = e ∨ stop m = e

lemma abs_axisDirection_apply_le (e : Fin 4) (i : Fin 2) : |axisDirection e i| ≤ 1 := by
  fin_cases e <;> fin_cases i <;> simp [axisDirection]

lemma exists_abs_axisDirection_eq_one (e : Fin 4) : ∃ i, |axisDirection e i| = 1 := by
  fin_cases e <;> first
    | (refine ⟨0, ?_⟩; simp [axisDirection]; done)
    | (refine ⟨1, ?_⟩; simp [axisDirection])

/-- The crossing as a pair of paths. -/
def crossingPairShape : PairShape where
  shape := crossingShape
  piece := ![fun s => planePoint s 0, fun s => planePoint 0 s]
  start := ![2, 3]
  stop := ![0, 1]
  contDiff m := by
    fin_cases m
    exacts [contDiff_planePoint contDiff_id contDiff_const,
      contDiff_planePoint contDiff_const contDiff_id]
  deriv_ne_zero m s := by
    have h0 : deriv (fun s : ℝ => planePoint s 0) s = planePoint 1 0 :=
      (hasDerivAt_planePoint (hasDerivAt_id s) (hasDerivAt_const s (0 : ℝ))).deriv
    have h1 : deriv (fun s : ℝ => planePoint 0 s) s = planePoint 0 1 :=
      (hasDerivAt_planePoint (hasDerivAt_const s (0 : ℝ)) (hasDerivAt_id s)).deriv
    intro h
    have e0 := congrArg (fun v => v 0) h
    have e1 := congrArg (fun v => v 1) h
    fin_cases m <;> simp [h0, h1] at e0 e1
  piece_mem m s hs := by
    have := abs_lt.2 (show -1 < s ∧ s < 1 from hs)
    fin_cases m <;> refine ⟨by simp [crossingShape], fun i => ?_⟩ <;> fin_cases i <;> simp [this]
  exists_piece := by
    rintro p ⟨h, hp⟩
    rcases mul_eq_zero.1 h with h0 | h1
    · exact ⟨1, p 1, abs_lt.1 (hp 1), plane_ext (by simp [h0]) (by simp)⟩
    · exact ⟨0, p 0, abs_lt.1 (hp 0), plane_ext (by simp) (by simp [h1])⟩
  piece_stop m s _ := by fin_cases m <;> refine plane_ext ?_ ?_ <;> simp [axisDirection]
  piece_start m s _ := by fin_cases m <;> refine plane_ext ?_ ?_ <;> simp [axisDirection]
  outer m s i h := by
    fin_cases m <;> fin_cases i <;> simp at h <;> linarith
  separated m m' s s' r he hv := by
    have h0 : deriv (fun s : ℝ => planePoint s 0) = fun _ => planePoint 1 0 := funext fun s =>
      (hasDerivAt_planePoint (hasDerivAt_id s) (hasDerivAt_const s (0 : ℝ))).deriv
    have h1 : deriv (fun s : ℝ => planePoint 0 s) = fun _ => planePoint 0 1 := funext fun s =>
      (hasDerivAt_planePoint (hasDerivAt_const s (0 : ℝ)) (hasDerivAt_id s)).deriv
    have e0 := congrArg (fun v => v 0) hv
    have e1 := congrArg (fun v => v 1) hv
    fin_cases m <;> fin_cases m' <;> simp [h0, h1] at e0 e1 ⊢ <;> linarith
  surjective e := by
    fin_cases e
    exacts [⟨0, .inr rfl⟩, ⟨1, .inr rfl⟩, ⟨0, .inl rfl⟩, ⟨1, .inl rfl⟩]

/-- The smoothing with sign `η` as a pair of paths. -/
def smoothingPairShape (η : ℝ) (hη : η ^ 2 = 1) (start stop : Fin 2 → Fin 4)
    (hstop : ∀ s, 1 / 2 ≤ s →
      modelArc η 1 s = s • axisDirection (stop 0) ∧ modelArc η (-1) s = s • axisDirection (stop 1))
    (hstart : ∀ s, s ≤ -(1 / 2) → modelArc η 1 s = -s • axisDirection (start 0) ∧
      modelArc η (-1) s = -s • axisDirection (start 1))
    (hsur : ∀ e, ∃ m, start m = e ∨ stop m = e) : PairShape where
  shape := {p | p 0 * p 1 = -η * Skein.bend ((p 0 + η * p 1) ^ 2)}
  piece := ![modelArc η 1, modelArc η (-1)]
  start := start
  stop := stop
  contDiff m := by fin_cases m <;> exact contDiff_modelArc _ _
  deriv_ne_zero m s h := by
    have key : ∀ ε, deriv (modelArc η ε) s ≠ 0 := fun ε h => by
      have hd := ((contDiff_modelArc η ε).differentiable (by simp) s).hasDerivAt
      rw [h] at hd
      have h0 := (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => ℝ) 0).hasFDerivAt.comp_hasDerivAt s hd
      have h1 := (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => ℝ) 1).hasFDerivAt.comp_hasDerivAt s hd
      have hsum := h0.add (h1.const_mul η)
      have hid : HasDerivAt (fun s : ℝ => s) 0 s :=
        (hsum.congr_of_eventuallyEq (.of_forall fun t => (modelArc_sum hη t).symm)).congr_deriv
          (by simp)
      exact one_ne_zero ((hasDerivAt_id s).unique hid)
    fin_cases m <;> exact key _ h
  piece_mem m s hs := by
    have key : ∀ ε : ℝ, ε ^ 2 = 1 → modelArc η ε s ∈
        {p | p 0 * p 1 = -η * Skein.bend ((p 0 + η * p 1) ^ 2)} ∩ modelSquare := fun ε hε => by
      have hg : Skein.smoothingWidth s < 1 := by
        rcases le_or_gt (1 / 4) (s ^ 2) with h | h
        · rw [Skein.smoothingWidth_eq_abs (Skein.bend_eq_zero h)]; exact abs_lt.2 hs
        · rw [Skein.smoothingWidth, Real.sqrt_lt' one_pos]; linarith [Skein.bend_le (s ^ 2)]
      obtain ⟨h1, h2⟩ : -1 < ε * Skein.smoothingWidth s ∧ ε * Skein.smoothingWidth s < 1 := by
        rcases sq_eq_one_iff.1 hε with rfl | rfl <;> constructor <;>
            linarith [Skein.smoothingWidth_pos s]
      refine ⟨by rw [mem_ofPred_eq, modelArc_sum hη, modelArc_mul hε], fun i => abs_lt.2 ?_⟩
      fin_cases i <;> simp only [modelArc, Fin.zero_eta, Fin.mk_one, planePoint_zero,
        planePoint_one]
      · exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
      · rcases sq_eq_one_iff.1 hη with rfl | rfl <;>
          exact ⟨by linarith [hs.1, hs.2], by linarith [hs.1, hs.2]⟩
    fin_cases m <;> exact key _ (by norm_num)
  exists_piece := by
    rintro p ⟨h, hp⟩
    set s := p 0 + η * p 1 with hs
    have hs1 : |s| < 1 := by
      rcases le_or_gt (1 / 4) (s ^ 2) with h' | h'
      · rw [mem_ofPred_eq, Skein.bend_eq_zero h', mul_zero] at h
        rcases mul_eq_zero.1 h with e | e
        · rw [hs, e, zero_add, abs_mul]
          rcases sq_eq_one_iff.1 hη with rfl | rfl <;> simpa using hp 1
        · rw [hs, e, mul_zero, add_zero]; exact hp 0
      · exact abs_lt.2 ⟨by nlinarith, by nlinarith⟩
    have hd : (p 0 - η * p 1) ^ 2 = Skein.smoothingWidth s ^ 2 := by
      have h' : p 0 * p 1 = -η * Skein.bend ((p 0 + η * p 1) ^ 2) := h
      rw [Skein.sq_smoothingWidth, hs]
      linear_combination (-4 * η) * h'
        + (4 * Skein.bend ((p 0 + η * p 1) ^ 2)) * hη
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 hd with e | e
    · refine ⟨0, s, abs_lt.1 hs1, plane_ext ?_ ?_⟩ <;>
        simp only [modelArc, Matrix.cons_val_zero, planePoint_zero, planePoint_one, one_mul] <;>
        rw [← e, hs] <;> first | linear_combination p 1 * hη | ring
    · refine ⟨1, s, abs_lt.1 hs1, plane_ext ?_ ?_⟩ <;>
        simp only [modelArc, Matrix.cons_val_one, Matrix.cons_val_zero, planePoint_zero,
          planePoint_one, neg_one_mul] <;>
        rw [← e, hs] <;> first | linear_combination p 1 * hη | ring
  piece_stop m s hs := by
    fin_cases m
    exacts [(hstop s hs).1, (hstop s hs).2]
  piece_start m s hs := by
    fin_cases m
    exacts [(hstart s hs).1, (hstart s hs).2]
  outer m s i h := by
    have key : ∀ ε : ℝ, ε ^ 2 = 1 → 7 / 10 < |modelArc η ε s i| → 1 / 2 < |s| := by
      intro ε hε h
      by_contra hs
      have hs' : s ^ 2 ≤ 1 / 4 := by nlinarith [not_lt.1 hs, sq_abs s, abs_nonneg s]
      have hg : Skein.smoothingWidth s ≤ 3 / 4 := by
        rw [Skein.smoothingWidth, Real.sqrt_le_left (by norm_num)]; linarith [Skein.bend_le (s ^ 2)]
      obtain ⟨hs1, hs2⟩ := abs_le.1 (not_lt.1 hs)
      have hη' := sq_eq_one_iff.1 hη
      have hε' := sq_eq_one_iff.1 hε
      have hle : |modelArc η ε s i| ≤ 7 / 10 := by
        rw [abs_le]
        fin_cases i <;> simp only [modelArc, Fin.zero_eta, Fin.mk_one, planePoint_zero,
          planePoint_one] <;> rcases hη' with rfl | rfl <;> rcases hε' with rfl | rfl <;>
          constructor <;> linarith [Skein.smoothingWidth_pos s]
      linarith
    fin_cases m <;> exact key _ (by norm_num) h
  separated m m' s s' r he hv := by
    have hs : s = s' := by
      fin_cases m <;> fin_cases m' <;> simp only [Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero,
        Matrix.cons_val_one] at he <;> rw [← modelArc_sum hη s, he, modelArc_sum hη]
    subst hs
    have hm : m = m' := by
      fin_cases m <;> fin_cases m' <;> first
        | rfl
        | (simp only [Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one] at he
           have h' := modelArc_diff (η := η) (ε := 1) hη s
           first
             | rw [he, modelArc_diff hη] at h'
             | rw [← he, modelArc_diff hη] at h'
           linarith [Skein.smoothingWidth_pos s])
    subst hm
    refine ⟨rfl, ?_⟩
    have hne : deriv ((![modelArc η 1, modelArc η (-1)] : Fin 2 → ℝ → _) m) s ≠ 0 := by
      intro h
      have key : ∀ ε, deriv (modelArc η ε) s ≠ 0 := fun ε h => by
        have hd := ((contDiff_modelArc η ε).differentiable (by simp) s).hasDerivAt
        rw [h] at hd
        have hsum := ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => ℝ)
            0).hasFDerivAt.comp_hasDerivAt s hd).add
          (((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => ℝ) 1).hasFDerivAt.comp_hasDerivAt s
            hd).const_mul η)
        exact one_ne_zero ((hasDerivAt_id s).unique
          ((hsum.congr_of_eventuallyEq (.of_forall fun t => (modelArc_sum hη t).symm)).congr_deriv
            (by simp)))
      fin_cases m <;> exact key _ h
    have : r = 1 := smul_left_injective ℝ hne (hv.symm.trans (one_smul ℝ _).symm)
    linarith
  surjective := hsur

/-- The smoothing with arcs in the second and fourth quadrants as a pair of paths. -/
def smoothingPairShapeA : PairShape :=
  smoothingPairShape 1 (one_pow 2) ![3, 2] ![0, 1]
    (fun s hs => by
      have hg : Skein.smoothingWidth s = s := by
        rw [Skein.smoothingWidth_eq_abs (Skein.bend_eq_zero (by nlinarith)),
          abs_of_nonneg (by linarith)]
      constructor <;> refine plane_ext ?_ ?_ <;> simp [modelArc, axisDirection, hg])
    (fun s hs => by
      have hg : Skein.smoothingWidth s = -s := by
        rw [Skein.smoothingWidth_eq_abs (Skein.bend_eq_zero (by nlinarith)),
          abs_of_nonpos (by linarith)]
      constructor <;> refine plane_ext ?_ ?_ <;> simp [modelArc, axisDirection, hg])
    (fun e => by fin_cases e; exacts [⟨0, .inr rfl⟩, ⟨1, .inr rfl⟩, ⟨1, .inl rfl⟩, ⟨0, .inl rfl⟩])

/-- The smoothing with arcs in the first and third quadrants as a pair of paths. -/
def smoothingPairShapeB : PairShape :=
  smoothingPairShape (-1) (by norm_num) ![1, 2] ![0, 3]
    (fun s hs => by
      have hg : Skein.smoothingWidth s = s := by
        rw [Skein.smoothingWidth_eq_abs (Skein.bend_eq_zero (by nlinarith)),
          abs_of_nonneg (by linarith)]
      constructor <;> refine plane_ext ?_ ?_ <;> simp [modelArc, axisDirection, hg])
    (fun s hs => by
      have hg : Skein.smoothingWidth s = -s := by
        rw [Skein.smoothingWidth_eq_abs (Skein.bend_eq_zero (by nlinarith)),
          abs_of_nonpos (by linarith)]
      constructor <;> refine plane_ext ?_ ?_ <;> simp [modelArc, axisDirection, hg])
    (fun e => by fin_cases e; exacts [⟨0, .inr rfl⟩, ⟨0, .inl rfl⟩, ⟨1, .inl rfl⟩, ⟨1, .inr rfl⟩])

lemma shape_smoothingPairShapeA : smoothingPairShapeA.shape = smoothingShapeA := by
  ext p; simp [smoothingPairShapeA, smoothingPairShape, smoothingShapeA]

lemma shape_smoothingPairShapeB : smoothingPairShapeB.shape = smoothingShapeB := by
  ext p; simp [smoothingPairShapeB, smoothingPairShape, smoothingShapeB, sub_eq_add_neg]

end Canon.MarkedSurface
