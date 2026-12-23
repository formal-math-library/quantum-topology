import Canon.VolumeConjecture.Modularity.Proofs.Effective.RegionNumbers
import Canon.VolumeConjecture.Modularity.Proofs.Effective.PlaneLevels

/-!
# The criterion over a region from one comparison of numbers

A checked `RegionNumbers` and the tests of its plane certificate give all hypotheses of the
criterion over the region save the integral near the saddle.

## Main definitions

* `VolumeConjecture.ModularityAux.RegionNumbers.Tested`: the tests of the plane certificate.
* `VolumeConjecture.ModularityAux.RegionNumbers.Bounded`: the tests with the levels on the torus
  as inequalities, which covers in other coordinates give as well.
* `VolumeConjecture.ModularityAux.RegionNumbers.CoreLevel`: what is asked of the core.

## Main results

* `RegionNumbers.regionLevels`, `RegionNumbers.edgeLevels`: the levels.
* `RegionNumbers.sumAt_root_ne_zero`: the sum.
* `RegionNumbers.cuspTwist_root_ne_zero`: the twist.
-/

noncomputable section

open Complex MeasureTheory Metric Set Matrix Canon Canon.QuantumDilog
open VolumeConjecture.Expansion
open VolumeConjecture.Expansion.GridTable (piUpper Between between_pi)
open scoped Real

namespace VolumeConjecture.ModularityAux

namespace RegionNumbers

variable {n : ℕ} (D : DilogData n) (X : RegionNumbers n D.numTerms)

/-- The tests of the plane certificate, with its program and the pieces of the segment above the
saddle. -/
structure Tested (Q : PlaneProgram) (pieces : ℕ) : Prop where
  valid : X.cert.valid D = true
  program : X.cert.program D = Q
  outer : PlaneProgram.outerCheck n Q X.cert.innerRegion (X.cert.innerArgRegion D) X.outerLevel
    = true
  edge : PlaneProgram.outerCheck n Q (List.replicate n (X.edge, 256))
    (List.replicate D.numTerms (X.edge, 256 - X.edge)) X.edgeLevel = true
  line : X.cert.lineCheck D = true
  segment : X.cert.segmentCheck D Q = true
  far : X.cert.farCheck Q = true
  value : X.cert.valueCheck D pieces = true

/-- The tests of the lines, the segments and the value at the saddle, and the levels on the torus
off the inner region and nearer than the edge to the ends. -/
structure Bounded (Q : PlaneProgram) (pieces : ℕ) : Prop where
  valid : X.cert.valid D = true
  program : X.cert.program D = Q
  outer : ∀ x ∈ Icc (0 : Fin n → ℝ) 1, x ∉ X.cert.innerSet D →
    D.realValue x ≤ X.outerLevel / 2 ^ 30
  edge : ∀ x ∈ Icc (0 : Fin n → ℝ) 1, x ∉ boxSet D (List.replicate n (X.edge, 256))
      (List.replicate D.numTerms (X.edge, 256 - X.edge)) →
    D.realValue x ≤ X.edgeLevel / 2 ^ 30
  line : X.cert.lineCheck D = true
  segment : X.cert.segmentCheck D Q = true
  value : X.cert.valueCheck D pieces = true

/-- What the criterion asks of a neighbourhood `G` of the saddle: it holds the saddle and lies in
the inner region, off it the plane is below the value at the saddle by the gap of the two levels,
and the integral over it is at least that of the budget. -/
structure CoreLevel (x₀ v : Fin n → ℝ) (G : Set (Fin n → ℝ)) : Prop where
  saddle_mem : x₀ ∈ G
  plane_le : ∀ x ∈ X.cert.regionSet D, x ∉ G →
    (D.potential (complexPoint x (v + X.cert.plane.slantMatrix.mulVec (x - x₀)))).re ≤
      (D.potential (complexPoint x₀ v)).re -
        (X.cert.saddleLevel / 2 ^ 30 - X.cert.planeLevel / 2 ^ 30)
  subset_inner : G ⊆ X.cert.innerSet D
  measurable : MeasurableSet G
  le_integral : ∀ N : ℕ, X.budget.level ≤ N → (X.budget.core : ℝ) * √(2 * π / N) ^ n ≤
    (∫ x in G, Complex.exp
      (D.exponent N (complexPoint x (v + X.cert.plane.slantMatrix *ᵥ (x - x₀))) -
        D.exponent N (complexPoint x₀ v))).re

variable {D X} {Q : PlaneProgram} {pieces : ℕ} {x₀ v x : Fin n → ℝ}
  {G : Set (Fin n → ℝ)}

/-- The covers give the levels on the torus. -/
theorem Tested.bounded (ht : Tested D X Q pieces) : Bounded D X Q pieces where
  valid := ht.valid
  program := ht.program
  outer _ hx hx' := PlaneCertificate.realValue_le_of_outerCheck ht.valid ht.program
    (List.length_ofFn ..) ht.outer hx hx'
  edge _ hx hx' := PlaneCertificate.realValue_le_of_outerCheck ht.valid ht.program (by simp)
    ht.edge hx hx'
  line := ht.line
  segment := ht.segment
  value := ht.value

/-! ### The numbers over the reals -/

theorem abs_shift_re_eq (T : DilogTerm n) : |T.shift.re| = (shiftAbs T : ℝ) := by
  simp [DilogTerm.shift, shiftAbs]

theorem gain_eq (T : DilogTerm n) :
    max 0 (-((T.sign : ℝ) * T.shift.re)) = (gainOf T : ℝ) := by
  simp [DilogTerm.shift, gainOf]

theorem phaseWeight_eq (i : Fin n) : D.phaseWeight i = (weightRat D i : ℝ) := by
  simp [DilogData.phaseWeight, weightRat]

theorem abs_phaseSlope_eq (i : Fin n) : |D.phaseSlope i| = (slopeAbs D i : ℝ) := by
  simp [DilogData.phaseSlope, slopeAbs]

theorem abs_le_formAbs {c : Fin n → ℤ} {off : ℤ × ℤ} {b : IntBox} {w : ℝ}
    (hb : b.Mem 256 x) (h1 : (off.1 : ℝ) ≤ w - ∑ k, (c k : ℝ) * (x k * 256))
    (h2 : w - ∑ k, (c k : ℝ) * (x k * 256) ≤ (off.2 : ℝ)) :
    |w| ≤ (formAbs c off b : ℝ) := by
  obtain ⟨g1, g2⟩ := linearForm_mem (c := c) hb
  rw [formAbs]
  push_cast
  rw [abs_le']
  exact ⟨le_max_of_le_right ((by linarith : w ≤ _).trans (le_abs_self _)),
    le_max_of_le_left ((by linarith : -w ≤ _).trans (neg_le_abs _))⟩

theorem regionBox_mem (hx : x ∈ X.cert.regionSet D) : (regionBox D X).Mem 256 x := by
  intro i
  obtain ⟨h1, h2⟩ := hx.1 i
  simp only [List.getD_eq_getElem?_getD] at h1 h2
  simp only [regionBox, IntBox.range, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases h : X.cert.region[(i : ℕ)]? <;> simp_all

theorem symbolSlack_ge {Y L dd : Fin D.numTerms → ℚ} {δ : Fin n → ℝ}
    (hd : ∀ j, |(D.term j).dir δ| ≤ (dd j : ℝ)) (hY : ∀ j, 0 ≤ Y j) :
    ∑ j, |((D.term j).sign : ℝ)| * (π * Real.exp (π * Y j + L j) / (10 * X.budget.level) +
      |((D.term j).shift).re| * (L j + 2 * π * Y j) + π * |(D.term j).dir δ|) ≤
      (symbolSlack D X Y L dd : ℝ) := by
  rw [symbolSlack]
  push_cast
  refine Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  have hπ : π ≤ (piUpper : ℝ) := between_pi.2
  have hY' : (0 : ℝ) ≤ Y j := Rat.cast_nonneg.2 (hY j)
  have hπY : π * Y j ≤ (piUpper : ℝ) * Y j := mul_le_mul_of_nonneg_right hπ hY'
  have he : Real.exp (π * Y j + L j) ≤ (expUpper (piUpper * Y j + L j) : ℝ) :=
    (Real.exp_le_exp.2 (by push_cast; linarith)).trans (exp_le_expUpper _)
  rw [abs_shift_re_eq]
  refine add_le_add (add_le_add (div_le_div_of_nonneg_right
    (mul_le_mul hπ he (Real.exp_pos _).le (Real.pi_pos.le.trans hπ)) (by positivity))
    (mul_le_mul_of_nonneg_left (by linarith) ?_))
    (mul_le_mul hπ (hd j) (abs_nonneg _) (Real.pi_pos.le.trans hπ))
  rw [← abs_shift_re_eq]
  exact abs_nonneg _

theorem tubeSlack_le {Y L dd : Fin D.numTerms → ℚ} {H d : Fin n → ℚ} {δ : Fin n → ℝ}
    (hd : ∀ j, |(D.term j).dir δ| ≤ (dd j : ℝ)) (hY : ∀ j, 0 ≤ Y j)
    (hδ : ∀ i, |δ i| ≤ (d i : ℝ)) (hH : ∀ i, 0 ≤ H i) :
    D.tubeSlack X.budget.level (fun j => (Y j : ℝ)) (fun j => (L j : ℝ)) (fun i => (H i : ℝ)) δ ≤
      (tubeUpper D X Y L dd H d : ℝ) := by
  rw [DilogData.tubeSlack, tubeUpper]
  push_cast
  refine add_le_add (symbolSlack_ge hd hY)
    (mul_le_mul (by linarith [between_pi.2]) (add_le_add
      (Finset.sum_le_sum fun i _ => ?_) (le_of_eq (Finset.sum_congr rfl fun i _ => ?_)))
      ?_ (by linarith [between_pi.2, Real.pi_pos]))
  · rw [phaseWeight_eq]
    exact mul_le_mul_of_nonneg_left (hδ i) (Rat.cast_nonneg.2 (by unfold weightRat; positivity))
  · rw [abs_phaseSlope_eq]
  · refine add_nonneg (Finset.sum_nonneg fun i _ => mul_nonneg ?_ (abs_nonneg _))
      (Finset.sum_nonneg fun i _ => mul_nonneg (abs_nonneg _) (Rat.cast_nonneg.2 (hH i)))
    rw [phaseWeight_eq]
    exact Rat.cast_nonneg.2 (by unfold weightRat; positivity)

theorem tiltSlack_le {Y L dd : Fin D.numTerms → ℚ} {d : Fin n → ℚ} {δ : Fin n → ℝ}
    (hd : ∀ j, |(D.term j).dir δ| ≤ (dd j : ℝ)) (hY : ∀ j, 0 ≤ Y j)
    (hδ : ∀ i, |δ i| ≤ (d i : ℝ)) :
    D.tiltSlack X.budget.level (fun j => (Y j : ℝ)) (fun j => (L j : ℝ)) δ ≤
      (tiltSlackUpper D X Y L dd d : ℝ) := by
  rw [DilogData.tiltSlack, tiltSlackUpper]
  push_cast
  refine add_le_add (symbolSlack_ge hd hY) (div_le_div_of_nonneg_right
    (mul_le_mul (by linarith [between_pi.2]) (Finset.sum_le_sum fun i _ => ?_)
      (Finset.sum_nonneg fun i _ => mul_nonneg (abs_nonneg _) (abs_nonneg _))
      (by linarith [between_pi.2, Real.pi_pos])) (Nat.cast_nonneg _))
  rw [abs_phaseSlope_eq]
  exact mul_le_mul_of_nonneg_left (hδ i) (Rat.cast_nonneg.2 (abs_nonneg _))

theorem tilt_le {im : IntBox} (hv : im.Mem (2 ^ 20) v) (hx : x ∈ Icc (0 : Fin n → ℝ) 1) :
    D.tilt x 0 v ≤ (tiltUpper D im : ℝ) := by
  set q : Fin n → Fin n → ℝ := fun i l => (D.quad i l : ℝ) + D.quad l i
  set S : ℝ := ∑ l, max 0 (∑ i, ((scaleUpper (-(D.quad i l + D.quad l i))
    (coordInterval im i) : ℚ) : ℝ)) + ∑ i, ((scaleUpper (-D.linN i) (coordInterval im i) : ℚ) : ℝ)
  have e : D.tilt x 0 v = 2 * π * (∑ l, x l * ∑ i, -(q i l) * v i + ∑ i, -(D.linN i : ℝ) * v i) := by
    have e' : ∑ i, ((∑ l, q i l * x l) + D.linN i) * v i =
        ∑ l, x l * ∑ i, q i l * v i + ∑ i, (D.linN i : ℝ) * v i := by
      simp only [add_mul, Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      simp only [mul_comm, mul_left_comm]
    simp only [DilogData.tilt, Pi.zero_apply, mul_zero, Finset.sum_const_zero, add_zero]
    rw [e']
    simp only [neg_mul, Finset.sum_neg_distrib, mul_neg]
    ring
  have hS : ∑ l, x l * ∑ i, -(q i l) * v i + ∑ i, -(D.linN i : ℝ) * v i ≤ S := by
    refine add_le_add (Finset.sum_le_sum fun l _ => ?_) (Finset.sum_le_sum fun i _ => ?_)
    · refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_) (hx.1 l)).trans
        ((mul_le_mul_of_nonneg_left (le_max_right 0 _) (hx.1 l)).trans
          (mul_le_of_le_one_left (le_max_left _ _) (hx.2 l)))
      have h := le_scaleUpper (k := -(D.quad i l + D.quad l i)) (coordInterval_mem hv i).1
      push_cast at h
      exact h
    · have h := le_scaleUpper (k := -D.linN i) (coordInterval_mem hv i).1
      push_cast at h
      exact h
  rw [e, tiltUpper]
  push_cast
  exact (mul_le_mul_of_nonneg_left (hS.trans (le_max_right 0 S)) Real.two_pi_pos.le).trans
    (mul_le_mul_of_nonneg_right (by linarith [between_pi.2]) (le_max_left _ _))

theorem sineCheck_spec {L : ℚ} {a : ℚ × ℚ} {s : ℚ} (h : sineCheck L a s = true) :
    Real.log 2 ≤ (L : ℝ) ∧ 0 < (a.1 : ℝ) - s ∧ (a.2 : ℝ) + s < 1 ∧
      (0 ≤ s → Real.exp (-(L : ℝ)) ≤ 2 * Real.sin (π * ((a.1 : ℝ) - s)) ∧
        Real.exp (-(L : ℝ)) ≤ 2 * Real.sin (π * ((a.2 : ℝ) + s))) := by
  simp only [sineCheck, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨hL, h0⟩, h1⟩, h01⟩, hlo⟩, hhi⟩ := h
  have hL0 : 0 ≤ L := le_trans (by norm_num) hL
  have hlog : Real.log 2 ≤ (L : ℝ) :=
    Real.log_two_lt_d9.le.trans (le_trans (by norm_num) (Rat.cast_le.2 hL))
  refine ⟨hlog, by exact_mod_cast h0, by exact_mod_cast h1, fun hs => ⟨?_, ?_⟩⟩
  · have h' := sinPiLower_le h0.le (by linarith : a.1 - s ≤ 1)
    have := (exp_neg_le_expNegUpper hL0).trans (Rat.cast_le.2 hlo)
    push_cast at h' this
    linarith
  · have h' := sinPiLower_le (by linarith : 0 ≤ a.2 + s) h1.le
    have := (exp_neg_le_expNegUpper hL0).trans (Rat.cast_le.2 hhi)
    push_cast at h' this
    linarith

/-! ### The geometry -/

theorem check_spec (hX : X.check D = true) :
    X.budget.check n = true ∧ X.rangeCheck D = true ∧ X.shapeCheck D = true ∧
      X.budgetCheck D = true := by
  simpa only [check, Bool.and_eq_true, and_assoc] using hX

theorem level_spec (hX : X.check D = true) : 256 ≤ X.budget.level := by
  have h := (check_spec hX).2.2.1
  simp only [shapeCheck, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1.1.1.1.1.1.1.1

theorem range_spec (hX : X.check D = true) (j : Fin D.numTerms) :
    let T := D.term j
    let s := shiftAbs T / X.budget.level
    let lo : ℚ := ((X.cert.argRegion.getD j (0, 0)).1 : ℚ) / 256
    let hi : ℚ := ((X.cert.argRegion.getD j (0, 0)).2 : ℚ) / 256
    s + 1 / (2 * X.budget.level) ≤ lo ∧ hi ≤ 1 - (s + 1 / (2 * X.budget.level)) ∧
      sineCheck (X.logSine j) (lo, hi) s = true ∧
      sineCheck (X.edgeLogSine j) ((X.edge : ℚ) / 256, 1 - (X.edge : ℚ) / 256) s = true ∧
      sineCheck (X.centreLogSine j) (argInterval T X.cert.plane.saddleRe) s = true ∧
      shiftAbs T + 1 / 2 ≤ (X.edge : ℚ) / 256 * X.budget.level ∧
      shiftAbs T ≤ X.budget.level ∧ |T.offset - T.atN| < (X.budget.level : ℤ) := by
  have h := (check_spec hX).2.1
  simp only [rangeCheck, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  simpa only [and_assoc] using h.2 j (List.mem_finRange j)

theorem hasArgBounds (hX : X.check D = true) {L : Fin D.numTerms → ℚ}
    {a : Fin D.numTerms → ℚ × ℚ}
    (hs : ∀ j, sineCheck (L j) (a j) (shiftAbs (D.term j) / X.budget.level) = true)
    {N : ℕ} (hN : X.budget.level ≤ N) (hx : ∀ i, |x i| ≤ 1)
    (hmem : ∀ j, Between (a j) ((D.term j).realArg x)) :
    D.HasArgBounds N (fun j => (L j : ℝ)) x := by
  have h0 : 0 < X.budget.level := by linarith [level_spec hX]
  have key : ∀ j, (0 : ℝ) ≤ (shiftAbs (D.term j) / X.budget.level : ℚ) ∧
      |((D.term j).shift).re| / X.budget.level =
        ((shiftAbs (D.term j) / X.budget.level : ℚ) : ℝ) := fun j => by
    refine ⟨Rat.cast_nonneg.2 (div_nonneg (abs_nonneg _) (Nat.cast_nonneg _)), ?_⟩
    rw [abs_shift_re_eq]
    push_cast
    rfl
  refine DilogData.hasArgBounds_of_mem_Icc h0 hN (lo := fun j => ((a j).1 : ℝ))
    (hi := fun j => ((a j).2 : ℝ)) hx hmem (fun j => ?_) (fun j => ?_) (fun j => ?_) (fun j => ?_)
  all_goals
    obtain ⟨k0, k⟩ := key j
    obtain ⟨-, h1, h2, h3⟩ := sineCheck_spec (hs j)
    rw [k]
  exacts [h1, h2, (h3 (Rat.cast_nonneg.1 k0)).1, (h3 (Rat.cast_nonneg.1 k0)).2]

theorem saddle_bounds (hX : X.check D = true) (hP : X.cert.plane.Fits x₀ v) :
    x₀ ∈ Icc (0 : Fin n → ℝ) 1 ∧ (∀ i, |v i| ≤ (saddleAbs D X i : ℝ)) ∧
      (∀ j, |(D.term j).dir v| ≤ (saddleDir D X j : ℝ)) := by
  refine ⟨?_, fun i => (coordInterval_mem hP.2 i).2, fun j => abs_dir_le _ hP.2⟩
  have h := (check_spec hX).2.1
  simp only [rangeCheck, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  have hi : ∀ i, x₀ i ∈ Icc (0 : ℝ) 1 := fun i => by
    obtain ⟨⟨-, g0⟩, g1⟩ := h.1 i (List.mem_finRange i)
    obtain ⟨h1, h2⟩ := hP.1 i
    have g0' : (0 : ℝ) ≤ (X.cert.plane.saddleRe.range i).1 := Int.cast_nonneg g0
    have g1' : ((X.cert.plane.saddleRe.range i).2 : ℝ) ≤ 2 ^ 17 := by exact_mod_cast g1
    constructor <;> nlinarith
  exact ⟨fun i => (hi i).1, fun i => (hi i).2⟩

theorem heights_nonneg (hX : X.check D = true) (hP : X.cert.plane.Fits x₀ v) :
    (∀ j, 0 ≤ dirBound D X j) ∧ (∀ i, 0 ≤ heightBound D X i) ∧
      (∀ j, 0 ≤ saddleDir D X j) ∧ ∀ i, 0 ≤ saddleAbs D X i := by
  obtain ⟨-, hv, hdv⟩ := saddle_bounds hX hP
  have a : ∀ j, 0 ≤ saddleDir D X j := fun j =>
    Rat.cast_nonneg.1 ((abs_nonneg _).trans (hdv j))
  have b : ∀ i, 0 ≤ saddleAbs D X i := fun i => Rat.cast_nonneg.1 ((abs_nonneg _).trans (hv i))
  have hl : 0 ≤ lineHeight D X := div_nonneg (Nat.cast_nonneg _) (by norm_num)
  exact ⟨fun j => add_nonneg (le_max_of_le_left (mul_nonneg hl (Nat.cast_nonneg _)))
    (div_nonneg (a j) (Nat.cast_nonneg _)), fun i => add_nonneg (le_max_of_le_left hl)
      (div_nonneg (b i) (Nat.cast_nonneg _)), a, b⟩

/-- A part of the saddle's imaginary part added to heights below the bounds stays in the tube. -/
theorem isTube_add (hX : X.check D = true) (hP : X.cert.plane.Fits x₀ v) {y : Fin n → ℝ} {r : ℝ}
    (hr : r ∈ Icc 0 (1 / (X.budget.level : ℝ)))
    (hy : ∀ i, |y i| ≤ max (lineHeight D X : ℝ) ((formAbs (X.cert.plane.slant i)
      (X.cert.plane.offset i) (regionBox D X) : ℝ) / 2 ^ 20))
    (hdy : ∀ j, |(D.term j).dir y| ≤ max
      ((lineHeight D X : ℝ) * ((Finset.univ.sup fun i => ((D.term j).coeff i).natAbs : ℕ) : ℝ))
      ((formAbs (X.cert.plane.dirSlope (D.term j).coeff)
        (lowerForm (D.term j).coeff X.cert.plane.offsetBox,
          upperForm (D.term j).coeff X.cert.plane.offsetBox) (regionBox D X) : ℝ) / 2 ^ 20)) :
    D.IsTube (fun j => (dirBound D X j : ℝ)) (fun i => (heightBound D X i : ℝ)) (y + r • v) := by
  obtain ⟨-, hv, hdv⟩ := saddle_bounds hX hP
  have key : ∀ {a b : ℝ}, |a| ≤ b → |r * a| ≤ b / X.budget.level := fun {a b} h => by
    rw [abs_mul, abs_of_nonneg hr.1]
    refine (mul_le_mul hr.2 h (abs_nonneg _) (by positivity)).trans_eq ?_
    ring
  refine ⟨fun i => ?_, fun j => ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, heightBound]
    push_cast
    exact (abs_add_le _ _).trans (add_le_add (hy i) (key (hv i)))
  · have e : (D.term j).dir (y + r • v) = (D.term j).dir y + r * (D.term j).dir v := by
      simp [DilogTerm.dir, mul_add, Finset.sum_add_distrib, Finset.mul_sum, mul_left_comm]
    rw [e]
    simp only [dirBound]
    push_cast
    exact (abs_add_le _ _).trans (add_le_add (hdy j) (key (hdv j)))

theorem abs_height_le (hP : X.cert.plane.Fits x₀ v) (hx : x ∈ X.cert.regionSet D) (i : Fin n) :
    |X.cert.plane.height x₀ v x i| ≤
      (formAbs (X.cert.plane.slant i) (X.cert.plane.offset i) (regionBox D X) : ℝ) / 2 ^ 20 := by
  obtain ⟨h1, h2⟩ := PlaneData.height_mem hP x i
  rw [le_div_iff₀ (by positivity), ← abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 20), ← abs_mul]
  exact abs_le_formAbs (regionBox_mem hx) h1 h2

theorem abs_dir_height_le (hP : X.cert.plane.Fits x₀ v) (hx : x ∈ X.cert.regionSet D)
    (c : Fin n → ℤ) :
    |∑ l, (c l : ℝ) * X.cert.plane.height x₀ v x l| ≤ (formAbs (X.cert.plane.dirSlope c)
      (lowerForm c X.cert.plane.offsetBox, upperForm c X.cert.plane.offsetBox)
      (regionBox D X) : ℝ) / 2 ^ 20 := by
  obtain ⟨h1, h2⟩ := PlaneData.dir_height_mem hP x c
  rw [le_div_iff₀ (by positivity), ← abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 20), ← abs_mul]
  exact abs_le_formAbs (regionBox_mem hx) h1 h2

/-- The entries of `1 + i s A` against their bounds. -/
theorem norm_entry_le {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (i k : Fin n) :
    ‖(1 + ((s : ℂ) * I) • X.cert.plane.slantMatrix.map Complex.ofReal) i k‖ ≤
      (entryBound D X i k : ℝ) := by
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply, PlaneData.slantMatrix,
    Matrix.of_apply, smul_eq_mul, entryBound]
  set a : ℝ := (X.cert.plane.slant i k : ℝ) / 2 ^ 12 with ha
  have hsa : (s * a) ^ 2 ≤ a ^ 2 := by
    rw [mul_pow]
    exact mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ hs.1 hs.2)
  rcases eq_or_ne i k with rfl | h
  · rw [Matrix.one_apply_eq, if_pos rfl]
    push_cast
    rw [← ha, show (s : ℂ) * I * (a : ℂ) = ((s * a : ℝ) : ℂ) * I by push_cast; ring,
      Complex.norm_def, Real.sqrt_le_left (by positivity)]
    simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.one_re,
      Complex.one_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im]
    nlinarith [sq_nonneg (a ^ 2)]
  · rw [Matrix.one_apply_ne h, if_neg h, zero_add]
    push_cast
    rw [← ha, norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hs.1]
    exact mul_le_of_le_one_left (abs_nonneg _) hs.2

omit X in
/-- A determinant is at most the permanent of bounds of the entries. -/
theorem norm_det_le_permanent {M : Matrix (Fin n) (Fin n) ℂ} {B : Matrix (Fin n) (Fin n) ℚ}
    (h : ∀ i k, ‖M i k‖ ≤ (B i k : ℝ)) : ‖M.det‖ ≤ (B.permanent : ℝ) := by
  rw [Matrix.det_apply, Matrix.permanent, Rat.cast_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun σ _ => ?_)
  rw [Rat.cast_prod]
  refine le_trans (le_of_eq ?_) (Finset.prod_le_prod (fun i _ => norm_nonneg _)
    fun i _ => h (σ i) i)
  rw [← norm_prod]
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with e | e <;> simp [e]

theorem norm_flux_le (hX : X.check D = true) (hP : X.cert.plane.Fits x₀ v)
    (hx : x ∈ X.cert.regionSet D) {s r : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (hr : r ∈ Icc 0 (1 / (X.budget.level : ℝ))) (j : Fin n) :
    ‖((1 + ((s : ℂ) * I) • X.cert.plane.slantMatrix.map Complex.ofReal).adjugate *ᵥ
      fun i => I * (((v + X.cert.plane.slantMatrix *ᵥ (x - x₀)) i - r * v i : ℝ) : ℂ)) j‖ ≤
      X.budget.flux := by
  obtain ⟨-, hv, -⟩ := saddle_bounds hX hP
  have hc := (check_spec hX).2.2.1
  simp only [shapeCheck, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hc
  refine le_trans ?_ (Rat.cast_le.2 (hc.1.1.2 j (List.mem_finRange j)))
  rw [Matrix.mulVec, dotProduct, fluxBound, Rat.cast_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  rw [norm_mul, Rat.cast_mul]
  have hH : ‖I * (((v + X.cert.plane.slantMatrix *ᵥ (x - x₀)) k - r * v k : ℝ) : ℂ)‖ ≤
      (heightBound D X k : ℝ) := by
    rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, heightBound]
    push_cast
    refine (abs_sub _ _).trans (add_le_add (le_max_of_le_right (abs_height_le hP hx k)) ?_)
    rw [abs_mul, abs_of_nonneg hr.1]
    exact (mul_le_mul hr.2 (hv k) (abs_nonneg _) (by positivity)).trans_eq
      (by rw [saddleAbs]; ring)
  refine mul_le_mul ?_ hH (norm_nonneg _) ?_
  · rw [Matrix.adjugate_apply]
    refine norm_det_le_permanent fun a b => ?_
    rw [Matrix.updateRow_apply, Matrix.updateRow_apply]
    split_ifs
    · rcases eq_or_ne b j with rfl | hb <;> simp [*]
    · exact norm_entry_le hs a b
  · refine le_trans (norm_nonneg _) (norm_det_le_permanent (M := Matrix.updateRow
      (1 + ((s : ℂ) * I) • X.cert.plane.slantMatrix.map Complex.ofReal) k (Pi.single j 1))
      fun a b => ?_)
    rw [Matrix.updateRow_apply, Matrix.updateRow_apply]
    split_ifs
    · rcases eq_or_ne b j with rfl | hb <;> simp [*]
    · exact norm_entry_le hs a b

theorem det_bound (hX : X.check D = true) :
    (X.budget.det : ℝ) ≤ ‖(1 + I • X.cert.plane.slantMatrix.map Complex.ofReal).det‖ := by
  have hc := (check_spec hX).2.2.1
  simp only [shapeCheck, Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨-, hd0⟩, hd⟩ := hc
  set M := (1 + I • X.cert.plane.slantMatrix.map Complex.ofReal)
  have e : ((gaussDet D X : GaussianInt) : ℂ) = (4096 : ℂ) ^ n * M.det := by
    have hsmul := Matrix.det_smul M (4096 : ℂ)
    rw [Fintype.card_fin] at hsmul
    rw [gaussDet, RingHom.map_det, RingHom.mapMatrix_apply, ← hsmul]
    congr 1
    ext i k
    simp only [M, Matrix.map_apply, Matrix.of_apply, Matrix.smul_apply, Matrix.add_apply,
      PlaneData.slantMatrix, GaussianInt.toComplex_def', smul_eq_mul, Matrix.one_apply]
    split_ifs <;> push_cast <;> ring
  have hn : ((X.budget.det : ℝ) * 4096 ^ n) ^ 2 ≤ ‖((gaussDet D X : GaussianInt) : ℂ)‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, ← GaussianInt.intCast_re,
      ← GaussianInt.intCast_im]
    have := (Rat.cast_le (K := ℝ)).2 hd
    push_cast at this
    linarith
  have hn' := le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) hn
  rw [e, norm_mul, norm_pow, show ‖(4096 : ℂ)‖ = 4096 by simp, mul_comm (X.budget.det : ℝ)] at hn'
  exact le_of_mul_le_mul_left hn' (by positivity)

theorem volume_region_le (hX : X.check D = true) :
    volume.real (X.cert.regionSet D) ≤ X.budget.volume := by
  have hc := (check_spec hX).2.2.1
  simp only [shapeCheck, Bool.and_eq_true, decide_eq_true_eq] at hc
  refine le_trans ?_ (Rat.cast_le.2 hc.1.1.1.2)
  set lo : Fin n → ℝ := fun i => ((X.cert.region.getD i (0, 0)).1 : ℝ) / 256
  set hi : Fin n → ℝ := fun i => ((X.cert.region.getD i (0, 0)).2 : ℝ) / 256
  have hsub : X.cert.regionSet D ⊆ Icc lo hi := fun x hx =>
    ⟨fun i => (div_le_iff₀ (by norm_num)).2 (hx.1 i).1,
      fun i => (le_div_iff₀ (by norm_num)).2 (hx.1 i).2⟩
  rcases isEmpty_or_nonempty (X.cert.regionSet D) with he | ⟨⟨y, hy⟩⟩
  · rw [Set.isEmpty_coe_sort.1 he, measureReal_empty]
    exact Rat.cast_nonneg.2 (Finset.prod_nonneg fun i _ => le_max_left _ _)
  · have hle : lo ≤ hi := (hsub hy).1.trans (hsub hy).2
    refine (measureReal_mono hsub isCompact_Icc.measure_ne_top).trans ?_
    rw [measureReal_def, Real.volume_Icc_pi_toReal hle, Rat.cast_prod]
    refine Finset.prod_le_prod (fun i _ => sub_nonneg.2 (hle i)) fun i _ => ?_
    push_cast
    exact le_max_of_le_right (le_of_eq (sub_div _ _ _).symm)

/-! ### The levels -/

/-- The levels of the potential over the region. -/
theorem regionLevels (hX : X.check D = true) (ht : Bounded D X Q pieces)
    (hP : X.cert.plane.Fits x₀ v) (hI : CoreLevel D X x₀ v G) :
    RegionLevels D X.budget x₀ v X.cert.plane.slantMatrix (X.cert.regionSet D) (X.cert.innerSet D)
      G (fun j => (dirBound D X j : ℝ)) (fun j => (X.logSine j : ℝ))
      (fun i => (heightBound D X i : ℝ)) (X.cert.height / 2 ^ 20) (X.cert.level / 2 ^ 30)
      (D.potential (complexPoint x₀ v)).re
      (X.cert.saddleLevel / 2 ^ 30 - X.cert.planeLevel / 2 ^ 30) := by
  have h256 := level_spec hX
  have hN₀ : (0 : ℝ) < X.budget.level := Nat.cast_pos.2 (by omega)
  have hb := (check_spec hX).2.2.2
  simp only [budgetCheck, Bool.and_eq_true, decide_eq_true_eq] at hb
  have houter : X.outerLevel ≤ X.cert.level := hb.1.1.1.2
  have hs := (check_spec hX).2.2.1
  simp only [shapeCheck, Bool.and_eq_true, decide_eq_true_eq] at hs
  have hh0 : 0 < X.cert.height := hs.1.1.1.1.1.1.2
  have hhle := (Rat.cast_le (K := ℝ)).2 hs.1.1.1.1.1.2
  have hhge := (Rat.cast_le (K := ℝ)).2 hs.1.1.1.1.2
  simp only [lineHeight] at hhle hhge
  push_cast at hhle hhge
  have hl : ((lineHeight D X : ℚ) : ℝ) = (X.cert.height : ℝ) / 2 ^ 20 := by
    rw [lineHeight]; push_cast; rfl
  refine ⟨by omega, fun x hx i => ?_, volume_region_le hX, fun x hx y hy =>
    PlaneCertificate.mem_regionSet_of_dist_le hx (hy.trans (one_div_le_one_div_of_le (by norm_num)
      (by exact_mod_cast h256))), hI.subset_inner hI.saddle_mem, fun x hx j => ?_, fun N hN x hx => ?_,
    fun j => (sineCheck_spec (range_spec hX j).2.2.1).1, by positivity, hhle, hhge,
    fun j y r hy hr => ?_, fun x hx s hs r hr => ?_, fun x hx s hs r hr j =>
      norm_flux_le hX hP hx hs hr j,
    fun x hx j y hy => PlaneCertificate.line_le ht.valid ht.line hx j hy,
    fun x hx hx' j y hy =>
      PlaneCertificate.side_le ht.valid ht.line houter ht.outer hx hx' j hy,
    fun x hx hx' s hs =>
      PlaneCertificate.segment_le ht.valid ht.program hP ht.segment houter ht.outer hx hx' hs,
    hI.plane_le, hI.subset_inner, hI.measurable,
    det_bound hX⟩
  · have hr := (check_spec hX).2.1
    simp only [rangeCheck, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hr
    obtain ⟨⟨hlo, -⟩, -⟩ := hr.1 i (List.mem_finRange i)
    have hlo' : (256 : ℝ) ≤ (X.budget.level : ℝ) * (X.cert.region.getD i (0, 0)).1 := by
      exact_mod_cast hlo
    refine ⟨?_, (PlaneCertificate.mem_Icc_of_regionSet ht.valid hx).2 i⟩
    rw [div_le_iff₀ hN₀]
    nlinarith [mul_le_mul_of_nonneg_left (hx.1 i).1 hN₀.le]
  · obtain ⟨h1, h2, -⟩ := range_spec hX j
    have h1' := (Rat.cast_le (K := ℝ)).2 h1
    have h2' := (Rat.cast_le (K := ℝ)).2 h2
    obtain ⟨g1, g2⟩ := hx.2 j
    rw [abs_shift_re_eq, add_div, div_div]
    push_cast at h1' h2'
    constructor <;> linarith
  · refine hasArgBounds hX (fun j => (range_spec hX j).2.2.1) hN (fun i => ?_) fun j => ?_
    · obtain ⟨g0, g1⟩ := PlaneCertificate.mem_Icc_of_regionSet ht.valid hx
      exact abs_le.2 ⟨by linarith [g0 i, show (0 : Fin n → ℝ) i = 0 from rfl], g1 i⟩
    · obtain ⟨g1, g2⟩ := hx.2 j
      constructor <;> push_cast <;> linarith
  · refine isTube_add hX hP hr (fun i => le_max_of_le_left ?_) fun k => le_max_of_le_left ?_
    · rw [hl]
      rcases eq_or_ne i j with rfl | h <;> simp [*]
      positivity
    · rw [hl, DilogTerm.dir, Finset.sum_eq_single j (fun i _ h => by simp [h]) (by simp),
        Pi.single_eq_same, abs_mul, mul_comm]
      refine mul_le_mul hy ?_ (abs_nonneg _) (by positivity)
      rw [← Int.cast_abs, ← Nat.cast_natAbs]
      exact_mod_cast Finset.le_sup (f := fun i => ((D.term k).coeff i).natAbs) (Finset.mem_univ j)
  · refine isTube_add hX hP hr (fun i => le_max_of_le_right ?_) fun k => le_max_of_le_right ?_
    · rw [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg hs.1]
      exact (mul_le_of_le_one_left (abs_nonneg _) hs.2).trans (abs_height_le hP hx i)
    · rw [DilogTerm.dir_smul, abs_mul, abs_of_nonneg hs.1]
      exact (mul_le_of_le_one_left (abs_nonneg _) hs.2).trans (abs_dir_height_le hP hx _)

/-- The levels off the inner region. -/
theorem edgeLevels (hX : X.check D = true) (ht : Bounded D X Q pieces) :
    EdgeLevels D X.budget (X.cert.innerSet D) (fun j => (X.edgeLogSine j : ℝ))
      ((X.edge : ℝ) / 256) (X.outerLevel / 2 ^ 30) (X.edgeLevel / 2 ^ 30) := by
  have hb := (check_spec hX).2.2.2
  simp only [budgetCheck, Bool.and_eq_true, decide_eq_true_eq] at hb
  have hs := (check_spec hX).2.2.1
  simp only [shapeCheck, Bool.and_eq_true, decide_eq_true_eq] at hs
  have hedge : (256 : ℝ) ≤ (X.edge : ℝ) * X.budget.level := by
    exact_mod_cast hs.1.1.1.1.1.1.1.2
  refine ⟨ht.outer, fun x hx _ hx' => ht.edge x hx fun hmem => hx' ?_,
    div_le_div_of_nonneg_right (Nat.cast_le.2 hb.1.1.1.1.2) (by norm_num), fun j => ?_,
    (le_div_iff₀ (by norm_num : (0 : ℝ) < 256)).2 (by linarith : 1 * 256 ≤ (X.edge : ℝ) * X.budget.level) |>.trans_eq
      (by ring),
    fun N hN x hx => hasArgBounds hX (fun j => (range_spec hX j).2.2.2.1) hN
      (fun i => abs_le.2 ⟨by linarith [hx.1.1 i, show (0 : Fin n → ℝ) i = 0 from rfl], hx.1.2 i⟩)
      fun j => ⟨by push_cast; exact (hx.2.2 j).1, by push_cast; exact (hx.2.2 j).2⟩,
    fun j => (sineCheck_spec (range_spec hX j).2.2.2.1).1⟩
  · obtain ⟨hb, ha⟩ := hmem
    refine ⟨hx, fun i => ?_, fun j => ?_⟩
    · have := (hb i).1
      simp [List.getD_eq_getElem?_getD, i.isLt] at this
      linarith
    · obtain ⟨a1, a2⟩ := ha j
      simp [List.getD_eq_getElem?_getD, j.isLt] at a1 a2
      have : X.edge ≤ 256 := by
        by_contra h
        have : (256 : ℝ) < X.edge := by exact_mod_cast not_le.1 h
        rw [Nat.sub_eq_zero_of_le (not_le.1 h).le] at a2
        push_cast at a2
        linarith
      rw [Nat.cast_sub this] at a2
      push_cast at a2
      constructor <;> linarith
  · have := (Rat.cast_le (K := ℝ)).2 (range_spec hX j).2.2.2.2.2.1
    push_cast at this
    rwa [abs_shift_re_eq]

/-- The exponent at the saddle. -/
theorem saddle_le (hX : X.check D = true)
    (hP : X.cert.plane.Fits x₀ v) {N : ℕ} (hN : X.budget.level ≤ N) :
    N * (D.potential (complexPoint x₀ v)).re - (X.centre : ℝ) ≤
      (D.exponent N (complexPoint x₀ v)).re := by
  obtain ⟨hx, hv, hdv⟩ := saddle_bounds hX hP
  have hb := (check_spec hX).2.2.2
  simp only [budgetCheck, Bool.and_eq_true, decide_eq_true_eq] at hb
  obtain ⟨hY, hH⟩ := (heights_nonneg hX hP).2.2
  have hbd : D.HasArgBounds N (fun j => (X.centreLogSine j : ℝ)) x₀ :=
    hasArgBounds hX (fun j => (range_spec hX j).2.2.2.2.1) hN
      (fun i => abs_le.2 ⟨by linarith [hx.1 i, show (0 : Fin n → ℝ) i = 0 from rfl], hx.2 i⟩)
      fun j => argInterval_mem (D.term j) hP.1
  have h := DilogData.sub_tubeSlack_le_re_exponent (N₀ := X.budget.level)
    (by linarith [level_spec hX]) hN
    (fun j => (sineCheck_spec (range_spec hX j).2.2.2.2.1).1) hbd
    (Y := fun j => (saddleDir D X j : ℝ)) (H := fun i => (saddleAbs D X i : ℝ)) ⟨hv, hdv⟩
    (le_refl (D.potential (complexPoint x₀ v)).re)
  have hC := (tubeSlack_le (X := X) (δ := 0) (L := X.centreLogSine) (d := fun _ => 0)
    (dd := fun _ => 0) (fun j => by simp [DilogTerm.dir]) hY (fun i => by simp) hH).trans
    (Rat.cast_le.2 hb.1.1.1.1.1.1.1.1.1.1.1.1.1)
  linarith

/-- **The sum at `exp (2πi / N)` does not vanish.** -/
theorem sumAt_root_ne_zero (hX : X.check D = true) (ht : Bounded D X Q pieces)
    (hP : X.cert.plane.Fits x₀ v) (hD : HasRootPhase D) (hI : CoreLevel D X x₀ v G)
    {N : ℕ} (hN : X.budget.level ≤ N) : sumAt D N (root N) ≠ 0 := by
  have h := regionLevels hX ht hP hI
  have hval := PlaneCertificate.value_le ht.valid hP ht.value
  obtain ⟨-, hv, hdv⟩ := saddle_bounds hX hP
  obtain ⟨hY, hH, -, -⟩ := heights_nonneg hX hP
  have hb := (check_spec hX).2.2.2
  simp only [budgetCheck, Bool.and_eq_true, decide_eq_true_eq] at hb
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨-, hfac⟩, hpla⟩, hout⟩, -⟩, hedge⟩, -⟩, -⟩, hord⟩, -⟩, -⟩, hr₀⟩, hr₁⟩,
    hr₂⟩ := hb
  have hz : ∀ j, |(D.term j).dir 0| ≤ ((0 : ℚ) : ℝ) := fun j => by simp [DilogTerm.dir]
  have hz' : ∀ i : Fin n, |(0 : Fin n → ℝ) i| ≤ ((0 : ℚ) : ℝ) := fun i => by simp
  have f := (Rat.cast_le (K := ℝ)).2 hfac
  have p := (Rat.cast_le (K := ℝ)).2 hpla
  have o := (Rat.cast_le (K := ℝ)).2 hout
  have e := (Rat.cast_le (K := ℝ)).2 hedge
  have w := (Rat.cast_le (K := ℝ)).2 hord
  push_cast at f p o e w
  refine h.sumAt_root_ne_zero (C₀ := (X.centre : ℝ)) (check_spec hX).1 (edgeLevels hX ht) ?_ ?_ ?_
    ?_ (C := D.tubeSlack X.budget.level _ _ _ ((0 : ℝ) • v))
    (by simpa using h.facetBound (r := 0) (by simp)) ?_ ?_ ?_ ?_ hD
    (fun j => by rw [abs_shift_re_eq]; exact_mod_cast (range_spec hX j).2.2.2.2.2.2.1)
    (fun M hM => saddle_le hX hP hM) hI.le_integral hN
  · linarith [tiltSlack_le (X := X) (L := X.edgeLogSine) (δ := 0) hz hY hz']
  · refine le_trans ?_ e
    exact add_le_add (Finset.sum_le_sum fun j _ => slack_one_le _) le_rfl
  · simpa only [gain_eq] using w
  · have := (Rat.cast_le (K := ℝ)).2 hr₀
    push_cast at this
    linarith
  · linarith [DilogData.tubeSlack_smul_le X.budget.level (fun j => (dirBound D X j : ℝ))
      (fun j => (X.logSine j : ℝ)) (fun i => (heightBound D X i : ℝ)) v (r := 0) (by simp) (D := D),
      tubeSlack_le (X := X) (L := X.logSine) hdv hY hv hH]
  · have := (Rat.cast_le (K := ℝ)).2 hr₁
    push_cast at this
    linarith
  · linarith [tubeSlack_le (X := X) (L := X.logSine) (δ := 0) hz hY hz' hH]
  · have := (Rat.cast_le (K := ℝ)).2 hr₂
    push_cast at this
    linarith

/-- **The twist at `-1 / c` does not vanish.** -/
theorem cuspTwist_root_ne_zero (hX : X.check D = true) (ht : Bounded D X Q pieces)
    (hP : X.cert.plane.Fits x₀ v) (hD : HasRootPhase D) (hI : CoreLevel D X x₀ v G)
    {c : ℕ} (hc : X.budget.level ≤ c) :
    cuspTwist D c (exp (2 * π * I / c)) (fun i => exp (2 * π * I * complexPoint x₀ v i / c)) ≠ 0 := by
  have h := regionLevels hX ht hP hI
  have hval := PlaneCertificate.value_le ht.valid hP ht.value
  obtain ⟨-, hv, hdv⟩ := saddle_bounds hX hP
  obtain ⟨hY, hH, -, -⟩ := heights_nonneg hX hP
  have hb := (check_spec hX).2.2.2
  simp only [budgetCheck, Bool.and_eq_true, decide_eq_true_eq] at hb
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨-, hfac⟩, hpla⟩, -⟩, hout⟩, -⟩, hvalid⟩, hedge⟩, hord⟩, -⟩, -⟩, hr₀⟩, hr₁⟩,
    hr₂⟩ := hb
  have hz : ∀ j, |(D.term j).dir 0| ≤ ((0 : ℚ) : ℝ) := fun j => by simp [DilogTerm.dir]
  have hz' : ∀ i : Fin n, |(0 : Fin n → ℝ) i| ≤ ((0 : ℚ) : ℝ) := fun i => by simp
  have f := (Rat.cast_le (K := ℝ)).2 hfac
  have p := (Rat.cast_le (K := ℝ)).2 hpla
  have o := (Rat.cast_le (K := ℝ)).2 hout
  have e := (Rat.cast_le (K := ℝ)).2 hedge
  have w := (Rat.cast_le (K := ℝ)).2 hord
  push_cast at f p o e w
  refine h.cuspTwist_root_ne_zero (C₀ := (X.centre : ℝ)) (check_spec hX).1 (edgeLevels hX ht)
    (T₀ := (tiltUpper D X.cert.plane.saddleIm : ℝ)) (fun x hx => tilt_le hP.2 hx) ?_ ?_ ?_
    ?_ (C := D.tubeSlack X.budget.level _ _ _ ((1 : ℝ) • v))
    (by simpa using h.facetBound (r := 1) (by simp)) ?_ ?_ ?_ ?_ hD
    (fun j => by rw [abs_shift_re_eq]; exact_mod_cast (range_spec hX j).2.2.2.2.2.2.1)
    (fun j => (range_spec hX j).2.2.2.2.2.2.2)
    (fun M hM => saddle_le hX hP hM) hI.le_integral hc
  · linarith [tiltSlack_le (X := X) (L := X.edgeLogSine) hdv hY hv]
  · exact le_trans (add_le_add (twistCost_one_le D hvalid hP.1 hP.2) le_rfl) e
  · simpa only [gain_eq] using w
  · have := (Rat.cast_le (K := ℝ)).2 hr₀
    push_cast at this
    linarith
  · rw [one_smul]
    linarith [tubeSlack_le (X := X) (L := X.logSine) hdv hY hv hH]
  · have := (Rat.cast_le (K := ℝ)).2 hr₁
    push_cast at this
    linarith
  · linarith [tubeSlack_le (X := X) (L := X.logSine) (δ := 0) hz hY hz' hH]
  · have := (Rat.cast_le (K := ℝ)).2 hr₂
    push_cast at this
    linarith

end RegionNumbers

end VolumeConjecture.ModularityAux

end
