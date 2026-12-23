import Canon.TangleGeneral.DimensionOne.Proofs.Halves.Extremum
import Canon.TangleGeneral.DimensionOne.Proofs.Halves.Source
import Canon.TangleGeneral.DimensionOne.Proofs.Halves.Strand
import Canon.TangleGeneral.Generation.Proofs.Members.ExtremumCells

/-!
# The pieces of the halves

A point of a configuration of the halves, with a colour, a centre and a radius, is drawn over a
family of turns as a strand through the centre or as an extremum of twice the radius, a minimum
marked positively or a maximum marked by the sign of the turn.  A piece stays within the radius of
its centre, and its only horizontal point is the centre of an extremum, a minimum or a marked
maximum.

## Main definitions

* `TangleGeneral.DimensionOne.halfPiece`: the curves of a piece.
* `TangleGeneral.DimensionOne.pieceMark`: their marks.

## Main results

* `TangleGeneral.DimensionOne.sum_sq_halfPiece_le`: a piece stays in its ball.
* `TangleGeneral.DimensionOne.halfPiece_tangle_spatial`, `pieceMark_map`: naturality.
* `TangleGeneral.DimensionOne.extremumPoint_halfPiece`: the horizontal points are extrema.
-/

open Set Function HigherBord HigherTangle TangleGeneral.Generation
open scoped ContDiff Matrix

noncomputable section

namespace TangleGeneral.DimensionOne

variable {k l : ℕ} (B : C(ExtSimplex l, Turn 0 k))
  (hB : ExtSimplex.IsSmooth fun s ↦ Generation.startVector (B s))

/-- The direction of a turn has unit length. -/
theorem dotProduct_dir_turnMember (s : ExtSimplex l) :
    (turnMember B hB).dir s.1 ⬝ᵥ (turnMember B hB).dir s.1 = 1 := by
  have h := norm_eq_of_mem_sphere ((B s).1 0)
  rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one, Fintype.sum_sum_type, Fin.sum_univ_castSucc,
    (B s).2.1] at h
  simp only [dotProduct, ← start_turnMember B hB s]
  simpa [pow_two, Turn.start] using h

/-- **The curves of a piece**: a strand, or an extremum of twice the radius. -/
def halfPiece (col : HalfColour) (c : (Fin (l + 1) → ℝ) → Fin k → ℝ) (hc : ContDiff ℝ ∞ c)
    (r : (Fin (l + 1) → ℝ) → ℝ) (hr : ContDiff ℝ ∞ r) (hr₀ : ∀ s : ExtSimplex l, 0 < r s.1) :
    Generation.Curve k l :=
  match col with
  | .inl b => strandCurve c hc B b
  | .inr up => extremumAt (turnMember B hB) up c hc (fun q ↦ 2 * r q) (contDiff_const.mul hr)
      fun s ↦ mul_pos two_pos (hr₀ s)

variable (col : HalfColour) {c : (Fin (l + 1) → ℝ) → Fin k → ℝ} (hc : ContDiff ℝ ∞ c)
  {r : (Fin (l + 1) → ℝ) → ℝ} (hr : ContDiff ℝ ∞ r) (hr₀ : ∀ s : ExtSimplex l, 0 < r s.1)

/-- A piece stays within its radius in each coordinate of the space. -/
theorem abs_halfPiece_sub_le (τ : ℝ) (s : ExtSimplex l) (i : Fin k) :
    |(halfPiece B hB col c hc r hr hr₀).path (τ, s.1) i.castSucc - c s.1 i| ≤ r s.1 := by
  rcases col with b | up
  · simpa [halfPiece, strandCurve] using (hr₀ s).le
  · refine (abs_extremumAt_sub_le _ up c hc _ _ _ (abs_turnMember_dir_le B hB) τ s i).trans_eq ?_
    exact mul_div_cancel_left₀ _ two_ne_zero

/-- **A piece stays in the ball of its radius.** -/
theorem sum_sq_halfPiece_le (τ : ℝ) (s : ExtSimplex l) :
    ∑ i : Fin k, ((halfPiece B hB col c hc r hr hr₀).path (τ, s.1) i.castSucc - c s.1 i) ^ 2 ≤
      r s.1 ^ 2 := by
  rcases col with b | up
  · simpa [halfPiece, strandCurve] using sq_nonneg (r s.1)
  · simp only [halfPiece, extremumAt_path_castSucc, add_sub_cancel_left]
    have hd := dotProduct_dir_turnMember B hB s
    simp only [dotProduct] at hd
    rw [Finset.sum_congr rfl fun i _ ↦ show (2 * r s.1 * (bend τ * (turnMember B hB).dir s.1 i)) ^ 2
        = (2 * r s.1 * bend τ) ^ 2 *
          ((turnMember B hB).dir s.1 i * (turnMember B hB).dir s.1 i) by ring,
      ← Finset.mul_sum, hd, mul_one, sq_le_sq, abs_mul, abs_mul, abs_two,
      abs_of_pos (hr₀ s)]
    nlinarith [abs_bend_le τ, hr₀ s]

variable {kk : Fin (k + 1) → ℕ} {I : ∀ i, IntSimplex (kk i) l}

/-- **When a piece is placed**: the intervals keep more than the radius from the centre and the
intervals of the last direction avoid zero. -/
theorem isPlaced_halfPiece
    (havoid : ∀ (s : ExtSimplex l) (i : Fin k) j, ∀ x : ℝ, |x - c s.1 i| ≤ r s.1 →
      x < (I i.castSucc).a j s ∨ (I i.castSucc).b j s < x)
    (hlast : ∀ (s : ExtSimplex l) j, 0 < (I (Fin.last k)).a j s ∨ (I (Fin.last k)).b j s < 0) :
    (halfPiece B hB col c hc r hr hr₀).IsPlaced I := by
  rcases col with b | up
  · exact isPlaced_strandCurve c hc B b fun s i j ↦
      havoid s i j _ (by simpa using (hr₀ s).le)
  · refine isPlaced_extremumAt _ up c hc _ _ _ (abs_turnMember_dir_le B hB) (fun s i j x hx ↦
      havoid s i j x (hx.trans_eq ?_)) hlast
    exact mul_div_cancel_left₀ _ two_ne_zero

variable {m : ℕ} (f : Fin (m + 1) → Fin (l + 1)) (B' : C(ExtSimplex m, Turn 0 k))
  (hB' : ExtSimplex.IsSmooth fun s ↦ Generation.startVector (B' s))
  {c' : (Fin (m + 1) → ℝ) → Fin k → ℝ} (hc' : ContDiff ℝ ∞ c')
  {r' : (Fin (m + 1) → ℝ) → ℝ} (hr' : ContDiff ℝ ∞ r') (hr₀' : ∀ s : ExtSimplex m, 0 < r' s.1)
  (hBf : ∀ s, B' s = B (ExtSimplex.map f s))
  (hcf : ∀ s : ExtSimplex m, c' s.1 = c (ExtSimplex.map f s).1)

include hBf in
/-- The direction of a pulled back family of turns is pulled back. -/
theorem dir_turnMember_map (s : ExtSimplex m) :
    (turnMember B' hB').dir s.1 = (turnMember B hB).dir (ExtSimplex.map f s).1 := funext fun i ↦ by
  rw [← start_turnMember, ← start_turnMember, hBf]

include hBf hcf in
/-- **Pieces commute with maps of vertices**; they depend only on the values over the simplex. -/
theorem halfPiece_tangle_spatial (hrf : ∀ s : ExtSimplex m, r' s.1 = r (ExtSimplex.map f s).1)
    (hI : (halfPiece B hB col c hc r hr hr₀).IsPlaced I)
    (hI' : (halfPiece B' hB' col c' hc' r' hr' hr₀').IsPlaced fun i ↦ (I i).spatial f) :
    ((halfPiece B hB col c hc r hr hr₀).tangle hI).spatial f =
      (halfPiece B' hB' col c' hc' r' hr' hr₀').tangle hI' := by
  have hd := dir_turnMember_map B hB f B' hB' hBf
  rw [Generation.Curve.tangle_spatial]
  refine Generation.Curve.tangle_congr _ (fun τ s ↦ ?_) (funext fun q ↦ ?_) _ _
  · rcases col with b | up
    · show Fin.snoc (α := fun _ ↦ ℝ) (c (ExtSimplex.map f s).1) (signOf b * τ) =
        Fin.snoc (α := fun _ ↦ ℝ) (c' s.1) (signOf b * τ)
      rw [hcf]
    · funext i
      show (extremumAt _ up c hc _ _ _).path (τ, (ExtSimplex.map f s).1) i = _
      cases i using Fin.lastCases with
      | cast i => simp [halfPiece, extremumAt_path_castSucc, hd, hcf, hrf]
      | last => simp [halfPiece, extremumAt_path_last, hrf]
  · obtain ⟨τ, s, t⟩ := q
    rcases col with b | up
    · funext i
      show endLine ((B (ExtSimplex.map f s), b), t) (Sum.inr i) =
        endLine ((B' s, b), t) (Sum.inr i)
      rw [hBf]
    · show ((1 - (t : ℝ)) * (2 * r (ExtSimplex.map f s).1) + t) •
          bentLine (turnMember B hB) up (τ, ExtSimplex.map f s, t) =
        ((1 - (t : ℝ)) * (2 * r' s.1) + t) • bentLine (turnMember B' hB') up (τ, s, t)
      rw [hrf]
      refine congrArg (_ • ·) ?_
      simp only [bentLine, bentDirection, DimensionOne.startVector, hd]
      refine congrArg (fun v ↦ _ • (v + _ + _)) (funext fun i ↦ ?_)
      show ((B (ExtSimplex.map f s)).1 _ : EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + 1))) (Sum.inr i) =
        ((B' s).1 _ : EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + 1))) (Sum.inr i)
      rw [hBf]

variable (sgn : C(ExtSimplex l, Bool))

/-- **The marks of a piece**: none on a strand, at an extremum the start of the turn times the
cutoff, with the sign of the turn on a maximum. -/
def pieceMark (c : (Fin (l + 1) → ℝ) → Fin k → ℝ) (r : (Fin (l + 1) → ℝ) → ℝ)
    (q : (Fin (k + 1) → ℝ) × ExtSimplex l) : Fin (k + 1) → ℝ :=
  match col with
  | .inl _ => 0
  | .inr up =>
    (endCutoff (turnMember B hB)
        ((2 * r q.2.1)⁻¹ • (q.1 - Fin.snoc (α := fun _ ↦ ℝ) (c q.2.1) 0)) q.2 *
      signOf (up || sgn q.2)) • DimensionOne.startVector (turnMember B hB) q.2

include hc hr hr₀ in
/-- The marks are continuous. -/
theorem continuous_pieceMark : Continuous (pieceMark B hB col sgn c r) := by
  rcases col with b | up
  · exact continuous_const
  · have hs : Continuous fun q : (Fin (k + 1) → ℝ) × ExtSimplex l ↦ q.2.1 :=
      continuous_subtype_val.comp continuous_snd
    have hy : Continuous fun q : (Fin (k + 1) → ℝ) × ExtSimplex l ↦
        (2 * r q.2.1)⁻¹ • (q.1 - Fin.snoc (α := fun _ ↦ ℝ) (c q.2.1) 0) :=
      ((continuous_const.mul (hr.continuous.comp hs)).inv₀ fun q ↦
        (mul_pos two_pos (hr₀ q.2)).ne').smul
          (continuous_fst.sub ((hc.continuous.comp hs).finSnoc continuous_const))
    have hb : Continuous fun q : (Fin (k + 1) → ℝ) × ExtSimplex l ↦ signOf (up || sgn q.2) :=
      (continuous_of_discreteTopology (f := fun b ↦ signOf (up || b))).comp
        (sgn.continuous.comp continuous_snd)
    exact (((continuous_endCutoff _).comp (hy.prodMk continuous_snd)).mul hb).smul
      (((turnMember B hB).smooth_dir.continuous.comp hs).finSnoc continuous_const)

include hBf hcf in
/-- The marks commute with maps of vertices. -/
theorem pieceMark_map (hrf : ∀ s : ExtSimplex m, r' s.1 = r (ExtSimplex.map f s).1)
    (sgn' : C(ExtSimplex m, Bool)) (hsf : ∀ s, sgn' s = sgn (ExtSimplex.map f s))
    (y : Fin (k + 1) → ℝ) (s : ExtSimplex m) :
    pieceMark B' hB' col sgn' c' r' (y, s) =
      pieceMark B hB col sgn c r (y, ExtSimplex.map f s) := by
  rcases col with b | up
  · rfl
  · simp only [pieceMark, endCutoff, DimensionOne.startVector, hcf, hrf, hsf,
      dir_turnMember_map B hB f B' hB' hBf]

/-- **The horizontal points of a piece are extrema**, in every family which contains it. -/
theorem extremumPoint_halfPiece {σ : PBordSimplex 0 1 (k + 1) kk l}
    (hI : (halfPiece B hB col c hc r hr hr₀).IsPlaced I)
    (hsub : ((halfPiece B hB col c hc r hr hr₀).tangle hI).M ⊆ σ.M) {x : Total 0 (k + 1) l}
    (hx : x ∈ ((halfPiece B hB col c hc r hr hr₀).tangle hI).M) (hh : IsHorizontal σ.M x) :
    extremumPoint σ.M x (pieceMark B hB col sgn c r x.2) := by
  set C := halfPiece B hB col c hc r hr hr₀ with hC
  have hc' : IsCurveAt σ.M x (C.parameterAt x) :=
    have h := C.isCurveAt hI hx
    ⟨h.contDiffAt, h.apply_zero, h.deriv_ne_zero, h.eventually_mem.mono fun t ht ↦ hsub ht⟩
  have hd : HasDerivAt (C.parameterAt x) (C.velocity (C.coord (x.2.1, x.2.2.1), x.2.2.1)) 0 := by
    have hg : HasDerivAt (fun t : ℝ ↦ ((C.coord (x.2.1, x.2.2.1) + t, x.2.2.1) :
        ℝ × (Fin (l + 1) → ℝ))) (1, 0) 0 :=
      ((hasDerivAt_id (0 : ℝ)).const_add _).prodMk (hasDerivAt_const 0 x.2.2.1)
    rw [← C.fderiv_path _ x.2.2]
    exact (C.smooth_path.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt_of_eq 0 hg
      (by simp)
  have h0 := hh.deriv_height hc'
  rw [((hasDerivAt_pi.1 hd) (Fin.last k)).deriv] at h0
  rcases col with b | up
  · simp [hC, halfPiece, strandCurve, signOf_ne_zero] at h0
  · have hτ : C.coord (x.2.1, x.2.2.1) = 0 := by
      simpa [hC, halfPiece, extremumAt, Generation.Curve.translate, Generation.Curve.rescale,
        extremumCurve, signOf_ne_zero, (hr₀ x.2.2).ne'] using h0
    have h2 : heightDeriv (C.parameterAt x) 2 = 2 * r x.2.2.1 * (signOf up * 8) := by
      rw [Generation.Curve.heightDeriv_parameterAt, hτ]
      simp only [hC, halfPiece, extremumAt_path_last]
      norm_num [iteratedDeriv_const_mul_field]
    have hpos := mul_pos two_pos (hr₀ x.2.2)
    cases up
    · refine Or.inr ⟨hh, _, hc', ?_, ?_⟩
      · rw [h2, show signOf false = -1 from rfl]
        nlinarith
      · have hxy : x.2.1 = Fin.snoc (α := fun _ ↦ ℝ) (c x.2.2.1) 0 := by
          rw [← hc'.apply_zero]
          show C.path (_ + 0, _) = _
          rw [hτ, add_zero]
          funext i
          cases i using Fin.lastCases with
          | cast i => simp [hC, halfPiece, extremumAt_path_castSucc, bend_eq_self]
          | last => simp [hC, halfPiece, extremumAt_path_last]
        have hv : deriv (C.parameterAt x) 0 =
            (2 * r x.2.2.1) • DimensionOne.startVector (turnMember B hB) x.2.2 := by
          rw [hd.deriv, hτ, ← C.line_zero]
          show ((1 - ((0 : unitInterval) : ℝ)) * (2 * r x.2.2.1) + ((0 : unitInterval) : ℝ)) •
            bentLine (turnMember B hB) false (0, x.2.2, 0) = _
          rw [bentLine_zero, (turnMember B hB).turn_zero]
          simp [DimensionOne.startVector]
        rw [hv]
        simp only [pieceMark, hxy, sub_self, smul_zero, endCutoff_zero, one_mul, Bool.false_or,
          smul_dotProduct, dotProduct_smul, smul_eq_mul]
        refine mul_ne_zero hpos.ne' (mul_ne_zero (signOf_ne_zero _) ?_)
        simpa [dotProduct, DimensionOne.startVector, Fin.sum_univ_castSucc] using
          (turnMember B hB).dotProduct_dir_ne_zero x.2.2
    · refine Or.inl ⟨hh, _, hc', ?_⟩
      rw [h2, show signOf true = 1 from rfl]
      linarith

end TangleGeneral.DimensionOne
