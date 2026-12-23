import Canon.TangleGeneral.DimensionOne.Proofs.Halves.CurveReading
import Canon.TangleGeneral.DimensionOne.Proofs.Halves.Zigzag.Cases
import Canon.TangleGeneral.DimensionOne.Proofs.Halves.Zigzag.Points
import Canon.TangleGeneral.DimensionOne.Proofs.Halves.Zigzag.Start

/-!
# A half of the zigzag is the drawing of its configuration

In the box of a half, moved to the cell, the stage at the start runs through an extremum and a
strand: the points, turning planes and marks of the drawing of two points, a quarter of the signed
direction from the origin and a half of it to the other side.

## Main definitions

* `TangleGeneral.DimensionOne.IsHalfPoint`: a point of a configuration is one of a half.

## Main results

* `TangleGeneral.DimensionOne.marked_eq_halfMember`: the half of the zigzag is the drawing.
-/

open Real Set Function HigherBord HigherTangle TangleGeneral.Generation
open TangleGeneral.DimensionZero
open TangleGeneral.Labels (LabelledSimplex)
open scoped ContDiff

noncomputable section

namespace TangleGeneral.DimensionOne

variable {k l : ℕ}

/-- The signs of the two halves along the signed direction. -/
def halfSign (b sgn : Bool) : ℝ :=
  signOf b * signOf sgn

/-- The sign squares to one. -/
theorem halfSign_mul_self (b sgn : Bool) : halfSign b sgn * halfSign b sgn = 1 := by
  cases b <;> cases sgn <;> norm_num [halfSign, signOf]

/-- The cutoffs of the zigzag about the extremum of a half are that of the extremum. -/
theorem zigCutoff_half (b sgn : Bool) {a : ℝ} (ha₀ : 0 ≤ a) (ha₁ : a ≤ 1 / 2) :
    zigCutoff (signOf sgn) (halfSign b sgn * a) =
      (1 - 16 * (a - 1 / 4) ^ 2) * signOf (b || sgn) := by
  have h₁ : (0 : ℝ) ≤ 1 - 16 * (a - 1 / 4) ^ 2 := by nlinarith
  have h₂ : (1 : ℝ) - 16 * (a + 1 / 4) ^ 2 ≤ 0 := by nlinarith
  have e₁ : (-a - 1 / 4) ^ 2 = (a + 1 / 4) ^ 2 := by ring
  have e₂ : (-a + 1 / 4) ^ 2 = (a - 1 / 4) ^ 2 := by ring
  have m₁ := max_eq_right h₁
  have m₂ := max_eq_left h₂
  cases b <;> cases sgn <;>
    simp only [zigCutoff, halfSign, signOf, Bool.false_eq_true, if_false, if_true, Bool.or_self,
      Bool.or_true, Bool.or_false, one_mul, mul_one, neg_mul,
      mul_neg, neg_neg, e₁, e₂, m₁, m₂] <;> ring

section Member

variable {K : Fin (k + 1) → SimplexCategory}
  {σ : LabelledSimplex (withRadius (halfPlanes k))
    (fun i : Fin (k + 0) ↦ (K i.castSucc).len) l}
  (hm : HasMargins (K := fun i ↦ K i.castSucc) σ.I (toColouredSpread σ))
  (B : C(ExtSimplex l, Turn 0 k))
  (hB : ExtSimplex.IsSmooth fun s ↦ Generation.startVector (B s))
  (J : IntSimplex (K (Fin.last k)).len l)
  (hJ : ∀ (s : ExtSimplex l) j, 0 < J.a j s ∨ J.b j s < 0)
  (sgn : C(ExtSimplex l, Bool)) (b : Bool)

/-- **A point is one of a half** at a parameter: the extremum or the strand. -/
structure IsHalfPoint (p : HalfPoint σ) (e : Bool) (s : ExtSimplex l) : Prop where
  /-- Its place. -/
  centre : pointCentre p s.1 =
    ((if e then 1 / 4 else -(1 / 2)) * halfSign b (sgn s)) • (turnMember B hB).dir s.1
  /-- Its colour. -/
  colour : pointColour p = if e then Sum.inr b else Sum.inl (sgn s)
  /-- Its radius. -/
  radius : pointRadius hm p s.1 = if e then 1 / 4 else 1 / 8

variable {hm B hB sgn b}

/-- The curve of the extremum of a half. -/
theorem IsHalfPoint.extremum_path {p : HalfPoint σ} {s : ExtSimplex l}
    (h : IsHalfPoint hm B hB sgn b p true s) (w : ℝ) :
    (pointPiece hm B hB p).path (halfSign b (sgn s) * w, s.1) = Fin.snoc (α := fun _ ↦ ℝ)
      ((halfSign b (sgn s) * (1 / 4 + bend w / 2)) • (turnMember B hB).dir s.1)
      (signOf b * (2 * w ^ 2)) := by
  have hb : bend (halfSign b (sgn s) * w) = halfSign b (sgn s) * bend w := by
    cases b <;> cases sgn s <;> simp [halfSign, signOf, bend_neg]
  simp only [pointPiece, h.colour, if_true, halfPiece]
  funext i
  cases i using Fin.lastCases with
  | cast i =>
    rw [extremumAt_path_castSucc, h.centre, h.radius, Fin.snoc_castSucc, hb]
    simp only [if_true, Pi.smul_apply, smul_eq_mul]
    ring
  | last =>
    rw [extremumAt_path_last, h.radius, Fin.snoc_last, mul_pow, sq (halfSign b (sgn s)),
      halfSign_mul_self, one_mul, if_pos rfl]
    ring

/-- The curve of the strand of a half. -/
theorem IsHalfPoint.strand_path {p : HalfPoint σ} {s : ExtSimplex l}
    (h : IsHalfPoint hm B hB sgn b p false s) (y : ℝ) :
    (pointPiece hm B hB p).path (signOf (sgn s) * y, s.1) = Fin.snoc (α := fun _ ↦ ℝ)
      ((halfSign b (sgn s) * -(1 / 2)) • (turnMember B hB).dir s.1) y := by
  simp only [pointPiece, h.colour, Bool.false_eq_true, if_false, halfPiece]
  show Fin.snoc (α := fun _ ↦ ℝ) (pointCentre p s.1) (signOf (sgn s) * (signOf (sgn s) * y)) = _
  rw [h.centre, ← mul_assoc, signOf_mul_self, one_mul, if_neg Bool.false_ne_true, mul_comm]

/-- The turning vectors of the extremum of a half. -/
theorem IsHalfPoint.extremum_line {p : HalfPoint σ} {s : ExtSimplex l}
    (h : IsHalfPoint hm B hB sgn b p true s) (v : ℝ) (t : unitInterval) :
    (pointPiece hm B hB p).line (v, s, t) =
      ((1 - (t : ℝ)) * (1 / 2) + t) • bentLine (turnMember B hB) b (v, s, t) := by
  simp only [pointPiece, h.colour, if_true, halfPiece]
  show ((1 - (t : ℝ)) * (2 * pointRadius hm p s.1) + t) • bentLine _ b _ = _
  rw [h.radius, if_pos rfl]
  norm_num

/-- The turning vectors of the strand of a half are those of the end on its side. -/
theorem IsHalfPoint.strand_line {p : HalfPoint σ} {s : ExtSimplex l}
    (h : IsHalfPoint hm B hB sgn b p false s) (v : ℝ) (t : unitInterval) :
    endVector (turnMember B hB) (sgn s) s t = (pointPiece hm B hB p).line (v, s, t) := by
  simp only [pointPiece, h.colour, Bool.false_eq_true, if_false, halfPiece]
  show _ = strandLine B (sgn s) _
  funext i
  unfold strandLine endLine endVector DimensionOne.startVector
  dsimp only
  split_ifs with ht
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, PiLp.add_apply, PiLp.smul_apply]
    cases i using Fin.lastCases with
    | cast i =>
      simp only [Fin.snoc_castSucc]
      rw [← start_turnMember B hB s]
      cases sgn s <;> simp [endSign, upward, signOf, Turn.start] <;> exact Or.inl rfl
    | last =>
      have h0 : ((B s).1 0 : EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + 1))) (Sum.inr (Fin.last k)) =
          0 := (B s).2.1
      cases sgn s <;> simp [endSign, upward, signOf, h0]
  · rfl

/-- The sign is one or minus one. -/
theorem halfSign_eq (b sgn : Bool) : halfSign b sgn = 1 ∨ halfSign b sgn = -1 := by
  cases b <;> cases sgn <;> norm_num [halfSign, signOf]

/-- A multiple of a product of scales of vectors gives back the vector. -/
theorem mul_inv_mul_mul {a a' : ℝ} (ha : a ≠ 0) (ha' : a' ≠ 0) (c : ℝ) :
    c * (a * a')⁻¹ * a * a' = c := by
  field_simp

/-- The sign of a half leaves absolute values. -/
theorem abs_signOf_mul (c : ℝ) : |signOf b * c| = |c| := by
  rw [abs_mul, show |signOf b| = 1 by cases b <;> simp [signOf], one_mul]

variable (D : StageData k l) (hT : D.turns = ⟨fun s ↦ (B s, sgn s),
    B.continuous.prodMk sgn.continuous⟩)
  (h₀ : ∀ s : ExtSimplex l, D.time s.1 = 0) (hW : ∀ s : ExtSimplex l, D.straight s.1 ≤ 0)
include hT h₀ hW

omit h₀ hW in
/-- The sign of the stages is that of the turns. -/
theorem sign_eq_signOf (s : ExtSimplex l) : D.sign = signOf (sgn s) := by
  rw [D.sign_eq s, hT]
  rfl

omit h₀ hW in
/-- The directions of the stages are those of the turns. -/
theorem dir_eq_turnMember (s : ExtSimplex l) : D.dir s.1 = (turnMember B hB).dir s.1 :=
  funext fun i ↦ by
    rw [D.dir_val, hT, ← start_turnMember]
    rfl

variable {kk : Fin (k + 1) → ℕ} (φ : BoxMove (k + 1) l)
  (hφ : ∀ i s t, φ.toFun i s t =
    t - if i = Fin.last k then 2 * (1 - signOf b) else 0)
include hφ

/-- **The moved points of the stages.** -/
theorem pullback_path (τ : ℝ) (s : ExtSimplex l) :
    (fun i ↦ φ.toFun i s (D.path (τ, s.1) i)) = Fin.snoc (α := fun _ ↦ ℝ)
      ((halfSign b (sgn s) * zigAcross (halfSign b (sgn s) * τ)) • (turnMember B hB).dir s.1)
      (signOf b * (zigHeight (halfSign b (sgn s) * τ) + 2)) := by
  rw [D.path_start (h₀ s) (hW s), sign_eq_signOf D hT s, dir_eq_turnMember (hB := hB) D hT s]
  funext i
  cases i using Fin.lastCases with
  | cast i =>
    rw [hφ, if_neg (Fin.castSucc_lt_last i).ne, sub_zero]
    simp only [Fin.snoc_castSucc, Pi.smul_apply, smul_eq_mul]
    cases b <;> cases sgn s <;> simp [halfSign, signOf, zigAcross_neg]
  | last =>
    rw [hφ, if_pos rfl]
    simp only [Fin.snoc_last]
    cases b <;> cases sgn s <;> simp [halfSign, signOf, zigHeight_neg] <;> ring

omit h₀ hW hφ in
/-- The vectors of the ends for the member of the stages. -/
theorem endVector_eq (e : Bool) (s : ExtSimplex l) (t : unitInterval) :
    endVector D.member e s t = endVector (turnMember B hB) e s t := by
  simp only [endVector, startVector, show D.member.dir s.1 = (turnMember B hB).dir s.1 from
    dir_eq_turnMember (hB := hB) D hT s]
  refine congrArg (ite _ _) (funext fun i ↦ ?_)
  exact congrArg (fun p : Turn 0 k × Bool ↦
    (p.1.1 _ : EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + 1))) (Sum.inr i)) (congrFun (congrArg
      (fun f : C(ExtSimplex l, Turn 0 k × Bool) ↦ ⇑f) hT) s)

omit h₀ hW hφ in
/-- The vectors of an extremum for the member of the stages. -/
theorem bentDirection_eq (v : ℝ) (s : ExtSimplex l) (t : unitInterval) :
    bentDirection D.member b (v, s, t) = bentDirection (turnMember B hB) b (v, s, t) := by
  simp only [bentDirection, startVector, show D.member.dir s.1 = (turnMember B hB).dir s.1 from
    dir_eq_turnMember (hB := hB) D hT s]
  refine congrArg (fun u ↦ u + _ + _) (funext fun i ↦ ?_)
  exact congrArg (fun p : Turn 0 k × Bool ↦
    (p.1.1 _ : EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + 1))) (Sum.inr i)) (congrFun (congrArg
      (fun f : C(ExtSimplex l, Turn 0 k × Bool) ↦ ⇑f) hT) s)

omit hφ in
/-- The mark at a point of the stages at the start. -/
theorem markAtPoint_start (τ : ℝ) (s : ExtSimplex l) :
    D.markAtPoint (D.path (τ, s.1), s) =
      zigCutoff (signOf (sgn s)) (zigAcross τ) •
        DimensionOne.startVector (turnMember B hB) s := by
  obtain ⟨hm', hs', -⟩ := D.stage_start (h₀ s) (hW s)
  rw [StageData.markAtPoint, D.markFactor_path, h₀ s,
    smoothTransition.zero_of_nonpos (show 2 * D.straight s.1 ≤ 0 by linarith [hW s]), hs',
    ZigStage.across, hm', hs', sign_eq_signOf D hT s,
    show max (1 / 2 : ℝ) 1 = 1 from max_eq_right (by norm_num)]
  simp [DimensionOne.startVector, dir_eq_turnMember (hB := hB) D hT s]

omit hφ in
/-- On the strand of a half there is no mark. -/
theorem markAtPoint_strand (hB : ExtSimplex.IsSmooth fun s ↦ Generation.startVector (B s))
    {τ : ℝ} {s : ExtSimplex l} (hf : halfSign b (sgn s) * τ ≤ -(5 / 4)) :
    D.markAtPoint (D.path (τ, s.1), s) = 0 := by
  have habs : |zigAcross τ| = 1 / 2 := by
    have h := zigAcross_before hf
    revert h
    cases b <;> cases sgn s <;> simp [halfSign, signOf, zigAcross_neg] <;>
      intro h <;> norm_num [h]
  rw [markAtPoint_start (hB := hB) D hT h₀ hW, zigCutoff_eq_zero
    (Or.inr habs.ge), zero_smul]

omit hφ in
/-- **On the extremum of a half the mark is that of its piece.** -/
theorem markAtPoint_extremum {p : HalfPoint σ} {τ w : ℝ} {s : ExtSimplex l}
    (hp : IsHalfPoint hm B hB sgn b p true s)
    (hw : zigAcross (halfSign b (sgn s) * τ) = 1 / 4 + bend w / 2) :
    D.markAtPoint (D.path (τ, s.1), s) = pieceMark B hB (pointColour p) sgn (pointCentre p)
      (pointRadius hm p) ((pointPiece hm B hB p).path (halfSign b (sgn s) * w, s.1), s) := by
  set ε := halfSign b (sgn s) with hε
  have hX : zigAcross τ = ε * (1 / 4 + bend w / 2) := by
    rw [← hw, hε]
    cases b <;> cases sgn s <;> simp [halfSign, signOf, zigAcross_neg]
  have hb := abs_le.1 (abs_bend_le w)
  rw [markAtPoint_start (hB := hB) D hT h₀ hW, hX, hε,
    zigCutoff_half b (sgn s) (by linarith) (by linarith), hp.extremum_path]
  simp only [hp.colour, if_true, pieceMark, hp.centre, hp.radius, endCutoff]
  refine congrArg (fun c : ℝ ↦ (c * signOf (b || sgn s)) •
    DimensionOne.startVector (turnMember B hB) s) ?_
  simp only [Pi.smul_apply, Pi.sub_apply, Fin.snoc_castSucc, smul_eq_mul]
  rw [show (fun i : Fin k ↦ (2 * (1 / 4 : ℝ))⁻¹ *
      (ε * (1 / 4 + bend w / 2) * (turnMember B hB).dir s.1 i -
        1 / 4 * ε * (turnMember B hB).dir s.1 i)) =
      (ε * bend w) • (turnMember B hB).dir s.1 from funext fun i ↦ by
    simp only [Pi.smul_apply, smul_eq_mul]; ring, smul_dotProduct, smul_eq_mul,
    mul_div_assoc, div_self ((turnMember B hB).dotProduct_dir_ne_zero s), mul_one, mul_pow,
    show ε ^ 2 = 1 by rw [sq, hε, halfSign_mul_self]]
  ring

omit hφ in
/-- Before the maximum the turning vectors are those of the strand. -/
theorem exists_line_strand {p : HalfPoint σ} {τ : ℝ} {s : ExtSimplex l}
    (hp : IsHalfPoint hm B hB sgn b p false s) (hf : halfSign b (sgn s) * τ ≤ -(5 / 4)) (v : ℝ)
    (t : unitInterval) : ∃ c : ℝ, c ≠ 0 ∧
      D.turning.line D.member (τ, s, t) = c • (pointPiece hm B hB p).line (v, s, t) := by
  obtain ⟨-, hb, -, -, -⟩ := D.turning_start (h₀ s) (hW s) τ
  have h5 : 5 / 4 ≤ |τ| := by
    rcases halfSign_eq b (sgn s) with e | e <;> rw [e] at hf
    · linarith [neg_le_abs τ]
    · linarith [le_abs_self τ]
  have hcl : 2 ≤ signOf (sgn s) * D.climb (τ, s) := by
    rw [hb, sign_eq_signOf D hT s, ← mul_assoc, signOf_mul_self, one_mul,
      zigHeightSlope_of_abs (by linarith)]
    linarith
  obtain ⟨c, hc, e⟩ := D.line_start_end (h₀ s) (hW s) (sgn s) (τ := τ) (by
    rcases le_abs.1 h5 with h | h
    · exact le_trans (by linarith) (le_abs_self _)
    · exact le_trans (by linarith) (neg_le_abs _)) (by
    rcases le_abs.1 h5 with h | h
    · exact le_trans (by linarith) (le_abs_self _)
    · exact le_trans (by linarith) (neg_le_abs _)) hcl t
  exact ⟨c, hc.ne', by rw [e, endVector_eq (hB := hB) D hT, hp.strand_line v]⟩

omit hφ in
/-- After the middle the turning vectors are those of the extremum at the same parameter. -/
theorem exists_line_after {p : HalfPoint σ} {τ : ℝ} {s : ExtSimplex l}
    (hp : IsHalfPoint hm B hB sgn b p true s) (hf : 1 / 4 ≤ halfSign b (sgn s) * τ)
    (t : unitInterval) : ∃ c : ℝ, c ≠ 0 ∧
      D.turning.line D.member (τ, s, t) = c • (pointPiece hm B hB p).line
        (halfSign b (sgn s) * (halfSign b (sgn s) * τ - 3 / 4), s, t) := by
  have hbs : signOf b = halfSign b (sgn s) * signOf (sgn s) := by
    rw [halfSign, mul_assoc, signOf_mul_self, mul_one]
  have hε₁ := halfSign_eq b (sgn s)
  set ε := halfSign b (sgn s) with hε
  have hτ4 : 1 / 4 ≤ |τ| := by
    rcases hε₁ with e | e <;> rw [e] at hf
    · linarith [le_abs_self τ]
    · linarith [neg_le_abs τ]
  obtain ⟨c, hc, e⟩ := D.line_start_extremum (h₀ s) (hW s) b (τ := τ)
    (v := ε * (ε * τ - 3 / 4)) hτ4 (by
      rcases hε₁ with e | e <;> rw [e] at hf ⊢
      · rw [if_pos (by linarith)]; ring
      · rw [if_neg (by linarith)]; ring) (by
      rw [sign_eq_signOf D hT s, hbs]
      rcases hε₁ with e | e <;> rw [e] at hf ⊢
      · rw [if_pos (by linarith), one_mul]
      · rw [if_neg (by linarith), neg_one_mul]) t
  have hpos : (0 : ℝ) < (1 - (t : ℝ)) * (1 / 2) + t := by linarith [t.2.1, t.2.2]
  set w := ε * (ε * τ - 3 / 4)
  refine ⟨c * (((1 - (t : ℝ)) * (1 / 2) + t) * ((1 - (t : ℝ)) * speed w + t))⁻¹,
    mul_ne_zero hc.ne' (inv_ne_zero (mul_pos hpos (bentScale_pos w t)).ne'), ?_⟩
  rw [e, bentDirection_eq (hB := hB) D hT, hp.extremum_line, bentLine, smul_smul, smul_smul,
    mul_inv_mul_mul hpos.ne' (bentScale_pos w t).ne']

omit hφ in
/-- In the middle the turning vectors are those of the extremum beyond its critical part. -/
theorem exists_line_middle {p : HalfPoint σ} {τ r : ℝ} {s : ExtSimplex l}
    (hp : IsHalfPoint hm B hB sgn b p true s) (hf : |τ| ≤ 1 / 4) (hr : 1 / 2 ≤ r)
    (t : unitInterval) : ∃ c : ℝ, c ≠ 0 ∧
      D.turning.line D.member (τ, s, t) =
        c • (pointPiece hm B hB p).line (halfSign b (sgn s) * -r, s, t) := by
  obtain ⟨-, hb, -, -, -⟩ := D.turning_start (h₀ s) (hW s) τ
  have hcl : 2 ≤ signOf (!sgn s) * D.climb (τ, s) := by
    rw [hb, sign_eq_signOf D hT s, ← mul_assoc,
      show signOf (!sgn s) * signOf (sgn s) = -1 by cases sgn s <;> simp [signOf]]
    linarith [zigHeightSlope_middle hf]
  obtain ⟨h₁, h₂⟩ := abs_le.1 hf
  obtain ⟨c, hc, e⟩ := D.line_start_end (h₀ s) (hW s) (!sgn s) (τ := τ)
    (le_trans (by linarith) (le_abs_self _)) (le_trans (by linarith) (neg_le_abs _)) hcl t
  set v := halfSign b (sgn s) * -r with hv'
  have hv : 1 / 2 ≤ |v| := by
    rw [hv', abs_mul, abs_neg, abs_of_pos (show 0 < r by linarith)]
    rcases halfSign_eq b (sgn s) with e | e <;> rw [e] <;> norm_num <;> linarith
  have hside : (decide (0 < v) == b) = !sgn s := by
    rw [hv']
    cases b <;> cases sgn s <;> simp [halfSign, signOf] <;> linarith
  have hpos : (0 : ℝ) < (1 - (t : ℝ)) * (1 / 2) + t := by linarith [t.2.1, t.2.2]
  refine ⟨c * (((1 - (t : ℝ)) * (1 / 2) + t) * ((1 - (t : ℝ)) * speed v + t))⁻¹,
    mul_ne_zero hc.ne' (inv_ne_zero (mul_pos hpos (bentScale_pos _ t)).ne'), ?_⟩
  rw [e, endVector_eq (hB := hB) D hT, hp.extremum_line, bentLine_end _ b hv, hside, smul_smul,
    smul_smul, mul_inv_mul_mul hpos.ne' (bentScale_pos v t).ne']

/-- **Each moved point in the box of a half is on one of its pieces**, with the same plane and
mark. -/
theorem exists_piece {τ : ℝ} {s : ExtSimplex l}
    (hlt : zigHeight (halfSign b (sgn s) * τ) < 1)
    (hpt : ∀ e, ∃ p : HalfPoint σ, IsHalfPoint hm B hB sgn b p e s) :
    ∃ (p : HalfPoint σ) (v : ℝ),
      (pointPiece hm B hB p).path (v, s.1) = (fun i ↦ φ.toFun i s (D.path (τ, s.1) i)) ∧
      (∀ t, ∃ a : ℝ, a ≠ 0 ∧
        D.turning.line D.member (τ, s, t) = a • (pointPiece hm B hB p).line (v, s, t)) ∧
      D.markAtPoint (D.path (τ, s.1), s) = pieceMark B hB (pointColour p) sgn (pointCentre p)
        (pointRadius hm p) ((pointPiece hm B hB p).path (v, s.1), s) := by
  rw [pullback_path (hB := hB) D hT h₀ hW φ hφ τ s]
  set f := halfSign b (sgn s) * τ with hf
  rcases zigHeight_lt_one_cases hlt with hl | hl
  · obtain ⟨p, hp⟩ := hpt false
    refine ⟨p, signOf (sgn s) * (signOf b * (zigHeight f + 2)), ?_,
      exists_line_strand D hT h₀ hW hp hl.le _, ?_⟩
    · rw [hp.strand_path, zigAcross_before hl.le]
    · rw [markAtPoint_strand D hT h₀ hW hB hl.le]
      simp only [hp.colour, Bool.false_eq_true, if_false, pieceMark]
  obtain ⟨p, hp⟩ := hpt true
  rcases le_or_gt (1 / 4) f with h | h
  · refine ⟨p, halfSign b (sgn s) * (f - 3 / 4), ?_, exists_line_after D hT h₀ hW hp h,
      markAtPoint_extremum D hT h₀ hW hp (zigAcross_after h)⟩
    rw [hp.extremum_path, zigAcross_after h, zigHeight_of_ge (by linarith)]
    congr 1
    ring
  · have hmid : |f| ≤ 1 / 4 := abs_le.2 ⟨hl.le, h.le⟩
    have hτ : |τ| ≤ 1 / 4 := by
      rw [hf, abs_mul] at hmid
      rcases halfSign_eq b (sgn s) with e | e <;> simpa [e] using hmid
    have h0 := neg_le_zigHeight_middle hmid
    set r := √((zigHeight f + 2) / 2) with hr
    have hr2 : (1 / 2 : ℝ) ≤ r := Real.le_sqrt_of_sq_le (by linarith)
    have ew : zigAcross f = 1 / 4 + bend (-r) / 2 := by
      rw [zigAcross_middle hmid, bend_of_le_neg_half (neg_le_neg hr2)]
      norm_num
    refine ⟨p, halfSign b (sgn s) * -r, ?_, exists_line_middle D hT h₀ hW hp hτ hr2,
      markAtPoint_extremum D hT h₀ hW hp ew⟩
    rw [hp.extremum_path, ew, neg_sq, hr, Real.sq_sqrt (by linarith)]
    congr 1
    ring

variable {I : ∀ i, IntSimplex (K i).len l}

section Box

variable (hIφ : φ.intervals (halfIntervals (σ := σ) J) = I)
  (hbox : ∀ z ∈ boxFamily (halfIntervals (σ := σ) J), |z.1 (Fin.last k)| < 3)
include hIφ hbox

/-- A point of the stages moved to the box of the half is on a piece, with the same turning
vectors up to factors and the same mark. -/
theorem exists_pointTangle (hpt : ∀ e s, ∃ p : HalfPoint σ, IsHalfPoint hm B hB sgn b p e s)
    {x : Total 0 (k + 1) l} (hx : x ∈ (D.curve I).carrier) :
    ∃ (p : HalfPoint σ) (v : ℝ),
      φ.pullback x ∈ (pointTangle hm B hB J hJ p).M ∧
      (pointPiece hm B hB p).coord ((φ.pullback x).2.1, x.2.2.1) = v ∧
      (∀ t, ∃ a : ℝ, a ≠ 0 ∧ D.turning.line D.member ((D.curve I).coord x.2, x.2.2, t) =
        a • (pointPiece hm B hB p).line (v, x.2.2, t)) ∧
      D.markAtPoint x.2 = pieceMark B hB (pointColour p) sgn (pointCentre p)
        (pointRadius hm p) (φ.pullback x).2 := by
  have hb : (φ.pullback x).2 ∈ boxFamily (halfIntervals (σ := σ) J) := by
    rw [← φ.mem_boxFamily_intervals, hIφ]
    exact hx.1
  obtain ⟨-, e⟩ := (D.curve I).coord_spec hx
  set τ := (D.curve I).coord x.2
  have hy : (φ.pullback x).2.1 = fun i ↦ φ.toFun i x.2.2 (D.path (τ, x.2.2.1) i) :=
    funext fun i ↦ congrArg (φ.toFun i x.2.2) (congrFun e i)
  have h3 := hbox _ hb
  rw [hy, pullback_path (hB := hB) D hT h₀ hW φ hφ τ x.2.2, Fin.snoc_last, abs_signOf_mul] at h3
  obtain ⟨p, v, hv, hline, hmark⟩ := exists_piece D hT h₀ hW φ hφ (τ := τ) (s := x.2.2)
    (hm := hm) (hB := hB) (by linarith [(abs_lt.1 h3).2]) fun e ↦ hpt e x.2.2
  refine ⟨p, v, ((pointPiece hm B hB p).mem_carrier_iff).2 ⟨hb, v, hy.trans hv.symm⟩,
    ?_, hline, ?_⟩
  · rw [hy, ← hv, (pointPiece hm B hB p).coord_path]
  · exact (congrArg D.markAtPoint (show x.2 = (D.path (τ, x.2.2.1), x.2.2) from
      Prod.ext e rfl)).trans (hmark.trans (congrArg _ (Prod.ext (hv.trans hy.symm) rfl)))

/-- **Each point of the drawing is a moved point of the stages.** -/
theorem mem_carrier_of_mem_halfTangle
    (hex : ∀ (p : HalfPoint σ) s, ∃ e, IsHalfPoint hm B hB sgn b p e s)
    {x : Total 0 (k + 1) l} (hx : φ.pullback x ∈ (halfTangle hm B hB J hJ).M) :
    x ∈ (D.curve I).carrier := by
  obtain ⟨p, hp⟩ := (mem_halfTangle_iff hm B hB J hJ).1 hx
  obtain ⟨hbp, v, e⟩ := ((pointPiece hm B hB p).mem_carrier_iff).1 hp
  refine ⟨by rw [← hIφ]; exact (φ.mem_boxFamily_intervals _ x).2 hbp, ?_⟩
  suffices h : ∃ τ, (fun i ↦ φ.toFun i x.2.2 (D.path (τ, x.2.2.1) i)) = (φ.pullback x).2.1 by
    obtain ⟨τ, hτ⟩ := h
    exact ⟨τ, trivial, funext fun i ↦ (φ.strictMono i x.2.2).injective (congrFun hτ i).symm⟩
  replace e : (φ.pullback x).2.1 = (pointPiece hm B hB p).path (v, x.2.2.1) := e
  have h3 := hbox _ hbp
  rw [e] at h3
  set ε := halfSign b (sgn x.2.2) with hε
  have hεε : ε * ε = 1 := halfSign_mul_self _ _
  obtain ⟨_ | _, h⟩ := hex p x.2.2
  · rw [show v = signOf (sgn x.2.2) * (signOf (sgn x.2.2) * v) by
      rw [← mul_assoc, signOf_mul_self, one_mul], h.strand_path] at e h3
    set y := signOf (sgn x.2.2) * v
    rw [Fin.snoc_last] at h3
    obtain ⟨f, hf, ef⟩ := exists_line_parameter (c := signOf b * y - 2)
      (by linarith [le_abs_self (signOf b * y), abs_signOf_mul (b := b) y])
    refine ⟨ε * f, ?_⟩
    rw [pullback_path (hB := hB) D hT h₀ hW φ hφ _ x.2.2, ← hε, ← mul_assoc ε, hεε, one_mul,
      zigAcross_before hf, ef, show φ.pullback x = (x.1, (φ.pullback x).2.1, x.2.2) from rfl, e,
      sub_add_cancel, ← mul_assoc, signOf_mul_self, one_mul]
  · rw [show v = ε * (ε * v) by rw [← mul_assoc, hεε, one_mul], hε, h.extremum_path] at e h3
    rw [← hε] at e h3
    set w := ε * v
    rw [Fin.snoc_last, abs_signOf_mul] at h3
    obtain ⟨f, -, ef, ea⟩ := exists_extremum_parameter (v := w)
      (by linarith [le_abs_self (2 * w ^ 2)])
    refine ⟨ε * f, ?_⟩
    rw [pullback_path (hB := hB) D hT h₀ hW φ hφ _ x.2.2, ← hε, ← mul_assoc ε, hεε, one_mul,
      ea, ef]
    exact e.symm

end Box

/-- **The half of the zigzag is the drawing of its points.** -/
theorem marked_eq_halfMember (hI : (D.curve I).IsPlaced)
    (hIφ : φ.intervals (halfIntervals (σ := σ) J) = I)
    (hbox : ∀ z ∈ boxFamily (halfIntervals (σ := σ) J), |z.1 (Fin.last k)| < 3)
    (hpt : ∀ e s, ∃ p : HalfPoint σ, IsHalfPoint hm B hB sgn b p e s)
    (hex : ∀ (p : HalfPoint σ) s, ∃ e, IsHalfPoint hm B hB sgn b p e s) :
    D.marked hI = φ.moveMarked (halfMember hm B hB J hJ sgn) := by
  have hIJ : (halfTangle hm B hB J hJ).I = halfIntervals (σ := σ) J :=
    (isUnion_halfTangle hm B hB J hJ).1
  have hst : ∀ (i : Fin (k + 1)) (s : ExtSimplex l) (u : ℝ), deriv (φ.toFun i s) u = 1 :=
    fun i s u ↦ by
      rw [show φ.toFun i s = fun t ↦ t - if i = Fin.last k then 2 * (1 - signOf b) else 0 from
        funext (hφ i s)]
      simp
  refine MarkedSimplex.ext_mark (TangSimplex.ext_framing
    (PBordSimplex.ext ?_ (Set.ext fun x ↦ ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩)) fun s v hv hv' t ↦ ?_)
    fun q hq hq' ↦ ?_
  · show I = φ.intervals (halfTangle hm B hB J hJ).I
    rw [hIJ, hIφ]
  · obtain ⟨p, v, hp, -⟩ := exists_pointTangle J hJ D hT h₀ hW φ hφ hIφ hbox hpt hx
    exact (mem_halfTangle_iff hm B hB J hJ).2 ⟨p, hp⟩
  · exact mem_carrier_of_mem_halfTangle J hJ D hT h₀ hW φ hφ hIφ hbox hex hx
  · obtain ⟨p, w, hp, hco, hline, -⟩ :=
      exists_pointTangle J hJ D hT h₀ hW φ hφ hIφ hbox hpt
        (x := (fun i ↦ v (Sum.inl i), fun i ↦ v (Sum.inr i), s)) hv
    refine Eq.trans ?_ (φ.moveTangles_toFun_of_stretch_eq (halfTangle hm B hB J hJ) s v hv'
      (a := 1) (fun i ↦ by rcases i with i | i <;> [exact i.elim0; exact hst i s _]) t).symm
    rw [(isUnion_halfTangle hm B hB J hJ).2.2 p (Finset.mem_univ p) s (φ.mapV s v) hp hv' t]
    obtain ⟨a, ha, hl⟩ := hline t
    refine (Generation.Curve.normalPlane_congr
      (hv := (D.curve I).boxVector_line_ne_zero (q := (v, s)) hv t)
      (hw := fun e ↦ (pointPiece hm B hB p).boxVector_line_ne_zero (w, s, t)
        ((smul_eq_zero.1 e).resolve_left ha)) ?_).trans
      ((normalPlane_smul ha ((pointPiece hm B hB p).boxVector_line_ne_zero (w, s, t)) _).trans
        (Generation.Curve.normalPlane_congr
          (hw := (pointPiece hm B hB p).boxVector_line_ne_zero _) ?_))
    · show boxVector (D.turning.line D.member _) = _
      rw [show ((D.curve I).coord (fun i ↦ v (Sum.inr i), s), s, t) =
        ((D.curve I).coord ((fun i ↦ v (Sum.inl i), fun i ↦ v (Sum.inr i), s) :
          Total 0 (k + 1) l).2, s, t) from rfl, hl, ← boxVectorL_apply, map_smul, boxVectorL_apply]
    · exact congrArg (fun u ↦ boxVector ((pointPiece hm B hB p).line (u, s, t))) hco.symm
  · obtain ⟨p, w, hp, -, -, hmk⟩ :=
      exists_pointTangle J hJ D hT h₀ hW φ hφ hIφ hbox hpt
        (x := (fun i ↦ q.1 (Sum.inl i), fun i ↦ q.1 (Sum.inr i), q.2)) hq
    refine funext fun i ↦ ?_
    show D.markAtPoint _ i = deriv (φ.toFun i q.2) (q.1 (Sum.inr i)) *
      halfMark hm B hB J hJ sgn ⟨(φ.mapV q.2 q.1, q.2), hq'⟩ i
    rw [hst, one_mul, halfMark_eq hm B hB J hJ sgn ⟨(φ.mapV q.2 q.1, q.2), hq'⟩ hp]
    exact congrFun hmk i

end Member

end TangleGeneral.DimensionOne
