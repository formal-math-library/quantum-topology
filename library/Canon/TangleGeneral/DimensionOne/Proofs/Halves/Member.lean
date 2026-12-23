import Canon.Lemmas.TangleGeneral.FiniteUnion
import Canon.TangleGeneral.DimensionOne.Proofs.Halves.Piece

/-!
# A configuration of the halves as marked curves

Over a family of turns with signs, a configuration with margins and an interval of time away from
zero is drawn as the union of the pieces of its points.  The margins keep the pieces apart and
off the intervals.  All horizontal points are minima or marked maxima.

## Main definitions

* `TangleGeneral.DimensionOne.halfMember`: the marked curves of a configuration.

## Main results

* `TangleGeneral.DimensionOne.hasPoints_halfMember`: their horizontal points are extrema.
* `TangleGeneral.DimensionOne.eq_of_mem_pointTangle`: the pieces are apart.
-/

open CategoryTheory Set Function HigherBord HigherTangle TangleGeneral.Generation
open TangleGeneral.DimensionZero
open TangleGeneral.Labels (LabelledSimplex points)
open scoped ContDiff

noncomputable section

namespace TangleGeneral.DimensionOne

variable {k l : ℕ} {K : Fin (k + 1) → SimplexCategory}
  (σ : LabelledSimplex (withRadius (halfPlanes k))
    (fun i : Fin (k + 0) ↦ (K i.castSucc).len) l)

/-- The sections of a configuration of the halves. -/
abbrev HalfPoint : Type :=
  {p : ExtCurve (k + 0) l // p ∈ sections (underTang (K := fun i ↦ K i.castSucc) σ)}

variable {σ}

/-- The colour of a point, constant along it. -/
def pointColour (p : HalfPoint σ) : HalfColour :=
  (sectionColour (K := fun i ↦ K i.castSucc) σ p.1 p.2 (ExtSimplex.vertex 0)).1

/-- A point has its colour at every parameter. -/
theorem fst_sectionColour (p : HalfPoint σ) (s : ExtSimplex l) :
    (sectionColour (K := fun i ↦ K i.castSucc) σ p.1 p.2 s).1 = pointColour p :=
  have := ExtSimplex.preconnectedSpace l
  PreconnectedSpace.constant inferInstance (continuous_fst.comp
    (sectionColour (K := fun i ↦ K i.castSucc) σ p.1 p.2).continuous)

/-- A point with its colour and cell is a curve of the coloured configuration. -/
theorem mk_mem_toColouredSpread (p : HalfPoint σ) :
    (sectionColour (K := fun i ↦ K i.castSucc) σ p.1 p.2, p.1, sectionCell ⟨p.1, p.2⟩) ∈
      (toColouredSpread (K := fun i ↦ K i.castSucc) σ).points := by
  classical
  exact Finset.mem_image.2
    ⟨⟨(p.1, sectionCell ⟨p.1, p.2⟩), mem_toSpread.2 ⟨p.2, rfl⟩⟩, Finset.mem_attach _ _, rfl⟩

/-- A smooth extension of the centre of a point. -/
def pointCentre (p : HalfPoint σ) : (Fin (l + 1) → ℝ) → Fin k → ℝ :=
  p.1.smooth.choose

/-- The centre is smooth. -/
theorem contDiff_pointCentre (p : HalfPoint σ) : ContDiff ℝ ∞ (pointCentre p) :=
  p.1.smooth.choose_spec.1

/-- The centre is the point. -/
theorem pointCentre_apply (p : HalfPoint σ) (s : ExtSimplex l) :
    pointCentre p s.1 = p.1.toFun s :=
  p.1.smooth.choose_spec.2 s

variable (hm : HasMargins (K := fun i ↦ K i.castSucc) σ.I (toColouredSpread σ))

/-- A smooth extension of the radius of a point. -/
def pointRadius (p : HalfPoint σ) : (Fin (l + 1) → ℝ) → ℝ :=
  (hm.smooth _ (mk_mem_toColouredSpread p)).choose

/-- The radius is smooth. -/
theorem contDiff_pointRadius (p : HalfPoint σ) : ContDiff ℝ ∞ (pointRadius hm p) :=
  (hm.smooth _ (mk_mem_toColouredSpread p)).choose_spec.1

/-- The radius is that of the label. -/
theorem pointRadius_apply (p : HalfPoint σ) (s : ExtSimplex l) :
    pointRadius hm p s.1 = (sectionColour (K := fun i ↦ K i.castSucc) σ p.1 p.2 s).2 :=
  (hm.smooth _ (mk_mem_toColouredSpread p)).choose_spec.2 s

/-- The radius is positive. -/
theorem pointRadius_pos (p : HalfPoint σ) (s : ExtSimplex l) : 0 < pointRadius hm p s.1 := by
  rw [pointRadius_apply]
  exact hm.pos _ (mk_mem_toColouredSpread p) s

include hm in
/-- What is within the radius of a point avoids the intervals. -/
theorem avoid_point (p : HalfPoint σ) (s : ExtSimplex l) (i : Fin k)
    (j : Fin ((K i.castSucc).len + 1)) (x : ℝ)
    (hx : |x - pointCentre p s.1 i| ≤ pointRadius hm p s.1) :
    x < (σ.I i).a j s ∨ (σ.I i).b j s < x := by
  rw [pointCentre_apply, pointRadius_apply] at hx
  obtain ⟨ha, hb⟩ := hm.lt_wall _ (mk_mem_toColouredSpread p) s i j
  obtain ⟨h₁, h₂⟩ := abs_le.1 hx
  rcases DimensionZero.lt_or_lt p.2 i j s with h | h
  · rw [abs_of_neg (sub_neg.2 (show p.1.toFun s i < (σ.I i).a j s from h))] at ha
    exact Or.inl (by linarith)
  · rw [abs_of_pos (sub_pos.2 (show (σ.I i).b j s < p.1.toFun s i from h))] at hb
    exact Or.inr (by linarith)

variable (B : C(ExtSimplex l, Turn 0 k))
  (hB : ExtSimplex.IsSmooth fun s ↦ Generation.startVector (B s))

/-- The curves of a point. -/
def pointPiece (p : HalfPoint σ) : Generation.Curve k l :=
  halfPiece B hB (pointColour p) (pointCentre p) (contDiff_pointCentre p) (pointRadius hm p)
    (contDiff_pointRadius hm p) (pointRadius_pos hm p)

variable (J : IntSimplex (K (Fin.last k)).len l)
  (hJ : ∀ (s : ExtSimplex l) j, 0 < J.a j s ∨ J.b j s < 0)

/-- The intervals of the space and of the time. -/
abbrev halfIntervals : ∀ i, IntSimplex (K i).len l :=
  IntSimplex.snocFamily (K := fun i ↦ (K i).len) σ.I J

include hJ in
/-- The pieces are placed. -/
theorem isPlaced_pointPiece (p : HalfPoint σ) :
    (pointPiece hm B hB p).IsPlaced (halfIntervals (σ := σ) J) :=
  isPlaced_halfPiece B hB _ _ _ _
    (fun s i j x hx ↦ by simpa [halfIntervals] using avoid_point hm p s i (j.cast (by simp)) x hx)
    fun s j ↦ by simpa [halfIntervals] using hJ s (j.cast (by simp))

/-- The tangle of a point. -/
def pointTangle (p : HalfPoint σ) : TangSimplex 0 k 1 (fun i ↦ (K i).len) l :=
  (pointPiece hm B hB p).tangle (isPlaced_pointPiece hm B hB J hJ p)

/-- A piece lies in the ball of its point. -/
theorem sum_sq_pointTangle_le {p : HalfPoint σ} {x : Total 0 (k + 1) l}
    (hx : x ∈ (pointTangle hm B hB J hJ p).M) :
    ∑ i : Fin k, (x.2.1 i.castSucc - p.1.toFun x.2.2 i) ^ 2 ≤
      (sectionColour (K := fun i ↦ K i.castSucc) σ p.1 p.2 x.2.2).2 ^ 2 := by
  have h := sum_sq_halfPiece_le B hB (pointColour p) (contDiff_pointCentre p)
    (contDiff_pointRadius hm p) (pointRadius_pos hm p)
    ((pointPiece hm B hB p).coord (x.2.1, x.2.2.1)) x.2.2
  rw [pointRadius_apply, pointCentre_apply] at h
  rw [hx.2]
  exact h

include hm in
/-- A place within the radii of two points shows that they are one. -/
theorem eq_of_sum_sq_le {p q : HalfPoint σ} (s : ExtSimplex l) (y : Fin k → ℝ)
    (hp : ∑ i, (y i - p.1.toFun s i) ^ 2 ≤
      (sectionColour (K := fun i ↦ K i.castSucc) σ p.1 p.2 s).2 ^ 2)
    (hq : ∑ i, (y i - q.1.toFun s i) ^ 2 ≤
      (sectionColour (K := fun i ↦ K i.castSucc) σ q.1 q.2 s).2 ^ 2) : p = q := by
  by_contra hne
  have h := hm.add_lt _ (mk_mem_toColouredSpread p) _ (mk_mem_toColouredSpread q)
    (fun e ↦ hne (Subtype.ext (congrArg (fun z ↦ z.2.1) e))) s
  have hp₀ := (hm.pos _ (mk_mem_toColouredSpread p) s).le
  have hq₀ := (hm.pos _ (mk_mem_toColouredSpread q) s).le
  set a := fun i : Fin k ↦ y i - p.1.toFun s i with ha
  set b := fun i : Fin k ↦ y i - q.1.toFun s i with hb
  set rp := (sectionColour (K := fun i ↦ K i.castSucc) σ p.1 p.2 s).2
  set rq := (sectionColour (K := fun i ↦ K i.castSucc) σ q.1 q.2 s).2
  have hab : |∑ i, a i * b i| ≤ rp * rq := by
    refine abs_le_of_sq_le_sq ((Finset.sum_mul_sq_le_sq_mul_sq _ a b).trans ?_)
      (mul_nonneg hp₀ hq₀)
    rw [mul_pow]
    exact mul_le_mul hp hq (Finset.sum_nonneg fun i _ ↦ sq_nonneg _) (sq_nonneg _)
  refine h.not_ge (Real.sqrt_le_iff.2 ⟨add_nonneg hp₀ hq₀, ?_⟩)
  calc ∑ i : Fin k, (p.1.toFun s i - q.1.toFun s i) ^ 2
      = ∑ i, a i ^ 2 - 2 * ∑ i, a i * b i + ∑ i, b i ^ 2 := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ by simp only [ha, hb]; ring
    _ ≤ (rp + rq) ^ 2 := by nlinarith [neg_abs_le (∑ i, a i * b i)]

/-- **The pieces of different points are apart.** -/
theorem eq_of_mem_pointTangle {p q : HalfPoint σ} {x : Total 0 (k + 1) l}
    (hp : x ∈ (pointTangle hm B hB J hJ p).M) (hq : x ∈ (pointTangle hm B hB J hJ q).M) :
    p = q :=
  eq_of_sum_sq_le hm x.2.2 (fun i ↦ x.2.1 i.castSucc) (sum_sq_pointTangle_le hm B hB J hJ hp)
    (sum_sq_pointTangle_le hm B hB J hJ hq)

open Classical in
/-- **The curves of a configuration.** -/
def halfTangle : TangSimplex 0 k 1 (fun i ↦ (K i).len) l :=
  finUnion (I := halfIntervals (σ := σ) J) (s := (Finset.univ : Finset (HalfPoint σ)))
    (f := pointTangle hm B hB J hJ) (fun _ _ ↦ rfl)
    fun _ _ _ _ hne ↦ disjoint_left.2 fun _ hp hq ↦ hne (eq_of_mem_pointTangle hm B hB J hJ hp hq)

/-- The curves of a configuration are the union of those of its points. -/
theorem isUnion_halfTangle :
    IsTangUnion (halfIntervals (σ := σ) J) Finset.univ (pointTangle hm B hB J hJ)
      (halfTangle hm B hB J hJ) :=
  isTangUnion_finUnion _ _

/-- The points of the curves of a configuration. -/
theorem mem_halfTangle_iff {x : Total 0 (k + 1) l} :
    x ∈ (halfTangle hm B hB J hJ).M ↔ ∃ p, x ∈ (pointTangle hm B hB J hJ p).M := by
  simp [(isUnion_halfTangle hm B hB J hJ).2.1]

variable (sgn : C(ExtSimplex l, Bool))

/-- A point of the curves, in box coordinates. -/
abbrev boxPoint {N : Set (Total 0 (k + 1) l)} (q : points N) : Total 0 (k + 1) l :=
  (fun i ↦ q.1.1 (Sum.inl i), fun j ↦ q.1.1 (Sum.inr j), q.1.2)

/-- A point of the curves is on a piece. -/
theorem exists_owner (q : points (halfTangle hm B hB J hJ).M) :
    ∃ p, boxPoint q ∈ (pointTangle hm B hB J hJ p).M :=
  (mem_halfTangle_iff hm B hB J hJ).1 q.2

/-- The mark at a point of the curves: that of its piece. -/
def halfMark (q : points (halfTangle hm B hB J hJ).M) : Fin (k + 1) → ℝ :=
  let p := (exists_owner hm B hB J hJ q).choose
  pieceMark B hB (pointColour p) sgn (pointCentre p) (pointRadius hm p) (boxPoint q).2

/-- On a piece the mark is that of the piece. -/
theorem halfMark_eq {p : HalfPoint σ} (q : points (halfTangle hm B hB J hJ).M)
    (hq : boxPoint q ∈ (pointTangle hm B hB J hJ p).M) :
    halfMark hm B hB J hJ sgn q =
      pieceMark B hB (pointColour p) sgn (pointCentre p) (pointRadius hm p) (boxPoint q).2 := by
  obtain rfl := eq_of_mem_pointTangle hm B hB J hJ
    (exists_owner hm B hB J hJ q).choose_spec hq
  rfl

/-- The mark is continuous, being so on each of finitely many closed pieces. -/
theorem continuous_halfMark : Continuous (halfMark hm B hB J hJ sgn) := by
  have hbox : Continuous fun q : points (halfTangle hm B hB J hJ).M ↦
      ((boxPoint q).2.1, (boxPoint q).2.2) := Generation.continuous_pointPosition
  refine LocallyFinite.continuous
    (f := fun p : HalfPoint σ ↦ {q | boxPoint q ∈ (pointTangle hm B hB J hJ p).M})
    (locallyFinite_of_finite _) (eq_univ_of_forall fun q ↦ ?_) (fun p ↦ ?_) fun p ↦ ?_
  · obtain ⟨p, hp⟩ := exists_owner hm B hB J hJ q
    exact mem_iUnion.2 ⟨p, hp⟩
  · have e : {q : points (halfTangle hm B hB J hJ).M |
        boxPoint q ∈ (pointTangle hm B hB J hJ p).M} =
        {q | (boxPoint q).2.1 = (pointPiece hm B hB p).path
          ((pointPiece hm B hB p).coord ((boxPoint q).2.1, (boxPoint q).2.2.1),
            (boxPoint q).2.2.1)} := by
      ext q
      refine ⟨fun h ↦ h.2, fun h ↦ ⟨?_, h⟩⟩
      exact (isUnion_halfTangle hm B hB J hJ).1 ▸ (halfTangle hm B hB J hJ).subset_box _ q.2
    rw [e]
    have h₂ : Continuous fun q : points (halfTangle hm B hB J hJ).M ↦
        ((boxPoint q).2.1, (boxPoint q).2.2.1) :=
      hbox.fst.prodMk (continuous_subtype_val.comp hbox.snd)
    exact isClosed_eq hbox.fst ((pointPiece hm B hB p).smooth_path.continuous.comp
      (((pointPiece hm B hB p).continuous_coord.comp h₂).prodMk h₂.snd))
  · exact ((continuous_pieceMark B hB _ (contDiff_pointCentre p) (contDiff_pointRadius hm p)
      (pointRadius_pos hm p) sgn).comp hbox).continuousOn.congr fun q hq ↦
        halfMark_eq hm B hB J hJ sgn q hq

/-- **The marked curves of a configuration.** -/
def halfMember : MarkedSimplex (fun i ↦ (K i).len) l where
  toTangSimplex := halfTangle hm B hB J hJ
  mark := ⟨halfMark hm B hB J hJ sgn, continuous_halfMark hm B hB J hJ sgn⟩

/-- **The horizontal points are minima and marked maxima.** -/
theorem hasPoints_halfMember : (halfMember hm B hB J hJ sgn).HasPoints extremumPoint := by
  intro x hx hh
  obtain ⟨p, hp⟩ := (mem_halfTangle_iff hm B hB J hJ).1 hx
  have e : (halfMember hm B hB J hJ sgn).markAt hx =
      pieceMark B hB (pointColour p) sgn (pointCentre p) (pointRadius hm p) x.2 := by
    refine halfMark_eq hm B hB J hJ sgn
      ⟨(euclid 0 (k + 1) (x.1, x.2.1), x.2.2), euclid_mem_fibre hx⟩ ?_
    exact hp
  rw [e]
  exact extremumPoint_halfPiece (σ := (halfMember hm B hB J hJ sgn).toPBordSimplex) B hB _ _ _ _
    sgn (isPlaced_pointPiece hm B hB J hJ p)
    (fun y hy ↦ (mem_halfTangle_iff hm B hB J hJ).2 ⟨p, hy⟩) hp hh

end TangleGeneral.DimensionOne
