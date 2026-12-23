import Canon.TangleGeneral.DimensionOne.Proofs.BaseValues.EndLabels
import Canon.TangleGeneral.DimensionZero.Proofs.Sections
import Canon.Lemmas.Tangle.Higher.Configuration

/-!
# The two ends of an extremum as a labelled configuration

Over a smooth family of directions `u`, none zero and with coordinates at most one, the two ends
of an extremum are the points `u / 2` and `- u / 2` of the cell, labelled by their side and the
parameter through any map to a space of labels.  As a labelled configuration this is natural in
the parameters.

## Main definitions

* `TangleGeneral.DimensionOne.Directions k l`: the families of directions.
* `TangleGeneral.DimensionOne.endPair u c`: the two ends labelled through `c`.

## Main results

* `TangleGeneral.DimensionOne.endPair_spatial`: naturality in the parameters.
-/

open Set HigherBord HigherTangle
open TangleGeneral.DimensionZero (ExtCurve ofSections graphs)
open scoped ContDiff

attribute [local instance] RealGrassmannian.topology

noncomputable section

namespace TangleGeneral.DimensionOne

variable {k l m : ℕ}

/-- A smooth family of directions: nowhere zero, with coordinates at most one. -/
@[ext]
structure Directions (k l : ℕ) where
  /-- The direction. -/
  curve : ExtCurve (k + 0) l
  /-- It is nowhere zero. -/
  ne_zero : ∀ s, curve.toFun s ≠ 0
  /-- Its coordinates are at most one. -/
  abs_le : ∀ s i, |curve.toFun s i| ≤ 1

namespace Directions

/-- The directions over a map of vertices. -/
def spatial (u : Directions k l) (f : Fin (m + 1) → Fin (l + 1)) : Directions k m where
  curve := u.curve.spatial f
  ne_zero _ := u.ne_zero _
  abs_le _ := u.abs_le _

/-- The end on the side of the direction, or the other one. -/
def endCurve (u : Directions k l) (b : Bool) : ExtCurve (k + 0) l where
  toFun s := (if b then (1 / 2 : ℝ) else -(1 / 2)) • u.curve.toFun s
  smooth := by
    obtain ⟨G, hG, e⟩ := u.curve.smooth
    exact ⟨fun z ↦ (if b then (1 / 2 : ℝ) else -(1 / 2)) • G z, hG.const_smul _,
      fun s ↦ congrArg _ (e s)⟩

/-- The pairing of a point with the direction. -/
def side (u : Directions k l) (x : Fin (k + 0) → ℝ) (s : ExtSimplex l) : ℝ :=
  ∑ i, x i * u.curve.toFun s i

/-- The pairing of an end with the direction. -/
theorem side_endCurve_eq (u : Directions k l) (b : Bool) (s : ExtSimplex l) :
    u.side ((u.endCurve b).toFun s) s =
      (if b then (1 / 2 : ℝ) else -(1 / 2)) * u.side (u.curve.toFun s) s := by
  simp only [side, endCurve, Finset.mul_sum, Pi.smul_apply, smul_eq_mul, mul_assoc]

/-- A direction pairs positively with itself. -/
theorem side_self_pos (u : Directions k l) (s : ExtSimplex l) :
    0 < u.side (u.curve.toFun s) s :=
  lt_of_le_of_ne (Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _) fun e ↦
    u.ne_zero s (funext fun i ↦ mul_self_eq_zero.1
      ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ mul_self_nonneg _).1 e.symm i
        (Finset.mem_univ i)))

/-- An end lies on its side. -/
theorem side_endCurve (u : Directions k l) (b : Bool) (s : ExtSimplex l) :
    0 < u.side ((u.endCurve b).toFun s) s ↔ b = true := by
  have := u.side_self_pos s
  rw [side_endCurve_eq]
  cases b <;> simp [this.le, this]

/-- The coordinates of an end have absolute value less than one. -/
theorem abs_endCurve (u : Directions k l) (b : Bool) (s : ExtSimplex l) (i : Fin (k + 0)) :
    |(u.endCurve b).toFun s i| < 1 := by
  change |(if b then (1 / 2 : ℝ) else -(1 / 2)) * u.curve.toFun s i| < 1
  rw [abs_mul]
  have := u.abs_le s i
  cases b <;> norm_num <;> linarith

open scoped Classical in
/-- The two ends. -/
def ends (u : Directions k l) : Finset (ExtCurve (k + 0) l) :=
  {u.endCurve true, u.endCurve false}

/-- The members of the two ends. -/
theorem mem_ends {u : Directions k l} {p : ExtCurve (k + 0) l} :
    p ∈ u.ends ↔ ∃ b, p = u.endCurve b := by
  classical
  simp [ends, or_comm]

end Directions

/-- The configuration of the two ends, as a tangle of dimension zero. -/
def endTangle (u : Directions k l) : TangSimplex 0 k 0 (fun _ ↦ 1) l :=
  ofSections (T := u.ends) (fun _ ↦ standardIntervals 1 l)
    (fun p hp s i ↦ by
      obtain ⟨b, rfl⟩ := Directions.mem_ends.1 hp
      have h := abs_lt.1 (u.abs_endCurve b s i)
      constructor <;> simp [standardIntervals] <;> linarith)
    (fun p hp i j s ↦ by
      obtain ⟨b, rfl⟩ := Directions.mem_ends.1 hp
      have h := not_mem_standardIntervals j s (u.abs_endCurve b s i)
      rwa [not_and_or, not_le, not_le] at h)
    fun p hp q hq s e ↦ by
      obtain ⟨b, rfl⟩ := Directions.mem_ends.1 hp
      obtain ⟨b', rfl⟩ := Directions.mem_ends.1 hq
      have h := u.side_endCurve b s
      rw [e, u.side_endCurve b' s] at h
      rw [show b = b' by cases b <;> cases b' <;> simp_all]

/-- The pairing with the direction, on the points of the two ends. -/
def endSide (u : Directions k l) (q : Labels.points (endTangle u).M) : ℝ :=
  u.side (fun i ↦ q.1.1 (Sum.inr i)) q.1.2

/-- The pairing with the direction vanishes at no point of the two ends. -/
theorem endSide_ne_zero (u : Directions k l) (q : Labels.points (endTangle u).M) :
    endSide u q ≠ 0 := by
  obtain ⟨p, hp, e⟩ := q.2
  obtain ⟨b, rfl⟩ := Directions.mem_ends.1 hp
  have h : endSide u q = u.side ((u.endCurve b).toFun q.1.2) q.1.2 :=
    congrArg (fun x ↦ u.side x q.1.2) e
  rw [h, u.side_endCurve_eq]
  exact mul_ne_zero (by cases b <;> norm_num) (u.side_self_pos _).ne'

/-- The side of a point of the two ends, continuous in the point. -/
def endBool (u : Directions k l) : C(Labels.points (endTangle u).M, Bool) where
  toFun q := decide (0 < endSide u q)
  continuous_toFun := by
    have hc : Continuous (endSide u) := by
      unfold endSide Directions.side
      exact continuous_finsetSum _ fun i _ ↦
        ((PiLp.continuous_apply 2 _ _).comp (continuous_fst.comp continuous_subtype_val)).mul
          ((continuous_apply i).comp (u.curve.continuous.comp
            (continuous_snd.comp continuous_subtype_val)))
    refine continuous_discrete_rng.2 fun b ↦ ?_
    cases b
    · convert (isOpen_Iio (a := (0 : ℝ))).preimage hc using 1
      ext q
      simpa using (endSide_ne_zero u q).le_iff_lt
    · convert (isOpen_Ioi (a := (0 : ℝ))).preimage hc using 1
      ext q
      simp

/-- The side of a point of an end is the side of the end. -/
theorem endBool_eq (u : Directions k l) (q : Labels.points (endTangle u).M) {b : Bool}
    (h : (fun i ↦ q.1.1 (Sum.inr i)) = (u.endCurve b).toFun q.1.2) : endBool u q = b := by
  have e : endSide u q = u.side ((u.endCurve b).toFun q.1.2) q.1.2 :=
    congrArg (fun x ↦ u.side x q.1.2) h
  change decide (0 < endSide u q) = b
  rw [e, decide_eq_decide.2 (u.side_endCurve b q.1.2)]
  cases b <;> rfl

variable {P P' : Type} [TopologicalSpace P] [TopologicalSpace P']
  {a : C(P, RealGrassmannian (0 + k) (EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + 0))))}
  {a' : C(P', RealGrassmannian (0 + k) (EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + 0))))}

/-- In dimension zero all planes are the whole space. -/
theorem toSubmodule_eq_top
    (Q : RealGrassmannian (0 + k) (EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + 0)))) :
    Q.toSubmodule = ⊤ :=
  Submodule.eq_top_of_finrank_eq (Q.2.2.trans (by simp))

/-- **The two ends of an extremum, labelled through the sides and the parameters.** -/
def endPair (u : Directions k l) (c : C(ExtSimplex l × Bool, P)) :
    Labels.LabelledSimplex a (fun _ ↦ 1) l where
  toPBordSimplex := (endTangle u).toPBordSimplex
  isSubmanifold s := ((endTangle u).framing s).isSubmanifold
  label := c.comp ((ContinuousMap.mk (fun q : Labels.points (endTangle u).M ↦ q.1.2)
    (continuous_snd.comp continuous_subtype_val)).prodMk (endBool u))
  toSubmodule_label q :=
    ((toSubmodule_eq_top _).trans (toSubmodule_eq_top _).symm).trans
      (((endTangle u).framing q.1.2).map_zero ⟨q.1.1, q.2⟩)

/-- **Pullbacks of the two ends.** -/
theorem endPair_spatial (u : Directions k l) (c : C(ExtSimplex l × Bool, P))
    (f : Fin (m + 1) → Fin (l + 1)) :
    (endPair (a := a) u c).spatial f = endPair (u.spatial f)
      (c.comp ((ContinuousMap.mk (ExtSimplex.map f) (ExtSimplex.continuous_map f)).prodMap
        (ContinuousMap.id Bool))) := by
  refine Labels.LabelledSimplex.ext_label (PBordSimplex.ext rfl (Set.ext fun x ↦ ?_))
    fun q _ _ ↦ rfl
  change (∃ p ∈ u.ends, x.2.1 = p.toFun (ExtSimplex.map f x.2.2)) ↔
    ∃ p ∈ (u.spatial f).ends, x.2.1 = p.toFun x.2.2
  simp only [Directions.mem_ends]
  exact ⟨fun ⟨_, ⟨b, rfl⟩, h⟩ ↦ ⟨_, ⟨b, rfl⟩, h⟩, fun ⟨_, ⟨b, rfl⟩, h⟩ ↦ ⟨_, ⟨b, rfl⟩, h⟩⟩

end TangleGeneral.DimensionOne
