import Canon.Other.Proofs.Lemmas.Skein.Reduced.Basic
import Canon.Other.Proofs.Lemmas.Skein.Stated.HalfPlane
import Canon.Other.Proofs.Lemmas.Skein.Stated.Insertion
import Canon.Other.Proofs.Lemmas.Skein.TangleGeneralPosition.BoundaryChart
import Canon.Other.Proofs.Lemmas.Skein.Stated.TangleOpens

/-!
# Corner arcs exist

At a marked boundary point there is a positive half plane chart that holds no other marked point,
and in it the rising half circle is, with any two signs, a corner arc. The tangles of the four
signings share their arc.

## Main results

* `Canon.Skein.exists_isCornerChart`
* `Canon.Skein.IsCornerChart.isCornerArc`
-/

noncomputable section

open Set Real
open scoped Manifold ContDiff

namespace Canon.Skein

/-- The half circle about the origin with height rising from `1/4` at `(0,-1/2)` to `3/4` at
`(0,1/2)`, vertically framed. -/
def cornerBand (t : ℝ) : FramedPoint (EuclideanHalfSpace 2) :=
  verticalPoint (sin (π * t) / 2) (-cos (π * t) / 2) (1 / 2 - cos (π * t) / 4) 1

lemma isTangleBand_cornerBand :
    IsTangleBand (fun i : Fin 0 => i.elim0) (fun _ : Fin 1 => cornerBand) := by
  have hx : ∀ t, HasDerivAt (fun t => sin (π * t) / 2) (cos (π * t) * π / 2) t := fun t => by
    simpa using (((hasDerivAt_id t).const_mul π).sin).div_const 2
  have hy : ∀ t, HasDerivAt (fun t => -cos (π * t) / 2) (sin (π * t) * π / 2) t := fun t => by
    simpa using ((((hasDerivAt_id t).const_mul π).cos).neg).div_const 2
  refine isTangleBand_single one_pos (by fun_prop) (by fun_prop) (by fun_prop) (by simp)
    (by simp) (fun t ht => ?_) (fun t _ => ?_) (by norm_num) ?_ ?_ (fun t _ => ?_)
    (fun s hs t ht _ hcos _ => ?_)
  · exact div_pos (sin_pos_of_pos_of_lt_pi (mul_pos pi_pos ht.1) (by nlinarith [ht.2, pi_pos]))
      two_pos
  · constructor <;> nlinarith [cos_le_one (π * t), neg_one_le_cos (π * t)]
  · rw [(hx 0).deriv]
    simp [pi_ne_zero]
  · rw [(hx 1).deriv]
    simp [pi_ne_zero]
  · rw [(hx t).deriv, (hy t).deriv]
    by_contra h
    push Not at h
    have h1 : cos (π * t) = 0 := by simpa [pi_ne_zero] using h.1
    have h2 : sin (π * t) = 0 := by simpa [pi_ne_zero] using h.2
    nlinarith [sin_sq_add_cos_sq (π * t)]
  · exact mul_left_cancel₀ pi_ne_zero (injOn_cos
      ⟨by nlinarith [hs.1, pi_pos], by nlinarith [hs.2, pi_pos]⟩
      ⟨by nlinarith [ht.1, pi_pos], by nlinarith [ht.2, pi_pos]⟩ (by linarith))

lemma vector_cornerBand (t : ℝ) :
    (cornerBand t).vector = ((0 : EuclideanSpace ℝ (Fin 2)), (1 : ℝ)) := rfl

/-- The points of the half circle are those of the corner model. -/
lemma image_cornerBand {X : Type*} (f : EuclideanHalfSpace 2 → ℝ → X) :
    (fun t => f (cornerBand t).proj.1 (cornerBand t).proj.2) '' Icc 0 1 =
      (fun q => f (halfPlanePoint q) (q 2)) '' cornerModel := by
  have hhp : ∀ q : EuclideanSpace ℝ (Fin 3), halfPlanePoint q = halfPlanePoint !₂[q 0, q 1, 0] :=
    fun q => Subtype.ext (by simp [halfPlanePoint])
  ext x
  constructor
  · rintro ⟨t, ht, rfl⟩
    refine ⟨!₂[sin (π * t) / 2, -cos (π * t) / 2, 1 / 2 - cos (π * t) / 4], ⟨?_, ?_, ?_⟩, ?_⟩
    · simpa using div_nonneg (sin_nonneg_of_nonneg_of_le_pi (mul_nonneg pi_pos.le ht.1)
        (by nlinarith [ht.2, pi_pos])) zero_le_two
    · simp
      linear_combination (sin_sq_add_cos_sq (π * t)) / 4
    · simp
      ring
    · show f _ _ = f _ _
      rw [hhp]
      simp [cornerBand, verticalPoint]
  · rintro ⟨q, ⟨h0, hc, hz⟩, rfl⟩
    have hq : -2 * q 1 ∈ Icc (-1 : ℝ) 1 := by
      constructor <;> nlinarith [sq_nonneg (q 0)]
    have e : π * (arccos (-2 * q 1) / π) = arccos (-2 * q 1) := by field_simp
    refine ⟨arccos (-2 * q 1) / π, ⟨div_nonneg (arccos_nonneg _) pi_pos.le,
      (div_le_one pi_pos).2 (arccos_le_pi _)⟩, ?_⟩
    have hsin : sin (arccos (-2 * q 1)) = 2 * q 0 := by
      rw [sin_arccos, show 1 - (-2 * q 1) ^ 2 = (2 * q 0) ^ 2 by linear_combination (-4) * hc,
        sqrt_sq (by linarith)]
    show f _ _ = f _ _
    rw [hhp q]
    simp only [cornerBand, verticalPoint, e, hsin, cos_arccos hq.1 hq.2, hz]
    congr 2
    · congr 1
      ext i
      fin_cases i <;> simp
    · ring

variable {S : MarkedSurface}

/-- A positive half plane chart about a marked point that holds no other marked point. -/
structure IsCornerChart (S : MarkedSurface) (p : S.carrier)
    (ψ : EuclideanHalfSpace 2 → S.carrier) : Prop where
  mem : p ∈ S.marked
  chart : IsPositiveHalfPlaneChart S.orientation ψ
  origin : ψ (halfPlanePoint 0) = p
  isolated : ∀ x, ψ x ∈ S.marked → ψ x = p

/-- At every marked boundary point there is a corner chart. -/
theorem exists_isCornerChart {p : S.carrier} (hp : p ∈ S.marked) (hb : p ∈ S.boundary) :
    ∃ ψ, IsCornerChart S p ψ := by
  have hW : ((S.marked : Set S.carrier) \ {p})ᶜ ∈ nhds p :=
    (S.marked.finite_toSet.sdiff.isClosed.isOpen_compl).mem_nhds fun h => h.2 rfl
  obtain ⟨ψ, hψ, h0, hmem⟩ :=
    exists_isPositiveHalfPlaneChart (o := S.orientation) (F := S.carrier) hb hW
  exact ⟨ψ, hp, hψ, h0, fun x hx => by_contra fun h => hmem x ⟨hx, h⟩⟩

namespace IsCornerChart

variable {p : S.carrier} {ψ : EuclideanHalfSpace 2 → S.carrier} (hψ : IsCornerChart S p ψ)

include hψ in
lemma isFreeColumn :
    IsFreeColumn S.orientation ψ (1 / 2) (1 / 2) (StatedTangle.empty S.carrier) := by
  refine ⟨hψ.chart, by norm_num, by norm_num, by norm_num, fun q z _ h => ?_, fun k hk => ?_⟩
  · simp [StatedTangle.empty, Tangle.empty, Tangle.image, Tangle.support] at h
  · simp [StatedTangle.empty, Tangle.empty, Tangle.support] at hk

include hψ in
lemma isTangleBand_cornerArc :
    IsTangleBand (fun i : Fin 0 => i.elim0)
      (fun _ : Fin 1 => fun t => insertPoint ψ (1 / 2) (1 / 2) (cornerBand t)) := by
  have h := hψ.isFreeColumn.isTangleBand_insertPoint isTangleBand_cornerBand
  refine Eq.mp ?_ h
  congr 1
  exact funext fun i => i.elim0

include hψ in
lemma cornerArc_mem_punctured {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (insertPoint ψ (1 / 2) (1 / 2) (cornerBand t)).proj.1 ∈ S.punctured := by
  intro h
  have e : ψ (cornerBand t).proj.1 = ψ (halfPlanePoint 0) :=
    (hψ.isolated _ h).trans hψ.origin.symm
  have e' := congrArg Subtype.val (hψ.chart.1.injective e)
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) e'
  have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) e'
  simp [cornerBand, verticalPoint, halfPlanePoint] at h0 h1
  nlinarith [sin_sq_add_cos_sq (π * t), sin_nonneg_of_nonneg_of_le_pi
    (mul_nonneg pi_pos.le ht.1) (by nlinarith [ht.2, pi_pos] : π * t ≤ π)]

/-- The rising half circle of a corner chart with sign `ε` at its lower end, on the edge after the
marked point, and `ε'` at its higher end, on the edge before it. -/
@[reducible] def cornerArc (ε ε' : ℤˣ) : StatedTangle S.punctured :=
  ⟨Tangle.restrictOpens S.punctured ⟨0, 1, _, _, hψ.isTangleBand_cornerArc⟩ (fun i => i.elim0)
    (fun _ _ ht => hψ.cornerArc_mem_punctured ht), fun q => cond q.2 ε' ε⟩

lemma val_endPoint_cornerArc (ε ε' : ℤˣ) (q : (hψ.cornerArc ε ε').End) :
    ((((hψ.cornerArc ε ε').endPoint q).proj.1 : S.carrier),
      ((hψ.cornerArc ε ε').endPoint q).proj.2) =
      (ψ (halfPlanePoint !₂[0, cond q.2 (1 / 2) (-(1 / 2)), 0]), cond q.2 (3 / 4) (1 / 4)) := by
  obtain ⟨i, b⟩ := q
  cases b <;>
    simp [Tangle.endPoint, FramedPoint.restrictOpens, insertPoint, insertMap, cornerBand,
      verticalPoint, endTime, neg_div, tangentMap] <;> norm_num

/-- The framed points of the rising half circle are those of the corner model. -/
lemma image_support_cornerArc (ε ε' : ℤˣ) :
    framedPointInSurface S '' (hψ.cornerArc ε ε').support =
      (fun q => ((ψ (halfPlanePoint q), q 2), ((0 : EuclideanSpace ℝ (Fin 2)), (1 : ℝ)))) ''
        cornerModel := by
  rw [← image_cornerBand (fun x z => (((ψ x, z)),
    ((0 : EuclideanSpace ℝ (Fin 2)), (1 : ℝ))))]
  have hs : (hψ.cornerArc ε ε').support =
      (hψ.cornerArc ε ε').arc 0 '' Icc 0 1 := by
    have he : ∀ f : Fin 1 → Set (FramedPoint S.punctured), ⋃ i, f i = f 0 := fun f =>
      Set.ext fun x => by simp [mem_iUnion, Fin.exists_fin_one]
    simp only [Tangle.support]
    rw [show (⋃ i : Fin 0, range ((hψ.cornerArc ε ε').loop i)) = ∅ from
      iUnion_of_empty _, empty_union]
    exact he fun i => (hψ.cornerArc ε ε').arc i '' Icc 0 1
  rw [hs, image_image]
  refine image_congr fun t ht => ?_
  simp only [projIcc_of_mem _ ht]
  refine Prod.ext ?_ ?_
  · simp [framedPointInSurface, FramedPoint.restrictOpens, insertPoint, insertMap, tangentMap]
  · show (insertPoint ψ (1 / 2) (1 / 2) (cornerBand t)).vector = _
    rw [hψ.isFreeColumn.vector_insertPoint, vector_cornerBand]
    exact Prod.ext (map_zero _) (by norm_num)

/-- The signed ends of the rising half circle. -/
lemma image_statedEnds_cornerArc (ε ε' : ℤˣ) :
    (fun e : (S.punctured × ℝ) × ℤˣ => (((e.1.1 : S.carrier), e.1.2), e.2)) ''
        (hψ.cornerArc ε ε').statedEnds =
      {((ψ (halfPlanePoint !₂[0, -(1 / 2), 0]), 1 / 4), ε),
        ((ψ (halfPlanePoint !₂[0, 1 / 2, 0]), 3 / 4), ε')} := by
  ext x
  constructor
  · rintro ⟨_, ⟨⟨i, b⟩, rfl⟩, rfl⟩
    have := hψ.val_endPoint_cornerArc ε ε' (i, b)
    cases b
    · exact .inl (Prod.ext this rfl)
    · exact .inr (Prod.ext this rfl)
  · rintro (rfl | rfl)
    · exact ⟨_, ⟨((0 : Fin 1), false), rfl⟩,
        Prod.ext (hψ.val_endPoint_cornerArc ε ε' (0, false)) rfl⟩
    · exact ⟨_, ⟨((0 : Fin 1), true), rfl⟩,
        Prod.ext (hψ.val_endPoint_cornerArc ε ε' (0, true)) rfl⟩

/-- In a corner chart the rising half circle is a corner arc. -/
theorem isCornerArc (ε ε' : ℤˣ) : IsCornerArc S p ε ε' (hψ.cornerArc ε ε') :=
  ⟨hψ.mem, ψ, hψ.chart, hψ.origin, hψ.isolated, hψ.image_support_cornerArc ε ε',
    hψ.image_statedEnds_cornerArc ε ε'⟩

end IsCornerChart

end Canon.Skein
