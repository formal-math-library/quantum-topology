import Canon.Other.Proofs.Lemmas.Skein.Splitting.EdgeSwap
import Canon.Other.Proofs.Lemmas.Skein.Stated.HalfPlaneModels
import Canon.Other.Proofs.Lemmas.Skein.StatedSpanning.TrivialArcIsotopy

/-!
# The value of an upright arc over a half plane chart

An upright arc over a half plane chart, or in a free column, has the value of the small arc with
its signs if its higher end is the later one on the edge, and `-A³` times this value, `A = u²`,
otherwise. For the second case two strands in an outlet are closed up to the U-shaped arc: the
crossing leaves that arc with the other order of heights and the turnback closed up to a circle,
whose value follows from the exchange of signs at the edge.

## Main results

* `Canon.Skein.IsFreeColumn.mk_insert_uprightArc`
* `Canon.Skein.StatedSkeinAlgebra.mk_uprightArc`
-/

noncomputable section

open Set Function Real Topology
open scoped Manifold ContDiff Topology

namespace Canon.Skein

open Splitting (Outlet edgeEnds)
open Bigon (coordSet risingChords edgeChords)
open BigonSkeinAlgebra (capValue)

/-- Across the edge along the U-shaped arc. -/
private def uX (t : ℝ) : ℝ := arcX (arcAngle t)

/-- Along the edge on the U-shaped arc. -/
private def uY (t : ℝ) : ℝ := turnY (arcAngle t)

/-- Heights on the U-shaped arc that rise with the position. -/
private def risingHeight (t : ℝ) : ℝ := 1 / 2 + uY t / 4

/-- Heights on the U-shaped arc that fall with the position near the edge and rise beyond. -/
private def turningHeight (t : ℝ) : ℝ := 1 / 2 - uY t / 4 + Bigon.lateRamp (uX t) * (uY t / 2)

private lemma contDiff_uX : ContDiff ℝ ∞ uX :=
  contDiff_arcX.comp (contDiff_const.add (contDiff_const.mul contDiff_id))

private lemma contDiff_uY : ContDiff ℝ ∞ uY :=
  contDiff_turnY.comp (contDiff_const.add (contDiff_const.mul contDiff_id))

private lemma uX_nonneg {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : 0 ≤ uX t :=
  arcX_nonneg (arcAngle_mem ht).1 (arcAngle_mem ht).2

private lemma uY_ends : uY 0 = 1 / 4 ∧ uY 1 = -(1 / 4) :=
  ⟨by rw [uY, arcAngle_zero, turnY_start], by rw [uY, arcAngle_one, turnY_end]⟩

private lemma uX_ends : uX 0 = 0 ∧ uX 1 = 0 :=
  ⟨by rw [uX, arcAngle_zero, arcX_start], by rw [uX, arcAngle_one, arcX_end]⟩

private lemma abs_uY_le (t : ℝ) : |uY t| ≤ 1 / 4 := abs_turnWidth_le _

/-- The U-shaped arc with any heights and length is a tangle. -/
private lemma isTangleBand_uArc {z : ℝ → ℝ} (hz : ContDiff ℝ ∞ z)
    (hh : ∀ t ∈ Icc (0 : ℝ) 1, z t ∈ Ioo (0 : ℝ) 1) (hne : z 0 ≠ z 1) :
    IsTangleBand (fun i : Fin 0 => i.elim0)
      (fun _ : Fin 1 => fun t => verticalPoint (uX t) (uY t) (z t) (1 / 4)) := by
  have hu := isTangleBand_uBand
  have hd := fun t => (contDiff_uX.differentiable (by simp) t).hasDerivAt
  have vel : ∀ t ∈ Icc (0 : ℝ) 1, (arcVelocity (fun u => (uBand u).proj) t).1 =
      !₂[deriv uX t, deriv uY t] := fun t ht =>
    congrArg Prod.fst (arcVelocity_halfPlane (x := uX) (y := uY) (z := fun u => 1 / 2 - uY u / 2)
      ht (fun _ h => uX_nonneg h) (hd t) (contDiff_uY.differentiable (by simp) t).hasDerivAt
      ((contDiff_const.sub (contDiff_uY.div_const 2)).differentiable (by simp) t).hasDerivAt
      (1 / 2))
  refine isTangleBand_single (by norm_num) contDiff_uX contDiff_uY hz uX_ends.1 uX_ends.2
    (fun t ht => ?_) hh hne ?_ ?_ (fun t ht => ?_) (fun s hs t ht hx hy _ => ?_)
  · have h := (isInteriorPoint_halfPlane _).1 (hu.arc_interior 0 t ht)
    have e : (uBand t).proj.1.1 = !₂[uX t, uY t] :=
      val_halfPlanePoint (by simpa [uX] using uX_nonneg (Ioo_subset_Icc_self ht))
    rw [e] at h
    simpa using h
  · have h := hu.transverse 0 false
    rw [vel _ (endTime_mem false)] at h
    simpa [endTime] using h
  · have h := hu.transverse 0 true
    rw [vel _ (endTime_mem true)] at h
    simpa [endTime] using h
  · have h := fst_ne_zero_of_linearIndependent (c := 1 / 2) (by norm_num) (hu.independent 0 t ht)
    rw [vel t ht] at h
    by_contra hn
    push Not at hn
    exact h (PiLp.ext fun i => by fin_cases i <;> simp [hn.1, hn.2])
  · refine (hu.injective 0 0 s hs t ht ?_).2
    show (uBand s).proj = (uBand t).proj
    rw [uBand, uBand]
    simp only [uX, uY] at hx hy
    rw [hx, hy]

private lemma contDiff_risingHeight : ContDiff ℝ ∞ risingHeight :=
  contDiff_const.add (contDiff_uY.div_const 4)

private lemma contDiff_turningHeight : ContDiff ℝ ∞ turningHeight :=
  (contDiff_const.sub (contDiff_uY.div_const 4)).add
    (((Real.smoothTransition.contDiff.comp
      ((contDiff_const.mul contDiff_id).sub contDiff_const)).comp contDiff_uX).mul
        (contDiff_uY.div_const 2))

private lemma risingHeight_mem (t : ℝ) : risingHeight t ∈ Ioo (0 : ℝ) 1 := by
  have := abs_le.1 (abs_uY_le t)
  constructor <;> rw [risingHeight] <;> linarith

private lemma turningHeight_mem (t : ℝ) : turningHeight t ∈ Ioo (0 : ℝ) 1 := by
  have hy := abs_le.1 (abs_uY_le t)
  have h0 : 0 ≤ Bigon.lateRamp (uX t) := Real.smoothTransition.nonneg _
  have h1 : Bigon.lateRamp (uX t) ≤ 1 := Real.smoothTransition.le_one _
  constructor <;> rw [turningHeight] <;> nlinarith

private lemma turningHeight_ends : turningHeight 0 = 7 / 16 ∧ turningHeight 1 = 9 / 16 := by
  norm_num [turningHeight, uY_ends.1, uY_ends.2, uX_ends.1, uX_ends.2,
    Bigon.isProfile_lateRamp.zero]

private lemma turningHeight_of_one_le {t : ℝ} (h : 1 ≤ uX t) :
    turningHeight t = risingHeight t := by
  rw [turningHeight, risingHeight, Bigon.lateRamp,
    Real.smoothTransition.one_of_one_le (by linarith)]
  ring

/-- Short of distance one the U-shaped arc consists of two straight strands. -/
private lemma abs_uY_of_lt {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (h : uX t < 1) :
    |uY t| = 1 / 4 := by
  obtain ⟨p, hp, e⟩ : uBand t ∈ _ := image_uBand ▸ mem_image_of_mem uBand ht
  have e' := congrArg (fun k : FramedPoint (EuclideanHalfSpace 2) => k.proj.1.1) e
  have h0 : 0 ≤ p 0 := by
    rcases hp with ⟨-, hp⟩ | ⟨-, hp, -⟩
    exacts [zero_le_one.trans hp, hp]
  simp only [halfColumnPoint, uBand, verticalPoint] at e'
  rw [val_halfPlanePoint (by simpa using h0),
    val_halfPlanePoint (by simpa [uX] using uX_nonneg ht)] at e'
  have e0 : p 0 = uX t := by
    simpa [uX] using congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) e'
  have e1 : p 1 = uY t := by
    simpa [uY] using congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) e'
  rcases hp with ⟨-, hp⟩ | ⟨⟨hp, -⟩, -⟩
  · exact absurd (e0 ▸ hp : 1 ≤ uX t) (not_le.2 h)
  · rw [← e1, ← Real.sqrt_sq_eq_abs, hp, show (1 : ℝ) / 16 = (1 / 4) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]

/-- Both straight strands reach out to distance one. -/
private lemma exists_uX_eq {s y : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (hy : |y| = 1 / 4) :
    ∃ t ∈ Icc (0 : ℝ) 1, uX t = s ∧ uY t = y := by
  have hp : (!₂[s, y, -y] : EuclideanSpace ℝ (Fin 3)) ∈
      turnbackModel ∩ {p | 1 ≤ p 0} ∪ strandsModel ∩ halfBox := by
    rcases hs.2.eq_or_lt with rfl | hs1
    · refine .inl ⟨?_, by simp⟩
      rcases eq_or_eq_neg_of_abs_eq hy with rfl | rfl
      · exact ⟨π / 2, by simp, by simp [turnWidth_of_ge], by simp⟩
      · exact ⟨-(π / 2), by simp, by simp [turnWidth_of_le], by simp⟩
    · refine .inr ⟨⟨?_, by simp⟩, by simpa using hs.1, fun i => ?_⟩
      · simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
        rw [← sq_abs, hy]; norm_num
      · fin_cases i <;> simp [abs_of_nonneg hs.1, hy, hs1] <;> norm_num
  obtain ⟨t, ht, e⟩ : halfColumnPoint !₂[s, y, -y] ∈ uBand '' Icc 0 1 :=
    image_uBand ▸ mem_image_of_mem halfColumnPoint hp
  rw [halfColumnPoint_mk] at e
  have e' := congrArg (fun k : FramedPoint (EuclideanHalfSpace 2) => k.proj.1.1) e
  simp only [uBand, verticalPoint] at e'
  rw [val_halfPlanePoint (by simpa [uX] using uX_nonneg ht),
    val_halfPlanePoint (by simpa using hs.1)] at e'
  exact ⟨t, ht, by simpa [uX] using congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) e',
    by simpa [uY] using congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) e'⟩

/-- The U-shaped arc with rising heights and signs `h` at the higher end and `l` at the lower. -/
private def risingStated (h l : ℤˣ) : StatedTangle (EuclideanHalfSpace 2) :=
  edgeArc _ (isTangleBand_uArc contDiff_risingHeight (fun t _ => risingHeight_mem t)
    (by norm_num [risingHeight, uY_ends.1, uY_ends.2])) h l

/-- The U-shaped arc with heights that fall near the edge and signs `h` at the higher end and `l`
at the lower. -/
private def turningStated (h l : ℤˣ) : StatedTangle (EuclideanHalfSpace 2) :=
  edgeArc _ (isTangleBand_uArc contDiff_turningHeight (fun t _ => turningHeight_mem t)
    (by norm_num [turningHeight_ends.1, turningHeight_ends.2])) l h

private lemma isUprightArc_uArc {z : ℝ → ℝ}
    (hb : IsTangleBand (fun i : Fin 0 => i.elim0)
      fun _ : Fin 1 => fun t => verticalPoint (uX t) (uY t) (z t) (1 / 4)) (a b : ℤˣ) :
    (edgeArc _ hb a b).toTangle.IsUprightArc := by
  refine ⟨rfl, rfl, fun _ t _ => ⟨1 / 4, by norm_num, rfl⟩, fun _ s hs t ht e => ?_⟩
  obtain ⟨e0, e1⟩ := halfPlanePoint_inj (by simpa [uX] using uX_nonneg hs)
    (by simpa [uX] using uX_nonneg ht) e
  refine (isTangleBand_uBand.injective 0 0 s hs t ht ?_).2
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at e0 e1
  show (uBand s).proj = (uBand t).proj
  rw [uBand, uBand, ← uX, ← uY, ← uX, ← uY, e0, e1]

private lemma isUprightArc_capStated (a b : ℤˣ) :
    (capStated a b).toTangle.IsUprightArc := by
  refine ⟨rfl, rfl, fun _ t _ => ⟨1 / 2, by norm_num, rfl⟩, fun _ s hs t ht e => ?_⟩
  have hx : ∀ u ∈ Icc (0 : ℝ) 1, 0 ≤ sin (π * u) / 2 := fun u hu =>
    div_nonneg (sin_nonneg_of_nonneg_of_le_pi (mul_nonneg pi_pos.le hu.1)
      (by nlinarith [pi_pos, hu.2])) two_pos.le
  obtain ⟨-, e1⟩ := halfPlanePoint_inj (by simpa using hx s hs) (by simpa using hx t ht) e
  simp only [Matrix.cons_val_one, Matrix.cons_val_zero] at e1
  exact mul_left_cancel₀ pi_pos.ne' (injOn_cos
    ⟨by nlinarith [pi_pos, hs.1], by nlinarith [pi_pos, hs.2]⟩
    ⟨by nlinarith [pi_pos, ht.1], by nlinarith [pi_pos, ht.2]⟩ (by linarith))

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F] [T2Space F] {o : ManifoldOrientation (𝓡∂ 2) F}
  {f : EuclideanHalfSpace 2 → F} {c r : ℝ} {β : StatedTangle F} {R : Type*} [CommRing R] {u : Rˣ}

open StatedSkeinAlgebra (mk_congr mk_capExtension_capValue)

namespace IsFreeColumn

/-- The model cap in a column adds the value of a small arc with its signs. -/
lemma mk_insert_capStated (h : IsFreeColumn o f c r β) (a b : ℤˣ) :
    StatedSkeinAlgebra.mk o u (h.insert (capStated a b)) =
      (capValue u a b : R) • StatedSkeinAlgebra.mk o u β := by
  have hA := h.agreesInColumn_insert (cap_agrees a b)
  refine mk_capExtension_capValue
    ⟨f, 2 * r * (1 / 2) + (c - r), 2 * r * (1 / 2), h.chart, ?_, ?_, ?_⟩
  · have hK : IsColumn (id ∘ halfPlanePoint) halfBox (1 / 2) (1 / 2)
        (∅ : Set (FramedPoint (EuclideanHalfSpace 2))) :=
      ⟨by norm_num, by norm_num, by norm_num, by simp⟩
    simpa [← comp_assoc] using h.isColumn_insert hK fun p hp => hp.2 2
  · rw [show 2 * r * (1 / 2) + (c - r) = c by ring, show 2 * r * (1 / 2) = r by ring]
    exact h.gap
  · simpa [← comp_assoc] using hA

/-- The outlet over a free column that the U-shaped arc leaves open short of distance one. -/
private def uOutlet (h : IsFreeColumn o f c r β) : Outlet o where
  chart := f
  center := c
  size := 2 * r
  positive := h.chart
  size_pos := by linarith [h.pos]
  bottom := by linarith [h.low]
  top := by linarith [h.high]
  rest := β.support ∪
    insertPoint f c r ''
      ((fun t => verticalPoint (uX t) (uY t) (risingHeight t) (1 / 4)) ''
        {t ∈ Icc (0 : ℝ) 1 | 1 ≤ uX t})
  restEnds := β.statedEnds
  avoids := by
    rintro k (hk | ⟨_, ⟨t, ⟨ht, h1⟩, rfl⟩, rfl⟩) ⟨q, ⟨hq1, hq2⟩, e⟩
    · exact h.free _ _ ⟨by dsimp only [Splitting.Slot.height]; nlinarith [h.pos, hq2.1],
      by dsimp only [Splitting.Slot.height]; nlinarith [h.pos, hq2.2]⟩ ⟨k, hk, e.symm⟩
    · have e' := h.chart.1.injective (congrArg Prod.fst e)
      obtain ⟨e0, -⟩ := planeCoords_inj hq1.1 (uX_nonneg ht) e'
      linarith [hq1.2]
  avoids_ends := by
    rintro _ ⟨p, rfl⟩ ⟨q, ⟨hq1, hq2⟩, e⟩
    exact h.free _ _ ⟨by dsimp only [Splitting.Slot.height]; nlinarith [h.pos, hq2.1],
      by dsimp only [Splitting.Slot.height]; nlinarith [h.pos, hq2.2]⟩
      ⟨β.endPoint p, mem_union_right _ (mem_iUnion.2 ⟨p.1, _, endTime_mem p.2, rfl⟩), e.symm⟩
  gap := by
    have e : f (planeCoords 0 0) = f (halfPlanePoint 0) :=
      congrArg f (Subtype.ext (PiLp.ext fun i => by
        fin_cases i <;> simp [planeCoords, halfPlanePoint]))
    intro k hk hs
    rcases hk with hk | ⟨_, ⟨t, ⟨ht, h1⟩, rfl⟩, rfl⟩
    · intro hm
      refine h.gap k hk ?_ ⟨?_, ?_⟩
      · rw [← e]; exact hs
      · linarith [hm.1, h.pos]
      · linarith [hm.2, h.pos]
    · refine absurd (connectedComponentIn_subset _ _ hs) ?_
      refine (𝓡∂ 2).disjoint_interior_boundary.notMem_of_mem_left (h.chart.isInteriorPoint ?_)
      rw [isInteriorPoint_halfPlane]
      show 0 < (halfPlanePoint !₂[uX t, uY t, 0]).1 0
      rw [val_halfPlanePoint (by simpa [uX] using uX_nonneg ht)]
      simpa using lt_of_lt_of_le one_pos h1

omit [T2Space F] in
private lemma frame_uOutlet (h : IsFreeColumn o f c r β) (x y z : ℝ) :
    (uOutlet h).frame (x, y, z) = insertPoint f c r (verticalPoint x y z (1 / 4)) := by
  refine framedPoint_ext ?_ ?_
  · rw [proj_insertPoint]
    refine Prod.ext rfl ?_
    show c + 2 * r * (z - 1 / 2) = 2 * r * z + (c - r)
    ring
  · rw [h.vector_insertPoint]
    refine Prod.ext (map_zero _).symm ?_
    show 2 * r / 4 = 2 * r * (1 / 4)
    ring

omit [T2Space F] in
private lemma point_uOutlet (h : IsFreeColumn o f c r β) (x y z : ℝ) :
    (uOutlet h).point (x, y, z) = insertMap f c r (verticalPoint x y z (1 / 4)).proj := by
  rw [← Splitting.Slot.proj_frame, frame_uOutlet, proj_insertPoint]

omit [T2Space F] in
/-- A U-shaped arc whose heights rise beyond distance one fills the outlet with its two strands. -/
private lemma isFilled_uArc (h : IsFreeColumn o f c r β) {z : ℝ → ℝ}
    (hb : IsTangleBand (fun i : Fin 0 => i.elim0)
      fun _ : Fin 1 => fun t => verticalPoint (uX t) (uY t) (z t) (1 / 4))
    {arc : Fin 2 → Bigon.StripCurve} {g : ℝ → ℝ → ℝ}
    (harc : ∀ i t, (arc i).coord t = (t, ![-(1 / 4), 1 / 4] i, g (![-(1 / 4), 1 / 4] i) t))
    (hg : ∀ t ∈ Icc (0 : ℝ) 1, uX t < 1 → z t = g (uY t) (uX t))
    (hg' : ∀ t ∈ Icc (0 : ℝ) 1, 1 ≤ uX t → z t = risingHeight t)
    (hg1 : ∀ t ∈ Icc (0 : ℝ) 1, uX t = 1 → z t = g (uY t) 1) (a b μ μ' : ℤˣ) :
    (uOutlet h).IsFilled (fun i : Fin 0 => i.elim0) arc ![b, a] ![μ, μ']
      (h.insert (edgeArc _ hb a b)) := by
  have hγ := isUprightArc_uArc hb a b
  have hcs : ∀ q, q ∈ coordSet (fun i : Fin 0 => i.elim0) arc ↔
      q.1 ∈ Icc (0 : ℝ) 1 ∧ |q.2.1| = 1 / 4 ∧ q.2.2 = g q.2.1 q.1 := by
    intro q
    rw [Bigon.mem_coordSet_arcs, Fin.exists_fin_two]
    constructor
    · rintro (⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩) <;> rw [harc] <;>
        refine ⟨hs, ?_, rfl⟩ <;> simp
    · obtain ⟨x, y, w⟩ := q
      rintro ⟨hx, hy, hw⟩
      simp only at hx hy hw
      subst hw
      rcases eq_or_eq_neg_of_abs_eq hy with rfl | rfl
      · exact .inr ⟨x, hx, by rw [harc]; simp⟩
      · exact .inl ⟨x, hx, by rw [harc]; simp⟩
  have hend : ∀ i, (arc i).coord 0 = (0, ![-(1 / 4), 1 / 4] i, g (![-(1 / 4), 1 / 4] i) 0) :=
    fun i => harc i 0
  constructor
  · rw [h.support_insert, hγ.support_eq 0]
    show _ = β.support ∪ _ ∪ _
    rw [union_assoc, image_image]
    congr 1
    ext k
    constructor
    · rintro ⟨t, ht, rfl⟩
      by_cases h1 : uX t < 1
      · refine .inr ⟨(uX t, uY t, g (uY t) (uX t)),
          (hcs _).2 ⟨⟨uX_nonneg ht, h1.le⟩, abs_uY_of_lt ht h1, rfl⟩, ?_⟩
        rw [frame_uOutlet, ← hg t ht h1]
      · refine .inl ⟨_, ⟨t, ⟨ht, not_lt.1 h1⟩, rfl⟩, ?_⟩
        exact congrArg (fun w => insertPoint f c r (verticalPoint (uX t) (uY t) w (1 / 4)))
          (hg' t ht (not_lt.1 h1)).symm
    · rintro (⟨_, ⟨t, ⟨ht, h1⟩, rfl⟩, rfl⟩ | ⟨⟨x, y, w⟩, hq, rfl⟩)
      · exact ⟨t, ht, congrArg (fun w => insertPoint f c r (verticalPoint (uX t) (uY t) w (1 / 4)))
          (hg' t ht h1)⟩
      · obtain ⟨hx, hy, hw⟩ := (hcs _).1 hq
        simp only at hx hy hw
        subst hw
        obtain ⟨t, ht, rfl, rfl⟩ := exists_uX_eq hx hy
        refine ⟨t, ht, ?_⟩
        rw [frame_uOutlet]
        refine congrArg (fun w => insertPoint f c r (verticalPoint (uX t) (uY t) w (1 / 4))) ?_
        rcases hx.2.eq_or_lt with e | e
        · exact (hg1 t ht e).trans (by rw [e])
        · exact hg t ht e
  · rw [h.statedEnds_insert]
    refine congrArg (β.statedEnds ∪ ·) ?_
    have hz0 : z 0 = g (1 / 4) 0 := by
      rw [hg 0 (left_mem_Icc.2 zero_le_one) (by rw [uX_ends.1]; exact one_pos), uX_ends.1,
        uY_ends.1]
    have hz1 : z 1 = g (-(1 / 4)) 0 := by
      rw [hg 1 (right_mem_Icc.2 zero_le_one) (by rw [uX_ends.2]; exact one_pos), uX_ends.2,
        uY_ends.2]
    have e0 : Prod.map (uOutlet h).point id ((arc 1).coord 0, a) =
        (insertMap f c r (verticalPoint (uX 0) (uY 0) (z 0) (1 / 4)).proj, a) := by
      rw [Prod.map_apply, hend, id_eq, point_uOutlet, hz0, uX_ends.1, uY_ends.1]
      simp
    have e1 : Prod.map (uOutlet h).point id ((arc 0).coord 0, b) =
        (insertMap f c r (verticalPoint (uX 1) (uY 1) (z 1) (1 / 4)).proj, b) := by
      rw [Prod.map_apply, hend, id_eq, point_uOutlet, hz1, uX_ends.2, uY_ends.2]
      simp
    ext e
    constructor
    · rintro ⟨_, ⟨⟨i, d⟩, rfl⟩, rfl⟩
      cases d
      · exact ⟨_, Splitting.mem_edgeEnds (ν := ![b, a]) (μ := ![μ, μ']) 1 false
          (congrArg Prod.fst (hend 1)), e0⟩
      · exact ⟨_, Splitting.mem_edgeEnds (ν := ![b, a]) (μ := ![μ, μ']) 0 false
          (congrArg Prod.fst (hend 0)), e1⟩
    · rintro ⟨q, hq, rfl⟩
      obtain ⟨i, d, rfl, h0⟩ := Splitting.exists_of_mem_edgeEnds hq
      cases d
      · fin_cases i
        · exact ⟨_, ⟨((0 : Fin 1), true), rfl⟩, e1.symm⟩
        · exact ⟨_, ⟨((0 : Fin 1), false), rfl⟩, e0.symm⟩
      · exact absurd ((congrArg Prod.fst (harc i 1)).symm.trans h0) one_ne_zero

omit [T2Space F] in
private lemma isFilled_rising (h : IsFreeColumn o f c r β) (a b μ μ' : ℤˣ) :
    (uOutlet h).IsFilled (fun i : Fin 0 => i.elim0) (risingChords (7 / 16) (9 / 16)) ![b, a]
      ![μ, μ'] (h.insert (risingStated a b)) :=
  isFilled_uArc h _ (g := fun y _ => 1 / 2 + y / 4)
    (fun i t => by
      fin_cases i <;> simp [risingChords, Bigon.StripCurve.coord, Bigon.graphCurve,
        Bigon.pairChordHeight] <;> norm_num)
    (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl) a b μ μ'

omit [T2Space F] in
private lemma isFilled_turning (h : IsFreeColumn o f c r β) (a b μ μ' : ℤˣ) :
    (uOutlet h).IsFilled (fun i : Fin 0 => i.elim0) (edgeChords (7 / 16) (9 / 16)) ![a, b]
      ![μ, μ'] (h.insert (turningStated a b)) :=
  isFilled_uArc h _ (g := fun y x => 1 / 2 - y / 4 + Bigon.lateRamp x * (y / 2))
    (fun i t => by
      fin_cases i <;> simp [edgeChords, Bigon.StripCurve.coord, Bigon.graphCurve,
        Bigon.pairChordHeight] <;> ring)
    (fun _ _ _ => rfl) (fun _ _ hx => turningHeight_of_one_le hx)
    (fun t _ hx => by show turningHeight t = _; unfold turningHeight; rw [hx]) b a μ μ'

private lemma uArc_coord {z : ℝ → ℝ} (hb : IsTangleBand (fun i : Fin 0 => i.elim0)
      fun _ : Fin 1 => fun t => verticalPoint (uX t) (uY t) (z t) (1 / 4)) (a b : ℤˣ) (d : Bool) :
    ((edgeArc _ hb a b).endPoint (0, d)).proj.1.1 1 = cond d (-(1 / 4)) (1 / 4) := by
  show (halfPlanePoint !₂[uX (endTime d), uY (endTime d), 0]).1 1 = _
  rw [val_halfPlanePoint (by simpa [uX] using uX_nonneg (endTime_mem d))]
  cases d <;> simp [endTime, uY_ends.1, uY_ends.2]

/-- The arc whose higher end is the later one is isotopic to the cap with its signs. -/
private lemma isIsotopic_capStated {γ : StatedTangle (EuclideanHalfSpace 2)}
    (hγ : γ.toTangle.IsUprightArc) {p q : γ.End}
    (hpq : (γ.endPoint q).height < (γ.endPoint p).height)
    (hside : (γ.endPoint p).proj.1.1 1 < (γ.endPoint q).proj.1.1 1) :
    γ.IsIsotopic (capStated (γ.state p) (γ.state q)) :=
  haveI : T2Space (EuclideanHalfSpace 2) := IsEmbedding.subtypeVal.t2Space
  StatedTangle.isIsotopic_of_isUprightArc isPositiveHalfPlaneChart_id hγ
    (isUprightArc_capStated _ _) (fun _ t _ => mem_range_self _) (fun _ t _ => mem_range_self _)
    (p' := ((0 : Fin 1), false)) (q' := ((0 : Fin 1), true)) hpq
    (by simp [Tangle.endPoint, capStated, capTangle, capBand, endTime, FramedPoint.height,
      verticalPoint]; norm_num)
    rfl rfl rfl rfl
    (iff_of_true hside (by
      simp [Tangle.endPoint, capStated, capTangle, capBand, endTime, verticalPoint,
        halfPlanePoint]; norm_num))
    rfl rfl

/-- The value of an upright arc of the half plane moved into a free column: `p` is its higher
end. -/
theorem mk_insert_uprightArc (h : IsFreeColumn o f c r β)
    {γ : StatedTangle (EuclideanHalfSpace 2)} (hγ : γ.toTangle.IsUprightArc) {p q : γ.End}
    (hpq : (γ.endPoint q).height < (γ.endPoint p).height) :
    StatedSkeinAlgebra.mk o u (h.insert γ) =
      (if (γ.endPoint p).proj.1.1 1 < (γ.endPoint q).proj.1.1 1
        then capValue u (γ.state p) (γ.state q)
        else -(u : R) ^ 6 * capValue u (γ.state p) (γ.state q)) • StatedSkeinAlgebra.mk o u β := by
  split_ifs with hside
  · rw [mk_congr (h.insert_isIsotopic (isIsotopic_capStated hγ hpq hside)), mk_insert_capStated]
  · -- the U-shaped arcs fill the outlet with two strands
    have hlt : (7 / 16 : ℝ) ≠ 9 / 16 := by norm_num
    have hl : (7 / 16 : ℝ) ∈ Ioo (0 : ℝ) 1 := by norm_num
    have ht : (9 / 16 : ℝ) ∈ Ioo (0 : ℝ) 1 := by norm_num
    have hturn : ∀ a b : ℤˣ,
        StatedSkeinAlgebra.mk o u (h.insert (turningStated a b)) =
          (capValue u a b : R) • StatedSkeinAlgebra.mk o u β := fun a b => by
      have hi := isIsotopic_capStated (γ := turningStated a b) (p := ((0 : Fin 1), true))
        (q := ((0 : Fin 1), false)) (isUprightArc_uArc _ _ _)
        (show turningHeight 0 < turningHeight 1 by
          rw [turningHeight_ends.1, turningHeight_ends.2]; norm_num)
        (by unfold turningStated; rw [uArc_coord, uArc_coord]; norm_num)
      rw [mk_congr (h.insert_isIsotopic hi), mk_insert_capStated]
      rfl
    obtain ⟨G, hG, eG⟩ := (isFilled_turning h (-1) 1 1 1).exists_mk_edgeChords (u := u) hl ht hlt
      (isFilled_turning h 1 (-1) 1 1)
    set a := γ.state p
    set b := γ.state q
    obtain ⟨β', G', hβ', hG', eR⟩ :=
      (isFilled_rising h a b 1 1).exists_mk_risingChords (u := u) hl ht hlt
    have hrev : γ.IsIsotopic (risingStated a b) := by
      have : T2Space (EuclideanHalfSpace 2) := IsEmbedding.subtypeVal.t2Space
      refine StatedTangle.isIsotopic_of_isUprightArc isPositiveHalfPlaneChart_id hγ
        (isUprightArc_uArc _ _ _) (fun _ t _ => mem_range_self _) (fun _ t _ => mem_range_self _)
        (p' := ((0 : Fin 1), false)) (q' := ((0 : Fin 1), true)) hpq
        (show risingHeight 1 < risingHeight 0 by
          norm_num [risingHeight, uY_ends.1, uY_ends.2])
        rfl rfl rfl rfl (iff_of_false hside ?_) rfl rfl
      unfold risingStated
      rw [uArc_coord, uArc_coord]
      norm_num
    rw [mk_congr (h.insert_isIsotopic hrev), eR,
      mk_congr (hβ'.isIsotopic (isFilled_turning h a b 1 1)),
      mk_congr (hG'.isIsotopic hG), hturn]
    rw [hturn, hturn] at eG
    have key := congrArg ((u : R) • ·) eG
    simp only [smul_add, smul_smul, Units.mul_inv, one_smul] at key
    rw [← sub_eq_iff_eq_add'] at key
    rw [← key]
    set x := (u : R)
    set y := (↑u⁻¹ : R)
    have hxy : x * y = 1 := Units.mul_inv u
    have c1 : capValue u (-1 : ℤˣ) 1 = -y ^ 5 := by simp [capValue, y]
    have c2 : capValue u (1 : ℤˣ) (-1) = y := by simp [capValue, y]
    have e1 : ((u ^ 2 : Rˣ) : R) = x ^ 2 := Units.val_pow_eq_pow_val u 2
    have e2 : (↑(u ^ 2)⁻¹ : R) = y ^ 2 := by rw [← inv_pow, Units.val_pow_eq_pow_val]
    rw [c1, c2, e1, e2]
    simp only [smul_smul, ← sub_smul, ← add_smul]
    congr 1
    linear_combination (-(capValue u a b) * y ^ 2 * (x * y + 1) * (x * y) -
      capValue u a b * y ^ 2 - capValue u a b * x ^ 6) * hxy

end IsFreeColumn

/-- The value of an upright arc with shadow in the range of a half plane chart; `p` is its higher
end and `a`, `b` are the coordinates of the ends in the chart. -/
theorem StatedSkeinAlgebra.mk_uprightArc (hf : IsPositiveHalfPlaneChart o f) {α : StatedTangle F}
    (hα : α.toTangle.IsUprightArc)
    (hr : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, (α.arc i t).proj.1 ∈ range f) {p q : α.End}
    (hpq : (α.endPoint q).height < (α.endPoint p).height) {a b : EuclideanHalfSpace 2}
    (ha : f a = (α.endPoint p).proj.1) (hb : f b = (α.endPoint q).proj.1) :
    StatedSkeinAlgebra.mk o u α = (if a.1 1 < b.1 1 then capValue u (α.state p) (α.state q)
      else -(u : R) ^ 6 * capValue u (α.state p) (α.state q)) • 1 := by
  obtain ⟨ζ, L, hband, hζ, -, hinj, h0, hpos, -, -, -, -, -, e0, e1, -, hi⟩ :=
    StatedTangle.exists_descendingArc hf hα hr hpq
  obtain rfl := hf.1.injective (e0.trans ha.symm)
  obtain rfl := hf.1.injective (e1.trans hb.symm)
  have him : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ (ζ t).im := fun t ht => by
    rcases ht.1.eq_or_lt with rfl | h
    · exact (h0 false).ge
    rcases ht.2.eq_or_lt with rfl | h'
    exacts [(h0 true).ge, (hpos t ⟨h, h'⟩).le]
  set γ := edgeArc _ hband (α.state p) (α.state q)
  have hγ : γ.toTangle.IsUprightArc :=
    ⟨rfl, rfl,
      fun _ t _ => ⟨5 / 8 - 3 / 8, by norm_num, by simp [γ, edgeFramed, FramedPoint.vector]⟩,
      fun _ s hs t ht e => hinj hs ht <| edgeCoords_injective <| by
        simpa [γ, edgeFramed, val_edgeCoordsPoint (him _ hs), val_edgeCoordsPoint (him _ ht)] using
          congrArg Subtype.val e⟩
  have h := (isFreeColumn_empty F hf).mk_insert_uprightArc (u := u) hγ
    (p := ((0 : Fin 1), false)) (q := ((0 : Fin 1), true))
    (show descent (5 / 8) (3 / 8) 1 < descent (5 / 8) (3 / 8) 0 by norm_num [descent])
  rw [mk_congr hi, h]
  rfl

end Canon.Skein

end
