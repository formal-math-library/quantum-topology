import Canon.Other.Proofs.Lemmas.Skein.GFiniteness.DrawingTurn
import Canon.Other.Proofs.Lemmas.Skein.GFiniteness.PortCube
import Canon.Other.Proofs.Lemmas.Skein.GFiniteness.SpanningFrame

/-!
# Frames of cubes exist

At every vertex a cube with exits in the directions of the edges there, and across every edge a
turned cube with exits along the axis, stretched so as to end in a thin band past `3 / 2` from the
middle, make a frame of cubes. The depth of the band is chosen last, by compactness.

## Main definitions

* `Canon.Skein.StarCube.midScale`: the stretch of a ball onto the middle of a slab.

## Main statements

* `Canon.Skein.GraphModel.nonempty_spanningFrame`
-/

noncomputable section

open Set Filter Function Metric
open scoped Manifold ContDiff Topology

namespace Canon.Skein

namespace StarCube


/-- An odd smooth step from `-1` to `1`. -/
def edgeStep (t : ℝ) : ℝ := Real.smoothTransition (2 * t) - Real.smoothTransition (-(2 * t))

/-- The stretch of the axis by `3 / 2`, moved outwards by `b` near and past `±1`. -/
def midStretch (b t : ℝ) : ℝ := 3 / 2 * t + b * edgeStep t

/-- The stretch of space onto the middle of a slab. -/
def midScale (b : ℝ) (u : Space) : Space := !₂[midStretch b (u 0), 3 / 4 * u 1, 3 / 4 * u 2]

/-- The step is smooth and monotone, bounded by one, and constant away from the middle. -/
lemma edgeStep_spec : ContDiff ℝ ∞ edgeStep ∧ Monotone edgeStep ∧ (∀ t, |edgeStep t| ≤ 1) ∧
    ∀ s t, 1 / 2 ≤ endSign s * t → edgeStep t = endSign s := by
  have h0 := Real.smoothTransition.nonneg
  have h1 := Real.smoothTransition.le_one
  refine ⟨?_, fun a b hab => ?_, fun t => ?_, fun s t h => ?_⟩
  · exact (Real.smoothTransition.contDiff.comp (contDiff_const.mul contDiff_id)).sub
      (Real.smoothTransition.contDiff.comp (contDiff_const.mul contDiff_id).neg)
  · exact sub_le_sub (Real.smoothTransition.monotone (by linarith))
      (Real.smoothTransition.monotone (by linarith))
  · exact abs_le.2 ⟨by linarith [h0 (2 * t), h1 (-(2 * t)), edgeStep.eq_def t],
      by linarith [h1 (2 * t), h0 (-(2 * t)), edgeStep.eq_def t]⟩
  · cases s <;> simp [endSign] at h <;> simp only [edgeStep, endSign]
    · rw [Real.smoothTransition.zero_of_nonpos (by linarith),
        Real.smoothTransition.one_of_one_le (by linarith)]
      simp
    · rw [Real.smoothTransition.one_of_one_le (by linarith),
        Real.smoothTransition.zero_of_nonpos (by linarith)]
      simp

variable {b : ℝ}

/-- The stretch of the axis increases strictly, keeps the origin and is close to the linear one. -/
lemma midStretch_spec (hb : 0 ≤ b) : StrictMono (midStretch b) ∧ midStretch b 0 = 0 ∧
    (∀ t, |midStretch b t - 3 / 2 * t| ≤ b) ∧
    ∀ s t, 1 / 2 ≤ endSign s * t → midStretch b t = 3 / 2 * t + b * endSign s := by
  obtain ⟨-, hm, hle, he⟩ := edgeStep_spec
  refine ⟨(strictMono_mul_left_of_pos (by norm_num)).add_monotone fun a a' h =>
    mul_le_mul_of_nonneg_left (hm h) hb, by simp [midStretch, edgeStep], fun t => ?_,
    fun s t h => by rw [midStretch, he s t h]⟩
  rw [midStretch, add_sub_cancel_left, abs_mul, abs_of_nonneg hb]
  exact mul_le_of_le_one_right hb (hle t)

/-- The stretch onto the middle of a slab is a positive embedding. -/
lemma isPositiveEmbedding_midScale (hb : 0 ≤ b) :
    IsPositiveEmbedding (standardOrientation 3) (midScale b) := by
  obtain ⟨hs, hm, -, -⟩ := edgeStep_spec
  have hst : ContDiff ℝ ∞ (midStretch b) :=
    (contDiff_const.mul contDiff_id).add (contDiff_const.mul hs)
  have hsm : ContDiff ℝ ∞ (midScale b) := contDiff_piLp' 2 fun i => by
    fin_cases i
    · exact hst.comp (contDiff_piLp_apply (p := 2) (i := (0 : Fin 3)))
    · exact contDiff_const.mul (contDiff_piLp_apply (p := 2) (i := (1 : Fin 3)))
    · exact contDiff_const.mul (contDiff_piLp_apply (p := 2) (i := (2 : Fin 3)))
  refine isPositiveEmbedding_of_isOrientationPreserving hsm.contMDiff (fun p q hpq => ?_)
    fun p => ?_
  · have hi : ∀ i, midScale b p i = midScale b q i := fun i => by rw [hpq]
    ext i
    fin_cases i
    · exact (midStretch_spec hb).1.injective (by simpa [midScale] using hi 0)
    · simpa [midScale] using hi 1
    · simpa [midScale] using hi 2
  have hpos : 0 < deriv (midStretch b) (p 0) := by
    have hd : HasDerivAt (midStretch b) (3 / 2 + b * deriv edgeStep (p 0)) (p 0) :=
      ((hasDerivAt_id' (p 0)).const_mul (3 / 2 : ℝ)).add
        (((hs.differentiable (by simp)) (p 0)).hasDerivAt.const_mul b) |>.congr_deriv (by ring)
    rw [hd.deriv]
    nlinarith [hm.deriv_nonneg (x := p 0)]
  have hD : fderiv ℝ (midScale b) p = axisScale ![deriv (midStretch b) (p 0), 3 / 4, 3 / 4] := by
    refine ContinuousLinearMap.ext fun v => ?_
    ext i
    have hp : ∀ i : Fin 3, HasFDerivAt (fun z : Space => z i)
        (EuclideanSpace.proj (𝕜 := ℝ) i) p := fun i =>
      (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt
    have e : fderiv ℝ (midScale b) p v i = fderiv ℝ (fun z => midScale b z i) p v :=
      (DFunLike.congr_fun ((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp p
        ((hsm.differentiable (by simp)) p).hasFDerivAt).fderiv v).symm
    rw [e]
    fin_cases i
    · have h : HasFDerivAt (fun z : Space => midStretch b (z 0))
          (deriv (midStretch b) (p 0) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)) p :=
        (hst.differentiable (by simp) (p 0)).hasDerivAt.comp_hasFDerivAt
          (f := fun z : Space => z 0) p (hp 0)
      simp [midScale, h.fderiv]
    · simp [midScale, ((hp 1).const_mul (3 / 4 : ℝ)).fderiv]
    · simp [midScale, ((hp 2).const_mul (3 / 4 : ℝ)).fderiv]
  refine (preservesOrientation_self_iff_det_pos _ _).2 ?_
  rw [show differential (𝓡 3) (𝓡 3) (midScale b) p = fderiv ℝ (midScale b) p from
    Closure.differential_eq_fderiv _ _, hD, det_axisScale]
  simp [Fin.prod_univ_three, hpos]

/-- The two directions along the axis of a slab. -/
def midAngle (s : Bool) : ℝ := if s then 0 else Real.pi

/-- The coordinates along and across the axis of a slab. -/
lemma coord_midAngle (s : Bool) (q : Space) : axialCoord (midAngle s) q = endSign s * q 0 ∧
    lateralCoord (midAngle s) q = endSign s * q 1 := by
  cases s <;> simp [midAngle, axialCoord_apply, lateralCoord_apply, endSign]

/-- Points with the same coordinates at a direction are equal. -/
lemma eq_of_coord_eq (φ : ℝ) {q q' : Space} (h0 : axialCoord φ q = axialCoord φ q')
    (h1 : lateralCoord φ q = lateralCoord φ q') (h2 : q 2 = q' 2) : q = q' := by
  rw [coord_decomp φ q, coord_decomp φ q', h0, h1, h2]

end StarCube

namespace GraphModel

open StarCube

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : ManifoldOrientation (𝓡 3) M} {Γ : GraphModel o}

/-- The open slab lies in the closed one. -/
lemma openSlab_subset_closedSlab : openSlab ⊆ closedSlab :=
  fun _ hp => ⟨hp.1.le, hp.2.1.le, hp.2.2.le⟩

section Star

variable {v : Γ.Vertex} {Φ : StarCube.Space → StarCube.Space}
  {x κ : {a : Γ.Edge × Bool // Γ.endPoint a = v} → ℝ}
  {c : {a : Γ.Edge × Bool // Γ.endPoint a = v} → Fin 3 → ℝ} {η k : ℝ}
  (hP : IsPortCube (fun a => Γ.angle a.1) (5 / 2) (12 / 5) 4 κ c Φ x η)
  (hc : ∀ a, κ a * c a 1 = k ∧ 2 * κ a * c a 0 = Γ.width * k ∧ 2 * κ a * c a 2 = Γ.width * k)
include hP

/-- A cube at a vertex meets a slab where a tube is glued to the ball. -/
lemma exists_end_of_starPort {z : StarCube.Space} {e : Γ.Edge} {p : StarCube.Space}
    (hp : p ∈ openSlab) (he : Γ.ball v (Φ z) = Γ.tube e p) :
    ∃ s, Γ.endPoint (e, s) = v ∧
      axialCoord (Γ.angle (e, s)) (Φ z) = 4 - endSign s * p 0 := by
  obtain ⟨s, -, hv, hq⟩ := Γ.eq_portMap_of_ball_eq_tube v e (Φ z)
    (mem_closedBall_zero_iff.2 ((hP.norm_lt z).le.trans (by norm_num))) p
    (openSlab_subset_closedSlab hp) he
  exact ⟨s, hv, by rw [hq]; exact (coord_portMap _ _ _ _).1⟩

include hc

/-- Near an exit a cube at a vertex is affine in the slab. -/
lemma starPort_eq (hk : 0 < k) (hkη : k * η ≤ 1 / 30) {e : Γ.Edge} {s : Bool}
    (hv : Γ.endPoint (e, s) = v) {z : StarCube.Space} (h0 : |z 0 - x ⟨(e, s), hv⟩| ≤ η)
    (h1 : |z 1 + 1| ≤ η) (h2 : |z 2| ≤ η) :
    Γ.ball v (Φ z) = Γ.tube e !₂[endSign s * (3 / 2 + k * (z 1 + 1)),
      -(endSign s * k * (z 0 - x ⟨(e, s), hv⟩)), k * z 2] := by
  obtain ⟨hA, hL, hZ⟩ := hP.coord_eq ⟨(e, s), hv⟩ h0 h1 h2
  obtain ⟨c1, c0, c2⟩ := hc ⟨(e, s), hv⟩
  set p : StarCube.Space := !₂[endSign s * (3 / 2 + k * (z 1 + 1)),
    -(endSign s * k * (z 0 - x ⟨(e, s), hv⟩)), k * z 2]
  have hσ := endSign_sq s
  have hb : ∀ y : ℝ, |y| ≤ η → |k * y| ≤ 1 / 30 := fun y hy => by
    rw [abs_mul, abs_of_pos hk]
    exact (mul_le_mul_of_nonneg_left hy hk.le).trans hkη
  have hps : endSign s * p 0 = 3 / 2 + k * (z 1 + 1) := by simp [p, ← mul_assoc, hσ.1]
  have hp : p ∈ closedSlab := by
    refine ⟨?_, ?_, ?_⟩
    · simp [p, abs_mul, hσ.2]
      exact abs_le.2 ⟨by linarith [(abs_le.1 (hb _ h1)).1], by linarith [(abs_le.1 (hb _ h1)).2]⟩
    · have := hb _ h0
      simp [p, abs_mul, hσ.2] at this ⊢
      linarith
    · have := hb _ h2
      simp [p] at this ⊢
      linarith
  rw [Γ.tube_eq_ball e s p hp (by rw [hps]; linarith [(abs_le.1 (hb _ h1)).1]), hv]
  congr 1
  obtain ⟨hA', hL', hZ'⟩ := coord_portMap Γ.width (Γ.angle (e, s)) s p
  refine eq_of_coord_eq (Γ.angle (e, s)) ?_ ?_ ?_
  · rw [hA', hps, hA, c1]; ring
  · rw [hL', hL, c0]
    simp [p]
    linear_combination Γ.width * k * (z 0 - x ⟨(e, s), hv⟩) * hσ.1.symm
  · rw [hZ', hZ, c2]
    simp [p]
    ring

/-- Lanes are in a cube at a vertex from its exit on, and meet its collar only at the exit. -/
lemma starPort_lane (hk : 0 < k) {e : Γ.Edge} {s : Bool} (hv : Γ.endPoint (e, s) = v)
    {p : StarCube.Space} (hp : p ∈ openSlab) (hs : 1 / 2 ≤ endSign s * p 0)
    (hp1 : |p 1| ≤ k * η / 2) (hp2 : p 2 = 0) :
    (3 / 2 ≤ endSign s * p 0 → Γ.tube e p ∈ (Γ.ball v ∘ Φ) '' closedBox) ∧
    ∀ z ∈ closedBox, Γ.ball v (Φ z) = Γ.tube e p → (|z 0| < 1 ∧ |z 2| < 1 ∧ z 1 < 1) ∧
      (z 1 ≤ -1 + η / 2 → |z 0 - x ⟨(e, s), hv⟩| < η ∧ |z 1 + 1| < η ∧ |z 2| < η) := by
  obtain ⟨-, c0, -⟩ := hc ⟨(e, s), hv⟩
  obtain ⟨hA, hL, hZ⟩ := coord_portMap Γ.width (Γ.angle (e, s)) s p
  set q := portMap Γ.width (Γ.angle (e, s)) s p
  have hsp : endSign s * p 0 < 2 :=
    (le_abs_self _).trans_lt (by rw [abs_mul, (endSign_sq s).2, one_mul]; exact hp.1)
  have hw := Γ.width_pos
  obtain ⟨hin, hout⟩ := hP.lane_closed ⟨(e, s), hv⟩ (q := q)
    (by rw [c0]; exact mul_pos hw hk) (by rw [hA]; exact ⟨by linarith, by linarith⟩) (by
      rw [c0, hL, abs_neg, abs_mul, abs_mul, (endSign_sq s).2, one_mul, abs_of_pos hw,
        mul_assoc, ← mul_div_assoc k]
      exact mul_le_mul_of_nonneg_left hp1 hw.le) (by rw [hZ, hp2, mul_zero])
  have htube : Γ.tube e p = Γ.ball v q := by
    rw [← hv]; exact Γ.tube_eq_ball e s p (openSlab_subset_closedSlab hp) hs
  refine ⟨fun h => ?_, fun z hz he => hout z hz
    ((Γ.isPositiveEmbedding_ball v).1.injective (he.trans htube))⟩
  obtain ⟨z, hz, hzq⟩ := hin (by rw [hA]; linarith)
  exact ⟨z, hz, by rw [comp_apply, hzq, htube]⟩

end Star

section Mid

variable {e : Γ.Edge} {Φ : StarCube.Space → StarCube.Space} {x κ : Bool → ℝ}
  {c : Bool → Fin 3 → ℝ} {η k b : ℝ}
  (hP : IsPortCube midAngle 1 (1 / 4) 2 κ c Φ x η)
  (hc : ∀ s, κ s * c s 1 = 2 / 3 * k ∧ 2 * κ s * c s 0 = 4 / 3 * k ∧
    2 * κ s * c s 2 = 4 / 3 * k)
include hP

/-- The axial coordinate of the cube across an edge. -/
lemma abs_midPort_le {z : StarCube.Space} (hz : z ∈ closedBox) :
    |Φ (halfTurnCube z) 0| ≤ 1 := by
  have hz' : halfTurnCube z ∈ closedBox := fun j => by rw [abs_halfTurnCube]; exact hz j
  have h1 := hP.axial_le true hz'
  have h2 := hP.axial_le false hz'
  rw [(coord_midAngle _ _).1] at h1 h2
  simp [endSign] at h1 h2
  exact abs_le.2 ⟨by linarith, h1⟩

/-- A cube across an edge ends in the band. -/
lemma midPort_slab (hb : 0 ≤ b) {z : StarCube.Space} (hz : z ∈ closedBox) :
    |midScale b (Φ (halfTurnCube z)) 0| ≤ 3 / 2 + b := by
  have h1 := abs_le.1 (abs_midPort_le hP hz)
  obtain ⟨-, -, hle, -⟩ := midStretch_spec hb
  have := abs_le.1 (hle (Φ (halfTurnCube z) 0))
  simp [midScale]
  exact abs_le.2 ⟨by linarith, by linarith⟩

/-- A cube across an edge lies in the middle of its slab. -/
lemma midPort_mem (hb : 0 ≤ b) (hb' : b ≤ 1 / 30) (z : StarCube.Space) :
    midScale b (Φ z) ∈ {p ∈ openSlab | |p 0| < 5 / 3} := by
  have hc : ∀ i, |Φ z i| < 41 / 40 := fun i => by
    have := (PiLp.norm_apply_le (p := 2) (Φ z) i).trans_lt (hP.norm_lt z)
    simpa using this
  obtain ⟨-, -, hle, -⟩ := midStretch_spec hb
  have h := abs_le.1 (hle (Φ z 0))
  have h0 := abs_lt.1 (hc 0)
  have hp : |midStretch b (Φ z 0)| < 5 / 3 := abs_lt.2 ⟨by linarith, by linarith⟩
  refine ⟨⟨?_, ?_, ?_⟩, by simpa [midScale] using hp⟩ <;> simp [midScale, abs_mul] <;>
    linarith [hc 1, hc 2]

include hc

/-- Near an exit a cube across an edge is affine in the slab. -/
lemma midPort_eq (hb : 0 ≤ b) (hk : 0 < k) (hkη : k * η ≤ 1 / 30) {s : Bool} {z : StarCube.Space}
    (h0 : |z 0 - -x s| ≤ η) (h1 : |z 1 - 1| ≤ η) (h2 : |z 2| ≤ η) :
    midScale b (Φ (halfTurnCube z)) = !₂[endSign s * (3 / 2 + b + k * (z 1 - 1)),
      -(endSign s * k * (z 0 - -x s)), k * z 2] := by
  obtain ⟨hA, hL, hZ⟩ := hP.coord_eq s (z := halfTurnCube z)
    (by simp [halfTurnCube]; rwa [sub_neg_eq_add, ← abs_neg, neg_add, ← sub_eq_add_neg] at h0)
    (by simp [halfTurnCube]; rwa [abs_sub_comm, ← neg_add_eq_sub] at h1)
    (by simpa [halfTurnCube] using h2)
  obtain ⟨c1, c0, c2⟩ := hc s
  rw [(coord_midAngle _ _).1, c1] at hA
  rw [(coord_midAngle _ _).2, c0] at hL
  rw [c2, show halfTurnCube z 2 = z 2 by simp [halfTurnCube]] at hZ
  rw [show halfTurnCube z 1 = -z 1 by simp [halfTurnCube]] at hA
  rw [show halfTurnCube z 0 = -z 0 by simp [halfTurnCube]] at hL
  have hσ := endSign_sq s
  have hb1 : |k * (z 1 - 1)| ≤ 1 / 30 := by
    rw [abs_mul, abs_of_pos hk]
    exact (mul_le_mul_of_nonneg_left h1 hk.le).trans hkη
  have hst := (midStretch_spec hb).2.2.2 s (Φ (halfTurnCube z) 0)
    (by rw [hA]; linarith [(abs_le.1 hb1).1])
  ext i
  fin_cases i <;> simp [midScale]
  · rw [hst]
    linear_combination 3 / 2 * endSign s * hA - 3 / 2 * Φ (halfTurnCube z) 0 * hσ.1
  · linear_combination 3 / 4 * endSign s * hL - 3 / 4 * Φ (halfTurnCube z) 1 * hσ.1
  · rw [hZ]; ring

/-- Lanes are in a cube across an edge up to the band, and meet its collar only at the exits. -/
lemma midPort_lane (hb : 0 ≤ b) (hb' : b ≤ 1 / 30) (hk : 0 < k) {p : StarCube.Space}
    (hp0 : |p 0| ≤ 5 / 3) (hp1 : |p 1| ≤ k * η / 2) (hp2 : p 2 = 0) :
    (|p 0| ≤ 3 / 2 + b → p ∈ (midScale b ∘ Φ ∘ halfTurnCube) '' closedBox) ∧
    ∀ z ∈ closedBox, midScale b (Φ (halfTurnCube z)) = p →
      (|z 0| < 1 ∧ |z 2| < 1 ∧ -1 < z 1) ∧
      (1 - η / 2 ≤ z 1 →
        ∀ s, 0 ≤ endSign s * p 0 → |z 0 - -x s| < η ∧ |z 1 - 1| < η ∧ |z 2| < η) := by
  obtain ⟨hmono, hzero, hle, hst⟩ := midStretch_spec hb
  have hcont : Continuous (midStretch b) := by
    have := edgeStep_spec.1.continuous
    unfold midStretch
    fun_prop
  have hb2 := abs_le.1 (hle 2)
  have hb3 := abs_le.1 (hle (-2))
  obtain ⟨t, ht, htp⟩ := intermediate_value_Icc (show (-2 : ℝ) ≤ 2 by norm_num) hcont.continuousOn
    (show p 0 ∈ Icc (midStretch b (-2)) (midStretch b 2) from
      ⟨by linarith [(abs_le.1 hp0).1], by linarith [(abs_le.1 hp0).2]⟩)
  set q : StarCube.Space := !₂[t, 4 / 3 * p 1, 0]
  have hq : midScale b q = p := by
    ext i
    fin_cases i <;> simp [midScale, q, htp, hp2]
    ring
  have hsign : ∀ s, 0 ≤ endSign s * p 0 → 0 ≤ endSign s * t := fun s hs => by
    cases s <;> simp [endSign] at hs ⊢
    · exact hmono.le_iff_le.1 (by rw [hzero, htp]; linarith)
    · exact hmono.le_iff_le.1 (by rw [hzero, htp]; linarith)
  have hlane : ∀ s, 0 ≤ endSign s * p 0 →
      (endSign s * t ≤ 1 → q ∈ Φ '' closedBox) ∧ ∀ u ∈ closedBox, Φ u = q →
        (|u 0| < 1 ∧ |u 2| < 1 ∧ u 1 < 1) ∧
        (u 1 ≤ -1 + η / 2 → |u 0 - x s| < η ∧ |u 1 + 1| < η ∧ |u 2| < η) := fun s hs => by
    have h := hP.lane_closed s (q := q) (by rw [(hc s).2.1]; linarith) ?_ ?_ (by simp [q])
    · rwa [(coord_midAngle s q).1, show q 0 = t by simp [q]] at h
    · rw [(coord_midAngle s q).1]
      refine ⟨by simpa [q] using hsign s hs, (le_abs_self _).trans ?_⟩
      rw [abs_mul, (endSign_sq s).2, one_mul]
      simpa [q] using abs_le.2 ⟨ht.1, ht.2⟩
    · rw [(coord_midAngle s q).2, (hc s).2.1, abs_mul, (endSign_sq s).2, one_mul]
      simp [q, abs_mul]
      linarith
  obtain ⟨s₀, hs₀⟩ : ∃ s, 0 ≤ endSign s * p 0 := by
    rcases le_total 0 (p 0) with h | h
    · exact ⟨true, by simpa [endSign] using h⟩
    · exact ⟨false, by simpa [endSign] using h⟩
  refine ⟨fun h => ?_, fun z hz he => ?_⟩
  · have ht1 : endSign s₀ * t ≤ 1 := le_of_not_gt fun hlt => by
      have h' := hst s₀ t (by linarith)
      rw [htp] at h'
      have h'' := (le_abs_self (endSign s₀ * p 0)).trans_eq
        (by rw [abs_mul, (endSign_sq s₀).2, one_mul])
      have e : endSign s₀ * p 0 = 3 / 2 * (endSign s₀ * t) + b := by
        rw [h']
        linear_combination b * (endSign_sq s₀).1
      linarith
    obtain ⟨u, hu, huq⟩ := (hlane s₀ hs₀).1 ht1
    exact ⟨halfTurnCube u, fun j => by rw [abs_halfTurnCube]; exact hu j,
      by simp only [comp_apply, halfTurnCube_halfTurnCube, huq, hq]⟩
  · have hzq : Φ (halfTurnCube z) = q :=
      (isPositiveEmbedding_midScale hb).1.injective (he.trans hq.symm)
    have hz' : halfTurnCube z ∈ closedBox := fun j => by rw [abs_halfTurnCube]; exact hz j
    refine ⟨?_, fun hlow s hs => ?_⟩
    · obtain ⟨g0, g2, g1⟩ := ((hlane s₀ hs₀).2 _ hz' hzq).1
      simp [halfTurnCube] at g0 g2 g1
      exact ⟨g0, g2, by linarith⟩
    · have h := ((hlane s hs).2 _ hz' hzq).2 (by simp [halfTurnCube]; linarith)
      simp [halfTurnCube] at h
      rw [sub_neg_eq_add, abs_sub_comm (z 1), ← neg_add_eq_sub]
      exact ⟨by rw [← abs_neg, neg_add, ← sub_eq_add_neg]; exact h.1, h.2⟩

end Mid

/-- Thickened graphs have frames of cubes. -/
theorem nonempty_spanningFrame (Γ : GraphModel o) : Nonempty Γ.SpanningFrame := by
  classical
  -- the exits of the cubes
  choose θS hθS using fun v : Γ.Vertex =>
    exists_radialVector_ne fun a : {a : Γ.Edge × Bool // Γ.endPoint a = v} => Γ.angle a.1
  choose mS LS xS hS using fun v => exists_exitFrame (R := 5 / 2) (r₁ := 12 / 5) (by norm_num)
    (by norm_num) (hθS v)
  have hθM : ∀ s, radialVector (Real.pi / 2) ≠ radialVector (midAngle s) := fun s h => by
    have := congrArg (fun p : StarCube.Space => p 1) h
    cases s <;> simp [midAngle, radialVector] at this
  obtain ⟨mM, LM, xM, hM⟩ :=
    exists_exitFrame (R := 1) (r₁ := 1 / 4) (by norm_num) (by norm_num) hθM
  have hαS : ∀ v, Injective fun a : {a : Γ.Edge × Bool // Γ.endPoint a = v} =>
      radialVector (Γ.angle a.1) := fun v a a' h =>
    Subtype.ext (Γ.radialVector_angle_injective (a.2.trans a'.2.symm) h)
  have hαM : Injective fun s => radialVector (midAngle s) := fun s s' h => by
    have := congrArg (fun p : StarCube.Space => p 0) h
    cases s <;> cases s' <;> simp [radialVector, midAngle] at this ⊢ <;> norm_num at this
  -- the scale
  set κS := fun v (a : {a : Γ.Edge × Bool // Γ.endPoint a = v}) => exitScale (5 / 2) (LS v) (xS v a)
  set κM := fun s => exitScale 1 LM (xM s)
  have hκS : ∀ v a, 0 < κS v a := fun v a => exitScale_pos (by norm_num) (hS v).length_pos _
  have hκM : ∀ s, 0 < κM s := fun s => exitScale_pos one_pos hM.length_pos _
  have hpos : ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 < r := self_mem_nhdsWithin
  have hlt : ∀ {b : ℝ}, 0 < b → ∀ᶠ r in 𝓝[>] (0 : ℝ), r < b := fun hb =>
    (eventually_lt_nhds hb).filter_mono nhdsWithin_le_nhds
  obtain ⟨k, hk, hk1, hkS, hkM⟩ := (hpos.and ((hlt one_pos).and
    ((eventually_all.2 fun v => eventually_all.2 fun a => hlt (hκS v a)).and
      (eventually_all.2 fun s => hlt (hκM s))))).exists
  set cS := fun v (a : {a : Γ.Edge × Bool // Γ.endPoint a = v}) =>
    (![Γ.width * k / (2 * κS v a), k / κS v a, Γ.width * k / (2 * κS v a)] : Fin 3 → ℝ)
  set cM := fun s => (fun _ => 2 * k / (3 * κM s) : Fin 3 → ℝ)
  have hw := Γ.width_pos
  have hcS : ∀ v a i, 0 < cS v a i ∧ cS v a i ≤ 1 := fun v a i => by
    have := hκS v a
    have := hkS v a
    have h2 : Γ.width * k ≤ k := mul_le_of_le_one_left hk.le (by linarith [Γ.width_le])
    fin_cases i <;> simp [cS] <;> refine ⟨by positivity, (div_le_one (by positivity)).2 ?_⟩ <;>
      linarith
  have hcM : ∀ s i, 0 < cM s i ∧ cM s i ≤ 1 := fun s i => by
    have := hκM s
    have := hkM s
    exact ⟨by positivity, (div_le_one (by positivity)).2 (by linarith)⟩
  choose ΦS ηS hηS hΦS using fun v => (hS v).exists_isPortCube (r₂ := 4) (hαS v) (hcS v)
  obtain ⟨ΦM, ηM, hηM, hΦM⟩ := hM.exists_isPortCube (r₂ := 2) hαM hcM
  -- the boxes
  obtain ⟨η, hη, hη1, hηS', hηM'⟩ := (hpos.and ((hlt (show (0 : ℝ) < 1 / 80 by norm_num)).and
    ((eventually_all.2 fun v => hlt (hηS v)).and (hlt hηM)))).exists
  have hPS := fun v => hΦS v η hη (hηS' v).le
  have hPM := hΦM η hη hηM'.le
  have hcS' : ∀ v a, κS v a * cS v a 1 = k ∧ 2 * κS v a * cS v a 0 = Γ.width * k ∧
      2 * κS v a * cS v a 2 = Γ.width * k := fun v a => by
    have := (hκS v a).ne'
    refine ⟨?_, ?_, ?_⟩ <;> simp [cS] <;> field_simp
  have hcM' : ∀ s, κM s * cM s 1 = 2 / 3 * k ∧ 2 * κM s * cM s 0 = 4 / 3 * k ∧
      2 * κM s * cM s 2 = 4 / 3 * k := fun s => by
    have := (hκM s).ne'
    refine ⟨?_, ?_, ?_⟩ <;> simp [cM] <;> field_simp <;> norm_num
  -- the band
  obtain ⟨m, hm, hmS, hmM⟩ := (hpos.and
    ((eventually_all.2 fun v => (hPS v).eventually_margin hη).and
      (hPM.eventually_margin hη))).exists
  obtain ⟨β, hβ, hβη, hβm⟩ := (hpos.and ((hlt hη).and (hlt hm))).exists
  set b := k * β
  have hb : 0 ≤ b := (mul_pos hk hβ).le
  have hbβ : b ≤ β := mul_le_of_le_one_left hβ.le hk1.le
  have hkη : k * η ≤ η := mul_le_of_le_one_left hη.le hk1.le
  set star : Γ.Vertex → StarCube.Space → M := fun v => Γ.ball v ∘ ΦS v
  set mid : Γ.Edge → StarCube.Space → M := fun e => (Γ.tube e ∘ midScale b ∘ ΦM) ∘ halfTurnCube
  have hstar : ∀ v e, ∀ z, ∀ p ∈ openSlab, star v z = Γ.tube e p →
      ∃ a : {a : Γ.Edge × Bool // Γ.endPoint a = v},
        a.1.1 = e ∧ axialCoord (Γ.angle a.1) (ΦS v z) = 4 - endSign a.1.2 * p 0 :=
    fun v e z p hp he => by
      obtain ⟨s, hs, h⟩ := exists_end_of_starPort (hPS v) hp he
      exact ⟨⟨(e, s), hs⟩, rfl, h⟩
  have hmid : ∀ e z p, mid e z = Γ.tube e p → midScale b (ΦM (halfTurnCube z)) = p :=
    fun e z p he => (Γ.isPositiveEmbedding_tube e).1.injective he
  refine ⟨
    { star := star
      mid := mid
      exit := fun h => xS (Γ.endPoint h) ⟨h, rfl⟩
      top := fun h => -xM h.2
      scale := k
      size := η
      band := β
      lane := k * η / 2
      collar := η / 2
      scale_pos := hk
      band_pos := hβ
      band_lt_size := hβη
      size_le := by linarith
      scale_mul_le := by linarith [mul_add k η β]
      lane_pos := by positivity
      lane_le := by linarith [mul_pos hk hη]
      lane_le_one := by linarith
      collar_pos := by linarith
      isPositiveEmbedding_star := fun v => (hPS v).isPositiveEmbedding.comp
        (Γ.isPositiveEmbedding_ball v).2.1 (Γ.isPositiveEmbedding_ball v).1.injective
        (Γ.isPositiveEmbedding_ball v).isOrientationPreserving
      isPositiveEmbedding_mid := fun e => ?_
      range_star := fun v => ?_
      range_mid := fun e => ?_
      exit_mem := fun h => (hPS _).abs_add_lt ⟨h, rfl⟩
      top_mem := fun h => by rw [abs_neg]; exact hPM.abs_add_lt h.2
      exit_sep := fun h h' hne hv => ?_
      top_sep := fun e => ?_
      star_eq := fun e s z h0 h1 h2 =>
        starPort_eq (hPS _) (hcS' _) hk (by linarith) rfl h0 h1 h2
      mid_eq := fun e s z h0 h1 h2 => congrArg (Γ.tube e)
        (midPort_eq hPM hcM' hb hk (by linarith) h0 h1 h2)
      star_slab := fun v e z hz p hp he => ?_
      mid_slab := fun e z hz p hp he => by
        rw [← hmid e z p he]; exact midPort_slab hPM hb hz
      star_central := fun h q hq0 hq1 hq2 => ?_
      mid_central := fun e q hq0 hq1 hq2 => ?_
      star_ball := fun v => ?_
      star_lane := fun e s p hp hs hp0 hp1 hp2 =>
        starPort_lane (hPS _) (hcS' _) hk rfl hp hs hp1 hp2
      mid_lane := fun e p hp hp0 hp1 hp2 => ?_ }⟩
  · exact (((hPM.isPositiveEmbedding.comp (isPositiveEmbedding_midScale hb).2.1
      (isPositiveEmbedding_midScale hb).1.injective
      (isPositiveEmbedding_midScale hb).isOrientationPreserving).comp
      (Γ.isPositiveEmbedding_tube e).2.1 (Γ.isPositiveEmbedding_tube e).1.injective
      (Γ.isPositiveEmbedding_tube e).isOrientationPreserving)).comp_halfTurnCube
  · rintro _ ⟨z, rfl⟩
    exact ⟨ΦS v z, mem_ball_zero_iff.2 (((hPS v).norm_lt z).trans_le (by norm_num)), rfl⟩
  · rintro _ ⟨z, rfl⟩
    exact ⟨_, midPort_mem hPM hb (by linarith) _, rfl⟩
  · have hx : ∀ w (a : {a : Γ.Edge × Bool // Γ.endPoint a = w}),
        xS (Γ.endPoint a.1) ⟨a.1, rfl⟩ = xS w a := by rintro w ⟨a, rfl⟩; rfl
    have := (hPS _).apart ⟨h, rfl⟩ ⟨h', hv.symm⟩ fun he => hne (congrArg Subtype.val he)
    rwa [← hx _ ⟨h', hv.symm⟩] at this
  · have hsign : ∀ s, 0 < endSign s * xM s := fun s => by
      have h := congrArg (fun p : StarCube.Space => p 0) (hM.angle_eq s)
      simp only [exitAngle, radialVector, Matrix.cons_val_zero] at h
      rw [show Real.pi / 2 + Real.pi + 2 * Real.arctan (LM * xM s) =
        (2 * Real.arctan (LM * xM s) + Real.pi) + Real.pi / 2 by ring,
        Real.cos_add_pi_div_two, Real.sin_add_pi, neg_neg, Real.sin_two_mul, Real.sin_arctan,
        Real.cos_arctan] at h
      have hX : endSign s = xM s * (2 * LM / (√(1 + (LM * xM s) ^ 2) *
          √(1 + (LM * xM s) ^ 2))) := by
        rw [show endSign s = Real.cos (midAngle s) by cases s <;> simp [midAngle, endSign]]
        exact h.trans (by field_simp)
      have hp : 0 < 2 * LM / (√(1 + (LM * xM s) ^ 2) * √(1 + (LM * xM s) ^ 2)) := by
        have := hM.length_pos
        positivity
      have := mul_pos hp (mul_self_pos.2 (show xM s ≠ 0 from fun h0 => by
        cases s <;> simp [h0, endSign] at hX))
      rw [hX]
      linarith
    have h := hPM.apart true false (by simp)
    have h1 := hsign true
    have h2 := hsign false
    simp [endSign] at h1 h2
    rw [abs_of_pos (by linarith)] at h
    linarith
  · obtain ⟨a, rfl, ha⟩ := hstar v e z p hp he
    exact ⟨a.1.2, a.2, by linarith [(hPS v).axial_le a hz]⟩
  · rintro ⟨z, hz, hzq⟩
    obtain ⟨p, hp, hpe⟩ : mid h.1 z ∈ Γ.tube h.1 '' openSlab :=
      ⟨_, (midPort_mem hPM hb (by linarith) _).1, rfl⟩
    obtain ⟨a, ha1, ha⟩ := hstar _ _ q p hp (hzq.symm.trans hpe.symm)
    have hp0 := (hmid _ _ _ hpe.symm) ▸ midPort_slab hPM hb hz
    have hqbox : q ∈ closedBox := fun j => by
      fin_cases j
      · exact hq0.trans (by norm_num)
      · show |q 1| ≤ 1
        exact abs_le.2 ⟨by linarith [hq1.1], by linarith [hq1.2]⟩
      · simp [hq2]
    have := hmS _ a q hqbox hq1.1
    have hs : endSign a.1.2 * p 0 ≤ |p 0| :=
      (le_abs_self _).trans_eq (by rw [abs_mul, (endSign_sq _).2, one_mul])
    linarith
  · refine ⟨_, (midPort_mem hPM hb (by linarith) _).1, ?_, rfl⟩
    have hqbox : halfTurnCube q ∈ closedBox := fun j => by
      rw [abs_halfTurnCube]
      fin_cases j
      · exact hq0.trans (by norm_num)
      · show |q 1| ≤ 1
        exact abs_le.2 ⟨by linarith [hq1.1], by linarith [hq1.2]⟩
      · simp [hq2]
    have hlow : -1 + η ≤ halfTurnCube q 1 := by simp [halfTurnCube]; linarith [hq1.2]
    have h1 := hmM true _ hqbox hlow
    have h2 := hmM false _ hqbox hlow
    rw [(coord_midAngle _ _).1] at h1 h2
    simp [endSign] at h1 h2
    have := abs_le.1 ((midStretch_spec hb).2.2.1 (ΦM (halfTurnCube q) 0))
    simp [midScale]
    exact abs_lt.2 ⟨by linarith, by linarith⟩
  · rw [image_comp]
    refine image_mono ((hPS v).inner_subset.trans (image_mono ?_))
    exact fun z hz => ⟨hz.1, by linarith [hz.2]⟩
  · obtain ⟨hin, hout⟩ := midPort_lane hPM hcM' hb (by linarith) hk hp0 hp1 hp2
    refine ⟨fun h => ?_, fun z hz he => hout z hz (hmid e z p he)⟩
    obtain ⟨z, hz, hzp⟩ := hin h
    exact ⟨z, hz, congrArg (Γ.tube e) hzp⟩

end GraphModel

end Canon.Skein
