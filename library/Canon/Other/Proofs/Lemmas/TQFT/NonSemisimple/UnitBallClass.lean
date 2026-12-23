import Canon.Other.Proofs.Lemmas.Manifold.Relative.Homotopy
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.UnitBall

/-!
# The class of the ball with one arc is determined on the sphere

Inversion about the second end of the orthogonal arc takes the sphere to a plane and the arc to a
half line orthogonal to it. Pushing straight onto the plane deforms the ball without the arc into
the sphere without the two ends, fixing the sphere. So a class of the complement of the arc
relative to the base point is determined by its restriction to the sphere.

## Main results

* `Canon.BallArc.exists_pushToSphere`
* `Canon.BallArc.eq_of_map_outPunctured_eq`
-/

noncomputable section

open Set Function Metric
open scoped Manifold ContDiff unitInterval

namespace Canon.BallArc

/-- Three-space. -/
private abbrev V := EuclideanSpace ℝ (Fin 3)

lemma norm_sq_apply (p : V) : ‖p‖ ^ 2 = p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 := by
  simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]

/-- The square of the distance from the second end of the arc is positive off that end. -/
lemma sq_dist_secondEnd_pos {q : V} (hq : q ≠ !₂[4 / 5, 0, 3 / 5]) :
    0 < (q 0 - 4 / 5) ^ 2 + q 1 ^ 2 + (q 2 - 3 / 5) ^ 2 := by
  refine lt_of_lt_of_eq (pow_pos (norm_pos_iff.2 (sub_ne_zero.2 hq)) 2) ?_
  rw [norm_sq_apply]
  simp

/-- In the inversion about the second end of the arc the function of the arc is affine. -/
lemma circleFunction_inverted {a b c : ℝ} (h : 0 < a ^ 2 + b ^ 2 + c ^ 2) :
    circleFunction !₂[4 / 5 + a / (a ^ 2 + b ^ 2 + c ^ 2), b / (a ^ 2 + b ^ 2 + c ^ 2),
      3 / 5 + c / (a ^ 2 + b ^ 2 + c ^ 2)] =
      ⟨-(1 - 8 / 3 * (-3 / 5 * a + 4 / 5 * c)) / (2 * (a ^ 2 + b ^ 2 + c ^ 2)),
        b / (a ^ 2 + b ^ 2 + c ^ 2)⟩ := by
  set q : V := !₂[4 / 5 + a / (a ^ 2 + b ^ 2 + c ^ 2), b / (a ^ 2 + b ^ 2 + c ^ 2),
    3 / 5 + c / (a ^ 2 + b ^ 2 + c ^ 2)]
  have hq : q 0 = 4 / 5 + a / (a ^ 2 + b ^ 2 + c ^ 2) ∧ q 1 = b / (a ^ 2 + b ^ 2 + c ^ 2) ∧
      q 2 = 3 / 5 + c / (a ^ 2 + b ^ 2 + c ^ 2) := ⟨rfl, rfl, rfl⟩
  refine Complex.ext ?_ hq.2.1
  show -(q 0 ^ 2 + q 1 ^ 2 + q 2 ^ 2 - 10 / 3 * q 2 + 1) / 2 = _
  rw [hq.1, hq.2.1, hq.2.2]
  field_simp
  ring

/-- The sum of squares of a point of a plane beside the origin is positive. -/
lemma sq_sum_pos_of_le {a b c : ℝ} (h : 4 / 5 * a + 3 / 5 * c + 1 / 2 ≤ 0) :
    0 < a ^ 2 + b ^ 2 + c ^ 2 := by
  nlinarith [sq_nonneg b, sq_nonneg (4 * c - 3 * a), sq_nonneg (4 * a + 3 * c)]

/-- The squared distance from the second end of the arc. -/
def secondEndDist (p : V) : ℝ := (p 0 - 4 / 5) ^ 2 + p 1 ^ 2 + (p 2 - 3 / 5) ^ 2

/-- The height above the plane that is the inverted sphere, along its normal. -/
def invertedHeight (p : V) : ℝ :=
  4 / 5 * ((p 0 - 4 / 5) / secondEndDist p) + 3 / 5 * ((p 2 - 3 / 5) / secondEndDist p) + 1 / 2

/-- A point pushed the fraction `s` of the way to the sphere along the circle through the second
end of the arc that meets the sphere there at right angles. -/
def pushPoint (s : ℝ) (p : V) : V :=
  let a := (p 0 - 4 / 5) / secondEndDist p - s * invertedHeight p * (4 / 5)
  let b := p 1 / secondEndDist p
  let c := (p 2 - 3 / 5) / secondEndDist p - s * invertedHeight p * (3 / 5)
  !₂[4 / 5 + a / (a ^ 2 + b ^ 2 + c ^ 2), b / (a ^ 2 + b ^ 2 + c ^ 2),
    3 / 5 + c / (a ^ 2 + b ^ 2 + c ^ 2)]

variable {p : V}

lemma invertedHeight_eq (hp : p ≠ !₂[4 / 5, 0, 3 / 5]) :
    invertedHeight p = (‖p‖ ^ 2 - 1) / (2 * secondEndDist p) := by
  have h : secondEndDist p ≠ 0 := (sq_dist_secondEnd_pos hp).ne'
  rw [invertedHeight, norm_sq_apply]
  field_simp
  simp only [secondEndDist]
  ring

lemma invertedHeight_nonpos (hp : p ≠ !₂[4 / 5, 0, 3 / 5]) (h : ‖p‖ ≤ 1) :
    invertedHeight p ≤ 0 := by
  rw [invertedHeight_eq hp]
  exact div_nonpos_of_nonpos_of_nonneg
    (by nlinarith [norm_nonneg p]) (mul_pos two_pos (sq_dist_secondEnd_pos hp)).le

lemma pushPoint_eq_self (hp : p ≠ !₂[4 / 5, 0, 3 / 5]) {s : ℝ} (h : s * invertedHeight p = 0) :
    pushPoint s p = p := by
  have hn := sq_dist_secondEnd_pos hp
  set N := secondEndDist p with hN
  have e : ((p 0 - 4 / 5) / N) ^ 2 + (p 1 / N) ^ 2 + ((p 2 - 3 / 5) / N) ^ 2 = 1 / N := by
    have : N ≠ 0 := hn.ne'
    field_simp
    rw [hN, secondEndDist]
    ring
  simp only [pushPoint, ← hN, h, zero_mul, sub_zero, e]
  have : N ≠ 0 := hn.ne'
  ext k
  fin_cases k <;> simp <;> field_simp <;> ring

lemma norm_pushPoint_sq (hp : p ≠ !₂[4 / 5, 0, 3 / 5]) (h : ‖p‖ ≤ 1) {s : ℝ} (hs : s ≤ 1) :
    ‖pushPoint s p‖ ≤ 1 ∧ (s = 1 → ‖pushPoint s p‖ = 1) ∧
      (circleFunction (pushPoint s p) = 0 → circleFunction p = 0) := by
  have hn : (0 : ℝ) < secondEndDist p := sq_dist_secondEnd_pos hp
  have hd := invertedHeight_nonpos hp h
  set N := secondEndDist p with hN
  set a := (p 0 - 4 / 5) / N - s * invertedHeight p * (4 / 5) with ha
  set b := p 1 / N with hb
  set c := (p 2 - 3 / 5) / N - s * invertedHeight p * (3 / 5) with hc
  have hlin : 4 / 5 * a + 3 / 5 * c + 1 / 2 = (1 - s) * invertedHeight p := by
    rw [ha, hc, invertedHeight, ← hN]
    ring
  have hle : 4 / 5 * a + 3 / 5 * c + 1 / 2 ≤ 0 :=
    hlin.trans_le (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 hs) hd)
  have hM := sq_sum_pos_of_le (b := b) hle
  have hP : pushPoint s p = !₂[4 / 5 + a / (a ^ 2 + b ^ 2 + c ^ 2), b / (a ^ 2 + b ^ 2 + c ^ 2),
      3 / 5 + c / (a ^ 2 + b ^ 2 + c ^ 2)] := rfl
  have hsq : ‖pushPoint s p‖ ^ 2 =
      1 + 2 * (4 / 5 * a + 3 / 5 * c + 1 / 2) / (a ^ 2 + b ^ 2 + c ^ 2) := by
    rw [hP, norm_sq_apply]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.vecHead,
      Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one]
    field_simp
    ring
  refine ⟨?_, fun h1 => ?_, fun e => ?_⟩
  · rw [← pow_le_one_iff_of_nonneg (norm_nonneg _) two_ne_zero, hsq]
    linarith [div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos zero_le_two hle) hM.le]
  · rw [← pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero, hsq, hlin, h1]
    simp
  · rw [hP, circleFunction_inverted hM] at e
    have hre : -(1 - 8 / 3 * (-3 / 5 * a + 4 / 5 * c)) / (2 * (a ^ 2 + b ^ 2 + c ^ 2)) = 0 :=
      congrArg Complex.re e
    have him : b / (a ^ 2 + b ^ 2 + c ^ 2) = 0 := congrArg Complex.im e
    rw [div_eq_zero_iff, or_iff_left (mul_pos two_pos hM).ne'] at hre
    rw [div_eq_zero_iff, or_iff_left hM.ne'] at him
    refine Complex.ext ?_ (show p 1 = 0 by simpa [hb, hn.ne'] using him)
    have hz : 1 - 8 / 3 * ((-3 / 5 * (p 0 - 4 / 5) + 4 / 5 * (p 2 - 3 / 5)) / N) = 0 := by
      have e' : -3 / 5 * a + 4 / 5 * c =
          (-3 / 5 * (p 0 - 4 / 5) + 4 / 5 * (p 2 - 3 / 5)) / N := by rw [ha, hc]; ring
      rw [← e']
      linarith
    field_simp at hz
    rw [hN, secondEndDist] at hz
    show -(p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 - 10 / 3 * p 2 + 1) / 2 = 0
    linarith

lemma continuousOn_pushPoint :
    ContinuousOn (fun q : ℝ × V => pushPoint q.1 q.2)
      {q | q.2 ≠ !₂[4 / 5, 0, 3 / 5] ∧ ‖q.2‖ ≤ 1 ∧ q.1 ≤ 1} := by
  intro q ⟨hp, hball, hs⟩
  refine ContinuousAt.continuousWithinAt ?_
  have hv : ∀ k, ContinuousAt (fun q : ℝ × V => q.2 k) q := fun k =>
    ((EuclideanSpace.proj (𝕜 := ℝ) k).continuous.comp continuous_snd).continuousAt
  have hN : secondEndDist q.2 ≠ 0 := (sq_dist_secondEnd_pos hp).ne'
  have hNc : ContinuousAt (fun q : ℝ × V => secondEndDist q.2) q :=
    ((((hv 0).sub continuousAt_const).pow 2).add ((hv 1).pow 2)).add
      (((hv 2).sub continuousAt_const).pow 2)
  have h0 : ContinuousAt (fun q : ℝ × V => (q.2 0 - 4 / 5) / secondEndDist q.2) q :=
    ((hv 0).sub continuousAt_const).div hNc hN
  have hb : ContinuousAt (fun q : ℝ × V => q.2 1 / secondEndDist q.2) q := (hv 1).div hNc hN
  have h2 : ContinuousAt (fun q : ℝ × V => (q.2 2 - 3 / 5) / secondEndDist q.2) q :=
    ((hv 2).sub continuousAt_const).div hNc hN
  have hd : ContinuousAt (fun q : ℝ × V => q.1 * invertedHeight q.2) q :=
    continuous_fst.continuousAt.mul
      (((continuousAt_const.mul h0).add (continuousAt_const.mul h2)).add continuousAt_const)
  have ha : ContinuousAt (fun q : ℝ × V => (q.2 0 - 4 / 5) / secondEndDist q.2 -
      q.1 * invertedHeight q.2 * (4 / 5)) q := h0.sub (hd.mul continuousAt_const)
  have hc : ContinuousAt (fun q : ℝ × V => (q.2 2 - 3 / 5) / secondEndDist q.2 -
      q.1 * invertedHeight q.2 * (3 / 5)) q := h2.sub (hd.mul continuousAt_const)
  have hM := ((ha.pow 2).add (hb.pow 2)).add (hc.pow 2)
  have hle : 4 / 5 * ((q.2 0 - 4 / 5) / secondEndDist q.2 - q.1 * invertedHeight q.2 * (4 / 5)) +
      3 / 5 * ((q.2 2 - 3 / 5) / secondEndDist q.2 - q.1 * invertedHeight q.2 * (3 / 5)) +
      1 / 2 ≤ 0 := by
    refine le_of_eq_of_le ?_ (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 hs)
      (invertedHeight_nonpos hp hball))
    rw [invertedHeight]
    ring
  have hMn := (sq_sum_pos_of_le (b := q.2 1 / secondEndDist q.2) hle).ne'
  refine (PiLp.continuous_toLp _ _).continuousAt.comp (continuousAt_pi.2 fun k => ?_)
  fin_cases k
  exacts [continuousAt_const.add (ha.div hM hMn), hb.div hM hMn,
    continuousAt_const.add (hc.div hM hMn)]

variable (r : ℕ) [r.AtLeastTwo]

/-- The complement of the arc is deformed into the sphere, fixing the sphere. -/
theorem exists_pushToSphere :
    ∃ H : C(I × (cobordism r).Complement, (cobordism r).Complement),
      (∀ z, H (0, z) = z) ∧ (∀ z, ‖domain.val (H (1, z)).1‖ = 1) ∧
        ∀ s z, ‖domain.val z.1‖ = 1 → H (s, z) = z := by
  have hne : ∀ z : (cobordism r).Complement, domain.val z.1 ≠ !₂[4 / 5, 0, 3 / 5] := fun z e =>
    z.2 ((mem_image r).2 ⟨1, right_mem_Icc.2 zero_le_one, point_one.trans e.symm⟩)
  have hball : ∀ z : (cobordism r).Complement, ‖domain.val z.1‖ ≤ 1 := fun z =>
    mem_closedBall_zero_iff.1 (domain.val_mem z.1)
  have key := fun (q : I × (cobordism r).Complement) =>
    norm_pushPoint_sq (hne q.2) (hball q.2) q.1.2.2
  have hcont : Continuous fun q : I × (cobordism r).Complement =>
      pushPoint q.1 (domain.val q.2.1) :=
    continuousOn_pushPoint.comp_continuous
      (f := fun q : I × (cobordism r).Complement => ((q.1 : ℝ), domain.val q.2.1))
      ((continuous_subtype_val.comp continuous_fst).prodMk
        (domain.continuous_val.comp (continuous_subtype_val.comp continuous_snd)))
      fun q => ⟨hne q.2, hball q.2, q.1.2.2⟩
  let pt : I × (cobordism r).Complement → domain.Space := fun q =>
    ⟨pushPoint q.1 (domain.val q.2.1), mem_closedBall_zero_iff.2 (key q).1⟩
  have hpt : ∀ q, domain.val (pt q) = pushPoint q.1 (domain.val q.2.1) := fun q => rfl
  have hoff : ∀ q, pt q ∈ (graph r).imageᶜ := fun q h => by
    have h' := (circleFunction_val_eq_zero r (z := pt q)).2 h
    rw [hpt] at h'
    exact q.2.2 ((circleFunction_val_eq_zero r (z := q.2.1)).1 ((key q).2.2 h'))
  have hptc : Continuous pt := domain.isEmbedding_val.continuous_iff.2 hcont
  let H : C(I × (cobordism r).Complement, (cobordism r).Complement) :=
    ⟨fun q => ⟨pt q, hoff q⟩, hptc.subtype_mk hoff⟩
  have hfix : ∀ q : I × (cobordism r).Complement,
      (q.1 : ℝ) * invertedHeight (domain.val q.2.1) = 0 → H q = q.2 := fun q h =>
    Subtype.ext (domain.val_injective ((hpt q).trans (pushPoint_eq_self (hne q.2) h)))
  exact ⟨H, fun z => hfix (0, z) (by simp),
    fun z => (congrArg norm (hpt (1, z))).trans ((key (1, z)).2.1 rfl),
    fun s z h => hfix (s, z) (by simp [invertedHeight_eq (hne z), h])⟩

/-- Classes of the complement of the arc with one restriction to the sphere are equal. -/
theorem eq_of_map_outPunctured_eq {c c' : RelativeCohomologyOne (cobordism r).Complement
      (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) (Subtype.val ⁻¹' (cobordism r).basePoints)}
    (h : RelativeCohomologyOne.map (cobordism r).outPunctured
        (cobordism r).mapsTo_outPunctured c =
      RelativeCohomologyOne.map (cobordism r).outPunctured
        (cobordism r).mapsTo_outPunctured c') : c = c' := by
  obtain ⟨H, hH0, hH1, hHfix⟩ := exists_pushToSphere r
  let y : (cobordism r).Complement → UnitSphere 2 := fun z =>
    ⟨domain.val (H (1, z)).1, mem_sphere_zero_iff_norm.2 (hH1 z)⟩
  have hy : ∀ z, bordism.outFace (y z) = (H (1, z)).1 := fun z => exists_outFace_eq (hH1 z)
  let ρ : C((cobordism r).Complement, (DecoratedSurface.gradingSphere r 0).Punctured) :=
    ⟨fun z => ⟨y z, fun hp => (H (1, z)).2 (hy z ▸
        ((Set.ext_iff.1 (cobordism r).image_inter_boundary _).2 (Or.inr ⟨_, hp, rfl⟩)).1)⟩,
      ((domain.continuous_val.comp (continuous_subtype_val.comp
        (H.continuous.comp (continuous_const.prodMk continuous_id)))).subtype_mk _).subtype_mk _⟩
  have hbase : ∀ z : (cobordism r).Complement, z.1 ∈ (cobordism r).basePoints →
      ‖domain.val z.1‖ = 1 := by
    rintro z (⟨x, -, -⟩ | ⟨x, -, hx⟩)
    · exact isEmptyElim (α := (ClosedOrientedManifold.empty 2).carrier) x
    · rw [← hx]
      exact (congrArg norm (val_outFace x)).trans (norm_eq_of_mem_sphere x)
  have hρ : MapsTo ρ (Subtype.val ⁻¹' (cobordism r).basePoints)
      (DecoratedSurface.gradingSphere r 0).baseSet := fun z hz => by
    show y z ∈ range (DecoratedSurface.gradingSphere r 0).basePoint
    rcases hz with ⟨x, -, -⟩ | ⟨x, hx, e⟩
    · exact isEmptyElim (α := (ClosedOrientedManifold.empty 2).carrier) x
    · have e' : y z = x := bordism.injective_outFace (by
        rw [hy, hHfix 1 z (hbase z (Or.inr ⟨x, hx, e⟩))]
        exact e.symm)
      exact e' ▸ hx
  have hcomp : MapsTo ((cobordism r).outPunctured.comp ρ)
      (Subtype.val ⁻¹' (cobordism r).basePoints) (Subtype.val ⁻¹' (cobordism r).basePoints) :=
    (cobordism r).mapsTo_outPunctured.comp hρ
  let F : ContinuousMap.Homotopy (ContinuousMap.id (cobordism r).Complement)
      ((cobordism r).outPunctured.comp ρ) :=
    { toContinuousMap := H
      map_zero_left := hH0
      map_one_left := fun z => Subtype.ext (hy z).symm }
  have key : ∀ e : RelativeCohomologyOne (cobordism r).Complement
      (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) (Subtype.val ⁻¹' (cobordism r).basePoints),
      e = RelativeCohomologyOne.map ρ hρ
        (RelativeCohomologyOne.map (cobordism r).outPunctured
          (cobordism r).mapsTo_outPunctured e) := fun e => by
    rw [RelativeCohomologyOne.map_map]
    conv_lhs => rw [← RelativeCohomologyOne.map_id e]
    exact RelativeCohomologyOne.map_eq_of_homotopy (mapsTo_id _) hcomp F (fun u z hz => by
      show (H (u, z)).1 ∈ (cobordism r).basePoints
      rw [hHfix u z (hbase z hz)]
      exact hz) e
  rw [key c, key c', h]

end Canon.BallArc

end
