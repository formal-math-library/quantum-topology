import Canon.Other.Proofs.Lemmas.Skein.Finiteness.BandEvaluation.PillowShape
import Canon.Other.Proofs.Lemmas.Skein.Finiteness.BandEvaluation.Chart

/-!
# Diagrams on the pillow

Seen from a point at half the thickness above the centre of a vertex, the arcs of diagrams on
either side lie on the pillow with its arms along the ports, framed outwards. Along a slab the
section of the pillow is one ellipse; it carries the strands of the diagrams and the middle plane
of the box of the band near the row, and near the ports it is the section of an arm.
-/

noncomputable section

open Set Real Metric Bundle
open scoped Manifold ContDiff

namespace Canon.Skein

open LineKink (Space framed)

/-- A point of the ellipse across a slab with half width `w`, for a pillow of thickness `c`, with
a vector in the plane across the slab that points out of it. -/
def IsOnSection (w c : ℝ) (p v : Space) : Prop :=
  v 0 = 0 ∧ (2 * (w * p 2 - c / 2) / c) ^ 2 + (w * p 1 / c) ^ 2 = 1 ∧
    0 < 4 * (w * p 2 - c / 2) * (w * v 2) + w * p 1 * (w * v 1)

/-- The vertical has neither depth nor lateral part in any direction. -/
theorem coord_up (α : ℝ) :
    axialCoord α !₂[(0 : ℝ), 0, 1] = 0 ∧ lateralCoord α !₂[(0 : ℝ), 0, 1] = 0 := by
  simp [axialCoord_apply, lateralCoord_apply]

/-- The centre of the pillow is at half its thickness. -/
theorem norm_pillowCentre {c : ℝ} (hc : 0 ≤ c) : ‖pillowCentre c‖ = c / 2 := by
  simp [pillowCentre, EuclideanSpace.norm_eq, Fin.sum_univ_three,
    Real.sqrt_sq (show (0 : ℝ) ≤ c / 2 by linarith)]

/-- The ball about the centre of a thin pillow is in the ball of radius three. -/
theorem norm_le_three_of_near {c : ℝ} (hc : 0 ≤ c) (hc1 : c ≤ 1 / 32) {q : Space}
    (hq : ‖q - pillowCentre c‖ ≤ 29 / 10) : ‖q‖ ≤ 3 := by
  linarith [norm_le_norm_sub_add q (pillowCentre c), norm_pillowCentre hc]

/-- The coordinates of a point of the section are within the thickness. -/
theorem IsOnSection.abs_le {w c : ℝ} (hc : 0 < c) {p v : Space} (h : IsOnSection w c p v) :
    |w * p 2 - c / 2| ≤ c / 2 ∧ |w * p 1| ≤ c := by
  have h1 := abs_le_one_iff_mul_self_le_one.2
    (show (2 * (w * p 2 - c / 2) / c) * (2 * (w * p 2 - c / 2) / c) ≤ 1 by
      nlinarith [h.2.1, sq_nonneg (w * p 1 / c)])
  have h2 := abs_le_one_iff_mul_self_le_one.2
    (show (w * p 1 / c) * (w * p 1 / c) ≤ 1 by
      nlinarith [h.2.1, sq_nonneg (2 * (w * p 2 - c / 2) / c)])
  rw [abs_div, abs_of_pos hc, div_le_one hc] at h1 h2
  rw [abs_mul, abs_two] at h1
  exact ⟨by linarith, h2⟩

/-- A point over a leg, on either side of the pillow, with the framing there. -/
theorem isOnPillow_leg {κ : Type*} {θ : κ → ℝ} (x : κ) {c ν : ℝ} (hc : 0 < c) (hc1 : c ≤ 1 / 32)
    (hν : ν = 1 ∨ ν = -1) {P : ℝ × ℝ} (hP : |P.2| < c) (hP0 : P.2 ≠ 0)
    (hθ : ∀ q, axialCoord (θ x) q = axialCoord P.1 q ∧ lateralCoord (θ x) q = lateralCoord P.1 q)
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρ : ρ ≤ 5 / 2) :
    let q := fanPoint P ρ (legAngle P) + pillowHeight c ν 1 P.2 ρ • !₂[0, 0, 1]
    q ∈ ball (pillowCentre c) (29 / 10) ∧ IsOnPillow c θ q (legFraming ν P ρ) := by
  intro q
  obtain ⟨μ, hμ, hμ0, hμ1, hA, hL, hz⟩ := coord_fanPoint_legAngle P ρ hρ0
  obtain ⟨⟨hs0, hs1⟩, hs2, hs3⟩ := legSpread_spec hρ0
  have qA : axialCoord P.1 q = ρ * μ := by simp [q, hA, coord_up]
  have qL : lateralCoord P.1 q = P.2 * legSpread ρ * μ := by simp [q, hL, coord_up]
  set S := √(1 - (legLevel ρ * P.2 / c) ^ 2) with hS
  have hS0 : 0 < S := Real.sqrt_pos.2 (radicand_pos hc hP ρ)
  have hS2 : S ^ 2 = 1 - (legLevel ρ * P.2 / c) ^ 2 := Real.sq_sqrt (radicand_pos hc hP ρ).le
  have q2 : q 2 - c / 2 = ν * (c / 2 * S) := by
    simp [q, hz, pillowHeight, pillowHalfHeight, hS]
  have hν2 : ν ^ 2 = 1 := by rcases hν with rfl | rfl <;> norm_num
  have hLb : |P.2 * legSpread ρ * μ| ≤ 3 / 2 * c := by
    rw [abs_mul, abs_mul, abs_of_pos hs0, abs_of_pos hμ0]
    refine (mul_le_of_le_one_right (by positivity) hμ1).trans ?_
    rw [mul_comm (3 / 2 : ℝ)]
    exact mul_le_mul hP.le hs1 hs0.le hc.le
  refine ⟨?_, ?_⟩
  · rw [mem_ball_iff_norm]
    have hn := norm_sq_eq_coord P.1 (q - pillowCentre c)
    have e1 : axialCoord P.1 (q - pillowCentre c) = ρ * μ := by
      rw [map_sub, qA, show axialCoord P.1 (pillowCentre c) = 0 by
        simp [pillowCentre, axialCoord_apply], sub_zero]
    have e2 : lateralCoord P.1 (q - pillowCentre c) = P.2 * legSpread ρ * μ := by
      rw [map_sub, qL, show lateralCoord P.1 (pillowCentre c) = 0 by
        simp [pillowCentre, lateralCoord_apply], sub_zero]
    rw [e1, e2, show (q - pillowCentre c) 2 = q 2 - c / 2 by simp [pillowCentre], q2] at hn
    have h1 : (ρ * μ) ^ 2 ≤ (5 / 2) ^ 2 :=
      pow_le_pow_left₀ (by positivity) ((mul_le_of_le_one_right hρ0.le hμ1).trans hρ) 2
    have h2 : (P.2 * legSpread ρ * μ) ^ 2 ≤ (3 / 2 * c) ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) hLb 2
    have h3 : (ν * (c / 2 * S)) ^ 2 ≤ (c / 2) ^ 2 := by
      rw [mul_pow, hν2, one_mul, mul_pow, hS2]
      exact mul_le_of_le_one_right (sq_nonneg _) (by linarith [sq_nonneg (legLevel ρ * P.2 / c)])
    nlinarith [norm_nonneg (q - pillowCentre c), mul_self_le_mul_self hc.le hc1]
  rcases le_or_gt ρ (1 / 4) with h4 | h4
  · refine .inl ⟨?_, ?_, ?_⟩
    · rw [q2, mul_pow, hν2, one_mul, hS, (legLevel_spec ρ).2.1 (by linarith)]
      simp
    · have hn := norm_sq_eq_coord P.1 (q - q 2 • !₂[0, 0, 1])
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] at hn
      simp [coord_up, qA, qL] at hn
      have h1 : (ρ * μ) ^ 2 ≤ (1 / 4) ^ 2 :=
        pow_le_pow_left₀ (by positivity) ((mul_le_of_le_one_right hρ0.le hμ1).trans h4) 2
      have h2 : (P.2 * legSpread ρ * μ) ^ 2 ≤ (3 / 64) ^ 2 := by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hLb.trans (by linarith)) 2
      linarith
    · rw [q2, legFraming, (framingShare_spec ρ).2.1 (by linarith)]
      simp
      rcases hν with rfl | rfl <;> simp <;> positivity
  · have hμone : μ = 1 := by
      rw [hμ, (legWeight_spec ρ).2.2 (by linarith), sub_self, zero_div, add_zero]
    rw [hμone, mul_one] at qA
    rw [hμone, mul_one] at qL
    refine .inr ⟨x, ?_, ?_, ?_, .inl ?_, ?_⟩
    · rw [InArm, (hθ q).1, (hθ q).2, qA, qL]
      rw [hμone, mul_one] at hLb
      exact ⟨h4, by linarith⟩
    · rw [pillowGauge, (hθ q).1, (hθ q).2, qA, qL, q2, armFactor]
      rw [show 2 * (ν * (c / 2 * S)) / c = ν * S by field_simp,
        show legLevel ρ / legSpread ρ * (P.2 * legSpread ρ) / c = legLevel ρ * P.2 / c by
          field_simp, mul_pow, hν2, one_mul, hS2]
      ring
    · rw [(hθ _).1, legFraming]
      simp [coord_up, (coord_radialVector_add P.1).2.1]
    · intro h
      have : ν * (c / 2 * S) ≠ 0 := mul_ne_zero (by rcases hν with rfl | rfl <;> norm_num)
        (by positivity)
      exact this (by rw [← q2, h]; ring)
    · rw [(hθ q).1, (hθ q).2, (hθ _).2, qA, qL, q2, legFraming]
      simp [coord_up, (coord_radialVector_add P.1).1, (coord_radialVector (P.1 + π / 2)).2.2]
      obtain ⟨⟨f0, f1⟩, fz, -⟩ := framingShare_spec ρ
      have hsg : P.2 * Real.sign P.2 = |P.2| := by
        rcases lt_or_gt_of_ne hP0 with h | h
        · rw [Real.sign_of_neg h, abs_of_neg h]; ring
        · rw [Real.sign_of_pos h, abs_of_pos h]; ring
      rw [show 4 * (ν * (c / 2 * S)) * ((1 - framingShare ρ) * ν) +
          armFactor ρ ^ 2 * (P.2 * legSpread ρ * (framingShare ρ * Real.sign P.2)) =
          ν ^ 2 * (2 * c * S * (1 - framingShare ρ)) +
            armFactor ρ ^ 2 * legSpread ρ * framingShare ρ * (P.2 * Real.sign P.2) by ring,
        hν2, hsg, one_mul]
      rcases le_or_gt ρ 1 with h1 | h1
      · rw [fz h1]
        simp
        positivity
      · rw [(armFactor_spec hρ0).2.2 (by linarith), hs3 (by linarith)]
        rcases f1.lt_or_eq with hf | hf
        · have := mul_pos (mul_pos (mul_pos two_pos hc) hS0) (sub_pos.2 hf)
          positivity
        · rw [hf]
          simp [hP0]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {o : ManifoldOrientation I M}

namespace GraphModel

variable (Γ : GraphModel o) {a : Γ.Edge → ℕ} {c ν : ℝ}

/-- The directions of the ports at a vertex. -/
abbrev portDirection (v : Γ.Vertex) (x : {x : Γ.Edge × Bool // Γ.endPoint x = v}) : ℝ :=
  Γ.angle x.1

/-- A framed point on the pillow with arms at some vertex, within `29/10` of its centre. -/
def IsPillowPoint (c : ℝ) (z : TangentBundle I M) : Prop :=
  ∃ v q u, z = framed I (Γ.ball v) (q, u) ∧ q ∈ Metric.ball (pillowCentre c) (29 / 10) ∧
    IsOnPillow c (Γ.portDirection v) q u

/-- A framed point of the section of a slab, at a place of the slab in `S`. -/
def IsSlabPoint (c : ℝ) (e : Γ.Edge) (S : Set ℝ) (z : TangentBundle I M) : Prop :=
  ∃ p v, z = framed I (Γ.tube e) (p, v) ∧ p 0 ∈ S ∧ IsOnSection Γ.width c p v

variable {Γ}

/-- Channels at a vertex are told apart by the directions of their ports. -/
theorem areSeparated_portDirection (hc : Γ.IsNarrow c) (v : Γ.Vertex) :
    AreSeparated c (Γ.portDirection v) := fun x y q h1 h2 h3 h4 =>
  congrArg Γ.angle (hc.separated x.1 y.1 (x.2.trans y.2.symm) q h1 h2 h3 h4)

/-- An arc of a diagram on a side of the pillow lies on it. -/
theorem isPillowPoint_arcPiece (hc : Γ.IsNarrow c) (hν : ν = 1 ∨ ν = -1) (D : Γ.Diagram a)
    (y : Σ v, Fin (∑ j, Γ.portSizes a v j)) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    Γ.IsPillowPoint c (Γ.arcPiece c ν 1 D y t) := by
  obtain ⟨v, i⟩ := y
  set j := (D v).rowMap i
  set P := Γ.endLeg c (Γ.endAt v i) with hP
  set Q := Γ.endLeg c (Γ.endAt v j) with hQ
  have hD := isArcInterval_row i j
  have hpos := (Γ.isShadowAt_fanArc (c := c) v i j ht.1 ht.2).1
  obtain ⟨hsym, -, -, -, hmid⟩ :=
    arcDepth_spec hD (t := t) (by linarith [ht.1]) (by linarith [ht.2])
  refine ⟨v, pillowArc c ν 1 P Q (rowDepth i j) (rowGap (∑ l, Γ.portSizes a v l)) t,
    pillowArcFraming ν P Q (rowDepth i j) (rowGap (∑ l, Γ.portSizes a v l)) t,
    Γ.vertexArc_eq c ν 1 v P Q _ _ t, ?_⟩
  -- over one leg
  have hleg : ∀ k : Fin (∑ l, Γ.portSizes a v l), ∀ {ρ : ℝ}, 0 < ρ → ρ ≤ 5 / 2 →
      fanPoint (Γ.endLeg c (Γ.endAt v k)) ρ (legAngle (Γ.endLeg c (Γ.endAt v k))) +
          pillowHeight c ν 1 (Γ.endLeg c (Γ.endAt v k)).2 ρ • !₂[0, 0, 1] ∈
          Metric.ball (pillowCentre c) (29 / 10) ∧
        IsOnPillow c (Γ.portDirection v) (fanPoint (Γ.endLeg c (Γ.endAt v k)) ρ
          (legAngle (Γ.endLeg c (Γ.endAt v k))) +
          pillowHeight c ν 1 (Γ.endLeg c (Γ.endAt v k)).2 ρ • !₂[0, 0, 1])
          (legFraming ν (Γ.endLeg c (Γ.endAt v k)) ρ) := fun k ρ h0 h1 =>
    isOnPillow_leg (θ := Γ.portDirection v) ⟨(Γ.endAt v k).1, (Γ.portOrder v _).2⟩ hc.pos
      hc.le_one hν (Γ.endLeg_spec hc _).1 (Γ.endLeg_spec hc _).2.1
      (fun q => ⟨(coord_portAngle (Γ.endAt v k).1 q).1.symm,
        (coord_portAngle (Γ.endAt v k).1 q).2.symm⟩) h0 h1
  rcases le_or_gt t (9 / 20) with h | h
  · obtain ⟨e1, e2⟩ := pillowArc_eq_of_le (c := c) (ν := ν) (r := 1) (P := P) (Q := Q)
      (D := rowDepth i j) (ε := rowGap (∑ l, Γ.portSizes a v l)) h
    rw [e1, e2]
    exact hleg i hpos (arcDepth_le_start hD ht.1 (by linarith)).1
  rcases le_or_gt (11 / 20) t with h' | h'
  · obtain ⟨s1, s2⟩ := pillowArc_symm (c := c) (ν := ν) (r := 1) (P := P) (Q := Q) hD
      (t := t) (by linarith [ht.1]) (by linarith [ht.2])
    obtain ⟨e1, e2⟩ := pillowArc_eq_of_le (c := c) (ν := ν) (r := 1) (P := Q) (Q := P)
      (D := rowDepth i j) (ε := rowGap (∑ l, Γ.portSizes a v l)) (t := 1 - t) (by linarith)
    rw [← s1, ← s2, e1, e2, hsym]
    exact hleg j hpos
      (hsym ▸ (arcDepth_le_start hD (t := 1 - t) (by linarith [ht.2]) (by linarith)).1)
  · obtain ⟨e1, e2⟩ := pillowArc_eq_of_mid (c := c) (ν := ν) (r := 1) (P := P) (Q := Q) hD
      (t := t) (by linarith) (by linarith)
    rw [e1, e2]
    set ρ := arcDepth (rowDepth i j) (rowGap (∑ l, Γ.portSizes a v l)) t with hρ
    have h8 : ρ ≤ 1 / 8 := (hmid (by linarith) (by linarith)).trans hD.le
    set α := (1 - arcShare t) * legAngle P + arcShare t * legAngle Q
    have hν2 : ν * ν = 1 := by rcases hν with rfl | rfl <;> norm_num
    refine ⟨?_, .inl ⟨?_, ?_, ?_⟩⟩
    · have e : ρ • radialVector α + (1 * (c / 2 + ν * (c / 2))) • !₂[0, 0, 1] - pillowCentre c =
          ρ • radialVector α + (ν * (c / 2)) • !₂[0, 0, 1] := by
        ext l
        fin_cases l <;> simp [pillowCentre, radialVector]
      rw [mem_ball_iff_norm, e]
      refine (norm_add_le _ _).trans_lt ?_
      have h1 : ‖radialVector α‖ = 1 := by
        simp [EuclideanSpace.norm_eq, Fin.sum_univ_three, radialVector]
      have h2 : ‖(!₂[0, 0, 1] : Space)‖ = 1 := by simp [EuclideanSpace.norm_eq, Fin.sum_univ_three]
      rw [norm_smul, norm_smul, h1, h2, Real.norm_of_nonneg hpos.le, Real.norm_eq_abs, abs_mul]
      rcases hν with rfl | rfl <;> simp [abs_of_pos (half_pos hc.pos)] <;> linarith [hc.le_one]
    · simp [radialVector, mul_pow]
      rw [show ν ^ 2 = 1 by rw [sq]; exact hν2, one_mul]
    · simp [radialVector]
      rw [show (ρ * cos α) ^ 2 + (ρ * sin α) ^ 2 = ρ ^ 2 by
        linear_combination ρ ^ 2 * Real.cos_sq_add_sin_sq α]
      exact (pow_le_pow_left₀ hpos.le h8 2).trans_lt (by norm_num)
    · simp [radialVector]
      rw [show ν * (c / 2) * ν = ν * ν * (c / 2) by ring, hν2]
      linarith [hc.pos]

/-- A strand of a diagram on a side of the pillow runs on the section of its slab. -/
theorem isSlabPoint_strandPiece (hc : Γ.IsNarrow c) (hν : ν = 1 ∨ ν = -1) (x : Γ.StrandEnd a)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    Γ.IsSlabPoint c x.1.1 (Icc (-(3 / 2)) (3 / 2)) (Γ.strandPiece c ν 1 x t) := by
  have hν1 : |ν| ≤ 1 := by rcases hν with rfl | rfl <;> simp
  obtain ⟨-, h1, h0, h2⟩ := Γ.strandPoint_spec hc hν1 ⟨zero_le_one, le_rfl⟩ x ht
  obtain ⟨hl, hl0, -⟩ := Γ.endLeg_spec hc x
  refine ⟨_, _, Γ.strandPiece_eq c ν 1 x t, abs_le.1 h0, by simp, ?_, ?_⟩
  · rw [h1, h2, pillowHeight, pillowHalfHeight, (legLevel_spec 1).2.2 (by norm_num), one_mul,
      one_mul, add_sub_cancel_left]
    have hν2 : ν ^ 2 = 1 := by rcases hν with rfl | rfl <;> norm_num
    have hr := radicand_pos hc.pos hl 1
    rw [(legLevel_spec 1).2.2 (by norm_num), one_mul] at hr
    rw [show 2 * (ν * (c / 2 * √(1 - ((Γ.endLeg c x).2 / c) ^ 2))) / c =
      ν * √(1 - ((Γ.endLeg c x).2 / c) ^ 2) by field_simp [hc.pos.ne'], mul_pow, hν2, one_mul,
      Real.sq_sqrt hr.le, div_pow, div_pow, sq_abs]
    ring
  · have := Γ.width_pos
    rw [h1]
    simp [this.ne']
    exact hl0

/-- A point on the pillow over a slab is there beyond `11/10`. -/
theorem IsPillowPoint.lt_abs_fst (hc : Γ.IsNarrow c) {z : TangentBundle I M}
    (h : Γ.IsPillowPoint c z) {e : Γ.Edge} {p : Space} (hp : p ∈ closedSlab)
    (hz : z.proj = Γ.tube e p) : 11 / 10 < |p 0| := by
  obtain ⟨v, q, u, rfl, hq, -⟩ := h
  rw [mem_ball_iff_norm] at hq
  have hn : ‖q‖ ≤ 3 := norm_le_three_of_near hc.pos.le hc.le_one hq.le
  obtain ⟨s, -, -, hA, -, -⟩ := coord_of_ball_eq_tube hn hp hz
  have h2 := sq_coord_le (Γ.angle (e, s)) (q - pillowCentre c)
  rw [map_sub, hA, show axialCoord (Γ.angle (e, s)) (pillowCentre c) = 0 by
    simp [pillowCentre, axialCoord_apply]] at h2
  have h3 : endSign s * p 0 ≤ |p 0| := (le_abs_self _).trans_eq (by
    rw [abs_mul, (endSign_sq s).2, one_mul])
  linarith

/-- A point on the pillow over the middle of a slab is on the section of the slab. -/
theorem IsPillowPoint.isOnSection (hc : Γ.IsNarrow c) {e : Γ.Edge} {p v : Space}
    (h : Γ.IsPillowPoint c (framed I (Γ.tube e) (p, v))) (hp : p ∈ openSlab)
    (hp1 : Γ.width * |p 1| ≤ 2 * c) : IsOnSection Γ.width c p v ∧ 11 / 10 < |p 0| := by
  have hps : p ∈ closedSlab := ⟨hp.1.le, hp.2.1.le, hp.2.2.le⟩
  refine ⟨?_, h.lt_abs_fst hc hps rfl⟩
  obtain ⟨w, q, u, he, hq, hon⟩ := h
  rw [mem_ball_iff_norm] at hq
  have hn : ‖q‖ ≤ 3 := norm_le_three_of_near hc.pos.le hc.le_one hq.le
  obtain ⟨s, hw, hs, hA, hL, -⟩ :=
    coord_of_ball_eq_tube hn hps (congrArg (·.proj) he).symm
  have hA2 : 2 < axialCoord (Γ.angle (e, s)) q := by
    rw [hA]
    have : endSign s * p 0 ≤ |p 0| := (le_abs_self _).trans_eq (by
      rw [abs_mul, (endSign_sq s).2, one_mul])
    linarith [hp.1]
  have hne : endSign s * p 0 ≠ 1 / 2 := fun h' => by
    have h2 := sq_coord_le (Γ.angle (e, s)) (q - pillowCentre c)
    rw [map_sub, hA, show axialCoord (Γ.angle (e, s)) (pillowCentre c) = 0 by
      simp [pillowCentre, axialCoord_apply]] at h2
    linarith
  subst hw
  rw [Γ.framed_tube_eq_ball e s hp (lt_of_le_of_ne hs (Ne.symm hne))] at he
  have hinj := injective_tangentMap (Γ.isPositiveEmbedding_ball (Γ.endPoint (e, s))).1.injective
    (fun x => ((Γ.isPositiveEmbedding_ball _).bijective_mfderiv x).injective) he
  obtain ⟨hq', hu'⟩ := TotalSpace.mk.inj hinj
  obtain rfl := hq'
  obtain rfl := eq_of_heq hu'
  obtain ⟨eA, eL, e2⟩ := coord_portMap Γ.width (Γ.angle (e, s)) s p
  rcases hon with ⟨-, hr, -⟩ | ⟨x, ⟨hxA, hxL⟩, hG, hu0, -, hpos⟩
  · have := sq_axialCoord_le (Γ.angle (e, s)) (portMap Γ.width (Γ.angle (e, s)) s p)
    nlinarith
  have hx : Γ.angle (e, s) = Γ.portDirection _ x :=
    congrArg Γ.angle (hc.separated (e, s) x.1 x.2.symm _ (hL.le.trans hp1) (by linarith)
      hxL.le (by linarith))
  rw [← hx] at hG hu0 hpos
  have h34 : 3 / 4 ≤ 4 - endSign s * p 0 := by linarith
  rw [pillowGauge, eA, eL, e2, (armFactor_spec (by linarith)).2.2 h34] at hG
  simp only [map_add, map_sub, map_smul, smul_eq_mul, (coord_radialVector _).1,
    (coord_radialVector_add _).2.1] at hu0
  simp [coord_up, endSign] at hu0
  rw [eA, eL, e2, (armFactor_spec (by linarith)).2.2 h34] at hpos
  simp [coord_up, (coord_radialVector _).2.1, (coord_radialVector_add _).1,
    (coord_radialVector _).2.2] at hpos
  refine ⟨?_, ?_, ?_⟩
  · cases s <;> simpa [endSign] using hu0
  · rw [← hG]
    rcases s with _ | _ <;> simp [endSign, neg_div]
  · cases s <;> simp [endSign] at hpos <;> linarith

/-- A point of the section of a slab near a port is on an arm of the pillow. -/
theorem IsSlabPoint.isPillowPoint (hc : Γ.IsNarrow c) {e : Γ.Edge} {z : TangentBundle I M}
    (h : Γ.IsSlabPoint c e {x | 23 / 20 ≤ |x| ∧ |x| < 2} z) : Γ.IsPillowPoint c z := by
  obtain ⟨p, v, rfl, ⟨hlo, hhi⟩, hsec⟩ := h
  obtain ⟨b2, b1⟩ := hsec.abs_le hc.pos
  obtain ⟨hv0, hgauge, hpos⟩ := hsec
  have hw := Γ.width_pos
  obtain ⟨s, hs⟩ : ∃ s, endSign s * p 0 = |p 0| := by
    rcases le_total 0 (p 0) with h | h
    · exact ⟨true, by simp [endSign, abs_of_nonneg h]⟩
    · exact ⟨false, by simp [endSign, abs_of_nonpos h]⟩
  have hp : p ∈ openSlab := by
    rw [abs_le] at b1 b2
    refine ⟨hhi, abs_lt.2 ⟨?_, ?_⟩, abs_lt.2 ⟨?_, ?_⟩⟩ <;>
      refine lt_of_mul_lt_mul_left ?_ hw.le <;> linarith [hc.le_width, hc.pos]
  refine ⟨_, _, _, Γ.framed_tube_eq_ball e s hp (by linarith) v, ?_, .inr ⟨⟨(e, s), rfl⟩, ?_⟩⟩
  all_goals obtain ⟨eA, eL, e2⟩ := coord_portMap Γ.width (Γ.angle (e, s)) s p
  · rw [mem_ball_iff_norm]
    have hn := norm_sq_eq_coord (Γ.angle (e, s))
      (portMap Γ.width (Γ.angle (e, s)) s p - pillowCentre c)
    rw [show axialCoord (Γ.angle (e, s)) (portMap Γ.width (Γ.angle (e, s)) s p - pillowCentre c) =
        4 - |p 0| by
          rw [map_sub, eA, hs]
          simp [pillowCentre, axialCoord_apply],
      show lateralCoord (Γ.angle (e, s)) (portMap Γ.width (Γ.angle (e, s)) s p - pillowCentre c) =
        -(endSign s * (Γ.width * p 1)) by
          rw [map_sub, eL]
          simp [pillowCentre, lateralCoord_apply, mul_assoc],
      show (portMap Γ.width (Γ.angle (e, s)) s p - pillowCentre c) 2 = Γ.width * p 2 - c / 2 by
          simp [e2, pillowCentre]] at hn
    rw [neg_sq, mul_pow, sq (endSign s), (endSign_sq s).1, one_mul] at hn
    have h1 := pow_le_pow_left₀ (abs_nonneg _) b1 2
    have h2 := pow_le_pow_left₀ (abs_nonneg _) b2 2
    rw [sq_abs] at h1 h2
    nlinarith [norm_nonneg (portMap Γ.width (Γ.angle (e, s)) s p - pillowCentre c),
      mul_self_le_mul_self hc.pos.le hc.le_one,
      mul_self_le_mul_self (show 0 ≤ 4 - |p 0| by linarith)
        (show 4 - |p 0| ≤ 57 / 20 by linarith)]
  · have h34 : 3 / 4 < 4 - endSign s * p 0 := by linarith
    have hf := (armFactor_spec (show 0 < 4 - endSign s * p 0 by linarith)).2.2 h34.le
    refine ⟨⟨by rw [eA]; linarith, ?_⟩, ?_, ?_, .inr (by rw [eA]; exact h34), ?_⟩
    · rw [eL, abs_neg, mul_assoc, abs_mul, (endSign_sq s).2, one_mul]
      linarith [hc.pos]
    · rw [pillowGauge, eA, eL, e2, hf, one_mul, ← hgauge]
      rcases s with _ | _ <;> simp [endSign, neg_div]
    · simp [hv0, coord_up, (coord_radialVector_add _).2.1]
    · rw [eA, eL, e2, hf]
      simp [coord_up, (coord_radialVector _).2.1, (coord_radialVector_add _).1,
        (coord_radialVector _).2.2]
      cases s <;> simp [endSign] <;> linarith

end GraphModel

end Canon.Skein
