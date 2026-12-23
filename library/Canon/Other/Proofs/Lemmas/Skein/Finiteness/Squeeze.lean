import Canon.Other.Proofs.Lemmas.Skein.Finiteness.SqueezeMaps
import Canon.Other.Proofs.Lemmas.Skein.Finiteness.SupportedFamilies
import Canon.Other.Proofs.Lemmas.Skein.Grading
import Canon.Other.Proofs.Lemmas.Skein.LocalModel.GraphModel
import Mathlib.Topology.MetricSpace.Thickening

/-!
# Squeezing flat sets of a graph model into any neighbourhood of its spine

The flat set of a graph model with radius `ρ` and width `c` lies at height zero: in each ball the
disc of radius `ρ` and the channels of half width `c` towards the ports, in each slab the strip
around the axis. For narrow channels a smooth family of injective immersions of the manifold keeps
the flat set of radius one inside itself and finally carries it into a given neighbourhood of the
spine: the channels are first narrowed along the slabs, then inside the balls, and then the discs
shrink.
-/

noncomputable section

open Set Filter Function Metric
open scoped Manifold ContDiff Topology

namespace Canon.Skein

/-- The coordinate along the direction of a given angle. -/
def axialCoord (θ : ℝ) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ :=
  Real.cos θ • EuclideanSpace.proj 0 + Real.sin θ • EuclideanSpace.proj 1

/-- The horizontal coordinate across the direction of a given angle. -/
def lateralCoord (θ : ℝ) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ :=
  -Real.sin θ • EuclideanSpace.proj 0 + Real.cos θ • EuclideanSpace.proj 1

lemma axialCoord_apply (θ : ℝ) (q : EuclideanSpace ℝ (Fin 3)) :
    axialCoord θ q = Real.cos θ * q 0 + Real.sin θ * q 1 := by simp [axialCoord]

lemma lateralCoord_apply (θ : ℝ) (q : EuclideanSpace ℝ (Fin 3)) :
    lateralCoord θ q = -Real.sin θ * q 0 + Real.cos θ * q 1 := by simp [lateralCoord]

/-- The direction across an angle has lateral coordinate one, axial coordinate and height zero. -/
lemma coord_radialVector_add (θ : ℝ) :
    lateralCoord θ (radialVector (θ + Real.pi / 2)) = 1 ∧
      axialCoord θ (radialVector (θ + Real.pi / 2)) = 0 ∧
      EuclideanSpace.proj (2 : Fin 3) (radialVector (θ + Real.pi / 2)) = (0 : ℝ) := by
  simp [lateralCoord_apply, axialCoord_apply, radialVector, Real.cos_add_pi_div_two,
    Real.sin_add_pi_div_two]
  constructor
  · linear_combination Real.sin_sq_add_cos_sq θ
  · ring

/-- The square of the norm in the coordinates of a direction. -/
lemma norm_sq_eq_coord (θ : ℝ) (q : EuclideanSpace ℝ (Fin 3)) :
    ‖q‖ ^ 2 = axialCoord θ q ^ 2 + lateralCoord θ q ^ 2 + q 2 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, axialCoord_apply, lateralCoord_apply]
  simp only [Real.norm_eq_abs, sq_abs]
  linear_combination -(q 0 ^ 2 + q 1 ^ 2) * Real.sin_sq_add_cos_sq θ

/-- A point is the combination of its three coordinates in the frame of a direction. -/
lemma coord_decomp (θ : ℝ) (q : EuclideanSpace ℝ (Fin 3)) :
    q = axialCoord θ q • radialVector θ + lateralCoord θ q • radialVector (θ + Real.pi / 2) +
      q 2 • !₂[0, 0, 1] := by
  ext i
  fin_cases i <;>
    simp [axialCoord_apply, lateralCoord_apply, radialVector, Real.cos_add_pi_div_two,
      Real.sin_add_pi_div_two]
  · linear_combination -q 0 * Real.sin_sq_add_cos_sq θ
  · linear_combination -q 1 * Real.sin_sq_add_cos_sq θ

/-- The coordinates of a glued point of a slab in the frame of its port. -/
lemma coord_portMap (w θ : ℝ) (s : Bool) (p : EuclideanSpace ℝ (Fin 3)) :
    axialCoord θ (portMap w θ s p) = 4 - endSign s * p 0 ∧
      lateralCoord θ (portMap w θ s p) = -(endSign s * w * p 1) ∧
      portMap w θ s p 2 = w * p 2 := by
  simp [portMap, lateralCoord_apply, axialCoord_apply, radialVector, Real.cos_add_pi_div_two,
    Real.sin_add_pi_div_two]
  constructor
  · linear_combination (4 - endSign s * p 0) * Real.sin_sq_add_cos_sq θ
  · linear_combination -(endSign s * w * p 1) * Real.sin_sq_add_cos_sq θ

/-- The sign of an end squares to one and has absolute value one. -/
lemma endSign_sq (s : Bool) : endSign s * endSign s = 1 ∧ |endSign s| = 1 := by
  cases s <;> simp [endSign]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {o : ManifoldOrientation I M}

namespace GraphModel

variable (Γ : GraphModel o)

/-- The channel condition: the point lies within `c` of a ray towards a port at `v`. -/
def InChannel (c : ℝ) (v : Γ.Vertex) (q : EuclideanSpace ℝ (Fin 3)) : Prop :=
  ∃ a, Γ.endPoint a = v ∧ |lateralCoord (Γ.angle a) q| ≤ c ∧ 0 ≤ axialCoord (Γ.angle a) q

/-- The flat set: discs of radius `ρ`, channels and strips of half width `c`, at height zero. -/
def flatSet (ρ c : ℝ) : Set M :=
  (⋃ v, Γ.ball v '' {q | q 2 = 0 ∧ ‖q‖ ≤ 3 ∧ (‖q‖ ≤ ρ ∨ Γ.InChannel c v q)}) ∪
    ⋃ e, Γ.tube e '' {p | p 2 = 0 ∧ |p 0| ≤ 2 ∧ |p 1| ≤ c / Γ.width}

/-- Narrow channels at one vertex meet only near its centre. -/
structure IsNarrow (c : ℝ) : Prop where
  pos : 0 < c
  le_width : c ≤ Γ.width / 4
  le_one : c ≤ 1 / 32
  separated : ∀ a b, Γ.endPoint a = Γ.endPoint b → ∀ q : EuclideanSpace ℝ (Fin 3),
    |lateralCoord (Γ.angle a) q| ≤ 2 * c → 1 / 4 ≤ axialCoord (Γ.angle a) q →
    |lateralCoord (Γ.angle b) q| ≤ 2 * c → 0 ≤ axialCoord (Γ.angle b) q → a = b

/-- Distinct ends at one vertex enter in distinct directions. -/
lemma radialVector_angle_injective {a b : Γ.Edge × Bool} (hv : Γ.endPoint a = Γ.endPoint b)
    (h : radialVector (Γ.angle a) = radialVector (Γ.angle b)) : a = b := by
  obtain ⟨e, s⟩ := a
  obtain ⟨e', s'⟩ := b
  set p : Bool → EuclideanSpace ℝ (Fin 3) := fun t => !₂[endSign t * (3 / 2), 0, 0]
  have hp : ∀ t, p t ∈ closedSlab := fun t => by
    simp [p, closedSlab, abs_mul, (endSign_sq t).2]; norm_num
  have hp0 : ∀ t, endSign t * p t 0 = 3 / 2 := fun t => by
    simp [p, ← mul_assoc, (endSign_sq t).1]
  have e1 := Γ.tube_eq_ball e s (p s) (hp s) (by rw [hp0]; norm_num)
  have e2 := Γ.tube_eq_ball e' s' (p s') (hp s') (by rw [hp0]; norm_num)
  have heq : Γ.tube e (p s) = Γ.tube e' (p s') := by
    rw [e1, e2, hv]
    congr 1
    simp [portMap, p, ← mul_assoc, (endSign_sq s).1, (endSign_sq s').1, h]
  obtain rfl : e = e' := by
    by_contra hne
    exact (Γ.disjoint_tube e e' hne).le_bot ⟨⟨p s, hp s, rfl⟩, p s', hp s', heq.symm⟩
  have h2 := congrArg (fun q : EuclideanSpace ℝ (Fin 3) => q 0)
    ((Γ.isPositiveEmbedding_tube e).1.injective heq)
  cases s <;> cases s' <;> first | rfl | (simp [p, endSign] at h2; norm_num at h2)

/-- All small enough widths are narrow. -/
theorem eventually_isNarrow : ∀ᶠ c in 𝓝[>] (0 : ℝ), Γ.IsNarrow c := by
  have hsep : ∀ᶠ c in 𝓝[>] (0 : ℝ), ∀ a b : Γ.Edge × Bool, Γ.endPoint a = Γ.endPoint b →
      ∀ q : EuclideanSpace ℝ (Fin 3), |lateralCoord (Γ.angle a) q| ≤ 2 * c →
        1 / 4 ≤ axialCoord (Γ.angle a) q → |lateralCoord (Γ.angle b) q| ≤ 2 * c →
        0 ≤ axialCoord (Γ.angle b) q → a = b := by
    simp only [eventually_all]
    intro a b hv
    set α := Γ.angle a
    set β := Γ.angle b
    have hexp : ∀ q, lateralCoord β q = axialCoord α q * Real.sin (α - β) +
        lateralCoord α q * Real.cos (α - β) ∧ axialCoord β q = axialCoord α q * Real.cos (α - β) -
        lateralCoord α q * Real.sin (α - β) := fun q => by
      simp only [lateralCoord_apply, axialCoord_apply, Real.sin_sub, Real.cos_sub]
      constructor
      · linear_combination -(-Real.sin β * q 0 + Real.cos β * q 1) * Real.sin_sq_add_cos_sq α
      · linear_combination -(Real.cos β * q 0 + Real.sin β * q 1) * Real.sin_sq_add_cos_sq α
    rcases eq_or_ne (Real.sin (α - β)) 0 with hs | hs
    · refine .of_forall fun c q _ hA _ hB => Γ.radialVector_angle_injective hv ?_
      obtain ⟨-, hq⟩ := hexp q
      have hc : Real.cos (α - β) = 1 := by
        have hsq := Real.sin_sq_add_cos_sq (α - β)
        rw [hs] at hsq hq
        nlinarith
      show radialVector α = radialVector β
      have h1 := Real.cos_add (α - β) β
      have h2 := Real.sin_add (α - β) β
      rw [sub_add_cancel, hs, hc, zero_mul, one_mul, sub_zero] at h1
      rw [sub_add_cancel, hs, hc, zero_mul, one_mul, zero_add] at h2
      simp [radialVector, h1, h2]
    · filter_upwards [nhdsWithin_le_nhds (gt_mem_nhds (show 0 < |Real.sin (α - β)| / 32 by
        positivity))] with c hc q hq hA hq' _
      obtain ⟨hl, -⟩ := hexp q
      have h1 : |lateralCoord α q * Real.cos (α - β)| ≤ 2 * c := by
        rw [abs_mul]
        exact (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)).trans hq
      have h2 : 1 / 4 * |Real.sin (α - β)| ≤ |axialCoord α q * Real.sin (α - β)| := by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_right (hA.trans (le_abs_self _)) (abs_nonneg _)
      have h3 : |axialCoord α q * Real.sin (α - β)| ≤ 2 * c + 2 * c := by
        rw [eq_sub_of_add_eq hl.symm]
        exact (abs_sub _ _).trans (add_le_add hq' h1)
      linarith [abs_pos.2 hs]
  filter_upwards [hsep, self_mem_nhdsWithin,
    nhdsWithin_le_nhds (gt_mem_nhds (show 0 < Γ.width / 4 from div_pos Γ.width_pos four_pos)),
    nhdsWithin_le_nhds (gt_mem_nhds (show (0 : ℝ) < 1 / 32 by norm_num))] with c h1 h2 h3 h4
  exact ⟨h2, h3.le, h4.le, h1⟩

variable {Γ} {c : ℝ}

/-- A point of a slab that is in a ball is glued to it at a port. -/
lemma coord_of_ball_eq_tube {v : Γ.Vertex} {e : Γ.Edge} {q p : EuclideanSpace ℝ (Fin 3)}
    (hq : ‖q‖ ≤ 3) (hp : p ∈ closedSlab) (h : Γ.ball v q = Γ.tube e p) :
    ∃ s, Γ.endPoint (e, s) = v ∧ 1 / 2 ≤ endSign s * p 0 ∧
      axialCoord (Γ.angle (e, s)) q = 4 - endSign s * p 0 ∧
      |lateralCoord (Γ.angle (e, s)) q| = Γ.width * |p 1| ∧ q 2 = Γ.width * p 2 := by
  obtain ⟨s, hs, hv, hq'⟩ :=
    Γ.eq_portMap_of_ball_eq_tube v e q (mem_closedBall_zero_iff.2 hq) p hp h
  obtain ⟨hA, hC, hz⟩ := coord_portMap Γ.width (Γ.angle (e, s)) s p
  rw [← hq'] at hA hC hz
  refine ⟨s, hv, hs, hA, ?_, hz⟩
  rw [hC, abs_neg, mul_assoc, abs_mul, (endSign_sq s).2, one_mul, abs_mul, abs_of_pos Γ.width_pos]

/-- A point shared by a ball and an open slab, brought towards the centre of the ball, is in the
open slab or within two of the centre along a port and within the width across it. -/
lemma ball_smul_cases {v : Γ.Vertex} {e : Γ.Edge} {q p : EuclideanSpace ℝ (Fin 3)} (hq : ‖q‖ ≤ 3)
    (hp : p ∈ openSlab) (he : Γ.ball v q = Γ.tube e p) {m : ℝ} (hm : 0 < m) (hm1 : m ≤ 1) :
    (∃ θ, |axialCoord θ (m • q)| ≤ 2 ∧ |lateralCoord θ (m • q)| < Γ.width ∧
        |(m • q) 2| < Γ.width) ∨
      ∃ p' ∈ openSlab, Γ.tube e p' = Γ.ball v (m • q) := by
  have hp' : p ∈ closedSlab := ⟨hp.1.le, hp.2.1.le, hp.2.2.le⟩
  obtain ⟨s, hs, hv, hport⟩ :=
    Γ.eq_portMap_of_ball_eq_tube v e q (mem_closedBall_zero_iff.2 hq) p hp' he
  subst hv hport
  have hw := Γ.width_pos
  obtain ⟨hA, hB, hZ⟩ := coord_portMap Γ.width (Γ.angle (e, s)) s p
  set q := portMap Γ.width (Γ.angle (e, s)) s p
  have hs2 : endSign s * p 0 < 2 := lt_of_le_of_lt
    ((le_abs_self _).trans (by rw [abs_mul, (endSign_sq s).2, one_mul])) hp.1
  have hsm : ∀ k, |p k| < 1 → |m * p k| < 1 := fun k hk => by
    rw [abs_mul, abs_of_pos hm]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (abs_nonneg _) hm1) hk
  rcases le_or_gt (m * (4 - endSign s * p 0)) 2 with hle | hgt
  · refine .inl ⟨Γ.angle (e, s), ?_, ?_, ?_⟩
    · rw [map_smul, hA, smul_eq_mul, abs_of_nonneg (mul_nonneg hm.le (by linarith))]
      exact hle
    · rw [map_smul, hB, smul_eq_mul, mul_neg, abs_neg,
        show m * (endSign s * Γ.width * p 1) = endSign s * Γ.width * (m * p 1) by ring, abs_mul,
        abs_mul, (endSign_sq s).2, one_mul, abs_of_pos hw]
      exact mul_lt_of_lt_one_right hw (hsm 1 hp.2.1)
    · rw [PiLp.smul_apply, smul_eq_mul, hZ, show m * (Γ.width * p 2) = Γ.width * (m * p 2) by ring,
        abs_mul, abs_of_pos hw]
      exact mul_lt_of_lt_one_right hw (hsm 2 hp.2.2)
  · set p' : EuclideanSpace ℝ (Fin 3) :=
      !₂[endSign s * (4 - m * (4 - endSign s * p 0)), m * p 1, m * p 2]
    have hm' := mul_le_mul hm1 (show 4 - endSign s * p 0 ≤ 7 / 2 by linarith)
      (show 0 ≤ 4 - endSign s * p 0 by linarith) zero_le_one
    have hp'' : p' ∈ openSlab := by
      refine ⟨?_, by simpa [p'] using hsm 1 hp.2.1, by simpa [p'] using hsm 2 hp.2.2⟩
      rw [show p' 0 = endSign s * (4 - m * (4 - endSign s * p 0)) by simp [p'], abs_mul,
        (endSign_sq s).2, one_mul, abs_lt]
      constructor <;> linarith
    have hport : portMap Γ.width (Γ.angle (e, s)) s p' = m • q := by
      simp only [q, portMap]
      ext k
      fin_cases k <;> simp [p', ← mul_assoc, (endSign_sq s).1] <;> ring
    refine .inr ⟨p', hp'', ?_⟩
    rw [← hport]
    refine Γ.tube_eq_ball e s p' ⟨hp''.1.le, hp''.2.1.le, hp''.2.2.le⟩ ?_
    simp [p', ← mul_assoc, (endSign_sq s).1]
    linarith

/-- A point over a channel far out is glued to a point over the strip of its slab. -/
lemma exists_tube_eq_of_channel (hc : Γ.IsNarrow c) {a : Γ.Edge × Bool}
    {q : EuclideanSpace ℝ (Fin 3)} (hz : |q 2| ≤ Γ.width) (hA : 2 ≤ axialCoord (Γ.angle a) q)
    (hA' : axialCoord (Γ.angle a) q ≤ 7 / 2) (hC : |lateralCoord (Γ.angle a) q| ≤ c) :
    ∃ p, Γ.width * p 2 = q 2 ∧ endSign a.2 * p 0 = 4 - axialCoord (Γ.angle a) q ∧
      Γ.width * |p 1| = |lateralCoord (Γ.angle a) q| ∧ p ∈ closedSlab ∧
      Γ.ball (Γ.endPoint a) q = Γ.tube a.1 p := by
  set A := axialCoord (Γ.angle a) q
  set C := lateralCoord (Γ.angle a) q
  set σ := endSign a.2
  have hσ : σ * σ = 1 ∧ |σ| = 1 := endSign_sq a.2
  have hw := Γ.width_pos
  set p : EuclideanSpace ℝ (Fin 3) := !₂[σ * (4 - A), -(σ * C / Γ.width), q 2 / Γ.width]
  have hp0 : σ * p 0 = 4 - A := by simp [p, ← mul_assoc, hσ.1]
  have hp1 : Γ.width * |p 1| = |C| := by
    simp [p, abs_mul, abs_div, hσ.2, abs_of_pos hw]; field_simp
  have hp : p ∈ closedSlab := by
    refine ⟨?_, ?_, by simpa [p, abs_div, abs_of_pos hw, div_le_one hw] using hz⟩
    · simp [p, abs_mul, hσ.2, abs_le]; constructor <;> linarith
    · have : Γ.width * |p 1| ≤ Γ.width * 1 := by rw [hp1]; linarith [hc.le_width]
      exact le_of_mul_le_mul_left this hw
  have hp2 : Γ.width * p 2 = q 2 := by simp [p]; field_simp
  refine ⟨p, hp2, hp0, hp1, hp, ?_⟩
  rw [Γ.tube_eq_ball a.1 a.2 p hp (by rw [hp0]; linarith), Prod.mk.eta]
  congr 1
  have hσw : σ * Γ.width * p 1 = -C := by
    simp [p]
    field_simp
    rw [pow_two, hσ.1]; ring
  conv_lhs => rw [coord_decomp (Γ.angle a) q, ← hp2]
  show _ = portMap Γ.width (Γ.angle a) a.2 p
  simp only [portMap]
  rw [hp0, hσw]
  module

/-- What membership of the flat set says at a point of a ball in coordinates. -/
lemma of_ball_mem_flatSet {ρ : ℝ} {v : Γ.Vertex} {q : EuclideanSpace ℝ (Fin 3)} (hc : Γ.IsNarrow c)
    (hq : ‖q‖ ≤ 3) (h : Γ.ball v q ∈ Γ.flatSet ρ c) :
    q 2 = 0 ∧ (‖q‖ ≤ ρ ∨ Γ.InChannel c v q) := by
  rcases h with h | h
  · obtain ⟨v', q', ⟨hz, hq', hcase⟩, he⟩ := mem_iUnion.1 h
    obtain rfl : v' = v := by
      by_contra hne
      exact (Γ.disjoint_ball v' v hne).le_bot
        ⟨⟨q', mem_closedBall_zero_iff.2 hq', he⟩, q, mem_closedBall_zero_iff.2 hq, rfl⟩
    obtain rfl := (Γ.isPositiveEmbedding_ball v').1.injective he
    exact ⟨hz, hcase⟩
  · obtain ⟨e, p, ⟨hz, hp0, hp1⟩, he⟩ := mem_iUnion.1 h
    have hp : p ∈ closedSlab := ⟨hp0, hp1.trans (by
      rw [div_le_one Γ.width_pos]; linarith [hc.le_width, Γ.width_pos]), by simp [hz]⟩
    obtain ⟨s, hv, hs, hA, hC, hz'⟩ := coord_of_ball_eq_tube hq hp he.symm
    refine ⟨by rw [hz', hz, mul_zero], .inr ⟨(e, s), hv, ?_, ?_⟩⟩
    · rw [hC, mul_comm]; exact (le_div_iff₀ Γ.width_pos).1 hp1
    · rw [hA]
      have : endSign s * p 0 ≤ |p 0| := by
        refine (le_abs_self _).trans ?_
        rw [abs_mul, (endSign_sq s).2, one_mul]
      linarith

/-- What membership of the flat set says at a point of a slab in coordinates. -/
lemma of_tube_mem_flatSet {e : Γ.Edge} {p : EuclideanSpace ℝ (Fin 3)} (hc : Γ.IsNarrow c)
    (hp : p ∈ closedSlab) (hp1 : |p 1| ≤ 2 * c / Γ.width) (h : Γ.tube e p ∈ Γ.flatSet 1 c) :
    p 2 = 0 ∧ |p 1| ≤ c / Γ.width := by
  have hw := Γ.width_pos
  rcases h with h | h
  · obtain ⟨v, q, ⟨hz, hq, hcase⟩, he⟩ := mem_iUnion.1 h
    obtain ⟨s, hv, hs, hA, hC, hz'⟩ := coord_of_ball_eq_tube hq hp he
    have hp0 : endSign s * p 0 ≤ 2 := by
      refine (le_abs_self _).trans ?_
      rw [abs_mul, (endSign_sq s).2, one_mul]
      exact hp.1
    refine ⟨(mul_eq_zero.1 (hz' ▸ hz)).resolve_left hw.ne', ?_⟩
    rcases hcase with hr | ⟨b, hb, hbC, hbA⟩
    · have := norm_sq_eq_coord (Γ.angle (e, s)) q
      nlinarith [norm_nonneg q, sq_nonneg (lateralCoord (Γ.angle (e, s)) q), sq_nonneg (q 2)]
    · obtain rfl : (e, s) = b := hc.separated _ _ (hv.trans hb.symm) q
        (by rw [hC]; exact (mul_comm _ _).trans_le ((le_div_iff₀ hw).1 hp1))
        (by linarith) (hbC.trans (by linarith [hc.pos])) hbA
      rw [hC, mul_comm] at hbC
      exact (le_div_iff₀ hw).2 hbC
  · obtain ⟨e', p', ⟨hz, hp0, hp1'⟩, he⟩ := mem_iUnion.1 h
    obtain rfl : e' = e := by
      by_contra hne
      exact (Γ.disjoint_tube e' e hne).le_bot ⟨⟨p', ⟨hp0, hp1'.trans (by
        rw [div_le_one hw]; linarith [hc.le_width]), by simp [hz]⟩, he⟩, p, hp, rfl⟩
    obtain rfl := (Γ.isPositiveEmbedding_tube e').1.injective he
    exact ⟨hz, hp1'⟩

/-- A coordinate of space is at most the norm. -/
lemma sq_coord_le (θ : ℝ) (q : EuclideanSpace ℝ (Fin 3)) : axialCoord θ q ≤ ‖q‖ := by
  refine (le_abs_self _).trans ((sq_le_sq₀ (abs_nonneg _) (norm_nonneg q)).1 ?_)
  rw [sq_abs, norm_sq_eq_coord θ q]
  nlinarith [sq_nonneg (lateralCoord θ q), sq_nonneg (q 2)]

/-- A point of space within the given bounds on its coordinates lies in a centred ball. -/
lemma norm_le_of_coord {θ A B Z r : ℝ} {q : EuclideanSpace ℝ (Fin 3)} (hr : 0 ≤ r)
    (hA : |axialCoord θ q| ≤ A) (hB : |lateralCoord θ q| ≤ B) (hZ : |q 2| ≤ Z)
    (h : A ^ 2 + B ^ 2 + Z ^ 2 ≤ r ^ 2) : ‖q‖ ≤ r := by
  refine (sq_le_sq₀ (norm_nonneg q) hr).1 ?_
  rw [norm_sq_eq_coord θ q]
  nlinarith [pow_le_pow_left₀ (abs_nonneg _) hA 2, pow_le_pow_left₀ (abs_nonneg _) hB 2,
    pow_le_pow_left₀ (abs_nonneg _) hZ 2, sq_abs (axialCoord θ q), sq_abs (lateralCoord θ q),
    sq_abs (q 2)]

/-- The flat set after the slabs have been narrowed to `δ`: the channels are narrow from
`5 / 2` on. -/
def slabNarrowedSet (Γ : GraphModel o) (c δ : ℝ) : Set M :=
  (⋃ v, Γ.ball v '' {q | q 2 = 0 ∧ ‖q‖ ≤ 3 ∧ (‖q‖ ≤ 1 ∨ ∃ a, Γ.endPoint a = v ∧
      |lateralCoord (Γ.angle a) q| ≤ c ∧ 0 ≤ axialCoord (Γ.angle a) q ∧
      (5 / 2 ≤ axialCoord (Γ.angle a) q → |lateralCoord (Γ.angle a) q| ≤ δ))}) ∪
    ⋃ e, Γ.tube e '' {p | p 2 = 0 ∧ |p 0| ≤ 3 / 2 ∧ |p 1| ≤ δ / Γ.width}

variable [T2Space M]

/-- A compact part of the open thickening lies, outside the open slabs, in closed balls of a
radius less than three. -/
theorem exists_radius_of_compact (Γ : GraphModel o) {C : Set M} (hC : IsCompact C)
    (hCR : C ⊆ Γ.region) : ∃ c, 0 ≤ c ∧ c < 3 ∧
      ∀ x ∈ C, (∀ e, x ∉ Γ.tube e '' openSlab) → ∃ v, x ∈ Γ.ball v '' closedBall 0 c := by
  have hemb := fun v => (Γ.isPositiveEmbedding_ball v).1
  set C' : Set M := C \ ⋃ e, Γ.tube e '' openSlab
  have hopen : IsOpen (⋃ e, Γ.tube e '' openSlab) := isOpen_iUnion fun e =>
    (Γ.isPositiveEmbedding_tube e).1.isOpenMap _ (by
      simp only [openSlab, ofPred_and]
      exact (isOpen_lt (by fun_prop) continuous_const).inter
        ((isOpen_lt (by fun_prop) continuous_const).inter
          (isOpen_lt (by fun_prop) continuous_const)))
  have hbound : ∀ v, ∀ᶠ c in 𝓝[<] (3 : ℝ),
      Γ.ball v ⁻¹' C' ∩ closedBall 0 3 ⊆ closedBall 0 c := fun v => by
    obtain ⟨r, hr, hsub⟩ := exists_lt_subset_ball
      (((hC.diff hopen).isClosed.preimage (hemb v).continuous).inter
        (isClosed_closedBall (x := (0 : EuclideanSpace ℝ (Fin 3))) (ε := 3)))
      (x := (0 : EuclideanSpace ℝ (Fin 3))) (r := 3) fun q hq => by
        obtain ⟨⟨hx, hns⟩, hq3⟩ := hq
        rcases hCR hx with h | h
        · obtain ⟨v', q', hq', he⟩ := mem_iUnion.1 h
          obtain rfl : v' = v := by
            by_contra hne
            exact (Γ.disjoint_ball _ _ hne).le_bot
              ⟨⟨q', ball_subset_closedBall hq', he⟩, q, hq3, rfl⟩
          obtain rfl := (hemb v').injective he
          exact hq'
        · exact absurd h hns
    filter_upwards [nhdsWithin_le_nhds (eventually_ge_nhds hr)] with c hc
    exact hsub.trans (ball_subset_closedBall.trans (closedBall_subset_closedBall hc))
  obtain ⟨c, ⟨hcC, hc0⟩, hc3⟩ := (((eventually_all.2 hbound).and
    (nhdsWithin_le_nhds (eventually_ge_nhds (show (0 : ℝ) < 3 by norm_num)))).and
      self_mem_nhdsWithin).exists
  refine ⟨c, hc0, hc3, fun x hx hns => ?_⟩
  have hns' : x ∉ ⋃ e, Γ.tube e '' openSlab := by simpa using hns
  obtain ⟨v, q, hq, rfl⟩ := mem_iUnion.1 ((hCR hx).resolve_right hns')
  exact ⟨v, q, hcC v ⟨⟨hx, hns'⟩, ball_subset_closedBall hq⟩, rfl⟩

/-- The first stage narrows the strips along the slabs. -/
theorem exists_narrowSlabs (hc : Γ.IsNarrow c) {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) :
    ∃ k : ℝ → M → M, ContMDiff (𝓘(ℝ).prod I) I ∞ (fun p : ℝ × M => k p.1 p.2) ∧
      (∀ s, Injective (k s)) ∧ (∀ s x, Injective (mfderiv I I (k s) x)) ∧ k 0 = id ∧
      (∀ s x, x ∉ Γ.region → k s x = x) ∧
      (∀ s, MapsTo (k s) (Γ.flatSet 1 c) (Γ.flatSet 1 c)) ∧
      MapsTo (k 1) (Γ.flatSet 1 c) (Γ.slabNarrowedSet c (η * c)) := by
  have hw := Γ.width_pos
  have hcw : 0 < c / Γ.width := div_pos hc.pos hw
  have hd : c / Γ.width < 2 * c / Γ.width := div_lt_div_of_pos_right (by linarith [hc.pos]) hw
  have hd1 : 2 * c / Γ.width ≤ 1 := by rw [div_le_one hw]; linarith [hc.le_width]
  set ℓ : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := EuclideanSpace.proj 1
  set n : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 1 1
  set χ : EuclideanSpace ℝ (Fin 3) → ℝ := fun p =>
    evenCutoff (3 / 2) (19 / 10) (p 0) * evenCutoff (1 / 4) (1 / 2) (p 2)
  have hp0s : ContDiff ℝ ∞ fun p : EuclideanSpace ℝ (Fin 3) => p 0 :=
    (EuclideanSpace.proj (0 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff
  have hp2s : ContDiff ℝ ∞ fun p : EuclideanSpace ℝ (Fin 3) => p 2 :=
    (EuclideanSpace.proj (2 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff
  have hχs : ContDiff ℝ ∞ χ :=
    ((contDiff_evenCutoff (3 / 2) (19 / 10)).comp hp0s).mul
      ((contDiff_evenCutoff (1 / 4) (1 / 2)).comp hp2s)
  have hχn : ∀ p (r : ℝ), χ (p + r • n) = χ p := fun p r => by simp [χ, n]
  have hχb : ∀ p, 0 ≤ χ p ∧ χ p ≤ 1 := fun p =>
    ⟨mul_nonneg (evenCutoff_mem _ _ _).1 (evenCutoff_mem _ _ _).1,
      mul_le_one₀ (evenCutoff_mem _ _ _).2 (evenCutoff_mem _ _ _).1 (evenCutoff_mem _ _ _).2⟩
  set t : ℝ → ℝ := fun s => Real.smoothTransition s * (1 - η)
  have ht : ∀ s p, 0 ≤ t s * χ p ∧ t s * χ p < 1 := fun s p => by
    have h0 := Real.smoothTransition.nonneg s
    have ht1 : t s ≤ 1 - η := mul_le_of_le_one_left (by linarith) (Real.smoothTransition.le_one s)
    have ht0 : 0 ≤ t s := mul_nonneg h0 (by linarith)
    exact ⟨mul_nonneg ht0 (hχb p).1, by nlinarith [hχb p]⟩
  set g := fun (s : ℝ) p => lateralSqueeze ℓ n χ (c / Γ.width) (2 * c / Γ.width) (t s) p
  set C : Set (EuclideanSpace ℝ (Fin 3)) :=
    {p | |p 0| ≤ 19 / 10 ∧ |p 1| ≤ 2 * c / Γ.width ∧ |p 2| ≤ 1 / 2}
  have hCslab : C ⊆ closedSlab := fun p hp =>
    ⟨hp.1.trans (by norm_num), hp.2.1.trans hd1, hp.2.2.trans (by norm_num)⟩
  have hC : IsCompact C := by
    refine isCompact_of_isClosed_isBounded ?_
      ((isBounded_closedBall (x := (0 : EuclideanSpace ℝ (Fin 3))) (r := 3)).subset fun p hp => ?_)
    · simp only [C, ofPred_and]
      exact (isClosed_le (by fun_prop) continuous_const).inter
        ((isClosed_le (by fun_prop) continuous_const).inter
          (isClosed_le (by fun_prop) continuous_const))
    · have := hCslab hp
      refine mem_closedBall_zero_iff.2 (norm_le_of_coord (θ := 0) (A := 2) (B := 1) (Z := 1)
        (by norm_num) ?_ ?_ this.2.2 (by norm_num))
      · simpa [axialCoord_apply] using this.1
      · simpa [lateralCoord_apply] using this.2.1
  have hgC : ∀ s p, p ∉ C → g s p = p := fun s p hp => by
    refine lateralSqueeze_eq_self hcw.le hd ?_ _
    simp only [C, mem_ofPred_eq, not_and_or, not_le] at hp
    rcases hp with h | h | h
    · exact .inl (mul_eq_zero.2 (.inl (evenCutoff_of_le_abs (by norm_num) (by norm_num) h.le)))
    · exact .inr h.le
    · exact .inl (mul_eq_zero.2 (.inr (evenCutoff_of_le_abs (by norm_num) (by norm_num) h.le)))
  have hts : ContDiff ℝ ∞ fun p : ℝ × EuclideanSpace ℝ (Fin 3) => (t p.1, p.2) :=
    ((Real.smoothTransition.contDiff.comp contDiff_fst).mul contDiff_const).prodMk contDiff_snd
  have hg : ContDiff ℝ ∞ fun p : ℝ × EuclideanSpace ℝ (Fin 3) => g p.1 p.2 := by
    have h := (contDiff_lateralSqueeze (ℓ := ℓ) (n := n) hχs (c / Γ.width)
      (2 * c / Γ.width)).comp hts
    simpa only [g, comp_def] using h
  obtain ⟨k, hk, hinj, himm, hin, hout⟩ := exists_supported_family Γ.tube
    (fun e => (Γ.isPositiveEmbedding_tube e).2.1) (fun e => (Γ.isPositiveEmbedding_tube e).1)
    (fun e q => (Γ.isPositiveEmbedding_tube e).bijective_mfderiv q) (fun _ => g)
    (fun _ => hg)
    (fun _ => C) (fun _ => hC) (fun _ => hgC)
    (fun _ s => injective_lateralSqueeze hcw.le hd (by simp [ℓ, n]) hχn (ht s))
    (fun _ s q => injective_fderiv_lateralSqueeze hcw.le hd (by simp [ℓ, n]) hχs hχn (ht s) q)
    fun e e' hne => (Γ.disjoint_tube e e' hne).mono (image_mono hCslab) (image_mono hCslab)
  have hmove : ∀ s e p, p ∈ C → Γ.tube e p ∈ Γ.flatSet 1 c → k s (Γ.tube e p) = Γ.tube e (g s p) ∧
      g s p 0 = p 0 ∧ g s p 2 = 0 ∧ |g s p 1| ≤ |p 1| ∧ |p 1| ≤ c / Γ.width ∧
      (|p 0| ≤ 3 / 2 → s = 1 → |g s p 1| ≤ η * c / Γ.width) := fun s e p hp hx => by
    obtain ⟨hz, hp1⟩ := of_tube_mem_flatSet hc (hCslab hp) hp.2.1 hx
    have h0 : g s p 0 = p 0 :=
      map_lateralSqueeze (EuclideanSpace.proj (0 : Fin 3)) (by simp [n]) _ _
    have h2 : g s p 2 = p 2 :=
      map_lateralSqueeze (EuclideanSpace.proj (2 : Fin 3)) (by simp [n]) _ _
    have h1 : g s p 1 = squeezeFun (c / Γ.width) (2 * c / Γ.width) (t s * χ p) (p 1) :=
      coord_lateralSqueeze (ℓ := ℓ) (by simp [ℓ, n]) (t s) p
    refine ⟨hin s e p hp, h0, h2.trans hz, ?_, hp1, fun hp0 hs => ?_⟩
    · rw [h1]; exact abs_squeezeFun_le (ht s p).1 (ht s p).2.le _
    · have hχ1 : χ p = 1 := by
        show evenCutoff (3 / 2) (19 / 10) (p 0) * evenCutoff (1 / 4) (1 / 2) (p 2) = 1
        rw [evenCutoff_of_abs_le (by norm_num) (by norm_num) hp0,
          evenCutoff_of_abs_le (by norm_num) (by norm_num) (by rw [hz, abs_zero]; norm_num),
              one_mul]
      have hts : t s = 1 - η := by simp [t, hs, Real.smoothTransition.one]
      rw [h1, squeezeFun_of_abs_le hcw.le hd hp1, hχ1, mul_one, hts, sub_sub_cancel, abs_mul,
        abs_of_pos hη, mul_div_assoc]
      gcongr
  have hfix : ∀ s x, x ∉ Γ.region → k s x = x := fun s x hx => hout s x fun e ⟨p, hp, he⟩ =>
    hx (.inr (mem_iUnion.2 ⟨e, p, ⟨hp.1.trans_lt (by norm_num),
      hp.2.1.trans_lt (by rw [div_lt_one hw]; linarith [hc.le_width]),
      hp.2.2.trans_lt (by norm_num)⟩, he⟩))
  refine ⟨k, hk, hinj, himm, funext fun x => ?_, hfix, fun s x hx => ?_, fun x hx => ?_⟩
  · by_cases h : ∃ e, x ∈ Γ.tube e '' C
    · obtain ⟨e, p, hp, rfl⟩ := h
      rw [hin 0 e p hp]
      simp [g, t, Real.smoothTransition.zero, lateralSqueeze, squeezeFun]
    · exact hout 0 x (not_exists.1 h)
  · by_cases h : ∃ e, x ∈ Γ.tube e '' C
    · obtain ⟨e, p, hp, rfl⟩ := h
      obtain ⟨he, h0, h2, h1, hp1, -⟩ := hmove s e p hp hx
      rw [he]
      exact .inr (mem_iUnion.2 ⟨e, _, ⟨h2, h0 ▸ (hCslab hp).1, h1.trans hp1⟩, rfl⟩)
    · rwa [hout s x (not_exists.1 h)]
  have hstrip : ∀ e q, q 2 = 0 → |q 0| ≤ 2 → |q 1| ≤ c / Γ.width →
      (|q 0| ≤ 3 / 2 → |q 1| ≤ η * c / Γ.width) →
      Γ.tube e q ∈ Γ.slabNarrowedSet c (η * c) := fun e q hz h0 h1 hin' => by
    rcases le_or_gt |q 0| (3 / 2) with hle | hgt
    · exact .inr (mem_iUnion.2 ⟨e, q, ⟨hz, hle, hin' hle⟩, rfl⟩)
    · obtain ⟨s, hs⟩ : ∃ s, endSign s * q 0 = |q 0| := by
        rcases abs_choice (q 0) with h | h
        · exact ⟨true, by simp [endSign, h]⟩
        · exact ⟨false, by simp [endSign, h]⟩
      have hq : q ∈ closedSlab := ⟨h0, h1.trans (by
        rw [div_le_one hw]; linarith [hc.le_width]), by simp [hz]⟩
      refine .inl (mem_iUnion.2 ⟨Γ.endPoint (e, s), _, ?_,
        (Γ.tube_eq_ball e s q hq (by linarith [hs])).symm⟩)
      obtain ⟨hA, hC', hz'⟩ := coord_portMap Γ.width (Γ.angle (e, s)) s q
      have hC'' : |lateralCoord (Γ.angle (e, s)) (portMap Γ.width (Γ.angle (e, s)) s q)| ≤ c := by
        rw [hC', abs_neg, mul_assoc, abs_mul, (endSign_sq s).2, one_mul, abs_mul, abs_of_pos hw,
          mul_comm]
        exact (le_div_iff₀ hw).1 h1
      have hA' := hA.trans (by rw [hs])
      refine ⟨by rw [hz', hz, mul_zero], ?_, .inr ⟨(e, s), rfl, hC'', by linarith, fun h => ?_⟩⟩
      · refine norm_le_of_coord (θ := Γ.angle (e, s)) (A := 5 / 2) (B := 1 / 32) (Z := 0)
          (by norm_num) (by rw [hA', abs_of_nonneg (by linarith)]; linarith)
          (hC''.trans hc.le_one) (by simp [hz', hz]) (by norm_num)
      · linarith
  by_cases h : ∃ e, x ∈ Γ.tube e '' C
  · obtain ⟨e, p, hp, rfl⟩ := h
    obtain ⟨he, h0, h2, h1, hp1, hshr⟩ := hmove 1 e p hp hx
    rw [he]
    exact hstrip e _ h2 (h0 ▸ (hCslab hp).1) (h1.trans hp1) fun h' => hshr (h0 ▸ h') rfl
  · rw [hout 1 x (not_exists.1 h)]
    rcases hx with hx | hx
    · obtain ⟨v, q, ⟨hz, hq, hcase⟩, rfl⟩ := mem_iUnion.1 hx
      refine .inl (mem_iUnion.2 ⟨v, q, ⟨hz, hq, hcase.imp id ?_⟩, rfl⟩)
      rintro ⟨a, rfl, hC', hA⟩
      refine ⟨a, rfl, hC', hA, fun hA' => ?_⟩
      have hA3 : axialCoord (Γ.angle a) q ≤ 3 := (sq_coord_le _ _).trans hq
      obtain ⟨p, hpz, hp0, hp1, hps, he⟩ :=
        exists_tube_eq_of_channel hc (by rw [hz, abs_zero]; exact hw.le) (by linarith)
          (by linarith) hC'
      rw [hz, mul_eq_zero, or_iff_right hw.ne'] at hpz
      refine absurd ⟨a.1, p, ⟨?_, ?_, by simp [hpz]⟩, he.symm⟩ h
      · have := congrArg abs hp0
        rw [abs_mul, (endSign_sq a.2).2, one_mul,
          abs_of_nonneg (show 0 ≤ 4 - axialCoord (Γ.angle a) q by linarith)] at this
        linarith
      · rw [le_div_iff₀ hw]; linarith [hc.pos]
    · obtain ⟨e, p, ⟨hz, hp0, hp1⟩, rfl⟩ := mem_iUnion.1 hx
      refine hstrip e p hz hp0 hp1 fun h' =>
        absurd ⟨e, p, ⟨h'.trans (by norm_num), hp1.trans hd.le, by simp [hz]⟩, rfl⟩ h

/-- The second stage narrows the channels inside the balls. -/
theorem exists_narrowChannels (hc : Γ.IsNarrow c) {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) :
    ∃ k : ℝ → M → M, ContMDiff (𝓘(ℝ).prod I) I ∞ (fun p : ℝ × M => k p.1 p.2) ∧
      (∀ s, Injective (k s)) ∧ (∀ s x, Injective (mfderiv I I (k s) x)) ∧ k 0 = id ∧
      (∀ s x, x ∉ Γ.region → k s x = x) ∧
      (∀ s, MapsTo (k s) (Γ.flatSet 1 c) (Γ.flatSet 1 c)) ∧
      MapsTo (k 1) (Γ.slabNarrowedSet c (η * c)) (Γ.flatSet 1 (η * c)) := by
  have hw := Γ.width_pos
  have hc0 := hc.pos
  have hd : c < 2 * c := by linarith
  set χ : Γ.Edge × Bool → EuclideanSpace ℝ (Fin 3) → ℝ := fun a q =>
    evenCutoff (9 / 8) (51 / 40) (axialCoord (Γ.angle a) q - 13 / 8) *
      evenCutoff (1 / 16) (1 / 8) (q 2)
  have hp2s : ContDiff ℝ ∞ fun p : EuclideanSpace ℝ (Fin 3) => p 2 :=
    (EuclideanSpace.proj (2 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff
  have hχs : ∀ a, ContDiff ℝ ∞ (χ a) := fun a =>
    ((contDiff_evenCutoff (9 / 8) (51 / 40)).comp
      ((axialCoord (Γ.angle a)).contDiff.sub contDiff_const)).mul
      ((contDiff_evenCutoff (1 / 16) (1 / 8)).comp hp2s)
  have hn := fun a : Γ.Edge × Bool => coord_radialVector_add (Γ.angle a)
  set n := fun a : Γ.Edge × Bool => radialVector (Γ.angle a + Real.pi / 2)
  have hχn : ∀ a q (r : ℝ), χ a (q + r • n a) = χ a q := fun a q r => by
    have h2 : n a 2 = 0 := (hn a).2.2
    simp only [χ, map_add, map_smul, n, (hn a).2.1, smul_zero, add_zero]
    simp [n] at h2 ⊢
    simp [h2]
  have hχb : ∀ a q, 0 ≤ χ a q ∧ χ a q ≤ 1 := fun a q =>
    ⟨mul_nonneg (evenCutoff_mem _ _ _).1 (evenCutoff_mem _ _ _).1,
      mul_le_one₀ (evenCutoff_mem _ _ _).2 (evenCutoff_mem _ _ _).1 (evenCutoff_mem _ _ _).2⟩
  set t : ℝ → ℝ := fun s => Real.smoothTransition s * (1 - η)
  have ht : ∀ a s q, 0 ≤ t s * χ a q ∧ t s * χ a q < 1 := fun a s q => by
    have ht1 : t s ≤ 1 - η := mul_le_of_le_one_left (by linarith) (Real.smoothTransition.le_one s)
    have ht0 : 0 ≤ t s := mul_nonneg (Real.smoothTransition.nonneg s) (by linarith)
    exact ⟨mul_nonneg ht0 (hχb a q).1, by nlinarith [hχb a q]⟩
  set g := fun a (s : ℝ) q =>
    lateralSqueeze (lateralCoord (Γ.angle a)) (n a) (χ a) c (2 * c) (t s) q
  set C : Γ.Edge × Bool → Set (EuclideanSpace ℝ (Fin 3)) := fun a =>
    {q | |axialCoord (Γ.angle a) q - 13 / 8| ≤ 51 / 40 ∧
      |lateralCoord (Γ.angle a) q| ≤ 2 * c ∧ |q 2| ≤ 1 / 8}
  have hCball : ∀ a, C a ⊆ closedBall 0 3 := fun a q hq => by
    obtain ⟨hA, hB, hZ⟩ := hq
    rw [abs_le] at hA
    exact mem_closedBall_zero_iff.2 (norm_le_of_coord (θ := Γ.angle a) (A := 29 / 10) (B := 1 / 16)
      (Z := 1 / 8) (by norm_num) (abs_le.2 ⟨by linarith, by linarith⟩)
      (hB.trans (by linarith [hc.le_one])) hZ (by norm_num))
  have hC : ∀ a, IsCompact (C a) := fun a => by
    refine (isCompact_closedBall _ _).of_isClosed_subset ?_ (hCball a)
    simp only [C, ofPred_and]
    exact (isClosed_le (by fun_prop) continuous_const).inter
      ((isClosed_le (by fun_prop) continuous_const).inter
        (isClosed_le (by fun_prop) continuous_const))
  have hgC : ∀ a s q, q ∉ C a → g a s q = q := fun a s q hq => by
    refine lateralSqueeze_eq_self hc0.le hd ?_ _
    simp only [C, mem_ofPred_eq, not_and_or, not_le] at hq
    rcases hq with h | h | h
    · exact .inl (mul_eq_zero.2 (.inl (evenCutoff_of_le_abs (by norm_num) (by norm_num) h.le)))
    · exact .inr h.le
    · exact .inl (mul_eq_zero.2 (.inr (evenCutoff_of_le_abs (by norm_num) (by norm_num) h.le)))
  have hA1 : ∀ a q, q ∈ C a → 1 / 4 ≤ axialCoord (Γ.angle a) q := fun a q hq => by
    have := (abs_le.1 hq.1).1
    linarith
  have hts : ContDiff ℝ ∞ fun p : ℝ × EuclideanSpace ℝ (Fin 3) => (t p.1, p.2) :=
    ((Real.smoothTransition.contDiff.comp contDiff_fst).mul contDiff_const).prodMk contDiff_snd
  have hg : ∀ a, ContDiff ℝ ∞ fun p : ℝ × EuclideanSpace ℝ (Fin 3) => g a p.1 p.2 := fun a => by
    have h := (contDiff_lateralSqueeze (ℓ := lateralCoord (Γ.angle a)) (n := n a) (hχs a) c
      (2 * c)).comp hts
    simpa only [g, comp_def] using h
  obtain ⟨k, hk, hinj, himm, hin, hout⟩ := exists_supported_family
    (fun a => Γ.ball (Γ.endPoint a))
    (fun a => (Γ.isPositiveEmbedding_ball _).2.1) (fun a => (Γ.isPositiveEmbedding_ball _).1)
    (fun a q => (Γ.isPositiveEmbedding_ball _).bijective_mfderiv q) g
    hg
    C hC hgC
    (fun a s => injective_lateralSqueeze hc0.le hd (hn a).1 (hχn a) (ht a s))
    (fun a s q => injective_fderiv_lateralSqueeze hc0.le hd (hn a).1 (hχs a) (hχn a) (ht a s) q)
    fun a b hne => disjoint_left.2 fun x ⟨q, hq, e1⟩ ⟨q', hq', e2⟩ => by
      have hv : Γ.endPoint a = Γ.endPoint b := by
        by_contra hne'
        exact (Γ.disjoint_ball _ _ hne').le_bot ⟨⟨q, hCball a hq, e1⟩, q', hCball b hq', e2⟩
      obtain rfl : q' = q := (Γ.isPositiveEmbedding_ball _).1.injective
        ((hv ▸ e2).trans e1.symm)
      exact hne (hc.separated a b hv _ hq.2.1 (hA1 a _ hq) hq'.2.1
        (le_trans (by norm_num) (hA1 b _ hq')))
  have hmove : ∀ s a q, q ∈ C a → k s (Γ.ball (Γ.endPoint a) q) =
      Γ.ball (Γ.endPoint a) (g a s q) ∧
      axialCoord (Γ.angle a) (g a s q) = axialCoord (Γ.angle a) q ∧ g a s q 2 = q 2 ∧
      |lateralCoord (Γ.angle a) (g a s q)| ≤ |lateralCoord (Γ.angle a) q| ∧
      ‖g a s q‖ ≤ ‖q‖ := fun s a q hq => by
    have hA : axialCoord (Γ.angle a) (g a s q) = axialCoord (Γ.angle a) q :=
      map_lateralSqueeze _ (hn a).2.1 _ _
    have h2 : g a s q 2 = q 2 :=
      map_lateralSqueeze (EuclideanSpace.proj (2 : Fin 3)) (hn a).2.2 _ _
    have h1 : |lateralCoord (Γ.angle a) (g a s q)| ≤ |lateralCoord (Γ.angle a) q| := by
      rw [coord_lateralSqueeze (hn a).1]
      exact abs_squeezeFun_le (ht a s q).1 (ht a s q).2.le _
    refine ⟨hin s a q hq, hA, h2, h1, (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_⟩
    rw [norm_sq_eq_coord (Γ.angle a) q, norm_sq_eq_coord (Γ.angle a), hA, h2]
    have := sq_le_sq.2 h1
    linarith
  have hfix : ∀ s x, x ∉ Γ.region → k s x = x := fun s x hx => hout s x fun a ⟨q, hq, he⟩ =>
    hx (.inl (mem_iUnion.2 ⟨_, q, mem_ball_zero_iff.2 ((norm_le_of_coord (θ := Γ.angle a)
      (A := 29 / 10) (B := 1 / 16) (Z := 1 / 8) (r := 59 / 20) (by norm_num)
      (abs_le.2 ⟨by linarith [(abs_le.1 hq.1).1], by linarith [(abs_le.1 hq.1).2]⟩)
      (hq.2.1.trans (by linarith [hc.le_one])) hq.2.2 (by norm_num)).trans_lt (by norm_num)),
      he⟩))
  refine ⟨k, hk, hinj, himm, funext fun x => ?_, hfix, fun s x hx => ?_, fun x hx => ?_⟩
  · by_cases h : ∃ a, x ∈ Γ.ball (Γ.endPoint a) '' C a
    · obtain ⟨a, q, hq, rfl⟩ := h
      rw [hin 0 a q hq]
      simp [g, t, Real.smoothTransition.zero, lateralSqueeze, squeezeFun]
    · exact hout 0 x (not_exists.1 h)
  · by_cases h : ∃ a, x ∈ Γ.ball (Γ.endPoint a) '' C a
    · obtain ⟨a, q, hq, rfl⟩ := h
      obtain ⟨he, hA, h2, h1, hn'⟩ := hmove s a q hq
      have hq3 := mem_closedBall_zero_iff.1 (hCball a hq)
      obtain ⟨hz, hcase⟩ := of_ball_mem_flatSet hc hq3 hx
      rw [he]
      refine .inl (mem_iUnion.2 ⟨_, _, ⟨h2.trans hz, hn'.trans hq3, hcase.imp hn'.trans ?_⟩, rfl⟩)
      rintro ⟨b, hb, hbC, hbA⟩
      obtain rfl : a = b := hc.separated a b hb.symm q hq.2.1 (hA1 a q hq) (by linarith) hbA
      exact ⟨a, hb, h1.trans hbC, hA.symm ▸ hbA⟩
    · rwa [hout s x (not_exists.1 h)]
  have hsub : η * c ≤ c := mul_le_of_le_one_left hc0.le hη1
  by_cases h : ∃ a, x ∈ Γ.ball (Γ.endPoint a) '' C a
  · obtain ⟨a, q, hq, rfl⟩ := h
    obtain ⟨he, hA, h2, h1, hn'⟩ := hmove 1 a q hq
    have hq3 := mem_closedBall_zero_iff.1 (hCball a hq)
    have hmem : q 2 = 0 ∧ (‖q‖ ≤ 1 ∨ |lateralCoord (Γ.angle a) q| ≤ c ∧
        (5 / 2 ≤ axialCoord (Γ.angle a) q → |lateralCoord (Γ.angle a) q| ≤ η * c)) := by
      rcases hx with hx | hx
      · obtain ⟨v, q', ⟨hz, hq', hcase⟩, he'⟩ := mem_iUnion.1 hx
        obtain rfl : v = Γ.endPoint a := by
          by_contra hne
          exact (Γ.disjoint_ball _ _ hne).le_bot
            ⟨⟨q', mem_closedBall_zero_iff.2 hq', he'⟩, q, mem_closedBall_zero_iff.2 hq3, rfl⟩
        obtain rfl : q' = q := (Γ.isPositiveEmbedding_ball _).1.injective he'
        refine ⟨hz, hcase.imp id ?_⟩
        rintro ⟨b, hb, hbC, hbA, hb'⟩
        obtain rfl : a = b := hc.separated a b hb.symm _ hq.2.1 (hA1 a _ hq) (by linarith) hbA
        exact ⟨hbC, hb'⟩
      · obtain ⟨e, p, ⟨hz, hp0, hp1⟩, he'⟩ := mem_iUnion.1 hx
        have hp : p ∈ closedSlab := ⟨hp0.trans (by norm_num), hp1.trans (by
          rw [div_le_one hw]; linarith [hc.le_width]), by simp [hz]⟩
        obtain ⟨s, hv, hs, hA', hC', hz'⟩ := coord_of_ball_eq_tube hq3 hp he'.symm
        have hp0' : endSign s * p 0 ≤ |p 0| := by
          refine (le_abs_self _).trans ?_
          rw [abs_mul, (endSign_sq s).2, one_mul]
        have hle : |lateralCoord (Γ.angle (e, s)) q| ≤ η * c := by
          rw [hC', mul_comm]; exact (le_div_iff₀ hw).1 hp1
        obtain rfl : a = (e, s) :=
          hc.separated _ _ hv.symm q hq.2.1 (hA1 a q hq) (by linarith) (by linarith)
        exact ⟨by rw [hz', hz, mul_zero], .inr ⟨hle.trans hsub, fun _ => hle⟩⟩
    obtain ⟨hz, hcase⟩ := hmem
    rw [he]
    refine .inl (mem_iUnion.2 ⟨_, _, ⟨h2.trans hz, hn'.trans hq3, ?_⟩, rfl⟩)
    rcases hcase with hr | ⟨hqc, hfar⟩
    · exact .inl (hn'.trans hr)
    rcases lt_or_ge (axialCoord (Γ.angle a) q) (1 / 2) with hlt | hge
    · refine .inl (hn'.trans (norm_le_of_coord (θ := Γ.angle a) (A := 1 / 2) (B := 1 / 32) (Z := 0)
        (by norm_num) ?_ (hqc.trans hc.le_one) (by simp [hz]) (by norm_num)))
      rw [abs_le]; exact ⟨by linarith [hA1 a q hq], hlt.le⟩
    refine .inr ⟨a, rfl, ?_, by rw [hA]; linarith⟩
    rcases le_or_gt (axialCoord (Γ.angle a) q) (11 / 4) with hle | hgt
    · have hχ1 : χ a q = 1 := by
        show evenCutoff (9 / 8) (51 / 40) (axialCoord (Γ.angle a) q - 13 / 8) *
          evenCutoff (1 / 16) (1 / 8) (q 2) = 1
        rw [evenCutoff_of_abs_le (by norm_num) (by norm_num) (abs_le.2 ⟨by linarith, by linarith⟩),
          evenCutoff_of_abs_le (by norm_num) (by norm_num) (by rw [hz, abs_zero]; norm_num),
              one_mul]
      rw [coord_lateralSqueeze (hn a).1, squeezeFun_of_abs_le hc0.le hd hqc]
      simp only [t, hχ1, Real.smoothTransition.one, one_mul, mul_one, sub_sub_cancel]
      rw [abs_mul, abs_of_pos hη]
      gcongr
    · exact h1.trans (hfar (by linarith))
  · rw [hout 1 x (not_exists.1 h)]
    rcases hx with hx | hx
    · obtain ⟨v, q, ⟨hz, hq, hcase⟩, rfl⟩ := mem_iUnion.1 hx
      refine .inl (mem_iUnion.2 ⟨v, q, ⟨hz, hq, ?_⟩, rfl⟩)
      rcases hcase with hr | ⟨a, rfl, hqc, hA, hfar⟩
      · exact .inl hr
      rcases lt_or_ge (axialCoord (Γ.angle a) q) (1 / 2) with hlt | hge
      · exact .inl (norm_le_of_coord (θ := Γ.angle a) (A := 1 / 2) (B := 1 / 32) (Z := 0)
          (by norm_num) (abs_le.2 ⟨by linarith, hlt.le⟩) (hqc.trans hc.le_one) (by simp [hz])
          (by norm_num))
      rcases lt_or_ge (axialCoord (Γ.angle a) q) (5 / 2) with hlt' | hge'
      · exact absurd ⟨a, q, ⟨abs_le.2 ⟨by linarith, by linarith⟩, by linarith,
          by rw [hz, abs_zero]; norm_num⟩, rfl⟩ h
      · exact .inr ⟨a, rfl, hfar hge', hA⟩
    · obtain ⟨e, p, ⟨hz, hp0, hp1⟩, rfl⟩ := mem_iUnion.1 hx
      exact .inr (mem_iUnion.2 ⟨e, p, ⟨hz, hp0.trans (by norm_num), hp1⟩, rfl⟩)

/-- The third stage shrinks the discs. -/
theorem exists_shrinkDiscs (hc : Γ.IsNarrow c) {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) :
    ∃ k : ℝ → M → M, ContMDiff (𝓘(ℝ).prod I) I ∞ (fun p : ℝ × M => k p.1 p.2) ∧
      (∀ s, Injective (k s)) ∧ (∀ s x, Injective (mfderiv I I (k s) x)) ∧ k 0 = id ∧
      (∀ s x, x ∉ Γ.region → k s x = x) ∧
      (∀ s, MapsTo (k s) (Γ.flatSet 1 c) (Γ.flatSet 1 c)) ∧
      ∀ δ ≤ c, MapsTo (k 1) (Γ.flatSet 1 δ) (Γ.flatSet ρ δ) := by
  have h01 : (1 : ℝ) < 19 / 10 := by norm_num
  set t : ℝ → ℝ := fun s => Real.smoothTransition s * (1 - ρ)
  have ht : ∀ s, 0 ≤ t s ∧ t s < 1 := fun s => by
    have := mul_le_of_le_one_left (b := 1 - ρ) (by linarith) (Real.smoothTransition.le_one s)
    exact ⟨mul_nonneg (Real.smoothTransition.nonneg s) (by linarith), by linarith⟩
  set g := fun (s : ℝ) (q : EuclideanSpace ℝ (Fin 3)) => radialSqueeze 1 (19 / 10) (t s) q
  have hts : ContDiff ℝ ∞ fun p : ℝ × EuclideanSpace ℝ (Fin 3) => (t p.1, p.2) :=
    ((Real.smoothTransition.contDiff.comp contDiff_fst).mul contDiff_const).prodMk contDiff_snd
  have hg : ContDiff ℝ ∞ fun p : ℝ × EuclideanSpace ℝ (Fin 3) => g p.1 p.2 := by
    have h := (contDiff_radialSqueeze (V := EuclideanSpace ℝ (Fin 3)) 1 (19 / 10)).comp hts
    simpa only [g, comp_def] using h
  obtain ⟨k, hk, hinj, himm, hin, hout⟩ := exists_supported_family Γ.ball
    (fun v => (Γ.isPositiveEmbedding_ball v).2.1) (fun v => (Γ.isPositiveEmbedding_ball v).1)
    (fun v q => (Γ.isPositiveEmbedding_ball v).bijective_mfderiv q) (fun _ => g)
    (fun _ => hg)
    (fun _ => closedBall 0 (19 / 10)) (fun _ => isCompact_closedBall _ _)
    (fun _ s q hq => radialSqueeze_eq_self zero_le_one h01
      (le_of_lt (by simpa using hq)) _)
    (fun _ s => injective_radialSqueeze zero_le_one h01 (ht s).1 (ht s).2)
    (fun _ s q => injective_fderiv_radialSqueeze zero_le_one h01 (ht s).1 (ht s).2 q)
    fun v v' hne => (Γ.disjoint_ball v v' hne).mono
      (image_mono (closedBall_subset_closedBall (by norm_num)))
      (image_mono (closedBall_subset_closedBall (by norm_num)))
  have key : ∀ s δ σ, δ ≤ c → ρ ≤ σ → σ ≤ 1 → (∀ q : EuclideanSpace ℝ (Fin 3), ‖q‖ ≤ 1 →
      ‖g s q‖ ≤ σ) → MapsTo (k s) (Γ.flatSet 1 δ) (Γ.flatSet σ δ) := fun s δ σ hδ _ _ hdisc x hx
          => by
    have scale : ∀ q : EuclideanSpace ℝ (Fin 3), ∃ m : ℝ, 0 ≤ m ∧ m ≤ 1 ∧ g s q = m • q := fun q
        => by
      have h1 := evenCutoff_mem 1 (19 / 10) ‖q‖
      exact ⟨_, by nlinarith [ht s], by nlinarith [ht s], rfl⟩
    by_cases h : ∃ v, x ∈ Γ.ball v '' closedBall 0 (19 / 10)
    · obtain ⟨v, q, hq, rfl⟩ := h
      have hq' := mem_closedBall_zero_iff.1 hq
      obtain ⟨hz, hcase⟩ : q 2 = 0 ∧ (‖q‖ ≤ 1 ∨ Γ.InChannel δ v q) := by
        rcases hx with hx | hx
        · obtain ⟨v', q', ⟨hz, hq3, hcase⟩, he⟩ := mem_iUnion.1 hx
          obtain rfl : v' = v := by
            by_contra hne
            exact (Γ.disjoint_ball _ _ hne).le_bot ⟨⟨q', mem_closedBall_zero_iff.2 hq3, he⟩, q,
              mem_closedBall_zero_iff.2 (hq'.trans (by norm_num)), rfl⟩
          obtain rfl := (Γ.isPositiveEmbedding_ball v').1.injective he
          exact ⟨hz, hcase⟩
        · obtain ⟨e, p, ⟨hz, hp0, hp1⟩, he⟩ := mem_iUnion.1 hx
          have hp : p ∈ closedSlab := ⟨hp0, hp1.trans (by
            rw [div_le_one Γ.width_pos]; linarith [hc.le_width, Γ.width_pos]), by simp [hz]⟩
          obtain ⟨s', -, -, hA, -, -⟩ := coord_of_ball_eq_tube (hq'.trans (by norm_num)) hp he.symm
          have hp0' : endSign s' * p 0 ≤ |p 0| := by
            refine (le_abs_self _).trans ?_
            rw [abs_mul, (endSign_sq s').2, one_mul]
          exact absurd (sq_coord_le (Γ.angle (e, s')) q) (by linarith)
      obtain ⟨m, hm0, hm1, hm⟩ := scale q
      rw [hin s v q hq]
      refine .inl (mem_iUnion.2 ⟨v, g s q, ⟨by simp [hm, hz], ?_, hcase.imp (hdisc q) ?_⟩, rfl⟩)
      · rw [hm, norm_smul, Real.norm_of_nonneg hm0]; nlinarith [norm_nonneg q]
      rintro ⟨a, ha, hC, hA⟩
      refine ⟨a, ha, ?_, by rw [hm, map_smul, smul_eq_mul]; positivity⟩
      rw [hm, map_smul, smul_eq_mul, abs_mul, abs_of_nonneg hm0]
      exact (mul_le_of_le_one_left (abs_nonneg _) hm1).trans hC
    · rw [hout s x (not_exists.1 h)]
      rcases hx with hx | hx
      · obtain ⟨v, q, ⟨hz, hq3, hcase⟩, rfl⟩ := mem_iUnion.1 hx
        refine .inl (mem_iUnion.2 ⟨v, q, ⟨hz, hq3, .inr (hcase.resolve_left fun hr => h ⟨v, q,
          mem_closedBall_zero_iff.2 (hr.trans h01.le), rfl⟩)⟩, rfl⟩)
      · exact .inr hx
  refine ⟨k, hk, hinj, himm, funext fun x => ?_,
    fun s x hx => hout s x fun v ⟨q, hq, he⟩ => hx (.inl (mem_iUnion.2
      ⟨v, q, closedBall_subset_ball (by norm_num) hq, he⟩)),
    fun s => key s c 1 le_rfl hρ1 le_rfl fun q hq => ?_,
    fun δ hδ => key 1 δ ρ hδ le_rfl hρ1 fun q hq => ?_⟩
  · by_cases h : ∃ v, x ∈ Γ.ball v '' closedBall 0 (19 / 10)
    · obtain ⟨v, q, hq, rfl⟩ := h
      rw [hin 0 v q hq]
      simp [g, t, Real.smoothTransition.zero, radialSqueeze]
    · exact hout 0 x (not_exists.1 h)
  · rw [norm_radialSqueeze (ht s).1 (ht s).2.le]
    exact (le_abs_self _).trans ((abs_squeezeFun_le (ht s).1 (ht s).2.le _).trans
      ((abs_norm q).trans_le hq))
  · rw [norm_radialSqueeze (ht 1).1 (ht 1).2.le,
      squeezeFun_of_abs_le zero_le_one h01 (by rwa [abs_norm])]
    simp only [t, Real.smoothTransition.one, one_mul, sub_sub_cancel]
    exact mul_le_of_le_one_right hρ.le hq

omit [T2Space M] in
/-- A neighbourhood of the spine contains a small enough flat set. -/
theorem exists_flatSet_subset (Γ : GraphModel o) {W : Set M} (hW : IsOpen W) (hsW : Γ.spine ⊆ W) :
    ∃ δ > 0, Γ.flatSet δ δ ⊆ W := by
  have hball : ∀ v, ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ q : EuclideanSpace ℝ (Fin 3),
      q 2 = 0 → ‖q‖ ≤ 3 → (‖q‖ ≤ δ ∨ Γ.InChannel δ v q) → Γ.ball v q ∈ W := fun v => by
    set K : Set (EuclideanSpace ℝ (Fin 3)) := {0} ∪ ⋃ a ∈ {a | Γ.endPoint a = v},
      (fun r : ℝ => r • radialVector (Γ.angle a)) '' Icc 0 3
    have hK : IsCompact K := isCompact_singleton.union ((toFinite _).isCompact_biUnion fun a _ =>
      isCompact_Icc.image (by fun_prop))
    have hsub : K ⊆ Γ.ball v ⁻¹' W := by
      rintro q (rfl | hq)
      · exact hsW (.inl (.inl (mem_iUnion.2 ⟨v, rfl⟩)))
      · obtain ⟨a, rfl, r, hr, rfl⟩ := mem_iUnion₂.1 hq
        exact hsW (.inl (.inr (mem_iUnion.2 ⟨a, r, hr, rfl⟩)))
    obtain ⟨d, hd, hd'⟩ := hK.exists_thickening_subset_open
      (hW.preimage (Γ.isPositiveEmbedding_ball v).1.continuous) hsub
    filter_upwards [nhdsWithin_le_nhds (gt_mem_nhds hd)] with δ hδ q hz hq hcase
    refine hd' (mem_thickening_iff.2 ?_)
    rcases hcase with hr | ⟨a, ha, hC, hA⟩
    · exact ⟨0, .inl rfl, by rw [dist_zero_right]; linarith⟩
    · refine ⟨axialCoord (Γ.angle a) q • radialVector (Γ.angle a),
        .inr (mem_iUnion₂.2 ⟨a, ha, _, ⟨hA, (sq_coord_le _ _).trans hq⟩, rfl⟩), ?_⟩
      rw [dist_eq_norm]
      conv_lhs => arg 1; arg 1; rw [coord_decomp (Γ.angle a) q, hz]
      rw [zero_smul, add_zero, add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
      have hunit : ‖radialVector (Γ.angle a + Real.pi / 2)‖ = 1 := by
        refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).1 ?_
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
        simp [radialVector]
      rw [hunit, mul_one]
      linarith
  have htube : ∀ e, ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ p : EuclideanSpace ℝ (Fin 3),
      p 2 = 0 → |p 0| ≤ 2 → |p 1| ≤ δ / Γ.width → Γ.tube e p ∈ W := fun e => by
    set K : Set (EuclideanSpace ℝ (Fin 3)) := (fun r : ℝ => !₂[r, 0, 0]) '' Icc (-2) 2
    have hK : IsCompact K := isCompact_Icc.image (by fun_prop)
    have hsub : K ⊆ Γ.tube e ⁻¹' W := by
      rintro _ ⟨r, hr, rfl⟩
      rcases le_or_gt |r| 1 with h | h
      · exact hsW (.inr (mem_iUnion.2 ⟨e, r, abs_le.1 h, rfl⟩))
      · obtain ⟨s, hs⟩ : ∃ s, endSign s * r = |r| := by
          rcases abs_choice r with h' | h'
          · exact ⟨true, by simp [endSign, h']⟩
          · exact ⟨false, by simp [endSign, h']⟩
        have hr2 : |r| ≤ 2 := abs_le.2 hr
        refine hsW (.inl (.inr (mem_iUnion.2 ⟨(e, s), 4 - |r|, ⟨by linarith, by linarith⟩, ?_⟩)))
        rw [Γ.tube_eq_ball e s !₂[r, 0, 0] ⟨by simpa using hr2, by simp, by simp⟩
          (by simp; linarith)]
        simp [portMap, hs]
    obtain ⟨d, hd, hd'⟩ := hK.exists_thickening_subset_open
      (hW.preimage (Γ.isPositiveEmbedding_tube e).1.continuous) hsub
    filter_upwards [nhdsWithin_le_nhds (gt_mem_nhds (mul_pos hd Γ.width_pos))] with δ hδ p hz h0 h1
    refine hd' (mem_thickening_iff.2 ⟨!₂[p 0, 0, 0], ⟨p 0, abs_le.1 h0, rfl⟩, ?_⟩)
    rw [dist_eq_norm]
    refine lt_of_le_of_lt (norm_le_of_coord (θ := 0) (A := 0) (B := δ / Γ.width) (Z := 0)
      ((abs_nonneg _).trans h1) ?_ ?_ ?_ (by simp)) ((div_lt_iff₀ Γ.width_pos).2 hδ)
    · simp [axialCoord_apply]
    · simpa [lateralCoord_apply] using h1
    · simp [hz]
  obtain ⟨δ, ⟨hb, ht⟩, hδ⟩ := (((eventually_all.2 hball).and (eventually_all.2 htube)).and
    self_mem_nhdsWithin).exists
  refine ⟨δ, hδ, ?_⟩
  rintro x (hx | hx)
  · obtain ⟨v, q, ⟨hz, hq, hcase⟩, rfl⟩ := mem_iUnion.1 hx
    exact hb v q hz hq hcase
  · obtain ⟨e, p, ⟨hz, hp0, hp1⟩, rfl⟩ := mem_iUnion.1 hx
    exact ht e p hz hp0 hp1

/-- A narrow flat set moves inside itself, by a smooth family of injective immersions starting at
the identity and fixed outside the open thickening, into any neighbourhood of the spine. -/
theorem exists_squeeze (hc : Γ.IsNarrow c) {W : Set M} (hW : IsOpen W) (hsW : Γ.spine ⊆ W) :
    ∃ k : ℝ → M → M, ContMDiff (𝓘(ℝ).prod I) I ∞ (fun p : ℝ × M => k p.1 p.2) ∧
      (∀ s, Injective (k s)) ∧ (∀ s x, Injective (mfderiv I I (k s) x)) ∧ k 0 = id ∧
      (∀ s x, x ∉ Γ.region → k s x = x) ∧
      (∀ s, MapsTo (k s) (Γ.flatSet 1 c) (Γ.flatSet 1 c)) ∧ MapsTo (k 1) (Γ.flatSet 1 c) W := by
  obtain ⟨δ, hδ, hδW⟩ := exists_flatSet_subset Γ hW hsW
  set η := min 1 (δ / c)
  have hη : 0 < η := lt_min one_pos (div_pos hδ hc.pos)
  have hη1 : η ≤ 1 := min_le_left _ _
  have hηc : η * c ≤ δ := (le_div_iff₀ hc.pos).1 (min_le_right _ _)
  obtain ⟨k₁, hk₁, hi₁, hm₁, h0₁, hF₁, hP₁, hT₁⟩ := exists_narrowSlabs hc hη hη1
  obtain ⟨k₂, hk₂, hi₂, hm₂, h0₂, hF₂, hP₂, hT₂⟩ := exists_narrowChannels hc hη hη1
  obtain ⟨k₃, hk₃, hi₃, hm₃, h0₃, hF₃, hP₃, hT₃⟩ :=
    exists_shrinkDiscs hc (lt_min one_pos hδ) (min_le_left 1 δ)
  have hs : ∀ {k : ℝ → M → M}, ContMDiff (𝓘(ℝ).prod I) I ∞ (fun p : ℝ × M => k p.1 p.2) →
      ∀ s, MDifferentiable I I (k s) := fun {k} hk s =>
    (hk.comp (contMDiff_const.prodMk contMDiff_id)).mdifferentiable (by simp)
  refine ⟨fun s => k₃ s ∘ k₂ s ∘ k₁ s,
    hk₃.comp (contMDiff_fst.prodMk (hk₂.comp (contMDiff_fst.prodMk hk₁))),
    fun s => (hi₃ s).comp ((hi₂ s).comp (hi₁ s)), fun s x => ?_, ?_,
    fun s x hx => by simp only [comp_apply, hF₁ s x hx, hF₂ s x hx, hF₃ s x hx],
    fun s => (hP₃ s).comp ((hP₂ s).comp (hP₁ s)), fun x hx => hδW ?_⟩
  · rw [mfderiv_comp x (hs hk₃ s _) ((hs hk₂ s _).comp x (hs hk₁ s x)),
      mfderiv_comp x (hs hk₂ s _) (hs hk₁ s x)]
    exact (hm₃ s _).comp ((hm₂ s _).comp (hm₁ s x))
  · funext x; simp [h0₁, h0₂, h0₃]
  · have h3 := hT₃ _ (mul_le_of_le_one_left hc.pos.le hη1) (hT₂ (hT₁ hx))
    rcases h3 with h | h
    · obtain ⟨v, q, ⟨hz, hq, hcase⟩, he⟩ := mem_iUnion.1 h
      refine .inl (mem_iUnion.2 ⟨v, q, ⟨hz, hq, hcase.imp (·.trans (min_le_right _ _)) ?_⟩, he⟩)
      exact fun ⟨a, ha, hC, hA⟩ => ⟨a, ha, hC.trans hηc, hA⟩
    · obtain ⟨e, p, ⟨hz, hp0, hp1⟩, he⟩ := mem_iUnion.1 h
      exact .inr (mem_iUnion.2 ⟨e, p, ⟨hz, hp0, hp1.trans (by
        gcongr; exact Γ.width_pos.le)⟩, he⟩)

end GraphModel

end Canon.Skein
