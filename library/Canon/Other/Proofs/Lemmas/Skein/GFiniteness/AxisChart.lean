import Canon.Other.Proofs.Lemmas.Manifold.GraphSplitting.Squash
import Canon.Other.Proofs.Lemmas.Skein.Finiteness.PlanarComponent
import Canon.Other.Proofs.Lemmas.Skein.Finiteness.StatePorts
import Canon.Other.Proofs.Lemmas.Skein.GFiniteness.RowTwist

/-!
# Coordinates along the axis of an edge

The axis chart of an edge of a graph model continues the coordinates of its slab into the two
balls at its ends, along the radii of its ports: past the slab a point is the glued point of the
port, so straight lines along the axis stay radii. It is made a positive embedding of space into
the thickening by squashing space into a long thin box.

## Main definitions

* `Canon.Skein.GraphModel.axisPoint`, `Canon.Skein.GraphModel.axisChart`.

## Main statements

* `Canon.Skein.GraphModel.isPositiveEmbedding_axisChart`
* `Canon.Skein.GraphModel.exists_axisThickness`: thin enough boxes exist.
-/

noncomputable section

open Set Filter Real Metric Canon.GraphSplitting
open scoped Manifold ContDiff Topology

namespace Canon.Skein.GraphModel

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {o : ManifoldOrientation I M} (Γ : GraphModel o)

/-- The point with the coordinates `p` along the axis of the edge `e`. -/
def axisPoint (e : Γ.Edge) (p : StarCube.Space) : M :=
  if |p 0| ≤ 2 then Γ.tube e p
  else Γ.ball (Γ.endPoint (e, decide (0 < p 0)))
    (portMap Γ.width (Γ.angle (e, decide (0 < p 0))) (decide (0 < p 0)) p)

/-- Space squashed into the box of length up to `4 - ρ` and thickness `δ`. -/
def squashBox (ρ δ : ℝ) (z : StarCube.Space) : StarCube.Space :=
  !₂[squashTo (4 - 2 * ρ) (ρ / 6) (z 0), squashTo (δ / 2) (δ / 12) (z 1),
    squashTo (δ / 2) (δ / 12) (z 2)]

/-- The axis chart of an edge. -/
def axisChart (ρ δ : ℝ) (e : Γ.Edge) : StarCube.Space → M :=
  Γ.axisPoint e ∘ squashBox ρ δ

/-- The box is thin enough to tell the ports of every vertex apart beyond the radius `ρ`. -/
def IsAxisThickness (ρ δ : ℝ) : Prop :=
  0 < ρ ∧ ρ ≤ 1 ∧ 0 < δ ∧ δ ≤ 1 / 4 ∧
    ∀ a b, Γ.endPoint a = Γ.endPoint b → a ≠ b →
      2 * δ < ρ * ‖radialVector (Γ.angle a) - radialVector (Γ.angle b)‖

variable {Γ} {ρ δ : ℝ}

/-- Thin enough boxes exist. -/
theorem exists_axisThickness (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) : ∃ δ, Γ.IsAxisThickness ρ δ := by
  classical
  have hne : ∀ p : {p : (Γ.Edge × Bool) × (Γ.Edge × Bool) //
      Γ.endPoint p.1 = Γ.endPoint p.2 ∧ p.1 ≠ p.2},
      0 < ρ * ‖radialVector (Γ.angle p.1.1) - radialVector (Γ.angle p.1.2)‖ := fun p =>
    mul_pos hρ (norm_pos_iff.2 (sub_ne_zero.2 fun h =>
      p.2.2 (Γ.radialVector_angle_injective p.2.1 h)))
  obtain ⟨m, hm, hle⟩ : ∃ m > 0, ∀ p : {p : (Γ.Edge × Bool) × (Γ.Edge × Bool) //
      Γ.endPoint p.1 = Γ.endPoint p.2 ∧ p.1 ≠ p.2},
      m ≤ ρ * ‖radialVector (Γ.angle p.1.1) - radialVector (Γ.angle p.1.2)‖ := by
    obtain ⟨m, hm⟩ := Finite.exists_le fun p : {p : (Γ.Edge × Bool) × (Γ.Edge × Bool) //
      Γ.endPoint p.1 = Γ.endPoint p.2 ∧ p.1 ≠ p.2} =>
      (ρ * ‖radialVector (Γ.angle p.1.1) - radialVector (Γ.angle p.1.2)‖)⁻¹
    exact ⟨(max m 1)⁻¹, by positivity, fun p =>
      inv_le_of_inv_le₀ (hne p) ((hm p).trans (le_max_left _ _))⟩
  exact ⟨min (1 / 4) (m / 3), hρ, hρ1, lt_min (by norm_num) (by linarith), min_le_left _ _,
    fun a b hab hne' => by
      have := hle ⟨(a, b), hab, hne'⟩
      linarith [min_le_right (1 / 4 : ℝ) (m / 3)]⟩

/-- The coordinates of squashed space are bounded. -/
lemma squashBox_bounds (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hδ : 0 < δ) (z : StarCube.Space) :
    |squashBox ρ δ z 0| < 4 - ρ ∧ |squashBox ρ δ z 1| < δ ∧ |squashBox ρ δ z 2| < δ := by
  have h0 := abs_squashTo_lt (a := 4 - 2 * ρ) (δ := ρ / 6) (by linarith) (by linarith) (z 0)
  have h1 := abs_squashTo_lt (a := δ / 2) (δ := δ / 12) (by linarith) (by linarith) (z 1)
  have h2 := abs_squashTo_lt (a := δ / 2) (δ := δ / 12) (by linarith) (by linarith) (z 2)
  simp [squashBox]
  exact ⟨by linarith, by linarith, by linarith⟩

/-- The squash changes nothing in the inner box. -/
lemma squashBox_eq_self (hρ : 0 < ρ) (hδ : 0 < δ) {z : StarCube.Space}
    (h0 : |z 0| ≤ 4 - 2 * ρ) (h1 : |z 1| ≤ δ / 2) (h2 : |z 2| ≤ δ / 2) :
    squashBox ρ δ z = z := by
  ext i
  fin_cases i
  exacts [squashTo_eq_self (by linarith) h0, squashTo_eq_self (by linarith) h1,
    squashTo_eq_self (by linarith) h2]

/-- Past the middle of a slab the axis point is the glued point of the port. -/
theorem axisPoint_eq_ball {e : Γ.Edge} {s : Bool} {p : StarCube.Space}
    (h0 : 1 / 2 ≤ endSign s * p 0) (h1 : |p 1| ≤ 1) (h2 : |p 2| ≤ 1) :
    Γ.axisPoint e p = Γ.ball (Γ.endPoint (e, s)) (portMap Γ.width (Γ.angle (e, s)) s p) := by
  rw [axisPoint]
  split_ifs with h
  · exact Γ.tube_eq_ball e s p ⟨h, h1, h2⟩ h0
  · obtain rfl : decide (0 < p 0) = s := by
      cases s <;> simp [endSign] at h0 ⊢ <;> linarith
    rfl

/-- A point of the ball at a port has small lateral coordinate and height. -/
lemma portMap_coord_bounds {θ : ℝ} {s : Bool} {p : StarCube.Space} (h1 : |p 1| < δ)
    (h2 : |p 2| < δ) :
    |lateralCoord θ (portMap Γ.width θ s p)| < δ ∧ |portMap Γ.width θ s p 2| < δ := by
  have hw := Γ.width_pos
  have hw1 : Γ.width ≤ 1 := Γ.width_le.trans (by norm_num)
  obtain ⟨-, e1, e2⟩ := coord_portMap Γ.width θ s p
  rw [e1, e2, abs_neg, abs_mul, abs_mul, abs_mul, (endSign_sq s).2, one_mul, abs_of_pos hw]
  exact ⟨(mul_le_of_le_one_left (abs_nonneg _) hw1).trans_lt h1,
    (mul_le_of_le_one_left (abs_nonneg _) hw1).trans_lt h2⟩

/-- Two ports of a vertex share no point of small lateral coordinate beyond the radius `ρ`. -/
lemma eq_of_portMap_eq (h : Γ.IsAxisThickness ρ δ) {a b : Γ.Edge × Bool}
    (hv : Γ.endPoint a = Γ.endPoint b) {q : StarCube.Space}
    (hA : ρ < axialCoord (Γ.angle a) q) (hB : ρ < axialCoord (Γ.angle b) q)
    (hLa : |lateralCoord (Γ.angle a) q| < δ) (hLb : |lateralCoord (Γ.angle b) q| < δ) :
    a = b := by
  by_contra hne
  obtain ⟨hρ, -, hδ, -, hsep⟩ := h
  set u := radialVector (Γ.angle a)
  set u' := radialVector (Γ.angle b)
  set A := axialCoord (Γ.angle a) q
  set A' := axialCoord (Γ.angle b) q
  have hn : ∀ θ, ‖radialVector θ‖ = 1 := fun θ => by
    simp [radialVector, EuclideanSpace.norm_eq, Fin.sum_univ_three]
  have hd : ‖A • u - A' • u'‖ < 2 * δ := by
    have e : A • u - A' • u' =
        lateralCoord (Γ.angle b) q • radialVector (Γ.angle b + π / 2) -
          lateralCoord (Γ.angle a) q • radialVector (Γ.angle a + π / 2) := by
      have ea := coord_decomp (Γ.angle a) q
      have eb := coord_decomp (Γ.angle b) q
      linear_combination (norm := module) eb - ea
    rw [e]
    refine (norm_sub_le _ _).trans_lt ?_
    simp only [norm_smul, hn, mul_one, Real.norm_eq_abs]
    linarith
  have key : ρ ^ 2 * ‖u - u'‖ ^ 2 ≤ ‖A • u - A' • u'‖ ^ 2 := by
    rw [norm_sub_sq_real, norm_sub_sq_real, real_inner_smul_left, real_inner_smul_right, norm_smul,
      norm_smul, hn, hn]
    simp only [mul_one, Real.norm_eq_abs, sq_abs]
    have hi : inner ℝ u u' ≤ 1 := (real_inner_le_norm u u').trans (by rw [hn, hn, mul_one])
    nlinarith [sq_nonneg (A - A'), mul_le_mul hA.le hB.le hρ.le (hρ.le.trans hA.le)]
  have hs := hsep a b hv hne
  nlinarith [norm_nonneg (A • u - A' • u'), norm_nonneg (u - u')]

/-- Axis points of the box are told apart. -/
theorem injOn_axisPoint (hT : Γ.IsAxisThickness ρ δ) (e : Γ.Edge) :
    InjOn (Γ.axisPoint e) {p | |p 0| < 4 - ρ ∧ |p 1| < δ ∧ |p 2| < δ} := by
  obtain ⟨hρ, hρ1, hδ, hδ4, -⟩ := id hT
  -- a point past the slab in the coordinates of its ball
  have past : ∀ p : StarCube.Space, |p 0| < 4 - ρ → |p 1| < δ → |p 2| < δ → ¬ |p 0| ≤ 2 →
      ∃ s, Γ.axisPoint e p = Γ.ball (Γ.endPoint (e, s)) (portMap Γ.width (Γ.angle (e, s)) s p) ∧
        2 < endSign s * p 0 ∧
        ρ < axialCoord (Γ.angle (e, s)) (portMap Γ.width (Γ.angle (e, s)) s p) ∧
        axialCoord (Γ.angle (e, s)) (portMap Γ.width (Γ.angle (e, s)) s p) < 2 ∧
        portMap Γ.width (Γ.angle (e, s)) s p ∈ closedBall 0 3 := by
    intro p h0 h1 h2 hp
    rw [not_le] at hp
    obtain ⟨s, hs⟩ : ∃ s, endSign s * p 0 = |p 0| := by
      rcases abs_choice (p 0) with h' | h'
      · exact ⟨true, by simp [endSign, h']⟩
      · exact ⟨false, by simp [endSign, h']⟩
    obtain ⟨eA, -, -⟩ := coord_portMap Γ.width (Γ.angle (e, s)) s p
    refine ⟨s, axisPoint_eq_ball (by linarith) (by linarith) (by linarith), by linarith,
      by linarith, by linarith, mem_closedBall_zero_iff.2 ?_⟩
    obtain ⟨hl, hz⟩ := portMap_coord_bounds (Γ := Γ) (θ := Γ.angle (e, s)) (s := s) h1 h2
    refine norm_le_of_coord (θ := Γ.angle (e, s)) (A := 2) (B := 1) (Z := 1) (by norm_num)
      (abs_le.2 ⟨by linarith, by linarith⟩) (hl.le.trans (by linarith)) (hz.le.trans (by linarith))
      (by norm_num)
  rintro p ⟨hp0, hp1, hp2⟩ p' ⟨hp'0, hp'1, hp'2⟩ he
  -- a point in the slab is not past it
  have mixed : ∀ p p' : StarCube.Space, |p 0| ≤ 2 → |p 1| < δ → |p 2| < δ → |p' 0| < 4 - ρ →
      |p' 1| < δ → |p' 2| < δ → ¬ |p' 0| ≤ 2 → Γ.axisPoint e p ≠ Γ.axisPoint e p' := by
    intro p p' h0 h1 h2 h0' h1' h2' hnot heq
    obtain ⟨s, hs, -, hA, hA2, hb⟩ := past p' h0' h1' h2' hnot
    rw [axisPoint, if_pos h0, hs] at heq
    have hp : p ∈ closedSlab := ⟨h0, by linarith, by linarith⟩
    obtain ⟨s', hs', hv, hq⟩ := Γ.eq_portMap_of_ball_eq_tube _ e _ hb p hp heq.symm
    obtain ⟨eA, -, -⟩ := coord_portMap Γ.width (Γ.angle (e, s')) s' p
    have hA' : 2 ≤ axialCoord (Γ.angle (e, s')) (portMap Γ.width (Γ.angle (e, s')) s' p) := by
      rw [eA]
      have h' : endSign s' * p 0 ≤ |p 0| := by
        refine (le_abs_self _).trans ?_
        rw [abs_mul, (endSign_sq s').2, one_mul]
      linarith
    have := eq_of_portMap_eq hT (a := (e, s)) (b := (e, s')) hv.symm hA
      (by rw [hq]; linarith) (portMap_coord_bounds h1' h2').1
      (by rw [hq]; exact (portMap_coord_bounds h1 h2).1)
    rw [← this] at hA'
    rw [hq] at hA2
    obtain rfl : s' = s := (congrArg Prod.snd this).symm
    linarith
  by_cases h : |p 0| ≤ 2 <;> by_cases h' : |p' 0| ≤ 2
  · rw [axisPoint, if_pos h, axisPoint, if_pos h'] at he
    exact (Γ.isPositiveEmbedding_tube e).1.injective he
  · exact absurd he (mixed p p' h hp1 hp2 hp'0 hp'1 hp'2 h')
  · exact absurd he.symm (mixed p' p h' hp'1 hp'2 hp0 hp1 hp2 h)
  · obtain ⟨s, hs, hsp, hA, -, hb⟩ := past p hp0 hp1 hp2 h
    obtain ⟨s', hs', hsp', hA', -, hb'⟩ := past p' hp'0 hp'1 hp'2 h'
    rw [hs, hs'] at he
    have hv : Γ.endPoint (e, s) = Γ.endPoint (e, s') := by
      by_contra hne
      exact (Γ.disjoint_ball _ _ hne).le_bot ⟨⟨_, hb, he⟩, ⟨_, hb', rfl⟩⟩
    rw [hv] at he
    have hq := (Γ.isPositiveEmbedding_ball _).1.injective he
    have := eq_of_portMap_eq hT (a := (e, s)) (b := (e, s')) hv hA
      (by rw [hq]; exact hA') (portMap_coord_bounds hp1 hp2).1
      (by rw [hq]; exact (portMap_coord_bounds hp'1 hp'2).1)
    obtain rfl : s = s' := congrArg Prod.snd this
    have ea := coord_portMap Γ.width (Γ.angle (e, s)) s p
    have eb := coord_portMap Γ.width (Γ.angle (e, s)) s p'
    rw [hq] at ea
    have hw := Γ.width_pos.ne'
    have hs0 : endSign s ≠ 0 := by cases s <;> simp [endSign]
    obtain ⟨a0, a1, a2⟩ := ea
    obtain ⟨b0, b1, b2⟩ := eb
    rw [a0] at b0; rw [a1] at b1; rw [a2] at b2
    ext i; fin_cases i
    · exact mul_left_cancel₀ hs0 (sub_right_inj.1 b0)
    · exact mul_left_cancel₀ (mul_ne_zero hs0 hw) (neg_inj.1 b1)
    · exact mul_left_cancel₀ hw b2

/-- Near every point of the box the axis point is given by one positive embedding of space. -/
lemma exists_axisPoint_eventuallyEq (e : Γ.Edge) {p : StarCube.Space} (h1 : |p 1| < 1)
    (h2 : |p 2| < 1) :
    ∃ φ : StarCube.Space → M, IsPositiveEmbedding o φ ∧ Γ.axisPoint e =ᶠ[𝓝 p] φ := by
  have hc : ∀ i, ContinuousAt (fun z : StarCube.Space => |z i|) p := fun i =>
    (EuclideanSpace.proj (i : Fin 3) : StarCube.Space →L[ℝ] ℝ).continuous.abs.continuousAt
  rcases lt_or_ge |p 0| 2 with h | h
  · refine ⟨_, Γ.isPositiveEmbedding_tube e, ?_⟩
    filter_upwards [(hc 0).eventually_lt continuousAt_const h] with z hz
    exact if_pos hz.le
  obtain ⟨s, hs⟩ : ∃ s, endSign s * p 0 = |p 0| := by
    rcases abs_choice (p 0) with h' | h'
    · exact ⟨true, by simp [endSign, h']⟩
    · exact ⟨false, by simp [endSign, h']⟩
  refine ⟨Γ.ball (Γ.endPoint (e, s)) ∘ portMap Γ.width (Γ.angle (e, s)) s, ?_, ?_⟩
  · have hw := Γ.width_pos.ne'
    have hs0 : endSign s ≠ 0 := by cases s <;> simp [endSign]
    refine (Γ.isPositiveEmbedding_ball _).comp_of_det_pos (contDiff_piLp' 2 fun i => by
      fin_cases i <;> simp [portMap, radialVector] <;> fun_prop) (fun a b hab => ?_) fun q => ?_
    · obtain ⟨a0, a1, a2⟩ := coord_portMap Γ.width (Γ.angle (e, s)) s a
      obtain ⟨b0, b1, b2⟩ := coord_portMap Γ.width (Γ.angle (e, s)) s b
      rw [hab] at a0 a1 a2
      rw [a0] at b0; rw [a1] at b1; rw [a2] at b2
      ext i; fin_cases i
      · exact mul_left_cancel₀ hs0 (sub_right_inj.1 b0)
      · exact mul_left_cancel₀ (mul_ne_zero hs0 hw) (neg_inj.1 b1)
      · exact mul_left_cancel₀ hw b2
    set θ := Γ.angle (e, s)
    let L : StarCube.Space →L[ℝ] StarCube.Space :=
      (-endSign s) • (EuclideanSpace.proj (0 : Fin 3) : StarCube.Space →L[ℝ] ℝ).smulRight
          (radialVector θ) -
        (endSign s * Γ.width) • (EuclideanSpace.proj (1 : Fin 3) :
          StarCube.Space →L[ℝ] ℝ).smulRight (radialVector (θ + π / 2)) +
        Γ.width • (EuclideanSpace.proj (2 : Fin 3) : StarCube.Space →L[ℝ] ℝ).smulRight
          (!₂[0, 0, 1] : StarCube.Space)
    have hL : portMap Γ.width θ s = fun z => (4 : ℝ) • radialVector θ + L z := by
      funext z
      simp only [portMap, L, add_apply, sub_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
        PiLp.proj_apply]
      module
    rw [hL, (L.hasFDerivAt.const_add _).fderiv, Matrix.det_fin_three]
    have hpos : 0 < Γ.width ^ 2 := pow_pos Γ.width_pos 2
    simp [L, radialVector, cos_add_pi_div_two, sin_add_pi_div_two]
    cases s <;> simp [endSign] <;> nlinarith [sin_sq_add_cos_sq θ]
  · filter_upwards [continuousAt_const.eventually_lt
      (ContinuousAt.mul continuousAt_const (EuclideanSpace.proj (0 : Fin 3) :
        StarCube.Space →L[ℝ] ℝ).continuous.continuousAt)
      (show (1 / 2 : ℝ) < endSign s * p 0 by rw [hs]; linarith),
      (hc 1).eventually_lt continuousAt_const h1, (hc 2).eventually_lt continuousAt_const h2]
      with z hz hz1 hz2
    exact axisPoint_eq_ball (by simpa using hz.le) hz1.le hz2.le

/-- The squash has positive determinant. -/
lemma det_squashBox_pos (hρ : 0 < ρ) (hδ : 0 < δ) (q : StarCube.Space) :
    0 < Matrix.det (Matrix.of fun i j =>
      fderiv ℝ (squashBox ρ δ) q (EuclideanSpace.single j 1) i) := by
  let P : Fin 3 → StarCube.Space →L[ℝ] ℝ := fun i => EuclideanSpace.proj i
  let f : Fin 3 → ℝ → ℝ :=
    ![squashTo (4 - 2 * ρ) (ρ / 6), squashTo (δ / 2) (δ / 12), squashTo (δ / 2) (δ / 12)]
  have hf : ∀ i, ContDiff ℝ ∞ (f i) ∧ ∀ x, 0 < deriv (f i) x := fun i => by
    fin_cases i <;> exact ⟨contDiff_squashTo, deriv_squashTo_pos (by linarith)⟩
  have e : squashBox ρ δ = fun z => WithLp.toLp 2 fun i => f i (z i) := by
    funext z; ext i; fin_cases i <;> simp [squashBox, f]
  have he : ∀ i v, fderiv ℝ (squashBox ρ δ) q v i = deriv (f i) (q i) * v i := fun i v => by
    have hs : DifferentiableAt ℝ (squashBox ρ δ) q := by
      rw [e]
      exact (contDiff_piLp' (n := ∞) 2 fun i => (hf i).1.comp (P i).contDiff).differentiable
        (by simp) q
    have h1 : HasFDerivAt (fun z => squashBox ρ δ z i) (deriv (f i) (q i) • P i) q :=
      (HasDerivAt.comp_hasFDerivAt (f := fun z : StarCube.Space => z i) q
        ((hf i).1.differentiable
            (by simp) (q i)).hasDerivAt (P i).hasFDerivAt).congr_of_eventuallyEq
        (.of_forall fun z => by rw [e]; rfl)
    have h2 := DFunLike.congr_fun (((P i).hasFDerivAt.comp q hs.hasFDerivAt).unique h1) v
    simpa [P] using h2
  rw [Matrix.det_fin_three]
  simp [he]
  exact mul_pos (mul_pos ((hf 0).2 _) ((hf 1).2 _)) ((hf 2).2 _)

/-- The axis chart is a positive embedding of space. -/
theorem isPositiveEmbedding_axisChart (h : Γ.IsAxisThickness ρ δ) (e : Γ.Edge) :
    IsPositiveEmbedding o (Γ.axisChart ρ δ e) := by
  obtain ⟨hρ, hρ1, hδ, hδ4, -⟩ := id h
  have hs : ContDiff ℝ ∞ (squashBox ρ δ) := contDiff_piLp' 2 fun i => by
    fin_cases i
    · exact contDiff_squashTo.comp
          (EuclideanSpace.proj (0 : Fin 3) : StarCube.Space →L[ℝ] ℝ).contDiff
    · exact contDiff_squashTo.comp
          (EuclideanSpace.proj (1 : Fin 3) : StarCube.Space →L[ℝ] ℝ).contDiff
    · exact contDiff_squashTo.comp
          (EuclideanSpace.proj (2 : Fin 3) : StarCube.Space →L[ℝ] ℝ).contDiff
  have hsi : Function.Injective (squashBox ρ δ) := fun a b hab => by
    have he : ∀ i, squashBox ρ δ a i = squashBox ρ δ b i := fun i => by rw [hab]
    ext i; fin_cases i
    · exact squashTo_injective (a := 4 - 2 * ρ) (δ := ρ / 6) (by linarith) (he 0)
    · exact squashTo_injective (a := δ / 2) (δ := δ / 12) (by linarith) (he 1)
    · exact squashTo_injective (a := δ / 2) (δ := δ / 12) (by linarith) (he 2)
  have hloc : ∀ q, ∃ ψ, IsPositiveEmbedding o ψ ∧ Γ.axisChart ρ δ e =ᶠ[𝓝 q] ψ := fun q => by
    obtain ⟨-, h1, h2⟩ := squashBox_bounds hρ hρ1 hδ q
    obtain ⟨φ, hφ, heq⟩ := exists_axisPoint_eventuallyEq (Γ := Γ) e (p := squashBox ρ δ q)
      (by linarith) (by linarith)
    exact ⟨φ ∘ squashBox ρ δ, hφ.comp_of_det_pos hs hsi (det_squashBox_pos hρ hδ),
      hs.continuous.continuousAt.eventually heq⟩
  refine isPositiveEmbedding_of_isOrientationPreserving (fun q => ?_) (fun a b hab => hsi
    (injOn_axisPoint h e (squashBox_bounds hρ hρ1 hδ a) (squashBox_bounds hρ hρ1 hδ b) hab))
    fun q => ?_
  · obtain ⟨ψ, hψ, heq⟩ := hloc q
    exact hψ.2.1.contMDiffAt.congr_of_eventuallyEq heq
  · obtain ⟨ψ, hψ, heq⟩ := hloc q
    have := hψ.isOrientationPreserving q
    rwa [differential, ← heq.mfderiv_eq, ← heq.eq_of_nhds] at this

/-- The axis chart lies in the thickening. -/
theorem axisChart_mem_region (h : Γ.IsAxisThickness ρ δ) (e : Γ.Edge) (z : StarCube.Space) :
    Γ.axisChart ρ δ e z ∈ Γ.region := by
  obtain ⟨hρ, hρ1, hδ, hδ4, -⟩ := id h
  obtain ⟨h0, h1, h2⟩ := squashBox_bounds hρ hρ1 hδ z
  set p := squashBox ρ δ z
  show Γ.axisPoint e p ∈ _
  rcases lt_or_ge |p 0| 2 with hp | hp
  · rw [axisPoint, if_pos hp.le]
    exact .inr (mem_iUnion.2 ⟨e, p, ⟨hp, by linarith, by linarith⟩, rfl⟩)
  obtain ⟨s, hs⟩ : ∃ s, endSign s * p 0 = |p 0| := by
    rcases abs_choice (p 0) with h' | h'
    · exact ⟨true, by simp [endSign, h']⟩
    · exact ⟨false, by simp [endSign, h']⟩
  rw [axisPoint_eq_ball (s := s) (by linarith) (by linarith) (by linarith)]
  refine .inl (mem_iUnion.2 ⟨_, _, mem_ball_zero_iff.2 ?_, rfl⟩)
  obtain ⟨eA, -, -⟩ := coord_portMap Γ.width (Γ.angle (e, s)) s p
  obtain ⟨hl, hz⟩ := portMap_coord_bounds (Γ := Γ) (θ := Γ.angle (e, s)) (s := s) h1 h2
  refine lt_of_le_of_lt (norm_le_of_coord (θ := Γ.angle (e, s)) (A := 2) (B := 1) (Z := 1)
    (r := 5 / 2) (by norm_num) (abs_le.2 ⟨by linarith, by linarith⟩) (hl.le.trans (by linarith))
    (hz.le.trans (by linarith)) (by norm_num)) (by norm_num)

end Canon.Skein.GraphModel

end
