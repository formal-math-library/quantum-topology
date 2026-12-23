import Canon.Other.Proofs.Lemmas.Combinatorics.InvolutionPair
import Canon.Other.Proofs.Lemmas.Skein.FramedLink.CyclicPieces
import Canon.Other.Proofs.Lemmas.Skein.Finiteness.StateRows
import Canon.Other.Proofs.Lemmas.Skein.LineKink.Splice

/-!
# The framed pieces of a drawn diagram close up

The arcs and the straight pieces of a diagram continue each other smoothly at the ports and meet
nowhere else, whatever the side and the scale of the pillow. Directing each strand once turns them
into a family of cyclic pieces, so they make up framed links, isotopic when the scale changes.
-/

noncomputable section

open Set Real Function Bundle
open scoped Manifold ContDiff Topology

namespace Canon.Skein

open LineKink (Space framed contMDiff_framed linearIndependent_framed)

/-- Progress along a slab is strictly increasing and symmetric. -/
theorem slabProgress_spec : StrictMono slabProgress ∧
    (∀ t, slabProgress (1 - t) = -slabProgress t) ∧
    (∀ t ≤ 1 / 3, slabProgress t = -(3 / 2) + t / 2) := by
  refine ⟨fun x y h => ?_, fun t => ?_, fun t h => ?_⟩
  · have := smoothTransition.monotone (show 3 * x - 1 ≤ 3 * y - 1 by linarith)
    simp only [slabProgress]
    linarith
  · have hd := smoothTransition.pos_denom (3 * t - 1)
    have e : smoothTransition (3 * (1 - t) - 1) = 1 - smoothTransition (3 * t - 1) := by
      rw [smoothTransition, smoothTransition, show 3 * (1 - t) - 1 = 1 - (3 * t - 1) by ring,
        sub_sub_cancel, add_comm (expNegInvGlue (1 - (3 * t - 1))), eq_sub_iff_add_eq, ← add_div,
        add_comm (expNegInvGlue (1 - (3 * t - 1))), div_self hd.ne']
    rw [slabProgress, slabProgress, e]
    ring
  · rw [slabProgress, smoothTransition.zero_of_nonpos (by linarith)]
    ring

/-- The height over a leg depends only on the size of the offset. -/
theorem pillowHeight_neg (c ν r τ ρ : ℝ) : pillowHeight c ν r (-τ) ρ = pillowHeight c ν r τ ρ := by
  simp [pillowHeight, pillowHalfHeight, neg_div]

/-- The heights of the pillow stay between zero and its thickness. -/
theorem pillowHalfHeight_mem {c : ℝ} (hc : 0 < c) {τ : ℝ} (hτ : |τ| < c) (ρ : ℝ) :
    pillowHalfHeight c τ ρ ∈ Ioc 0 (c / 2) :=
  ⟨mul_pos (by linarith) (Real.sqrt_pos.2 (radicand_pos hc hτ ρ)),
    mul_le_of_le_one_right (by linarith)
      (Real.sqrt_le_one.2 (by linarith [sq_nonneg (legLevel ρ * τ / c)]))⟩

/-- A scaled height of a side of the pillow lies between zero and the thickness. -/
theorem pillowHeight_mem {c ν r : ℝ} (hc : 0 < c) (hν : |ν| ≤ 1) (hr : r ∈ Icc (0 : ℝ) 1) {τ : ℝ}
    (hτ : |τ| < c) (ρ : ℝ) : pillowHeight c ν r τ ρ ∈ Icc 0 c := by
  obtain ⟨g0, g1⟩ := pillowHalfHeight_mem hc hτ ρ
  have h : |ν * pillowHalfHeight c τ ρ| ≤ c / 2 := by
    rw [abs_mul, abs_of_pos g0]
    exact (mul_le_of_le_one_left g0.le hν).trans g1
  rw [abs_le] at h
  exact ⟨mul_nonneg hr.1 (by linarith),
    (mul_le_of_le_one_left (by linarith) hr.2).trans (by linarith)⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {o : ManifoldOrientation I M}

namespace GraphModel

variable (Γ : GraphModel o) {a : Γ.Edge → ℕ} {c ν : ℝ}

/-- In the overlap a framed point of a slab is a framed point of the ball. -/
theorem framed_tube_eq_ball (e : Γ.Edge) (s : Bool) {p : Space} (hp : p ∈ openSlab)
    (hs : 1 / 2 < endSign s * p 0) (v : Space) :
    framed I (Γ.tube e) (p, v) = framed I (Γ.ball (Γ.endPoint (e, s)))
      (portMap Γ.width (Γ.angle (e, s)) s p,
        -(endSign s * v 0) • radialVector (Γ.angle (e, s)) -
          (endSign s * Γ.width * v 1) • radialVector (Γ.angle (e, s) + π / 2) +
          (Γ.width * v 2) • !₂[0, 0, 1]) := by
  set w := Γ.width
  set θ := Γ.angle (e, s)
  set L : Space →L[ℝ] Space :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).smulRight (-(endSign s • radialVector θ)) +
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).smulRight
      (-((endSign s * w) • radialVector (θ + π / 2))) +
    (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).smulRight (w • !₂[0, 0, 1])
  have he : portMap w θ s = fun q => (4 : ℝ) • radialVector θ + L q := by
    funext q
    ext l
    fin_cases l <;> simp [portMap, L] <;> ring
  have hd : HasFDerivAt (portMap w θ s) L p := by
    rw [he]
    exact L.hasFDerivAt.const_add _
  have hev : Γ.tube e =ᶠ[𝓝 p] Γ.ball (Γ.endPoint (e, s)) ∘ portMap w θ s := by
    have h0 : ContinuousAt (fun q : Space => endSign s * q 0) p := by fun_prop
    have h1 : ∀ i : Fin 3, ContinuousAt (fun q : Space => |q i|) p := fun i => by fun_prop
    filter_upwards [h0.eventually_const_lt hs, (h1 0).eventually_lt_const hp.1,
      (h1 1).eventually_lt_const hp.2.1, (h1 2).eventually_lt_const hp.2.2] with q q0 q1 q2 q3
    exact Γ.tube_eq_ball e s q ⟨q1.le, q2.le, q3.le⟩ q0.le
  have hpt : Γ.tube e p = Γ.ball (Γ.endPoint (e, s)) (portMap w θ s p) := hev.self_of_nhds
  have hm : mfderiv (𝓡 3) I (Γ.tube e) p =
      (mfderiv (𝓡 3) I (Γ.ball (Γ.endPoint (e, s))) (portMap w θ s p)).comp L := by
    rw [hev.mfderiv_eq]
    exact (((Γ.isPositiveEmbedding_ball _).2.1.mdifferentiableAt (by simp)).hasMFDerivAt.comp p
      hd.hasMFDerivAt).mfderiv
  refine Eq.trans ?_ (congrArg (fun u => framed I (Γ.ball (Γ.endPoint (e, s)))
    (portMap w θ s p, u)) (?_ : L v = _))
  · show (⟨Γ.tube e p, mfderiv (𝓡 3) I (Γ.tube e) p v⟩ : TangentBundle I M) =
      ⟨Γ.ball (Γ.endPoint (e, s)) (portMap w θ s p),
        mfderiv (𝓡 3) I (Γ.ball (Γ.endPoint (e, s))) (portMap w θ s p) (L v)⟩
    rw [hm]
    exact TotalSpace.ext hpt (heq_of_eq rfl)
  · ext l
    fin_cases l <;> simp [L] <;> ring

/-- The point of a straight piece in the coordinates of its slab. -/
def strandPoint (c ν r : ℝ) (x : Γ.StrandEnd a) (t : ℝ) : Space :=
  !₂[-(endSign x.1.2 * slabProgress t),
    -(endSign x.1.2 * strandOffset c x.1.2 x.2 / Γ.width),
    pillowHeight c ν r (strandOffset c x.1.2 x.2) 1 / Γ.width]

/-- A straight piece is a framed curve in its slab. -/
theorem strandPiece_eq (c ν r : ℝ) (x : Γ.StrandEnd a) (t : ℝ) :
    Γ.strandPiece c ν r x t =
      framed I (Γ.tube x.1.1) (Γ.strandPoint c ν r x t, !₂[0, 1 / Γ.width, 0]) :=
  rfl

/-- An arc is a framed curve in its ball. -/
theorem vertexArc_eq (c ν r : ℝ) (v : Γ.Vertex) (P Q : ℝ × ℝ) (D ε t : ℝ) :
    Γ.vertexArc c ν r v P Q D ε t =
      framed I (Γ.ball v) (pillowArc c ν r P Q D ε t, pillowArcFraming ν P Q D ε t) :=
  rfl

/-- The other end of the other end is the end. -/
theorem otherEnd_involutive : Involutive (Γ.otherEnd (a := a)) := by
  rintro ⟨⟨e, s⟩, k⟩
  cases s <;> simp [otherEnd]

/-- The other end is another end. -/
theorem otherEnd_ne (x : Γ.StrandEnd a) : Γ.otherEnd x ≠ x := fun h => by
  have := congrArg (fun y : Γ.StrandEnd a => y.1.2) h
  simp [otherEnd] at this

/-- The place of the end of a strand in the row of its vertex. -/
def rowPlace (x : Γ.StrandEnd a) : Σ v, Fin (∑ j, Γ.portSizes a v j) :=
  (Equiv.ofBijective _ (Γ.bijective_endAt a)).symm x

/-- The end at the place of an end. -/
theorem endAt_rowPlace (x : Γ.StrandEnd a) :
    Γ.endAt (Γ.rowPlace x).1 (Γ.rowPlace x).2 = x :=
  (Equiv.ofBijective _ (Γ.bijective_endAt a)).apply_symm_apply x

/-- The place of the end at a place. -/
theorem rowPlace_endAt (v : Γ.Vertex) (i : Fin (∑ j, Γ.portSizes a v j)) :
    Γ.rowPlace (Γ.endAt v i) = ⟨v, i⟩ :=
  (Equiv.ofBijective _ (Γ.bijective_endAt a)).symm_apply_apply ⟨v, i⟩

/-- The end joined to an end by the diagram at their vertex. -/
def matchEnd (D : Γ.Diagram a) (x : Γ.StrandEnd a) : Γ.StrandEnd a :=
  Γ.endAt (Γ.rowPlace x).1 ((D (Γ.rowPlace x).1).rowMap (Γ.rowPlace x).2)

/-- The place of the end joined to an end. -/
theorem rowPlace_matchEnd (D : Γ.Diagram a) (x : Γ.StrandEnd a) :
    Γ.rowPlace (Γ.matchEnd D x) =
      ⟨(Γ.rowPlace x).1, (D (Γ.rowPlace x).1).rowMap (Γ.rowPlace x).2⟩ :=
  Γ.rowPlace_endAt _ _

/-- Joining is an involution. -/
theorem matchEnd_involutive (D : Γ.Diagram a) : Involutive (Γ.matchEnd D) := fun x => by
  rw [matchEnd, rowPlace_matchEnd, PlanarMatching.rowMap_involutive, endAt_rowPlace]

/-- An end is joined to another end. -/
theorem matchEnd_ne (D : Γ.Diagram a) (x : Γ.StrandEnd a) : Γ.matchEnd D x ≠ x := fun h => by
  have h' := congrArg Γ.rowPlace h
  rw [rowPlace_matchEnd] at h'
  exact (D _).rowMap_ne _ (eq_of_heq (Sigma.ext_iff.1 h').2)

/-- A straight piece reversed is that of the other end. -/
theorem strandPiece_reverse (c ν r : ℝ) (x : Γ.StrandEnd a) (t : ℝ) :
    Γ.strandPiece c ν r (Γ.otherEnd x) (1 - t) = Γ.strandPiece c ν r x t := by
  obtain ⟨⟨e, s⟩, k⟩ := x
  have hs : endSign (!s) = -endSign s := by cases s <;> simp [endSign]
  have h : Γ.strandPoint c ν r (⟨(e, !s), k.rev⟩ : Γ.StrandEnd a) (1 - t) =
      Γ.strandPoint c ν r ⟨(e, s), k⟩ t := by
    simp only [strandPoint, slabProgress_spec.2.1, strandOffset_rev, pillowHeight_neg, hs,
      neg_mul_neg]
  exact congrArg (fun p => framed I (Γ.tube e) (p, !₂[0, 1 / Γ.width, 0])) h

/-- An arc reversed is that of the end it joins to. -/
theorem arcPiece_reverse (c ν r : ℝ) (D : Γ.Diagram a) (x : Γ.StrandEnd a) {t : ℝ}
    (h₀ : -(1 / 2) ≤ t) (h₁ : t ≤ 3 / 2) :
    Γ.arcPiece c ν r D (Γ.rowPlace (Γ.matchEnd D x)) (1 - t) =
      Γ.arcPiece c ν r D (Γ.rowPlace x) t := by
  rw [rowPlace_matchEnd]
  simp only [arcPiece, vertexArc_eq, PlanarMatching.rowMap_involutive _ _]
  have hsym : ∀ i j : Fin (∑ l, Γ.portSizes a (Γ.rowPlace x).1 l),
      rowDepth i j = rowDepth j i := fun i j => by rw [rowDepth, rowDepth, abs_sub_comm]
  obtain ⟨e₁, e₂⟩ := pillowArc_symm (c := c) (ν := ν) (r := r)
    (P := Γ.endLeg c (Γ.endAt (Γ.rowPlace x).1 (Γ.rowPlace x).2))
    (Q := Γ.endLeg c (Γ.endAt (Γ.rowPlace x).1 ((D _).rowMap (Γ.rowPlace x).2)))
    (isArcInterval_row (Γ.rowPlace x).2 ((D _).rowMap (Γ.rowPlace x).2)) h₀ h₁
  rw [hsym _ (Γ.rowPlace x).2, e₁, e₂]

/-- A straight piece continues into the arc at its far end. -/
theorem strandPiece_join (hc : Γ.IsNarrow c) (hν : |ν| ≤ 1) {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1)
    (D : Γ.Diagram a) (x : Γ.StrandEnd a) {τ : ℝ} (hτ : |τ| < 1 / 3) :
    Γ.strandPiece c ν r x (1 + τ) = Γ.arcPiece c ν r D (Γ.rowPlace (Γ.otherEnd x)) τ := by
  obtain ⟨τ0, τ1⟩ := abs_lt.1 hτ
  set y := Γ.otherEnd x with hy
  have hxy : Γ.strandPiece c ν r x (1 + τ) = Γ.strandPiece c ν r y (-τ) := by
    rw [← Γ.strandPiece_reverse c ν r x (1 + τ), ← hy]
    congr 1
    ring
  obtain ⟨hl, -, hsign, -, -⟩ := Γ.endLeg_spec hc y
  have hw := Γ.width_pos
  have hy2 : (Γ.endLeg c y).2 = strandOffset c y.1.2 y.2 := rfl
  have hH := pillowHeight_mem hc.pos hν hr hl 1
  set p := Γ.strandPoint c ν r y (-τ) with hp_def
  have hp0 : endSign y.1.2 * p 0 = 3 / 2 + τ / 2 := by
    simp only [hp_def, strandPoint, slabProgress_spec.2.2 (-τ) (by linarith)]
    simp [← mul_assoc, (endSign_sq _).1]
    ring
  have hp : p ∈ openSlab := by
    refine ⟨?_, ?_, ?_⟩
    · rw [← one_mul |p 0|, ← (endSign_sq y.1.2).2, ← abs_mul, hp0, abs_lt]
      constructor <;> linarith
    · simp only [hp_def, strandPoint]
      simp [abs_div, abs_mul, (endSign_sq _).2, abs_of_pos hw]
      rw [div_lt_one hw]
      linarith [hc.le_width, hy2 ▸ hl]
    · simp only [hp_def, strandPoint]
      simp [abs_div, abs_of_pos hw]
      rw [div_lt_one hw, abs_of_nonneg (hy2 ▸ hH.1)]
      linarith [hc.le_width, hy2 ▸ hH.2]
  rw [hxy, Γ.strandPiece_eq, Γ.framed_tube_eq_ball y.1.1 y.1.2 hp (by rw [hp0]; linarith),
    arcPiece, Γ.vertexArc_eq, Γ.endAt_rowPlace]
  obtain ⟨e₁, e₂⟩ := pillowArc_eq_of_start (c := c) (ν := ν) (r := r)
    (P := Γ.endLeg c y) (Q := Γ.endLeg c (Γ.endAt (Γ.rowPlace y).1
      ((D (Γ.rowPlace y).1).rowMap (Γ.rowPlace y).2)))
    (isArcInterval_row (Γ.rowPlace y).2 ((D (Γ.rowPlace y).1).rowMap (Γ.rowPlace y).2))
    (t := τ) (by linarith) (by linarith)
  have hv : Γ.endPoint (y.1.1, y.1.2) = (Γ.rowPlace y).1 := by
    conv_lhs => rw [show (y.1.1, y.1.2) = y.1 from rfl, ← Γ.endAt_rowPlace y]
    exact (Γ.portOrder _ _).2
  have hrad : radialVector (Γ.angle (y.1.1, y.1.2)) = radialVector (Γ.portAngle y.1) ∧
      radialVector (Γ.angle (y.1.1, y.1.2) + π / 2) = radialVector (Γ.portAngle y.1 + π / 2) := by
    have hcs := Γ.coe_portAngle y.1
    have h1 := congrArg Real.Angle.cos hcs
    have h2 := congrArg Real.Angle.sin hcs
    simp only [Real.Angle.cos_coe, Real.Angle.sin_coe] at h1 h2
    simp [radialVector, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two, h1, h2]
  rw [e₁, e₂, hsign, hv]
  congr 1
  rw [portMap, hrad.1, hrad.2, hp0]
  refine Prod.ext ?_ ?_
  · simp only [hp_def, strandPoint, show (Γ.endLeg c y).1 = Γ.portAngle y.1 from rfl, hy2]
    simp only [Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_zero,
      Matrix.tail_cons, Matrix.head_cons]
    have h1 : endSign y.1.2 * Γ.width *
        -(endSign y.1.2 * strandOffset c y.1.2 y.2 / Γ.width) = -strandOffset c y.1.2 y.2 := by
      field_simp
      rw [pow_two, (endSign_sq _).1]
      ring
    rw [h1, mul_div_cancel₀ _ hw.ne']
    module
  · simp [show (Γ.endLeg c y).1 = Γ.portAngle y.1 from rfl, hw.ne']

/-- A straight piece lies in its slab, at its offset on the positive side of the axis and at
progress between the ends. -/
theorem strandPoint_spec (hc : Γ.IsNarrow c) (hν : |ν| ≤ 1) {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1)
    (x : Γ.StrandEnd a) {σ : ℝ} (hσ : σ ∈ Icc (0 : ℝ) 1) :
    Γ.strandPoint c ν r x σ ∈ closedSlab ∧
      Γ.width * Γ.strandPoint c ν r x σ 1 = |(Γ.endLeg c x).2| ∧
      |Γ.strandPoint c ν r x σ 0| ≤ 3 / 2 ∧
      Γ.width * Γ.strandPoint c ν r x σ 2 = pillowHeight c ν r (Γ.endLeg c x).2 1 := by
  have hl := (Γ.endLeg_spec hc x).1
  obtain ⟨h0, -⟩ := strandOffset_mem hc.pos x.1.2 x.2
  have hw := Γ.width_pos
  have hH := pillowHeight_mem hc.pos hν hr hl 1
  have hz : Γ.width * Γ.strandPoint c ν r x σ 2 = pillowHeight c ν r (Γ.endLeg c x).2 1 := by
    simp [strandPoint, endLeg, mul_div_cancel₀ _ hw.ne']
  have hy : Γ.width * Γ.strandPoint c ν r x σ 1 = |(Γ.endLeg c x).2| := by
    simp only [endLeg]
    rw [show |strandOffset c x.1.2 x.2| = -(endSign x.1.2 * strandOffset c x.1.2 x.2) by
      rw [← abs_of_pos h0, abs_neg, abs_mul, (endSign_sq _).2, one_mul]]
    simp [strandPoint]
    field_simp
  have hprog : slabProgress σ ∈ Icc (-(3 / 2) : ℝ) (3 / 2) := by
    have h0 : slabProgress 0 = -(3 / 2) := by rw [slabProgress_spec.2.2 0 (by norm_num)]; ring
    have h1 : slabProgress 1 = 3 / 2 := by
      rw [show (1 : ℝ) = 1 - 0 by ring, slabProgress_spec.2.1, h0, neg_neg]
    exact ⟨h0 ▸ slabProgress_spec.1.monotone hσ.1, h1 ▸ slabProgress_spec.1.monotone hσ.2⟩
  have hx : |Γ.strandPoint c ν r x σ 0| ≤ 3 / 2 := by
    simp [strandPoint, abs_mul, (endSign_sq _).2, abs_le]
    constructor <;> linarith [hprog.1, hprog.2]
  have hle : ∀ u, |Γ.width * u| ≤ c → |u| ≤ 1 := fun u hu =>
    le_of_mul_le_mul_left
      (by rw [abs_mul, abs_of_pos hw] at hu; linarith [hc.le_width]) hw
  refine ⟨⟨hx.trans (by norm_num), hle _ ?_, hle _ ?_⟩, hy, hx, hz⟩
  · rw [hy, abs_abs]; exact hl.le
  · rw [hz, abs_of_nonneg hH.1]; exact hH.2

/-- A point of an arc is over its shadow, at the height of the pillow, inside the ball. -/
theorem pillowArc_row_spec (hc : Γ.IsNarrow c) (hν : |ν| ≤ 1) {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1)
    (v : Γ.Vertex) (i j : Fin (∑ l, Γ.portSizes a v l)) {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1)
    {q sh : Space}
    (hqdef : q = pillowArc c ν r (Γ.endLeg c (Γ.endAt v i)) (Γ.endLeg c (Γ.endAt v j))
      (rowDepth i j) (rowGap (∑ l, Γ.portSizes a v l)) τ)
    (hshdef : sh = fanArc (Γ.endLeg c (Γ.endAt v i)) (Γ.endLeg c (Γ.endAt v j))
      (rowDepth i j) (rowGap (∑ l, Γ.portSizes a v l)) τ) :
    (∀ θ, axialCoord θ q = axialCoord θ sh ∧ lateralCoord θ q = lateralCoord θ sh) ∧
      q 0 = sh 0 ∧ q 1 = sh 1 ∧ sh 2 = 0 ∧
      q 2 = pillowHeight c ν r
        (arcLeg (Γ.endLeg c (Γ.endAt v i)) (Γ.endLeg c (Γ.endAt v j)) τ).2
        (arcDepth (rowDepth i j) (rowGap (∑ l, Γ.portSizes a v l)) τ) ∧
      q 2 ∈ Icc 0 c ∧ ‖q‖ ≤ 3 := by
  have hD := isArcInterval_row i j
  obtain ⟨hsym, -, -⟩ :=
    arcDepth_spec hD (t := τ) (by linarith [hτ.1]) (by linarith [hτ.2])
  have hdepth : arcDepth (rowDepth i j) (rowGap (∑ l, Γ.portSizes a v l)) τ ≤ 5 / 2 := by
    rcases le_or_gt τ (1 / 2) with h | h
    · exact (arcDepth_le_start hD hτ.1 (by linarith)).1
    · exact hsym ▸ (arcDepth_le_start hD (t := 1 - τ) (by linarith [hτ.2]) (by linarith)).1
  obtain ⟨hρ, hcase⟩ := Γ.isShadowAt_fanArc (c := c) v i j hτ.1 hτ.2
  rw [← hshdef] at hcase
  have hz3 : ∀ θ : ℝ, axialCoord θ !₂[(0 : ℝ), 0, 1] = 0 ∧
      lateralCoord θ !₂[(0 : ℝ), 0, 1] = 0 := fun θ => by
    simp [axialCoord_apply, lateralCoord_apply]
  have hq : ∀ θ, axialCoord θ q = axialCoord θ sh ∧ lateralCoord θ q = lateralCoord θ sh :=
    fun θ => by simp [hqdef, pillowArc, hshdef, hz3]
  have hs2 : sh 2 = 0 := by
    rcases hcase with ⟨k, -, hk⟩ | ⟨-, hk, -⟩ <;> simp [hk, fanPoint, radialVector]
  have e : q 2 = pillowHeight c ν r
      (arcLeg (Γ.endLeg c (Γ.endAt v i)) (Γ.endLeg c (Γ.endAt v j)) τ).2
      (arcDepth (rowDepth i j) (rowGap (∑ l, Γ.portSizes a v l)) τ) := by
    simp [hqdef, pillowArc, ← hshdef, hs2]
  have e01 : q 0 = sh 0 ∧ q 1 = sh 1 := by simp [hqdef, pillowArc, hshdef]
  have hleg : |(arcLeg (Γ.endLeg c (Γ.endAt v i)) (Γ.endLeg c (Γ.endAt v j)) τ).2| < c := by
    rw [arcLeg]
    split_ifs <;> exact (Γ.endLeg_spec hc _).1
  have hH := e ▸ pillowHeight_mem hc.pos hν hr hleg _
  have hqz : |q 2| ≤ c := by
    rw [abs_of_nonneg hH.1]
    exact hH.2
  refine ⟨hq, e01.1, e01.2, hs2, e, hH, ?_⟩
  rcases hcase with ⟨k, hθ, hk⟩ | ⟨h8, hk, -⟩
  · obtain ⟨μ, -, hμ0, hμ1, hA, hL, -⟩ :=
      coord_fanPoint_legAngle (Γ.endLeg c (Γ.endAt v k)) _ hρ
    rw [hθ] at hk
    rw [← hk] at hA hL
    refine norm_le_of_coord (θ := (Γ.endLeg c (Γ.endAt v k)).1) (A := 5 / 2) (B := 2 * c)
      (Z := c) (by norm_num) ?_ ?_ hqz (by nlinarith [hc.pos, hc.le_one])
    · rw [(hq _).1, hA, abs_of_pos (by positivity)]
      nlinarith
    · obtain ⟨⟨s0, s1⟩, -⟩ := legSpread_spec hρ
      rw [(hq _).2, hL, abs_mul, abs_mul, abs_of_pos s0, abs_of_pos hμ0]
      nlinarith [(Γ.endLeg_spec hc (Γ.endAt v k)).1, mul_le_mul
        (Γ.endLeg_spec hc (Γ.endAt v k)).1.le s1 s0.le hc.pos.le,
        mul_nonneg (abs_nonneg (Γ.endLeg c (Γ.endAt v k)).2) s0.le]
  · refine norm_le_of_coord (θ := (1 - arcShare τ) * legAngle (Γ.endLeg c (Γ.endAt v i)) +
      arcShare τ * legAngle (Γ.endLeg c (Γ.endAt v j))) (A := 1 / 8) (B := 0) (Z := c)
          (by norm_num) ?_ ?_ hqz
      (by nlinarith [hc.pos, hc.le_one])
    · rw [(hq _).1, show sh = _ from hk, map_smul, (coord_radialVector _).1, smul_eq_mul, mul_one,
          abs_of_pos hρ]
      exact h8
    · rw [(hq _).2, show sh = _ from hk, map_smul, (coord_radialVector _).2.1, smul_zero, abs_zero]

/-- A point of an arc reached from a slab is its start. -/
theorem eq_of_strand_proj_eq_arc (hc : Γ.IsNarrow c) (hν : |ν| ≤ 1) {r : ℝ}
    (hr : r ∈ Icc (0 : ℝ) 1) (D : Γ.Diagram a) (x y : Γ.StrandEnd a) {σ τ : ℝ}
    (hσ : σ ∈ Ico (0 : ℝ) 1) (hτ : τ ∈ Ico (0 : ℝ) 1)
    (h : (Γ.strandPiece c ν r x σ).proj = (Γ.arcPiece c ν r D (Γ.rowPlace y) τ).proj) :
    x = y := by
  set v := (Γ.rowPlace y).1 with hv
  set i := (Γ.rowPlace y).2
  set j := (D v).rowMap i
  have hD := isArcInterval_row i j
  set q := pillowArc c ν r (Γ.endLeg c (Γ.endAt v i)) (Γ.endLeg c (Γ.endAt v j)) (rowDepth i j)
    (rowGap (∑ l, Γ.portSizes a v l)) τ with hq_def
  set p := Γ.strandPoint c ν r x σ with hp_def
  have he : Γ.tube x.1.1 p = Γ.ball v q := h
  have hl' : |strandOffset c x.1.2 x.2| < c := (Γ.endLeg_spec hc x).1
  obtain ⟨hp, hp1, hp0, -⟩ := Γ.strandPoint_spec hc hν hr x (Ico_subset_Icc_self hσ)
  rw [← hp_def] at hp hp1 hp0
  replace hp1 : Γ.width * |p 1| = |(Γ.endLeg c x).2| := by
    rw [← abs_of_pos Γ.width_pos, ← abs_mul, hp1, abs_abs]
  have hprog : slabProgress σ < 3 / 2 := by
    have h1 : slabProgress 1 = 3 / 2 := by
      rw [show (1 : ℝ) = 1 - 0 by ring, slabProgress_spec.2.1,
        slabProgress_spec.2.2 0 (by norm_num)]
      ring
    exact h1 ▸ slabProgress_spec.1 hσ.2
  obtain ⟨hdepth, hdepth0⟩ := arcDepth_le_start hD hτ.1 hτ.2
  set sh := fanArc (Γ.endLeg c (Γ.endAt v i)) (Γ.endLeg c (Γ.endAt v j)) (rowDepth i j)
    (rowGap (∑ l, Γ.portSizes a v l)) τ with hsh
  obtain ⟨hρ, hcase⟩ := Γ.isShadowAt_fanArc (c := c) v i j hτ.1 hτ.2.le
  obtain ⟨hq, -, -, -, -, -, hnorm⟩ :=
    Γ.pillowArc_row_spec hc hν hr v i j (Ico_subset_Icc_self hτ) hq_def hsh
  obtain ⟨s, hv', hs, hA, hL, -⟩ := coord_of_ball_eq_tube hnorm hp he.symm
  have hA' : axialCoord (Γ.portAngle (x.1.1, s)) sh = 4 - endSign s * p 0 := by
    rw [(coord_portAngle _ _).1, ← (hq _).1, hA]
  have hL' : |lateralCoord (Γ.portAngle (x.1.1, s)) sh| = |(Γ.endLeg c x).2| := by
    rw [(coord_portAngle _ _).2, ← (hq _).2, hL, hp1]
  have hsp : endSign s * p 0 ≤ 3 / 2 := by
    refine (le_abs_self _).trans ?_
    rwa [abs_mul, (endSign_sq _).2, one_mul]
  rcases hcase with ⟨k, hθ, hk⟩ | ⟨h8, hk, -⟩
  · obtain ⟨μ, hμ, hμ0, hμ1, hAk, hLk, -⟩ :=
      coord_fanPoint_legAngle (Γ.endLeg c (Γ.endAt v k)) _ hρ
    rw [hθ] at hk
    rw [← hk] at hAk hLk
    have hk1 : |(Γ.endLeg c (Γ.endAt v k)).2| < c := (Γ.endLeg_spec hc _).1
    obtain ⟨⟨s0, s1⟩, -, hs3⟩ := legSpread_spec hρ
    have hport : (x.1.1, s) = (Γ.endAt v k).1 := by
      refine hc.separated _ _ (hv'.trans (Γ.portOrder v _).2.symm) sh ?_ ?_ ?_ ?_ <;>
        simp only [← (coord_portAngle _ _).1, ← (coord_portAngle _ _).2]
      · rw [hL']; linarith [hc.pos, (Γ.endLeg_spec hc x).1]
      · rw [hA']; linarith
      · rw [show Γ.portAngle (Γ.endAt v k).1 = (Γ.endLeg c (Γ.endAt v k)).1 from rfl, hLk,
          abs_mul, abs_mul, abs_of_pos s0, abs_of_pos hμ0]
        nlinarith [mul_le_mul hk1.le s1 s0.le hc.pos.le,
          mul_nonneg (abs_nonneg (Γ.endLeg c (Γ.endAt v k)).2) s0.le]
      · rw [show Γ.portAngle (Γ.endAt v k).1 = (Γ.endLeg c (Γ.endAt v k)).1 from rfl, hAk]
        positivity
    rw [hport] at hA' hL'
    rw [show Γ.portAngle (Γ.endAt v k).1 = (Γ.endLeg c (Γ.endAt v k)).1 from rfl] at hA' hL'
    rw [hAk] at hA'
    rw [hLk] at hL'
    have hρμ := mul_le_of_le_one_right hρ.le hμ1
    have hτ0 : τ = 0 := hdepth0 (by linarith)
    have hσ0 : endSign s * p 0 = 3 / 2 := by linarith
    have hs' : s = x.1.2 := by
      simp only [hp_def, strandPoint] at hσ0
      revert hσ0
      cases s <;> cases x.1.2 <;> simp [endSign] <;> intro <;> linarith [hprog]
    have hki : k = i := by
      subst hτ0
      have hθ' := hθ
      rw [(arcShare_spec 0).2.1 (by norm_num), sub_zero, one_mul, zero_mul, add_zero] at hθ'
      by_contra hne
      rcases lt_or_gt_of_ne hne with h' | h'
      · exact (Γ.legAngle_endAt hc v h').1.ne hθ'.symm
      · exact (Γ.legAngle_endAt hc v h').1.ne hθ'
    subst hki
    rw [Γ.endAt_rowPlace] at hport hL' hμ hk1
    have hρ52 : arcDepth (rowDepth i j) (rowGap (∑ l, Γ.portSizes a v l)) τ = 5 / 2 := by linarith
    rw [hρ52, (legWeight_spec (5 / 2)).2.2 (by norm_num), sub_self, zero_div, add_zero] at hμ
    rw [hs3 (by linarith), hμ, mul_one, mul_one] at hL'
    obtain ⟨⟨e, sy⟩, ky⟩ := y
    obtain ⟨⟨e', sx⟩, kx⟩ := x
    simp only [Prod.mk.injEq] at hport
    obtain ⟨rfl, rfl⟩ := hport
    subst hs'
    refine Sigma.ext rfl (heq_of_eq ?_)
    have ha := strandOffset_mem hc.pos s kx
    have hb := strandOffset_mem hc.pos s ky
    refine (strandOffset_strictMono hc.pos s).injective ?_
    simp only [endLeg] at hL'
    cases s <;> simp [endSign] at ha hb
    · rw [abs_of_pos hb.1, abs_of_pos ha.1] at hL'; exact hL'.symm
    · rw [abs_of_neg hb.1, abs_of_neg ha.1] at hL'; linarith
  · exfalso
    have := (sq_coord_le (Γ.portAngle (x.1.1, s)) sh).trans_eq
      ((congrArg norm hk).trans (by rw [norm_smul, Real.norm_eq_abs, abs_of_pos hρ]))
    rw [hA', show ‖radialVector _‖ = 1 by
      simp [radialVector, EuclideanSpace.norm_eq, Fin.sum_univ_three], mul_one] at this
    linarith

end GraphModel

end Canon.Skein
