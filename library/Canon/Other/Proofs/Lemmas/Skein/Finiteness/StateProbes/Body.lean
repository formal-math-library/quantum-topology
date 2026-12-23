import Canon.Other.Proofs.Lemmas.Skein.Finiteness.LowSqueeze
import Canon.Other.Proofs.Lemmas.Skein.Finiteness.StatePieces

/-!
# The body that holds the probes

The upper side of the pillow and the meridians lie in one compact set off the spine, which the
lower side of the pillow and all its scalings avoid; scaled to height zero the lower side lies in
the flat set.
-/

noncomputable section

open Set Function Bundle Real
open scoped Manifold ContDiff

namespace Canon.Skein

open LineKink (Space framed)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {o : ManifoldOrientation I M}

namespace GraphModel

variable (Γ : GraphModel o) {a : Γ.Edge → ℕ} {c : ℝ}

/-- The squared distance in a section of a slab, in the units of the balls, from the middle of the
pillow of thickness `c`. -/
def sectionDist (c : ℝ) (p : Space) : ℝ :=
  (Γ.width * p 1) ^ 2 + (Γ.width * p 2 - c / 2) ^ 2

/-- The body of the probes: the points at least half the thickness high and, near the middle of
the meridians, those at least twice the thickness away from the middle of the pillow. -/
def probeBody (c : ℝ) : Set M :=
  (⋃ v, Γ.ball v '' {q | ‖q‖ ≤ 3 ∧ c / 2 ≤ q 2}) ∪
    ⋃ e, Γ.tube e '' {p ∈ closedSlab |
      c / 2 ≤ Γ.width * p 2 ∨ |p 0 - 3 / 4| ≤ 1 / 8 ∧ 4 * c ^ 2 ≤ Γ.sectionDist c p}

/-- The body of the probes is compact. -/
theorem isCompact_probeBody (c : ℝ) : IsCompact (Γ.probeBody c) := by
  have hslab : IsCompact (closedSlab) := by
    refine (isCompact_closedBall (0 : Space) 4).of_isClosed_subset ?_ fun p hp => ?_
    · simp only [closedSlab, ofPred_and]
      exact (isClosed_le (by fun_prop) continuous_const).inter
        ((isClosed_le (by fun_prop) continuous_const).inter
          (isClosed_le (by fun_prop) continuous_const))
    · rw [mem_closedBall_zero_iff]
      refine norm_le_of_coord (θ := 0) (A := 2) (B := 1) (Z := 1) (by norm_num) ?_ ?_ hp.2.2
        (by norm_num) <;> simp [axialCoord_apply, lateralCoord_apply]
      exacts [hp.1, hp.2.1]
  refine (isCompact_iUnion fun v => IsCompact.image ?_
    (Γ.isPositiveEmbedding_ball v).1.continuous).union (isCompact_iUnion fun e =>
      IsCompact.image ?_ (Γ.isPositiveEmbedding_tube e).1.continuous)
  · refine (isCompact_closedBall (0 : Space) 3).of_isClosed_subset ?_ fun q hq =>
      mem_closedBall_zero_iff.2 hq.1
    simp only [ofPred_and]
    exact (isClosed_le continuous_norm continuous_const).inter
      (isClosed_le continuous_const (by fun_prop))
  · refine hslab.inter_right (.union ?_ ?_)
    · exact isClosed_le (continuous_const (y := c / 2))
        (show Continuous fun p : Space => Γ.width * p 2 by fun_prop)
    · exact (isClosed_le (show Continuous fun p : Space => |p 0 - 3 / 4| by fun_prop)
        (continuous_const (y := (1 : ℝ) / 8))).inter
        (isClosed_le (continuous_const (y := 4 * c ^ 2))
          (show Continuous fun p : Space =>
            (Γ.width * p 1) ^ 2 + (Γ.width * p 2 - c / 2) ^ 2 by fun_prop))

/-- A point of a slab within a ball is too far along the slab to lie among the meridians. -/
lemma not_abs_sub_le_of_ball_eq_tube {v : Γ.Vertex} {e : Γ.Edge} {q p : Space} (hq : ‖q‖ ≤ 3)
    (hp : p ∈ closedSlab) (h : Γ.ball v q = Γ.tube e p) : ¬|p 0 - 3 / 4| ≤ 1 / 8 := fun h0 => by
  obtain ⟨s, -, -, hA, -, -⟩ := coord_of_ball_eq_tube hq hp h
  have hs : endSign s * p 0 ≤ 7 / 8 := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul, (endSign_sq s).2, one_mul]
    exact abs_le.2 ⟨by linarith [(abs_le.1 h0).1], by linarith [(abs_le.1 h0).2]⟩
  linarith [sq_coord_le (Γ.angle (e, s)) q]

/-- A point of a ball below half the thickness is off the body of the probes. -/
lemma ball_notMem_probeBody {v : Γ.Vertex} {q : Space} (hq : ‖q‖ ≤ 3) (hz : q 2 < c / 2) :
    Γ.ball v q ∉ Γ.probeBody c := by
  rintro (h | h)
  · obtain ⟨v', q', ⟨hq', hz'⟩, he⟩ := mem_iUnion.1 h
    obtain rfl : v' = v := by
      by_contra hne
      exact (Γ.disjoint_ball v' v hne).le_bot
        ⟨⟨q', mem_closedBall_zero_iff.2 hq', he⟩, q, mem_closedBall_zero_iff.2 hq, rfl⟩
    obtain rfl := (Γ.isPositiveEmbedding_ball v').1.injective he
    linarith
  · obtain ⟨e, p, ⟨hp, hcase⟩, he⟩ := mem_iUnion.1 h
    rcases hcase with hc' | ⟨h0, -⟩
    · obtain ⟨s, -, -, -, -, hz'⟩ := coord_of_ball_eq_tube hq hp he.symm
      linarith
    · exact Γ.not_abs_sub_le_of_ball_eq_tube hq hp he.symm h0

/-- A point of a slab below half the thickness and near the middle of the pillow is off the body
of the probes. -/
lemma tube_notMem_probeBody {e : Γ.Edge} {p : Space} (hp : p ∈ closedSlab)
    (hz : Γ.width * p 2 < c / 2) (hd : Γ.sectionDist c p < 4 * c ^ 2) :
    Γ.tube e p ∉ Γ.probeBody c := by
  rintro (h | h)
  · obtain ⟨v, q, ⟨hq, hz'⟩, he⟩ := mem_iUnion.1 h
    obtain ⟨s, -, -, -, -, hz''⟩ := coord_of_ball_eq_tube hq hp he
    linarith
  · obtain ⟨e', p', ⟨hp', hcase⟩, he⟩ := mem_iUnion.1 h
    obtain rfl : e' = e := by
      by_contra hne
      exact (Γ.disjoint_tube e' e hne).le_bot ⟨⟨p', hp', he⟩, p, hp, rfl⟩
    obtain rfl := (Γ.isPositiveEmbedding_tube e').1.injective he
    rcases hcase with hc' | ⟨-, hd'⟩ <;> linarith

/-- The low flat sets are off the body of the probes. -/
theorem disjoint_probeBody_lowFlatSet (hc : Γ.IsNarrow c) {η : ℝ} (hη : η ≤ c / 2) :
    Disjoint (Γ.probeBody c) (Γ.lowFlatSet c η) := by
  have hw := Γ.width_pos
  refine Set.disjoint_right.2 ?_
  rintro x (h | h)
  · obtain ⟨v, q, ⟨-, hu, hq, -⟩, rfl⟩ := mem_iUnion.1 h
    exact Γ.ball_notMem_probeBody hq (by linarith [hc.pos])
  · obtain ⟨e, p, ⟨hl, hu, h0, h1⟩, rfl⟩ := mem_iUnion.1 h
    have hp1 : Γ.width * |p 1| ≤ c := by rwa [le_div_iff₀' hw] at h1
    have hz : Γ.width * p 2 ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hw.le hu
    have hp : p ∈ closedSlab := ⟨h0, h1.trans (by rw [div_le_one hw]; linarith [hc.le_width]),
      abs_le.2 ⟨by nlinarith [hc.le_width, hc.pos], by linarith⟩⟩
    refine Γ.tube_notMem_probeBody hp (by linarith [hc.pos]) ?_
    have : |Γ.width * p 2 - c / 2| ≤ c := abs_le.2 ⟨by linarith, by linarith [hc.pos]⟩
    have : |Γ.width * p 1| ≤ c := by rwa [abs_mul, abs_of_pos hw]
    rw [sectionDist, ← sq_abs (Γ.width * p 1), ← sq_abs (Γ.width * p 2 - c / 2)]
    nlinarith [abs_nonneg (Γ.width * p 1), abs_nonneg (Γ.width * p 2 - c / 2), hc.pos]

/-- The spine is off the body of the probes. -/
theorem disjoint_probeBody_spine (hc : 0 < c) : Disjoint (Γ.probeBody c) Γ.spine := by
  refine Set.disjoint_right.2 ?_
  rintro x ((h | h) | h)
  · obtain ⟨v, rfl⟩ := mem_iUnion.1 h
    exact Γ.ball_notMem_probeBody (by simp) (by simp; linarith)
  · obtain ⟨b, r, ⟨h0, h3⟩, rfl⟩ := mem_iUnion.1 h
    refine Γ.ball_notMem_probeBody ?_ (by simp [radialVector]; linarith)
    rw [norm_smul, show ‖radialVector _‖ = 1 by
      simp [radialVector, EuclideanSpace.norm_eq, Fin.sum_univ_three], mul_one, norm_of_nonneg h0]
    exact h3
  · obtain ⟨e, t, ht, rfl⟩ := mem_iUnion.1 h
    refine Γ.tube_notMem_probeBody ⟨?_, by simp, by simp⟩ (by simp; linarith) ?_
    · simpa using (abs_le.2 ht).trans (by norm_num : (1 : ℝ) ≤ 2)
    · simp [sectionDist]
      nlinarith

/-- An arc stays well inside its ball, low and near the centre or a channel. -/
theorem pillowArc_row_inChannel (hc : Γ.IsNarrow c) {ν r : ℝ} (hν : |ν| ≤ 1)
    (hr : r ∈ Icc (0 : ℝ) 1) (v : Γ.Vertex) (i j : Fin (∑ l, Γ.portSizes a v l)) {τ : ℝ}
    (hτ : τ ∈ Icc (0 : ℝ) 1) {q : Space}
    (hqdef : q = pillowArc c ν r (Γ.endLeg c (Γ.endAt v i)) (Γ.endLeg c (Γ.endAt v j))
      (rowDepth i j) (rowGap (∑ l, Γ.portSizes a v l)) τ) :
    ‖q‖ ≤ 29 / 10 ∧ (‖q‖ ≤ 1 ∨ Γ.InChannel c v q) := by
  obtain ⟨hq, -, -, -, -, ⟨hz0, hz1⟩, -⟩ := Γ.pillowArc_row_spec hc hν hr v i j hτ hqdef rfl
  have hz : |q 2| ≤ c := by rwa [abs_of_nonneg hz0]
  have hdepth : arcDepth (rowDepth i j) (rowGap (∑ l, Γ.portSizes a v l)) τ ≤ 5 / 2 := by
    have hD := isArcInterval_row i j
    rcases le_or_gt τ (1 / 2) with h | h
    · exact (arcDepth_le_start hD hτ.1 (by linarith)).1
    · exact (arcDepth_spec hD (t := τ) (by linarith [hτ.1]) (by linarith [hτ.2])).1 ▸
        (arcDepth_le_start hD (t := 1 - τ) (by linarith [hτ.2]) (by linarith)).1
  obtain ⟨hρ, hcase⟩ := Γ.isShadowAt_fanArc (c := c) v i j hτ.1 hτ.2
  rcases hcase with ⟨k, hθ, hk⟩ | ⟨h8, hk, -⟩
  · obtain ⟨μ, -, hμ0, hμ1, hA, hL, -⟩ :=
      coord_fanPoint_legAngle (Γ.endLeg c (Γ.endAt v k)) _ hρ
    rw [hθ] at hk
    rw [← hk] at hA hL
    have hlat : |lateralCoord (Γ.endLeg c (Γ.endAt v k)).1 q| ≤ c := by
      obtain ⟨⟨s0, s1⟩, -⟩ := legSpread_spec hρ
      obtain ⟨h0, h1⟩ := strandOffset_mem hc.pos (Γ.endAt v k).1.2 (Γ.endAt v k).2
      have ho : |(Γ.endLeg c (Γ.endAt v k)).2| ≤ c / 2 := by
        show |strandOffset c (Γ.endAt v k).1.2 (Γ.endAt v k).2| ≤ c / 2
        rw [abs_le]
        cases hs : (Γ.endAt v k).1.2 <;> rw [hs] at h0 h1 <;> simp [endSign] at h0 h1 <;>
          constructor <;> linarith
      rw [(hq _).2, hL, abs_mul, abs_mul, abs_of_pos s0, abs_of_pos hμ0]
      have := mul_le_mul ho s1 s0.le (by linarith [hc.pos])
      nlinarith [mul_nonneg (abs_nonneg (Γ.endLeg c (Γ.endAt v k)).2) s0.le]
    refine ⟨norm_le_of_coord (θ := (Γ.endLeg c (Γ.endAt v k)).1) (A := 5 / 2) (B := c) (Z := c)
      (by norm_num) ?_ hlat hz (by nlinarith [hc.pos, hc.le_one]), .inr ⟨(Γ.endAt v k).1,
        (Γ.portOrder v _).2, ?_, ?_⟩⟩
    · rw [(hq _).1, hA, abs_of_pos (by positivity)]
      nlinarith
    · rwa [← (coord_portAngle _ _).2]
    · rw [← (coord_portAngle _ _).1]
      show 0 ≤ axialCoord (Γ.endLeg c (Γ.endAt v k)).1 q
      rw [(hq _).1, hA]
      positivity
  · have h1 : ‖q‖ ≤ 1 := by
      refine norm_le_of_coord (θ := (1 - arcShare τ) * legAngle (Γ.endLeg c (Γ.endAt v i)) +
        arcShare τ * legAngle (Γ.endLeg c (Γ.endAt v j))) (A := 1 / 8) (B := 0) (Z := c)
        zero_le_one ?_ ?_ hz (by nlinarith [hc.pos, hc.le_one])
      · rw [(hq _).1, hk, map_smul, (coord_radialVector _).1, smul_eq_mul, mul_one, abs_of_pos hρ]
        exact h8
      · rw [(hq _).2, hk, map_smul, (coord_radialVector _).2.1, smul_zero, abs_zero]
    exact ⟨h1.trans (by norm_num), .inl h1⟩

/-- Twice the height over a leg on the upper side is at least the thickness, below it is less. -/
lemma pillowHeight_sides (hc : 0 < c) {τ : ℝ} (hτ : |τ| < c) (ρ : ℝ) {r : ℝ}
    (hr : r ∈ Icc (0 : ℝ) 1) :
    c / 2 ≤ pillowHeight c 1 1 τ ρ ∧ pillowHeight c (-1) r τ ρ < c / 2 := by
  obtain ⟨g0, g1⟩ := pillowHalfHeight_mem hc hτ ρ
  refine ⟨by rw [pillowHeight]; linarith, ?_⟩
  rw [pillowHeight]
  nlinarith [hr.1, hr.2]

/-- The upper side of the pillow lies in the body of the probes. -/
theorem proj_diagramSupport_upper (hc : Γ.IsNarrow c) (D : Γ.Diagram a) :
    TotalSpace.proj '' Γ.diagramSupport c 1 1 D ⊆ Γ.probeBody c := by
  have h1 : |(1 : ℝ)| ≤ 1 := by simp
  have hr : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  rintro _ ⟨z, hz, rfl⟩
  rcases hz with hz | hz
  · obtain ⟨x, t, ht, rfl⟩ := mem_iUnion.1 hz
    obtain ⟨hp, -, -, hz'⟩ := Γ.strandPoint_spec hc h1 hr x ht
    exact .inr (mem_iUnion.2 ⟨x.1.1, _, ⟨hp, .inl (hz' ▸
      (pillowHeight_sides hc.pos (Γ.endLeg_spec hc x).1 1 hr).1)⟩, rfl⟩)
  · obtain ⟨⟨v, i⟩, t, ht, rfl⟩ := mem_iUnion.1 hz
    obtain ⟨-, -, -, -, he, -, hn⟩ :=
      Γ.pillowArc_row_spec hc h1 hr v i ((D v).rowMap i) ht rfl rfl
    refine .inl (mem_iUnion.2 ⟨v, _, ⟨hn, he ▸ (pillowHeight_sides hc.pos ?_ _ hr).1⟩, rfl⟩)
    rw [arcLeg]
    split_ifs <;> exact (Γ.endLeg_spec hc _).1

/-- The meridians lie in the body of the probes. -/
theorem proj_meridianSupport (hc : 0 < c) (hcw : 32 * c ≤ Γ.width) (m : Γ.Edge → ℕ) :
    TotalSpace.proj '' Γ.meridianSupport c m ⊆ Γ.probeBody c := by
  have hw := Γ.width_pos
  rintro _ ⟨z, hz, rfl⟩
  obtain ⟨⟨e, j⟩, t, -, rfl⟩ := mem_iUnion.1 hz
  have h1 : ((j : ℝ) + 1) / ((m e : ℝ) + 1) < 1 := by
    rw [div_lt_one (by positivity)]
    have : (j : ℝ) + 1 ≤ m e := by exact_mod_cast j.isLt
    linarith
  have h2 : (0 : ℝ) < ((j : ℝ) + 1) / ((m e : ℝ) + 1) := by positivity
  refine .inr (mem_iUnion.2 ⟨e, _, ⟨⟨?_, ?_, ?_⟩, .inr ⟨?_, ?_⟩⟩, rfl⟩)
  · simp [meridianLevel, abs_le]
    constructor <;> linarith
  · have h0 : 0 ≤ 8 * c / Γ.width := by positivity
    simp [abs_mul]
    rw [abs_of_nonneg h0, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 4)]
    have := abs_sin_le_one (2 * π * t)
    have : 8 * c / Γ.width ≤ 1 / 4 := by rw [div_le_iff₀ hw]; linarith
    nlinarith [abs_nonneg (Real.sin (2 * π * t))]
  · simp
    have := abs_cos_le_one (2 * π * t)
    have h8 : 8 * c / Γ.width ≤ 1 / 4 := by rw [div_le_iff₀ hw]; linarith
    have h0 : 0 ≤ 8 * c / Γ.width := by positivity
    have hh : c / (2 * Γ.width) ≤ 1 / 4 ∧ 0 ≤ c / (2 * Γ.width) :=
      ⟨by rw [div_le_iff₀ (by positivity)]; linarith, by positivity⟩
    refine abs_le.2 ⟨?_, ?_⟩ <;>
      nlinarith [abs_le.1 this, hh.1, hh.2]
  · simp [meridianLevel, abs_le]
    constructor <;> linarith
  · simp [sectionDist]
    field_simp
    nlinarith [Real.sin_sq_add_cos_sq (2 * π * t), pow_pos hc 2]

/-- The lower side of the pillow, however scaled, avoids the body of the probes. -/
theorem proj_diagramSupport_lower (hc : Γ.IsNarrow c) {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1)
    (D : Γ.Diagram a) :
    Disjoint (TotalSpace.proj '' Γ.diagramSupport c (-1) r D) (Γ.probeBody c) := by
  have h1 : |(-1 : ℝ)| ≤ 1 := by simp
  rw [Set.disjoint_left]
  rintro _ ⟨z, hz, rfl⟩
  rcases hz with hz | hz
  · obtain ⟨x, t, ht, rfl⟩ := mem_iUnion.1 hz
    obtain ⟨hp, hy, -, hz'⟩ := Γ.strandPoint_spec hc h1 hr x ht
    have hl := (Γ.endLeg_spec hc x).1
    have hH := pillowHeight_mem hc.pos h1 hr hl 1
    show Γ.tube x.1.1 (Γ.strandPoint c (-1) r x t) ∉ Γ.probeBody c
    refine Γ.tube_notMem_probeBody hp (by rw [hz']; exact (pillowHeight_sides hc.pos hl 1 hr).2) ?_
    rw [sectionDist, hy, hz', sq_abs]
    nlinarith [hH.1, hH.2, sq_abs (Γ.endLeg c x).2, abs_nonneg (Γ.endLeg c x).2, hc.pos]
  · obtain ⟨⟨v, i⟩, t, ht, rfl⟩ := mem_iUnion.1 hz
    obtain ⟨-, -, -, -, he, -, hn⟩ :=
      Γ.pillowArc_row_spec hc h1 hr v i ((D v).rowMap i) ht rfl rfl
    refine Γ.ball_notMem_probeBody hn (he ▸ (pillowHeight_sides hc.pos ?_ _ hr).2)
    rw [arcLeg]
    split_ifs <;> exact (Γ.endLeg_spec hc _).1

/-- Scaled to height zero, a side of the pillow lies in the flat set. -/
theorem proj_diagramSupport_flat (hc : Γ.IsNarrow c) {ν : ℝ} (hν : |ν| ≤ 1) (D : Γ.Diagram a) :
    TotalSpace.proj '' Γ.diagramSupport c ν 0 D ⊆ Γ.flatSet 1 c := by
  have hr : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  rintro _ ⟨z, hz, rfl⟩
  rcases hz with hz | hz
  · obtain ⟨x, t, ht, rfl⟩ := mem_iUnion.1 hz
    obtain ⟨hp, hy, h0, hz'⟩ := Γ.strandPoint_spec hc hν hr x ht
    refine .inr (mem_iUnion.2 ⟨x.1.1, _, ⟨?_, h0.trans (by norm_num), ?_⟩, rfl⟩)
    · simpa [pillowHeight, Γ.width_pos.ne'] using hz'
    · rw [le_div_iff₀' Γ.width_pos, ← abs_of_pos Γ.width_pos, ← abs_mul, hy, abs_abs]
      exact (Γ.endLeg_spec hc x).1.le
  · obtain ⟨⟨v, i⟩, t, ht, rfl⟩ := mem_iUnion.1 hz
    obtain ⟨-, -, -, -, he, -, hn⟩ :=
      Γ.pillowArc_row_spec hc hν hr v i ((D v).rowMap i) ht rfl rfl
    exact .inl (mem_iUnion.2 ⟨v, _, ⟨by simpa [pillowHeight] using he, hn,
      (Γ.pillowArc_row_inChannel hc hν hr v i _ ht rfl).2⟩, rfl⟩)

end GraphModel

end Canon.Skein

end
