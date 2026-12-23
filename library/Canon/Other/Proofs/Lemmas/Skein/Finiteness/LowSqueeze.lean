import Canon.Other.Proofs.Lemmas.Skein.Finiteness.GraphModels
import Canon.Other.Proofs.Lemmas.Skein.Finiteness.Squeeze

/-!
# Squeezing low sets to the spine

A low flat set of a graph model consists of the points just below the flat set. Scaling the
heights in the slabs and in the balls brings it close to the flat set, which moves into any
neighbourhood of the spine. So the low flat set moves into such a neighbourhood without meeting
a given compact set off it.
-/

noncomputable section

open Set Function Filter Metric
open scoped Manifold ContDiff Topology

namespace Canon.Skein

/-- Multiplication of the height of a point of space. -/
def scaleHeight (f : ℝ) (p : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  !₂[p 0, p 1, f * p 2]

/-- The coordinates of a point with scaled height. -/
lemma scaleHeight_apply (f : ℝ) (p : EuclideanSpace ℝ (Fin 3)) :
    scaleHeight f p 0 = p 0 ∧ scaleHeight f p 1 = p 1 ∧ scaleHeight f p 2 = f * p 2 := by
  simp [scaleHeight]

/-- Scaling by one changes nothing. -/
lemma scaleHeight_one (p : EuclideanSpace ℝ (Fin 3)) : scaleHeight 1 p = p := by
  ext k; fin_cases k <;> simp [scaleHeight]

/-- Scaling heights commutes with the gluing maps of the ports. -/
lemma portMap_scaleHeight (w θ : ℝ) (s : Bool) (f : ℝ) (p : EuclideanSpace ℝ (Fin 3)) :
    portMap w θ s (scaleHeight f p) = scaleHeight f (portMap w θ s p) := by
  ext k
  fin_cases k <;> simp [portMap, scaleHeight, radialVector]
  ring

/-- Scaling heights keeps the coordinates along and across a direction. -/
lemma coord_scaleHeight (θ f : ℝ) (q : EuclideanSpace ℝ (Fin 3)) :
    axialCoord θ (scaleHeight f q) = axialCoord θ q ∧
      lateralCoord θ (scaleHeight f q) = lateralCoord θ q := by
  simp [axialCoord_apply, lateralCoord_apply, scaleHeight]

/-- Shrinking heights shrinks the norm. -/
lemma norm_scaleHeight_le {f : ℝ} (hf0 : 0 ≤ f) (hf : f ≤ 1) (q : EuclideanSpace ℝ (Fin 3)) :
    ‖scaleHeight f q‖ ≤ ‖q‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, Fin.sum_univ_three]
  simp only [Real.norm_eq_abs, sq_abs, scaleHeight_apply]
  nlinarith [sq_nonneg (q 2), mul_nonneg hf0 (sub_nonneg.2 hf)]

/-- A vertical squeeze scales the height. -/
lemma lateralSqueeze_height (χ : EuclideanSpace ℝ (Fin 3) → ℝ) (c d t : ℝ)
    (q : EuclideanSpace ℝ (Fin 3)) :
    lateralSqueeze (EuclideanSpace.proj (2 : Fin 3)) (EuclideanSpace.single 2 1) χ c d t q =
      scaleHeight (1 - t * χ q * evenCutoff c d (q 2)) q := by
  ext k
  fin_cases k <;>
    simp [lateralSqueeze, scaleHeight, squeezeFun]
  ring

namespace GraphModel

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {o : ManifoldOrientation I M} (Γ : GraphModel o)

/-- The low flat set: the points at most `η` below the flat set, heights being measured in the
balls. -/
def lowFlatSet (c η : ℝ) : Set M :=
  (⋃ v, Γ.ball v '' {q | -η ≤ q 2 ∧ q 2 ≤ 0 ∧ ‖q‖ ≤ 3 ∧ (‖q‖ ≤ 1 ∨ Γ.InChannel c v q)}) ∪
    ⋃ e, Γ.tube e '' {p | -η ≤ Γ.width * p 2 ∧ p 2 ≤ 0 ∧ |p 0| ≤ 2 ∧ |p 1| ≤ c / Γ.width}

variable {Γ} {c η : ℝ}

/-- Low flat sets grow with the height. -/
lemma lowFlatSet_mono {η' : ℝ} (h : η ≤ η') : Γ.lowFlatSet c η ⊆ Γ.lowFlatSet c η' :=
  union_subset_union
    (iUnion_mono fun v => image_mono fun q hq => ⟨by linarith [hq.1], hq.2⟩)
    (iUnion_mono fun e => image_mono fun p hp => ⟨by linarith [hp.1], hp.2⟩)

/-- A low flat set of height zero is the flat set. -/
lemma lowFlatSet_zero : Γ.lowFlatSet c 0 ⊆ Γ.flatSet 1 c :=
  union_subset_union
    (iUnion_mono fun v => image_mono fun q hq => ⟨by linarith [hq.1, hq.2.1], hq.2.2⟩)
    (iUnion_mono fun e => image_mono fun p hp => ⟨by nlinarith [hp.1, hp.2.1, Γ.width_pos],
      hp.2.2⟩)

/-- The flat set lies in every low flat set. -/
lemma flatSet_subset_lowFlatSet (hη : 0 ≤ η) : Γ.flatSet 1 c ⊆ Γ.lowFlatSet c η :=
  union_subset_union
    (iUnion_mono fun v => image_mono fun q hq => ⟨by rw [hq.1]; linarith, hq.1.le, hq.2⟩)
    (iUnion_mono fun e => image_mono fun p hp => ⟨by rw [hp.1]; linarith, hp.1.le, hp.2⟩)

/-- A point of a low flat set in a slab is low in its coordinates. -/
lemma le_of_tube_mem_lowFlatSet (hc : Γ.IsNarrow c) (hη : η ≤ Γ.width) {e : Γ.Edge}
    {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ closedSlab) (h : Γ.tube e p ∈ Γ.lowFlatSet c η) :
    -η ≤ Γ.width * p 2 ∧ p 2 ≤ 0 := by
  have hw := Γ.width_pos
  rcases h with h | h
  · obtain ⟨v, q, ⟨hl, hu, hq, -⟩, he⟩ := mem_iUnion.1 h
    obtain ⟨s, -, -, -, -, hz⟩ := coord_of_ball_eq_tube hq hp he
    exact ⟨hz ▸ hl, by nlinarith [hz ▸ hu]⟩
  · obtain ⟨e', p', ⟨hl, hu, h0, h1⟩, he⟩ := mem_iUnion.1 h
    obtain rfl : e' = e := by
      by_contra hne
      refine (Γ.disjoint_tube e' e hne).le_bot ⟨⟨p', ⟨h0, h1.trans ?_, abs_le.2 ⟨?_, ?_⟩⟩, he⟩,
        p, hp, rfl⟩
      · rw [div_le_one hw]; linarith [hc.le_width]
      · nlinarith
      · linarith
    obtain rfl := (Γ.isPositiveEmbedding_tube e').1.injective he
    exact ⟨hl, hu⟩

/-- A point of a low flat set in a ball is low in its coordinates. -/
lemma le_of_ball_mem_lowFlatSet (hc : Γ.IsNarrow c) (hη : η ≤ Γ.width) {v : Γ.Vertex}
    {q : EuclideanSpace ℝ (Fin 3)} (hq : ‖q‖ ≤ 3) (h : Γ.ball v q ∈ Γ.lowFlatSet c η) :
    -η ≤ q 2 ∧ q 2 ≤ 0 := by
  have hw := Γ.width_pos
  rcases h with h | h
  · obtain ⟨v', q', ⟨hl, hu, hq', -⟩, he⟩ := mem_iUnion.1 h
    obtain rfl : v' = v := by
      by_contra hne
      exact (Γ.disjoint_ball v' v hne).le_bot
        ⟨⟨q', mem_closedBall_zero_iff.2 hq', he⟩, q, mem_closedBall_zero_iff.2 hq, rfl⟩
    obtain rfl := (Γ.isPositiveEmbedding_ball v').1.injective he
    exact ⟨hl, hu⟩
  · obtain ⟨e, p, ⟨hl, hu, hp0, hp1⟩, he⟩ := mem_iUnion.1 h
    have hp : p ∈ closedSlab := ⟨hp0, hp1.trans (by rw [div_le_one hw]; linarith [hc.le_width]),
      abs_le.2 ⟨by nlinarith, by linarith⟩⟩
    obtain ⟨s, -, -, -, -, hz⟩ := coord_of_ball_eq_tube hq hp he.symm
    exact ⟨hz ▸ hl, hz ▸ mul_nonpos_of_nonneg_of_nonpos hw.le hu⟩

/-- Scaling the height in a slab lowers a low flat set by the factor. -/
lemma tube_scaleHeight_mem (hc : Γ.IsNarrow c) (hη : η ≤ Γ.width) {e : Γ.Edge}
    {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ closedSlab) (h : Γ.tube e p ∈ Γ.lowFlatSet c η)
    {f : ℝ} (hf0 : 0 ≤ f) (hf : f ≤ 1) : Γ.tube e (scaleHeight f p) ∈ Γ.lowFlatSet c (f * η) := by
  have hw := Γ.width_pos
  have hlow := le_of_tube_mem_lowFlatSet hc hη hp h
  obtain ⟨h0, h1, h2⟩ := scaleHeight_apply f p
  have hp' : scaleHeight f p ∈ closedSlab := ⟨by rw [h0]; exact hp.1, by rw [h1]; exact hp.2.1,
    by rw [h2, abs_mul, abs_of_nonneg hf0]
       exact (mul_le_of_le_one_left (abs_nonneg _) hf).trans hp.2.2⟩
  rcases h with h | h
  · obtain ⟨v, q, ⟨hl, hu, hq, hcase⟩, he⟩ := mem_iUnion.1 h
    obtain ⟨s, hs, hv, hport⟩ :=
      Γ.eq_portMap_of_ball_eq_tube v e q (mem_closedBall_zero_iff.2 hq) p hp he
    refine .inl (mem_iUnion.2 ⟨v, scaleHeight f q, ?_, ?_⟩)
    · obtain ⟨-, -, q2⟩ := scaleHeight_apply f q
      refine ⟨by rw [q2]; nlinarith, by rw [q2]; nlinarith,
        (norm_scaleHeight_le hf0 hf q).trans hq,
        hcase.imp (norm_scaleHeight_le hf0 hf q).trans ?_⟩
      exact fun ⟨a, ha, hL, hA⟩ => ⟨a, ha, by rwa [(coord_scaleHeight _ f q).2],
        by rwa [(coord_scaleHeight _ f q).1]⟩
    · rw [hport, ← portMap_scaleHeight, ← hv]
      exact (Γ.tube_eq_ball e s _ hp' (by rw [h0]; exact hs)).symm
  · obtain ⟨e', p', ⟨hl, hu, hp0, hp1⟩, he⟩ := mem_iUnion.1 h
    obtain rfl : e' = e := by
      by_contra hne
      refine (Γ.disjoint_tube e' e hne).le_bot ⟨⟨p', ⟨hp0, hp1.trans ?_, abs_le.2 ⟨?_, ?_⟩⟩, he⟩,
        p, hp, rfl⟩
      · rw [div_le_one hw]; linarith [hc.le_width]
      · nlinarith
      · linarith
    obtain rfl := (Γ.isPositiveEmbedding_tube e').1.injective he
    refine .inr (mem_iUnion.2 ⟨e', _, ⟨?_, ?_, by rwa [h0], by rwa [h1]⟩, rfl⟩)
    · rw [h2]; nlinarith [mul_le_mul_of_nonneg_left hl hf0]
    · rw [h2]; exact mul_nonpos_of_nonneg_of_nonpos hf0 hlow.2

/-- Scaling the height in a ball lowers a low flat set by the factor. -/
lemma ball_scaleHeight_mem (hc : Γ.IsNarrow c) (hη : η ≤ Γ.width) {v : Γ.Vertex}
    {q : EuclideanSpace ℝ (Fin 3)} (hq : ‖q‖ ≤ 3) (h : Γ.ball v q ∈ Γ.lowFlatSet c η) {f : ℝ}
    (hf0 : 0 ≤ f) (hf : f ≤ 1) : Γ.ball v (scaleHeight f q) ∈ Γ.lowFlatSet c (f * η) := by
  have hw := Γ.width_pos
  rcases h with h | h
  · obtain ⟨v', q', ⟨hl, hu, hq', hcase⟩, he⟩ := mem_iUnion.1 h
    obtain rfl : v' = v := by
      by_contra hne
      exact (Γ.disjoint_ball v' v hne).le_bot
        ⟨⟨q', mem_closedBall_zero_iff.2 hq', he⟩, q, mem_closedBall_zero_iff.2 hq, rfl⟩
    obtain rfl := (Γ.isPositiveEmbedding_ball v').1.injective he
    obtain ⟨-, -, q2⟩ := scaleHeight_apply f q'
    refine .inl (mem_iUnion.2 ⟨v', _, ⟨by rw [q2]; nlinarith, by rw [q2]; nlinarith,
      (norm_scaleHeight_le hf0 hf q').trans hq',
      hcase.imp (norm_scaleHeight_le hf0 hf q').trans ?_⟩, rfl⟩)
    exact fun ⟨a, ha, hL, hA⟩ => ⟨a, ha, by rwa [(coord_scaleHeight _ f q').2],
      by rwa [(coord_scaleHeight _ f q').1]⟩
  · obtain ⟨e, p, ⟨hl, hu, hp0, hp1⟩, he⟩ := mem_iUnion.1 h
    have hp : p ∈ closedSlab := ⟨hp0, hp1.trans (by rw [div_le_one hw]; linarith [hc.le_width]),
      abs_le.2 ⟨by nlinarith, by linarith⟩⟩
    obtain ⟨s, hs, hv, hport⟩ :=
      Γ.eq_portMap_of_ball_eq_tube v e q (mem_closedBall_zero_iff.2 hq) p hp he.symm
    obtain ⟨h0, h1, h2⟩ := scaleHeight_apply f p
    refine .inr (mem_iUnion.2 ⟨e, scaleHeight f p, ⟨?_, ?_, by rwa [h0], by rwa [h1]⟩, ?_⟩)
    · rw [h2]; nlinarith [mul_le_mul_of_nonneg_left hl hf0]
    · rw [h2]; exact mul_nonpos_of_nonneg_of_nonpos hf0 hu
    · rw [hport, ← portMap_scaleHeight, ← hv]
      refine Γ.tube_eq_ball e s _ ⟨by rwa [h0], by rw [h1]; exact hp.2.1, ?_⟩ (by rwa [h0])
      rw [h2, abs_mul, abs_of_nonneg hf0]
      exact (mul_le_of_le_one_left (abs_nonneg _) hf).trans hp.2.2

/-- A point of a low flat set lies over the middle part of a slab or over the inner part of a
ball. -/
lemma exists_middle_or_inner (hc : Γ.IsNarrow c) (hη : η ≤ Γ.width / 4) {x : M}
    (hx : x ∈ Γ.lowFlatSet c η) :
    (∃ e p, x = Γ.tube e p ∧ |p 0| ≤ 3 / 2 ∧ |p 1| ≤ 1 / 4 ∧ |Γ.width * p 2| ≤ η) ∨
      ∃ v q, x = Γ.ball v q ∧ ‖q‖ ≤ 3 ∧ q 0 ^ 2 + q 1 ^ 2 ≤ (14 / 5) ^ 2 ∧ |q 2| ≤ η := by
  have hw := Γ.width_pos
  have hw4 := Γ.width_le
  have hc32 := hc.le_one
  have hc14 : c / Γ.width ≤ 1 / 4 := (div_le_iff₀ hw).2 (by linarith [hc.le_width])
  have hplanar : ∀ (θ : ℝ) (q : EuclideanSpace ℝ (Fin 3)) (B : ℝ),
      |axialCoord θ q| ≤ 11 / 4 → |lateralCoord θ q| ≤ B → B ≤ 1 / 4 →
      q 0 ^ 2 + q 1 ^ 2 ≤ (14 / 5) ^ 2 := fun θ q B hA hB hB4 => by
    have h := norm_sq_eq_coord θ q
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] at h
    simp only [Real.norm_eq_abs, sq_abs] at h
    nlinarith [abs_le.1 hA, abs_le.1 hB]
  rcases hx with hx | hx
  · obtain ⟨v, q, ⟨hl, hu, hq, hcase⟩, rfl⟩ := mem_iUnion.1 hx
    have hz : |q 2| ≤ η := abs_le.2 ⟨hl, by linarith⟩
    rcases hcase with hr | ⟨a, rfl, hL, hA⟩
    · refine .inr ⟨v, q, rfl, hq, ?_, hz⟩
      have h := pow_le_pow_left₀ (norm_nonneg q) hr 2
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] at h
      simp only [Real.norm_eq_abs, sq_abs] at h
      nlinarith [sq_nonneg (q 2)]
    rcases le_or_gt (axialCoord (Γ.angle a) q) (11 / 4) with hle | hgt
    · exact .inr ⟨_, q, rfl, hq, hplanar _ q c (abs_le.2 ⟨by linarith, hle⟩) hL (by linarith), hz⟩
    obtain ⟨p, hp2, hp0, hp1, hp, he⟩ := exists_tube_eq_of_channel hc (by linarith) (by linarith)
      (((sq_coord_le _ q).trans hq).trans (by norm_num)) hL
    refine .inl ⟨a.1, p, he, ?_, ?_, by rwa [hp2]⟩
    · have := congrArg abs hp0
      rw [abs_mul, (endSign_sq a.2).2, one_mul,
        abs_of_nonneg (show 0 ≤ 4 - axialCoord (Γ.angle a) q by
          linarith [(sq_coord_le (Γ.angle a) q).trans hq])] at this
      linarith
    · refine le_trans ?_ hc14
      rw [le_div_iff₀ hw, mul_comm, hp1]
      exact hL
  · obtain ⟨e, p, ⟨hl, hu, hp0, hp1⟩, rfl⟩ := mem_iUnion.1 hx
    have hz : |Γ.width * p 2| ≤ η := abs_le.2 ⟨hl, by nlinarith⟩
    rcases le_or_gt |p 0| (3 / 2) with hle | hgt
    · exact .inl ⟨e, p, rfl, hle, hp1.trans hc14, hz⟩
    obtain ⟨s, hs⟩ : ∃ s, endSign s * p 0 = |p 0| := by
      rcases abs_choice (p 0) with h | h
      · exact ⟨true, by simp [endSign, h]⟩
      · exact ⟨false, by simp [endSign, h]⟩
    have hp : p ∈ closedSlab := ⟨hp0, hp1.trans (hc14.trans (by norm_num)),
      abs_le.2 ⟨by nlinarith, by linarith⟩⟩
    obtain ⟨hA, hL, hz'⟩ := coord_portMap Γ.width (Γ.angle (e, s)) s p
    have hA' : |axialCoord (Γ.angle (e, s)) (portMap Γ.width (Γ.angle (e, s)) s p)| ≤ 5 / 2 := by
      rw [hA, hs, abs_le]; constructor <;> linarith
    have hL' : |lateralCoord (Γ.angle (e, s)) (portMap Γ.width (Γ.angle (e, s)) s p)| ≤ c := by
      rw [hL, abs_neg, mul_assoc, abs_mul, (endSign_sq s).2, one_mul, abs_mul, abs_of_pos hw,
        mul_comm]
      exact (le_div_iff₀ hw).1 hp1
    refine .inr ⟨_, _, Γ.tube_eq_ball e s p hp (by linarith), ?_,
      hplanar _ _ c (hA'.trans (by norm_num)) hL' (by linarith), by rwa [hz']⟩
    exact norm_le_of_coord (θ := Γ.angle (e, s)) (by norm_num) hA' hL' (hz'.symm ▸ hz)
      (by nlinarith [abs_nonneg (Γ.width * p 2), hc.pos])

variable [T2Space M]

/-- The heights in the slabs scale down, by a smooth family of injective immersions fixed off the
slabs, to the factor `ε` low over their middle parts. -/
theorem exists_scaleSlabs (Γ : GraphModel o) (hη0 : 0 < η) (hη : η ≤ Γ.width / 4) {ε : ℝ}
    (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ k : ℝ → M → M, ContMDiff (𝓘(ℝ).prod I) I ∞ (fun p : ℝ × M => k p.1 p.2) ∧
      (∀ s, Injective (k s)) ∧ (∀ s x, Injective (mfderiv I I (k s) x)) ∧ k 0 = id ∧
      (∀ s x, x ∉ Γ.region → k s x = x) ∧
      (∀ s x, (∀ e, x ∉ Γ.tube e '' closedSlab) → k s x = x) ∧
      ∀ s e, ∀ p ∈ closedSlab, ∃ f, 0 ≤ f ∧ f ≤ 1 ∧
        k s (Γ.tube e p) = Γ.tube e (scaleHeight f p) ∧
        (s = 1 → |p 0| ≤ 3 / 2 → |p 1| ≤ 1 / 4 → |Γ.width * p 2| ≤ η → f = ε) := by
  have hw := Γ.width_pos
  set t : ℝ → ℝ := fun s => Real.smoothTransition s * (1 - ε)
  have ht : ∀ s, 0 ≤ t s ∧ t s ≤ 1 - ε := fun s =>
    ⟨mul_nonneg (Real.smoothTransition.nonneg s) (by linarith),
      mul_le_of_le_one_left (by linarith) (Real.smoothTransition.le_one s)⟩
  have hts : ContDiff ℝ ∞ fun p : ℝ × EuclideanSpace ℝ (Fin 3) => (t p.1, p.2) :=
    ((Real.smoothTransition.contDiff.comp contDiff_fst).mul contDiff_const).prodMk contDiff_snd
  set χ : EuclideanSpace ℝ (Fin 3) → ℝ := fun p =>
    evenCutoff (3 / 2) (19 / 10) (p 0) * evenCutoff (1 / 4) (1 / 2) (p 1)
  have hproj : ∀ k, ContDiff ℝ ∞ fun p : EuclideanSpace ℝ (Fin 3) => p k := fun k =>
    contDiff_piLp_apply (p := 2) (i := k)
  have hχs : ContDiff ℝ ∞ χ := ((contDiff_evenCutoff _ _).comp (hproj 0)).mul
    ((contDiff_evenCutoff _ _).comp (hproj 1))
  have hχn : ∀ p (r : ℝ), χ (p + r • EuclideanSpace.single 2 1) = χ p := fun p r => by simp [χ]
  have hχb : ∀ p, 0 ≤ χ p ∧ χ p ≤ 1 := fun p =>
    ⟨mul_nonneg (evenCutoff_mem _ _ _).1 (evenCutoff_mem _ _ _).1,
      mul_le_one₀ (evenCutoff_mem _ _ _).2 (evenCutoff_mem _ _ _).1 (evenCutoff_mem _ _ _).2⟩
  have hbound : ∀ s p, 0 ≤ t s * χ p ∧ t s * χ p < 1 := fun s p =>
    ⟨mul_nonneg (ht s).1 (hχb p).1,
      (mul_le_of_le_one_right (ht s).1 (hχb p).2).trans_lt (by linarith [ht s])⟩
  set C : Set (EuclideanSpace ℝ (Fin 3)) :=
    {p | |p 0| ≤ 19 / 10 ∧ |p 1| ≤ 1 / 2 ∧ |p 2| ≤ 2 * η / Γ.width}
  have hd : η / Γ.width < 2 * η / Γ.width := div_lt_div_of_pos_right (by linarith) hw
  have hd2 : 2 * η / Γ.width ≤ 1 / 2 := (div_le_iff₀ hw).2 (by linarith)
  have hC' : C ⊆ openSlab := fun p hp => ⟨hp.1.trans_lt (by norm_num),
    hp.2.1.trans_lt (by norm_num), hp.2.2.trans_lt (hd2.trans_lt (by norm_num))⟩
  have hC'' : C ⊆ closedSlab := fun p hp => ⟨(hC' hp).1.le, (hC' hp).2.1.le, (hC' hp).2.2.le⟩
  have hC : IsCompact C := by
    refine (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 3)) 3).of_isClosed_subset ?_
      fun p hp => mem_closedBall_zero_iff.2 (norm_le_of_coord (θ := 0) (A := 2) (B := 1) (Z := 1)
        (by norm_num) ?_ ?_ (hC'' hp).2.2 (by norm_num))
    · simp only [C, ofPred_and]
      exact (isClosed_le (by fun_prop) continuous_const).inter
        ((isClosed_le (by fun_prop) continuous_const).inter
          (isClosed_le (by fun_prop) continuous_const))
    · simpa [axialCoord_apply] using (hC'' hp).1
    · simpa [lateralCoord_apply] using (hC'' hp).2.1
  have hfix : ∀ s p, p ∉ C → lateralSqueeze (EuclideanSpace.proj (2 : Fin 3))
      (EuclideanSpace.single 2 1) χ (η / Γ.width) (2 * η / Γ.width) (t s) p = p := fun s p hp => by
    refine lateralSqueeze_eq_self (by positivity) hd ?_ _
    simp only [C, mem_ofPred_eq, not_and_or, not_le] at hp
    rcases hp with h | h | h
    · exact .inl (mul_eq_zero.2 (.inl (evenCutoff_of_le_abs (by norm_num) (by norm_num) h.le)))
    · exact .inl (mul_eq_zero.2 (.inr (evenCutoff_of_le_abs (by norm_num) (by norm_num) h.le)))
    · exact .inr h.le
  set g := fun (s : ℝ) p => lateralSqueeze (EuclideanSpace.proj (2 : Fin 3))
    (EuclideanSpace.single 2 1) χ (η / Γ.width) (2 * η / Γ.width) (t s) p with hgdef
  have hg : ContDiff ℝ ∞ fun p : ℝ × EuclideanSpace ℝ (Fin 3) => g p.1 p.2 := by
    have h := (contDiff_lateralSqueeze (ℓ := EuclideanSpace.proj (2 : Fin 3))
      (n := EuclideanSpace.single 2 1) hχs (η / Γ.width) (2 * η / Γ.width)).comp hts
    simpa only [g, comp_def] using h
  obtain ⟨k, hk, hinj, himm, hin, hout⟩ := exists_supported_family Γ.tube
    (fun e => (Γ.isPositiveEmbedding_tube e).2.1) (fun e => (Γ.isPositiveEmbedding_tube e).1)
    (fun e q => (Γ.isPositiveEmbedding_tube e).bijective_mfderiv q)
    (fun _ => g) (fun _ => hg)
    (fun _ => C) (fun _ => hC) (fun _ => hfix)
    (fun _ s => injective_lateralSqueeze (by positivity) hd (by simp) hχn (hbound s))
    (fun _ s q => injective_fderiv_lateralSqueeze (by positivity) hd (by simp) hχs hχn
      (hbound s) q)
    fun e e' hne => (Γ.disjoint_tube e e' hne).mono (image_mono hC'') (image_mono hC'')
  refine ⟨k, hk, hinj, himm, funext fun x => ?_,
    fun s x hx => hout s x fun e ⟨p, hp, he⟩ => hx (.inr (mem_iUnion.2 ⟨e, p, hC' hp, he⟩)),
    fun s x hx => hout s x fun e ⟨p, hp, he⟩ => hx e ⟨p, hC'' hp, he⟩, fun s e p hp => ?_⟩
  · by_cases h : ∃ e, x ∈ Γ.tube e '' C
    · obtain ⟨e, p, hp, rfl⟩ := h
      rw [hin 0 e p hp]
      simp [g, t, lateralSqueeze, squeezeFun, Real.smoothTransition.zero]
    · exact hout 0 x (not_exists.1 h)
  by_cases hpC : p ∈ C
  · have h1 := evenCutoff_mem (η / Γ.width) (2 * η / Γ.width) (p 2)
    have h0 := hbound s p
    refine ⟨1 - t s * χ p * evenCutoff (η / Γ.width) (2 * η / Γ.width) (p 2), ?_, ?_,
      (hin s e p hpC).trans (congrArg _ (lateralSqueeze_height _ _ _ _ p)), fun hs g0 g1 g2 => ?_⟩
    · nlinarith
    · linarith [mul_nonneg h0.1 h1.1]
    rw [abs_mul, abs_of_pos hw] at g2
    simp only [t, χ, hs, Real.smoothTransition.one,
      evenCutoff_of_abs_le (d := 19 / 10) (show (0 : ℝ) ≤ 3 / 2 by norm_num) (by norm_num) g0,
      evenCutoff_of_abs_le (d := 1 / 2) (show (0 : ℝ) ≤ 1 / 4 by norm_num) (by norm_num) g1,
      evenCutoff_of_abs_le (show (0 : ℝ) ≤ η / Γ.width by positivity) hd
        ((le_div_iff₀ hw).2 (by linarith))]
    ring
  · refine ⟨1, zero_le_one, le_rfl, ?_, fun _ g0 g1 g2 => absurd ?_ hpC⟩
    · rw [scaleHeight_one]
      refine hout s _ fun e' ⟨p', hp', he⟩ => ?_
      obtain rfl : e' = e := by
        by_contra hne
        exact (Γ.disjoint_tube e' e hne).le_bot ⟨⟨p', hC'' hp', he⟩, p, hp, rfl⟩
      exact hpC ((Γ.isPositiveEmbedding_tube e').1.injective he ▸ hp')
    · rw [abs_mul, abs_of_pos hw] at g2
      exact ⟨g0.trans (by norm_num), g1.trans (by norm_num), (le_div_iff₀ hw).2 (by linarith)⟩

/-- The heights in the balls scale down, by a smooth family of injective immersions fixed off the
balls, to the factor `ε` low over their inner parts. -/
theorem exists_scaleBalls (Γ : GraphModel o) (hη0 : 0 < η) (hη : η ≤ Γ.width / 4) {ε : ℝ}
    (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ k : ℝ → M → M, ContMDiff (𝓘(ℝ).prod I) I ∞ (fun p : ℝ × M => k p.1 p.2) ∧
      (∀ s, Injective (k s)) ∧ (∀ s x, Injective (mfderiv I I (k s) x)) ∧ k 0 = id ∧
      (∀ s x, x ∉ Γ.region → k s x = x) ∧
      (∀ s x, (∀ v, x ∉ Γ.ball v '' closedBall 0 3) → k s x = x) ∧
      ∀ s v q, ‖q‖ ≤ 3 → ∃ f, 0 ≤ f ∧ f ≤ 1 ∧
        k s (Γ.ball v q) = Γ.ball v (scaleHeight f q) ∧
        (s = 1 → q 0 ^ 2 + q 1 ^ 2 ≤ (14 / 5) ^ 2 → |q 2| ≤ η → f = ε) := by
  have hw4 := Γ.width_le
  set t : ℝ → ℝ := fun s => Real.smoothTransition s * (1 - ε)
  have ht : ∀ s, 0 ≤ t s ∧ t s ≤ 1 - ε := fun s =>
    ⟨mul_nonneg (Real.smoothTransition.nonneg s) (by linarith),
      mul_le_of_le_one_left (by linarith) (Real.smoothTransition.le_one s)⟩
  have hts : ContDiff ℝ ∞ fun p : ℝ × EuclideanSpace ℝ (Fin 3) => (t p.1, p.2) :=
    ((Real.smoothTransition.contDiff.comp contDiff_fst).mul contDiff_const).prodMk contDiff_snd
  set χ : EuclideanSpace ℝ (Fin 3) → ℝ := fun q =>
    Real.smoothTransition (((29 / 10) ^ 2 - (q 0 ^ 2 + q 1 ^ 2)) / ((29 / 10) ^ 2 - (14 / 5) ^ 2))
  have hproj : ∀ k, ContDiff ℝ ∞ fun p : EuclideanSpace ℝ (Fin 3) => p k := fun k =>
    contDiff_piLp_apply (p := 2) (i := k)
  have hχs : ContDiff ℝ ∞ χ := Real.smoothTransition.contDiff.comp
    ((contDiff_const.sub (((hproj 0).pow 2).add ((hproj 1).pow 2))).div_const _)
  have hχn : ∀ p (r : ℝ), χ (p + r • EuclideanSpace.single 2 1) = χ p := fun p r => by simp [χ]
  have hbound : ∀ s p, 0 ≤ t s * χ p ∧ t s * χ p < 1 := fun s p =>
    ⟨mul_nonneg (ht s).1 (Real.smoothTransition.nonneg _),
      (mul_le_of_le_one_right (ht s).1 (Real.smoothTransition.le_one _)).trans_lt
        (by linarith [ht s])⟩
  set C : Set (EuclideanSpace ℝ (Fin 3)) :=
    {q | q 0 ^ 2 + q 1 ^ 2 ≤ (29 / 10) ^ 2 ∧ |q 2| ≤ 2 * η}
  have hC' : C ⊆ Metric.ball 0 3 := fun q hq => by
    rw [mem_ball_zero_iff]
    refine (sq_lt_sq₀ (norm_nonneg _) (by norm_num)).1 ?_
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp only [Real.norm_eq_abs, sq_abs]
    have := pow_le_pow_left₀ (abs_nonneg _) (hq.2.trans (show 2 * η ≤ 1 / 8 by linarith)) 2
    rw [sq_abs] at this
    linarith [hq.1]
  have hC : IsCompact C := by
    refine (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 3)) 3).of_isClosed_subset ?_
      (hC'.trans ball_subset_closedBall)
    simp only [C, ofPred_and]
    exact (isClosed_le (by fun_prop) continuous_const).inter
      (isClosed_le (by fun_prop) continuous_const)
  have hd : η < 2 * η := by linarith
  have hfix : ∀ s q, q ∉ C → lateralSqueeze (EuclideanSpace.proj (2 : Fin 3))
      (EuclideanSpace.single 2 1) χ η (2 * η) (t s) q = q := fun s q hq => by
    refine lateralSqueeze_eq_self hη0.le hd ?_ _
    simp only [C, mem_ofPred_eq, not_and_or, not_le] at hq
    rcases hq with h | h
    · exact .inl (Real.smoothTransition.zero_of_nonpos
        (div_nonpos_of_nonpos_of_nonneg (by linarith) (by norm_num)))
    · exact .inr h.le
  set g := fun (s : ℝ) p => lateralSqueeze (EuclideanSpace.proj (2 : Fin 3))
    (EuclideanSpace.single 2 1) χ η (2 * η) (t s) p with hgdef
  have hg : ContDiff ℝ ∞ fun p : ℝ × EuclideanSpace ℝ (Fin 3) => g p.1 p.2 := by
    have h := (contDiff_lateralSqueeze (ℓ := EuclideanSpace.proj (2 : Fin 3))
      (n := EuclideanSpace.single 2 1) hχs η (2 * η)).comp hts
    simpa only [g, comp_def] using h
  obtain ⟨k, hk, hinj, himm, hin, hout⟩ := exists_supported_family Γ.ball
    (fun v => (Γ.isPositiveEmbedding_ball v).2.1) (fun v => (Γ.isPositiveEmbedding_ball v).1)
    (fun v q => (Γ.isPositiveEmbedding_ball v).bijective_mfderiv q)
    (fun _ => g) (fun _ => hg)
    (fun _ => C) (fun _ => hC) (fun _ => hfix)
    (fun _ s => injective_lateralSqueeze hη0.le hd (by simp) hχn (hbound s))
    (fun _ s q => injective_fderiv_lateralSqueeze hη0.le hd (by simp) hχs hχn (hbound s) q)
    fun v v' hne => (Γ.disjoint_ball v v' hne).mono
      (image_mono (hC'.trans ball_subset_closedBall))
      (image_mono (hC'.trans ball_subset_closedBall))
  refine ⟨k, hk, hinj, himm, funext fun x => ?_,
    fun s x hx => hout s x fun v ⟨q, hq, he⟩ => hx (.inl (mem_iUnion.2 ⟨v, q, hC' hq, he⟩)),
    fun s x hx => hout s x fun v ⟨q, hq, he⟩ => hx v ⟨q, ball_subset_closedBall (hC' hq), he⟩,
    fun s v q hq3 => ?_⟩
  · by_cases h : ∃ v, x ∈ Γ.ball v '' C
    · obtain ⟨v, q, hq, rfl⟩ := h
      rw [hin 0 v q hq]
      simp [g, t, lateralSqueeze, squeezeFun, Real.smoothTransition.zero]
    · exact hout 0 x (not_exists.1 h)
  by_cases hqC : q ∈ C
  · have h1 := evenCutoff_mem η (2 * η) (q 2)
    have h0 := hbound s q
    refine ⟨1 - t s * χ q * evenCutoff η (2 * η) (q 2), ?_, ?_,
      (hin s v q hqC).trans (congrArg _ (lateralSqueeze_height _ _ _ _ q)), fun hs g0 g2 => ?_⟩
    · nlinarith
    · linarith [mul_nonneg h0.1 h1.1]
    have hχ1 : χ q = 1 := Real.smoothTransition.one_of_one_le (by
      rw [le_div_iff₀ (by norm_num)]; linarith)
    simp only [t, hs, hχ1, Real.smoothTransition.one, evenCutoff_of_abs_le hη0.le hd g2]
    ring
  · refine ⟨1, zero_le_one, le_rfl, ?_, fun _ g0 g2 => absurd ?_ hqC⟩
    · rw [scaleHeight_one]
      refine hout s _ fun v' ⟨q', hq', he⟩ => ?_
      obtain rfl : v' = v := by
        by_contra hne
        exact (Γ.disjoint_ball v' v hne).le_bot
          ⟨⟨q', ball_subset_closedBall (hC' hq'), he⟩, q, mem_closedBall_zero_iff.2 hq3, rfl⟩
      exact hqC ((Γ.isPositiveEmbedding_ball v').1.injective he ▸ hq')
    · exact ⟨g0.trans (by norm_num), g2.trans (by linarith)⟩

/-- The heights of a low flat set scale down, by a smooth family of injective immersions fixed
outside the open thickening which keeps the low flat set. -/
theorem exists_lowerHeights (hc : Γ.IsNarrow c) (hη0 : 0 < η) (hη : η ≤ Γ.width / 4) {ε : ℝ}
    (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ k : ℝ → M → M, ContMDiff (𝓘(ℝ).prod I) I ∞ (fun p : ℝ × M => k p.1 p.2) ∧
      (∀ s, Injective (k s)) ∧ (∀ s x, Injective (mfderiv I I (k s) x)) ∧ k 0 = id ∧
      (∀ s x, x ∉ Γ.region → k s x = x) ∧
      (∀ s, MapsTo (k s) (Γ.lowFlatSet c η) (Γ.lowFlatSet c η)) ∧
      MapsTo (k 1) (Γ.lowFlatSet c η) (Γ.lowFlatSet c (ε * η)) := by
  have hw := Γ.width_pos
  have hη1 : η ≤ Γ.width := hη.trans (by linarith)
  obtain ⟨ka, hka, hia, hma, h0a, hFa, houta, hmovea⟩ := exists_scaleSlabs Γ hη0 hη hε hε1
  obtain ⟨kb, hkb, hib, hmb, h0b, hFb, houtb, hmoveb⟩ := exists_scaleBalls Γ hη0 hη hε hε1
  have hkeepb : ∀ s η', η' ≤ η → 0 ≤ η' → ∀ x ∈ Γ.lowFlatSet c η',
      kb s x ∈ Γ.lowFlatSet c η' := fun s η' hle h0 x hx => by
    by_cases h : ∃ v, x ∈ Γ.ball v '' closedBall 0 3
    · obtain ⟨v, q, hq, rfl⟩ := h
      have hq3 := mem_closedBall_zero_iff.1 hq
      obtain ⟨f, hf0, hf, he, -⟩ := hmoveb s v q hq3
      rw [he]
      exact lowFlatSet_mono (mul_le_of_le_one_left h0 hf)
        (ball_scaleHeight_mem hc (hle.trans hη1) hq3 hx hf0 hf)
    · rwa [houtb s x (not_exists.1 h)]
  have hkeepa : ∀ s, ∀ x ∈ Γ.lowFlatSet c η, ka s x ∈ Γ.lowFlatSet c η := fun s x hx => by
    by_cases h : ∃ e, x ∈ Γ.tube e '' closedSlab
    · obtain ⟨e, p, hp, rfl⟩ := h
      obtain ⟨f, hf0, hf, he, -⟩ := hmovea s e p hp
      rw [he]
      exact lowFlatSet_mono (mul_le_of_le_one_left hη0.le hf)
        (tube_scaleHeight_mem hc hη1 hp hx hf0 hf)
    · rwa [houta s x (not_exists.1 h)]
  have hks : ∀ {k : ℝ → M → M}, ContMDiff (𝓘(ℝ).prod I) I ∞ (fun p : ℝ × M => k p.1 p.2) →
      ∀ s, MDifferentiable I I (k s) := fun {k} hk s =>
    (hk.comp (contMDiff_const.prodMk contMDiff_id)).mdifferentiable (by simp)
  refine ⟨fun s => kb s ∘ ka s, hkb.comp (contMDiff_fst.prodMk hka),
    fun s => (hib s).comp (hia s), fun s x => ?_, funext fun x => by simp [h0a, h0b],
    fun s x hx => by simp only [comp_apply, hFa s x hx, hFb s x hx],
    fun s x hx => hkeepb s η le_rfl hη0.le _ (hkeepa s x hx), fun x hx => ?_⟩
  · rw [mfderiv_comp x (hks hkb s _) (hks hka s x)]
    exact (hmb s _).comp (hma s x)
  rcases exists_middle_or_inner hc hη hx with ⟨e, p, rfl, h0, h1, h2⟩ | ⟨v, q, rfl, hq, h01, h2⟩
  · have hp : p ∈ closedSlab := ⟨h0.trans (by norm_num), h1.trans (by norm_num), by
      rw [abs_mul, abs_of_pos hw] at h2
      nlinarith⟩
    obtain ⟨f, hf0, hf, he, hfε⟩ := hmovea 1 e p hp
    show kb 1 (ka 1 _) ∈ _
    rw [he, ← hfε rfl h0 h1 h2]
    exact hkeepb 1 _ (mul_le_of_le_one_left hη0.le hf) (mul_nonneg hf0 hη0.le) _
      (tube_scaleHeight_mem hc hη1 hp hx hf0 hf)
  · -- the first stage only scales the height in the ball
    obtain ⟨f, hf0, hf, he⟩ : ∃ f, 0 ≤ f ∧ f ≤ 1 ∧
        ka 1 (Γ.ball v q) = Γ.ball v (scaleHeight f q) := by
      by_cases h : ∃ e, Γ.ball v q ∈ Γ.tube e '' closedSlab
      · obtain ⟨e, p, hp, hpq⟩ := h
        obtain ⟨s, hs, hv, hport⟩ :=
          Γ.eq_portMap_of_ball_eq_tube v e q (mem_closedBall_zero_iff.2 hq) p hp hpq.symm
        obtain ⟨f, hf0, hf, he, -⟩ := hmovea 1 e p hp
        refine ⟨f, hf0, hf, ?_⟩
        obtain ⟨e0, e1, e2⟩ := scaleHeight_apply f p
        rw [← hpq, he, hport, ← portMap_scaleHeight, ← hv]
        refine Γ.tube_eq_ball e s _ ⟨by rw [e0]; exact hp.1, by rw [e1]; exact hp.2.1, ?_⟩
          (by rwa [e0])
        rw [e2, abs_mul, abs_of_nonneg hf0]
        exact (mul_le_of_le_one_left (abs_nonneg _) hf).trans hp.2.2
      · refine ⟨1, zero_le_one, le_rfl, (houta 1 _ (not_exists.1 h)).trans ?_⟩
        rw [scaleHeight_one]
    obtain ⟨h0', h1', h2'⟩ := scaleHeight_apply f q
    obtain ⟨g, hg0, hg, hge, hgε⟩ :=
      hmoveb 1 v (scaleHeight f q) ((norm_scaleHeight_le hf0 hf q).trans hq)
    show kb 1 (ka 1 _) ∈ _
    rw [he, hge, ← hgε rfl (by rw [h0', h1']; exact h01)
      (by rw [h2', abs_mul, abs_of_nonneg hf0]
          exact (mul_le_of_le_one_left (abs_nonneg _) hf).trans h2)]
    exact ball_scaleHeight_mem hc hη1 ((norm_scaleHeight_le hf0 hf q).trans hq)
      (lowFlatSet_mono (mul_le_of_le_one_left hη0.le hf)
        (ball_scaleHeight_mem hc hη1 hq hx hf0 hf)) hg0 hg

omit [T2Space M] in
/-- The low flat sets are compact. -/
lemma isCompact_lowFlatSet (hc : Γ.IsNarrow c) (hη : η ≤ Γ.width) :
    IsCompact (Γ.lowFlatSet c η) := by
  have hw := Γ.width_pos
  refine (isCompact_iUnion fun v => ?_).union (isCompact_iUnion fun e => ?_)
  · refine IsCompact.image ?_ (Γ.isPositiveEmbedding_ball v).1.continuous
    refine (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 3)) 3).of_isClosed_subset ?_
      fun q hq => mem_closedBall_zero_iff.2 hq.2.2.1
    simp only [ofPred_and, ofPred_or, InChannel, ofPred_exists]
    refine (isClosed_le continuous_const (by fun_prop)).inter
      ((isClosed_le (by fun_prop) continuous_const).inter
        ((isClosed_le (by fun_prop) continuous_const).inter
          ((isClosed_le (by fun_prop) continuous_const).union
            (isClosed_iUnion_of_finite fun a => ?_))))
    exact (isClosed_const (p := Γ.endPoint a = v)).inter
      ((isClosed_le (by fun_prop) continuous_const).inter
        (isClosed_le continuous_const (by fun_prop)))
  · refine IsCompact.image ?_ (Γ.isPositiveEmbedding_tube e).1.continuous
    refine (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 3)) 3).of_isClosed_subset ?_
      fun p hp => mem_closedBall_zero_iff.2 (norm_le_of_coord (θ := 0) (A := 2) (B := 1) (Z := 1)
        (by norm_num) (by simpa [axialCoord_apply] using hp.2.2.1)
        (by
          have := hp.2.2.2.trans (show c / Γ.width ≤ 1 by
            rw [div_le_one hw]; linarith [hc.le_width])
          simpa [lateralCoord_apply] using this)
        (abs_le.2 ⟨by nlinarith [hp.1], by linarith [hp.2.1]⟩) (by norm_num))
    simp only [ofPred_and]
    exact (isClosed_le continuous_const (by fun_prop)).inter
      ((isClosed_le (by fun_prop) continuous_const).inter
        ((isClosed_le (by fun_prop) continuous_const).inter
          (isClosed_le (by fun_prop) continuous_const)))

/-- A low flat set moves into any neighbourhood of the spine, by a smooth family of injective
immersions of the open thickening starting at the identity which keeps it off a given compact set
that it misses. -/
theorem exists_squeeze_low (hc : Γ.IsNarrow c) (hη0 : 0 < η) (hη : η ≤ Γ.width / 4) {Q : Set M}
    (hQ : IsCompact Q) (hQd : Disjoint Q (Γ.lowFlatSet c η)) {W : Set M} (hW : IsOpen W)
    (hsW : Γ.spine ⊆ W) :
    ∃ k : ℝ → Γ.regionOpens → Γ.regionOpens,
      ContMDiff (𝓘(ℝ).prod I) I ∞ (fun p : ℝ × Γ.regionOpens => k p.1 p.2) ∧
      (∀ s, Injective (k s)) ∧ (∀ s x, Injective (mfderiv I I (k s) x)) ∧ k 0 = id ∧
      ∀ x : Γ.regionOpens, (x : M) ∈ Γ.lowFlatSet c η →
        (∀ s, (k s x : M) ∉ Q) ∧ (k 1 x : M) ∈ W := by
  obtain ⟨kf, hkf, hfi, hfm, hf0, hfF, hfP, hfT⟩ := exists_squeeze hc hW hsW
  -- a neighbourhood of the flat set which the squeeze keeps off the compact set
  have hflat : ∀ {η'}, 0 ≤ η' → Γ.flatSet 1 c ⊆ Γ.lowFlatSet c η' := fun h =>
    flatSet_subset_lowFlatSet h
  set U := {x | ∀ s ∈ Icc (0 : ℝ) 1, kf s x ∉ Q} ∩ kf 1 ⁻¹' W
  have hUo : IsOpen U := by
    refine IsOpen.inter (isOpen_iff_mem_nhds.2 fun x hx => ?_) (hW.preimage
      (hkf.comp (contMDiff_const.prodMk contMDiff_id)).continuous)
    exact isCompact_Icc.eventually_forall_of_forall_eventually fun s hs =>
      (show Continuous fun z : M × ℝ => kf z.2 z.1 from
          hkf.continuous.comp continuous_swap).continuousAt.preimage_mem_nhds
        (x := (x, s)) (hQ.isClosed.isOpen_compl.mem_nhds (show kf s x ∈ Qᶜ from hx s hs))
  have hflatU : Γ.flatSet 1 c ⊆ U := fun x hx =>
    ⟨fun s _ h => hQd.notMem_of_mem_left h (hflat hη0.le (hfP s hx)), hfT hx⟩
  -- a low flat set inside it
  obtain ⟨ε, hε, hε1, hεU⟩ : ∃ ε > 0, ε ≤ 1 ∧ Γ.lowFlatSet c (ε * η) ⊆ U := by
    by_contra hne
    push Not at hne
    set K : ℕ → Set M := fun n => Γ.lowFlatSet c ((1 / ((n : ℝ) + 1)) * η) \ U
    have hle : ∀ n : ℕ, 1 / ((n : ℝ) + 1) ≤ 1 := fun n => by
      rw [div_le_one (by positivity)]
      linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]
    have hKc : ∀ n, IsCompact (K n) := fun n => (isCompact_lowFlatSet hc
      ((mul_le_of_le_one_left hη0.le (hle n)).trans (hη.trans (by linarith [Γ.width_pos])))).diff
        hUo
    obtain ⟨x, hx⟩ : (⋂ n, K n).Nonempty :=
      IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed K
        (fun n => sdiff_subset_sdiff_left (lowFlatSet_mono (by
          gcongr; linarith)))
        (fun n => by
          obtain ⟨x, hx, hxU⟩ := not_subset.1 (hne _ (by positivity) (hle n))
          exact ⟨x, hx, hxU⟩)
        (hKc 0) fun n => (hKc n).isClosed
    rw [mem_iInter] at hx
    refine (hx 0).2 (hflatU ?_)
    -- the intersection of the low flat sets is the flat set
    refine lowFlatSet_zero ?_
    have hlim : ∀ {z : ℝ}, (∀ n : ℕ, -(1 / ((n : ℝ) + 1) * η) ≤ z) → 0 ≤ z := fun {z} hz => by
      have h : Tendsto (fun n : ℕ => -(1 / ((n : ℝ) + 1) * η)) atTop (𝓝 0) := by
        simpa using ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).mul_const η).neg
      exact le_of_tendsto' h hz
    have hηw : ∀ n : ℕ, 1 / ((n : ℝ) + 1) * η ≤ Γ.width := fun n =>
      (mul_le_of_le_one_left hη0.le (hle n)).trans (hη.trans (by linarith [Γ.width_pos]))
    rcases (hx 0).1 with h | h
    · obtain ⟨v, q, ⟨-, hu, hq, hcase⟩, rfl⟩ := mem_iUnion.1 h
      refine .inl (mem_iUnion.2 ⟨v, q, ⟨?_, hu, hq, hcase⟩, rfl⟩)
      simpa using hlim fun n => (le_of_ball_mem_lowFlatSet hc (hηw n) hq (hx n).1).1
    · obtain ⟨e, p, ⟨hl, hu, h0, h1⟩, rfl⟩ := mem_iUnion.1 h
      have hl' : -Γ.width ≤ Γ.width * p 2 := by
        have := hηw 0
        simp only [Nat.cast_zero] at hl this
        linarith
      have hp : p ∈ closedSlab := ⟨h0, h1.trans (by
        rw [div_le_one Γ.width_pos]; linarith [hc.le_width, Γ.width_pos]),
        abs_le.2 ⟨by nlinarith [Γ.width_pos], by linarith⟩⟩
      refine .inr (mem_iUnion.2 ⟨e, p, ⟨?_, hu, h0, h1⟩, rfl⟩)
      simpa using hlim fun n => (le_of_tube_mem_lowFlatSet hc (hηw n) hp (hx n).1).1
  obtain ⟨kh, hkh, hhi, hhm, hh0, hhF, hhP, hhT⟩ := exists_lowerHeights hc hη0 hη hε hε1
  -- first the heights, then the squeeze
  set σ : ℝ → ℝ := fun s => Real.smoothTransition (2 * s - 1) with hσ
  set τ : ℝ → ℝ := fun s => Real.smoothTransition (2 * s) with hτ
  set k : ℝ → M → M := fun s => kf (σ s) ∘ kh (τ s) with hk'
  have hk : ContMDiff (𝓘(ℝ).prod I) I ∞ fun p : ℝ × M => k p.1 p.2 := by
    have h1 : ContMDiff 𝓘(ℝ) 𝓘(ℝ) ∞ σ := (Real.smoothTransition.contDiff.comp
      ((contDiff_const.mul contDiff_id).sub contDiff_const)).contMDiff
    have h2 : ContMDiff 𝓘(ℝ) 𝓘(ℝ) ∞ τ :=
      (Real.smoothTransition.contDiff.comp (contDiff_const.mul contDiff_id)).contMDiff
    exact hkf.comp ((h1.comp contMDiff_fst).prodMk
      (hkh.comp ((h2.comp contMDiff_fst).prodMk contMDiff_snd)))
  have hks : ∀ {k : ℝ → M → M}, ContMDiff (𝓘(ℝ).prod I) I ∞ (fun p : ℝ × M => k p.1 p.2) →
      ∀ s, MDifferentiable I I (k s) := fun {k} hk s =>
    (hk.comp (contMDiff_const.prodMk contMDiff_id)).mdifferentiable (by simp)
  have hki : ∀ s, Injective (k s) := fun s => (hfi _).comp (hhi _)
  have hkm : ∀ s x, Injective (mfderiv I I (k s) x) := fun s x => by
    rw [hk', mfderiv_comp x (hks hkf _ _) (hks hkh _ x)]
    exact (hfm _ _).comp (hhm _ x)
  have hmaps : ∀ s, ∀ x ∈ Γ.regionOpens, k s x ∈ Γ.regionOpens := fun s x hx => by
    by_contra hout
    have hfix : k s (k s x) = k s x := by
      show kf _ (kh _ (k s x)) = _
      rw [hhF _ _ hout, hfF _ _ hout]
    exact hout ((hki s hfix).symm ▸ hx)
  obtain ⟨k', hk₁, hi₁, hm₁, hval⟩ := exists_restrict_family Γ.regionOpens hk hki hkm hmaps
  refine ⟨k', hk₁, hi₁, hm₁, funext fun x => Subtype.ext ?_, fun x hx => ⟨fun s => ?_, ?_⟩⟩
  · rw [hval]
    simp [hk', hσ, hτ, hf0, hh0, Real.smoothTransition.zero_of_nonpos]
  · rw [hval]
    rcases le_or_gt s (1 / 2) with hs | hs
    · have : σ s = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)
      show kf (σ s) (kh (τ s) x) ∉ Q
      rw [this, hf0, id_eq]
      exact hQd.notMem_of_mem_right (hhP _ hx)
    · have : τ s = 1 := Real.smoothTransition.one_of_one_le (by linarith)
      show kf (σ s) (kh (τ s) x) ∉ Q
      rw [this]
      exact (hεU (hhT hx)).1 _ ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  · rw [hval]
    show kf (σ 1) (kh (τ 1) x) ∈ W
    rw [show σ 1 = 1 from Real.smoothTransition.one_of_one_le (by norm_num),
      show τ 1 = 1 from Real.smoothTransition.one_of_one_le (by norm_num)]
    exact (hεU (hhT hx)).2

end GraphModel

end Canon.Skein
