import Canon.Other.Proofs.Lemmas.Skein.Finiteness.GraphModels
import Canon.Other.Proofs.Lemmas.Skein.Finiteness.MiddleThickening
import Canon.Other.Proofs.Lemmas.Skein.Finiteness.Squeeze

/-!
# Squeezing the thickened graph into the thickened middle surface

Radial squeezes of the balls of a graph model carry any compact part of the open thickening into
the thickened middle surface. They fix a neighbourhood of the middle parts of the slabs, so a link
meets the levels there as before.
-/

noncomputable section

open Set Function Filter Metric
open scoped Manifold ContDiff Topology

namespace Canon.Skein.GraphModel

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {o : ManifoldOrientation I M} (Γ : GraphModel o)

/-- A point of space over a piece of the middle surface, at a height less than the scale of the
piece, gives a point of the thickened middle surface. -/
lemma pieceBase_mem_range_thickMap {i : Γ.Vertex ⊕ Γ.Edge} {r : EuclideanSpace ℝ (Fin 3)}
    (hr : middlePlanePart r ∈ Γ.middleDomain i) (hz : |r 2| < Γ.pieceScale i) :
    Γ.pieceBase i r ∈ range Γ.thickMap := by
  have hs := Γ.pieceScale_pos i
  obtain ⟨h0, h1⟩ : -1 < r 2 / Γ.pieceScale i ∧ r 2 / Γ.pieceScale i < 1 := abs_lt.1 (by
    rwa [abs_div, abs_of_pos hs, div_lt_one hs])
  have ht : (r 2 / Γ.pieceScale i + 1) / 2 ∈ openUnitInterval := ⟨by linarith, by linarith⟩
  refine ⟨(Γ.pieceIncl i ⟨_, hr⟩, ⟨_, ht⟩), ?_⟩
  rw [Γ.thickMap_eq (i := i) (by rw [middleChart_source]; exact mem_range_self _),
    middleChart_pieceIncl, pieceMap_eq_base]
  congr 1
  ext k
  fin_cases k <;> simp [liftPlane, middlePlanePart]
  field_simp
  ring

/-- The open slabs lie in the thickened middle surface. -/
lemma tube_mem_range_thickMap (e : Γ.Edge) {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ openSlab) :
    Γ.tube e p ∈ range Γ.thickMap :=
  Γ.pieceBase_mem_range_thickMap (i := .inr e) (r := p)
    ⟨by simpa [middlePlanePart] using hp.1, by simpa [middlePlanePart] using hp.2.1⟩ hp.2.2

/-- The parts of the balls near their middle discs lie in the thickened middle surface. -/
lemma ball_mem_range_thickMap (v : Γ.Vertex) {q : EuclideanSpace ℝ (Fin 3)}
    (hq : q 0 ^ 2 + q 1 ^ 2 < (5 / 2) ^ 2) (hz : |q 2| < Γ.width) :
    Γ.ball v q ∈ range Γ.thickMap := by
  refine Γ.pieceBase_mem_range_thickMap (i := .inl v) (r := q) (mem_ball_zero_iff.2 ?_) hz
  refine (sq_lt_sq₀ (norm_nonneg _) (by norm_num)).1 ?_
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simpa [middlePlanePart] using hq

/-- A point shared by a ball and an open slab, brought towards the centre of the ball, stays in
the thickened middle surface. -/
lemma ball_smul_mem_range_thickMap {v : Γ.Vertex} {e : Γ.Edge} {q p : EuclideanSpace ℝ (Fin 3)}
    (hq : ‖q‖ ≤ 3) (hp : p ∈ openSlab) (he : Γ.ball v q = Γ.tube e p) {m : ℝ} (hm : 0 < m)
    (hm1 : m ≤ 1) : Γ.ball v (m • q) ∈ range Γ.thickMap := by
  rcases ball_smul_cases hq hp he hm hm1 with ⟨θ, hA, hL, hZ⟩ | ⟨p', hp', he'⟩
  · refine Γ.ball_mem_range_thickMap _ ?_ hZ
    have hn := norm_sq_eq_coord θ (m • q)
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] at hn
    simp only [Real.norm_eq_abs, sq_abs] at hn
    nlinarith [sq_abs (axialCoord θ (m • q)), sq_abs (lateralCoord θ (m • q)),
      pow_le_pow_left₀ (abs_nonneg _) hA 2,
      pow_le_pow_left₀ (abs_nonneg _) (hL.le.trans Γ.width_le) 2]
  · exact he' ▸ Γ.tube_mem_range_thickMap e hp'

variable [T2Space M]

/-- A compact part of the open thickening moves, by a smooth family of injective immersions of the
open thickening starting at the identity, into the thickened middle surface. The family is the
identity near the middle parts of the slabs. -/
theorem exists_squeeze_thickMap {C : Set Γ.regionOpens} (hC : IsCompact C) :
    ∃ k : ℝ → Γ.regionOpens → Γ.regionOpens,
      ContMDiff (𝓘(ℝ).prod I) I ∞ (fun p : ℝ × Γ.regionOpens => k p.1 p.2) ∧
      (∀ s, Injective (k s)) ∧ (∀ s x, Injective (mfderiv I I (k s) x)) ∧ k 0 = id ∧
      (∀ x ∈ C, (k 1 x : M) ∈ range Γ.thickMap) ∧
      ∀ e, ∀ p ∈ closedSlab, |p 0| < 1 / 2 → ∀ x : Γ.regionOpens, (x : M) = Γ.tube e p →
        ∀ s, k s =ᶠ[𝓝 x] id := by
  have hw := Γ.width_pos
  have hemb := fun v => (Γ.isPositiveEmbedding_ball v).1
  obtain ⟨c, hc0, hc3, hcC⟩ := Γ.exists_radius_of_compact (hC.image continuous_subtype_val)
    (image_subset_iff.2 fun x _ => x.2)
  set d := (c + 3) / 2 with hd
  have hcd : c < d := by rw [hd]; linarith
  have hd3 : d < 3 := by rw [hd]; linarith
  -- the family on the manifold
  set t : ℝ → ℝ := fun s => Real.smoothTransition s * (1 - Γ.width / 4)
  have ht : ∀ s, 0 ≤ t s ∧ t s < 1 := fun s => by
    have hle : t s ≤ 1 - Γ.width / 4 :=
      mul_le_of_le_one_left (by linarith [Γ.width_le]) (Real.smoothTransition.le_one s)
    exact ⟨mul_nonneg (Real.smoothTransition.nonneg s) (by linarith [Γ.width_le]), by linarith⟩
  set g := fun (s : ℝ) (q : EuclideanSpace ℝ (Fin 3)) => radialSqueeze c d (t s) q
  have hts : ContDiff ℝ ∞ fun p : ℝ × EuclideanSpace ℝ (Fin 3) => (t p.1, p.2) :=
    ((Real.smoothTransition.contDiff.comp contDiff_fst).mul contDiff_const).prodMk contDiff_snd
  have hg : ContDiff ℝ ∞ fun p : ℝ × EuclideanSpace ℝ (Fin 3) => g p.1 p.2 := by
    have h := (contDiff_radialSqueeze (V := EuclideanSpace ℝ (Fin 3)) c d).comp hts
    simpa only [g, comp_def] using h
  have hsub : closedBall (0 : EuclideanSpace ℝ (Fin 3)) d ⊆ closedBall 0 3 :=
    closedBall_subset_closedBall hd3.le
  obtain ⟨k, hk, hinj, himm, hin, hout⟩ := exists_supported_family Γ.ball
    (fun v => (Γ.isPositiveEmbedding_ball v).2.1) hemb
    (fun v q => (Γ.isPositiveEmbedding_ball v).bijective_mfderiv q) (fun _ => g)
    (fun _ => hg) (fun _ => closedBall 0 d) (fun _ => isCompact_closedBall _ _)
    (fun _ s q hq => radialSqueeze_eq_self hc0 hcd (le_of_lt (by simpa using hq)) _)
    (fun _ s => injective_radialSqueeze hc0 hcd (ht s).1 (ht s).2)
    (fun _ s q => injective_fderiv_radialSqueeze hc0 hcd (ht s).1 (ht s).2 q)
    fun v v' hne => (Γ.disjoint_ball v v' hne).mono (image_mono hsub) (image_mono hsub)
  have hscale : ∀ s q, ∃ m : ℝ, 0 < m ∧ m ≤ 1 ∧ g s q = m • q := fun s q => by
    have h := evenCutoff_mem c d ‖q‖
    exact ⟨_, by nlinarith [ht s], by nlinarith [ht s], rfl⟩
  have hmaps : ∀ s, ∀ x ∈ Γ.region, k s x ∈ Γ.region := fun s x hx => by
    by_cases h : ∃ v, x ∈ Γ.ball v '' closedBall 0 d
    · obtain ⟨v, q, hq, rfl⟩ := h
      rw [hin s v q hq]
      obtain ⟨m, hm, hm1, he⟩ := hscale s q
      refine .inl (mem_iUnion.2 ⟨v, _, mem_ball_zero_iff.2 ?_, rfl⟩)
      rw [he, norm_smul, Real.norm_of_nonneg hm.le]
      exact ((mul_le_of_le_one_left (norm_nonneg q) hm1).trans
        (mem_closedBall_zero_iff.1 hq)).trans_lt hd3
    · rwa [hout s x (not_exists.1 h)]
  -- restricted to the open thickening
  obtain ⟨k', hk', hinj', himm', hval⟩ :=
    exists_restrict_family Γ.regionOpens hk hinj himm hmaps
  refine ⟨k', hk', hinj', himm', funext fun x => Subtype.ext ((hval 0 x).trans ?_), fun x hx => ?_,
    fun e p hp hp0 x hxp s => ?_⟩
  · show k 0 (x : M) = x
    by_cases h : ∃ v, (x : M) ∈ Γ.ball v '' closedBall 0 d
    · obtain ⟨v, q, hq, he⟩ := h
      rw [← he, hin 0 v q hq]
      simp [g, t, Real.smoothTransition.zero, radialSqueeze]
    · exact hout 0 _ (not_exists.1 h)
  · rw [hval]
    by_cases hslab : (x : M) ∈ ⋃ e, Γ.tube e '' openSlab
    · obtain ⟨e, p, hp, hpx⟩ := mem_iUnion.1 hslab
      by_cases h : ∃ v, (x : M) ∈ Γ.ball v '' closedBall 0 d
      · obtain ⟨v, q, hq, hqx⟩ := h
        rw [← hqx, hin 1 v q hq]
        obtain ⟨m, hm, hm1, he⟩ := hscale 1 q
        rw [he]
        exact Γ.ball_smul_mem_range_thickMap (mem_closedBall_zero_iff.1 (hsub hq)) hp
          (hqx.trans hpx.symm) hm hm1
      · rw [hout 1 _ (not_exists.1 h), ← hpx]
        exact Γ.tube_mem_range_thickMap e hp
    · obtain ⟨v, q, hqc, hqx⟩ := hcC x ⟨x, hx, rfl⟩ (by simpa using hslab)
      rw [← hqx, hin 1 v q (closedBall_subset_closedBall hcd.le hqc)]
      have hqn := mem_closedBall_zero_iff.1 hqc
      have he : g 1 q = (Γ.width / 4) • q := by
        simp [g, t, radialSqueeze, Real.smoothTransition.one,
          evenCutoff_of_abs_le hc0 hcd (x := ‖q‖) (by simpa using hqn)]
      have hn : ‖g 1 q‖ < Γ.width := by
        rw [he, norm_smul, Real.norm_of_nonneg (by positivity)]
        nlinarith
      have hsq : ‖g 1 q‖ ^ 2 < Γ.width ^ 2 :=
        pow_lt_pow_left₀ hn (norm_nonneg _) two_ne_zero
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] at hsq
      simp only [Real.norm_eq_abs, sq_abs] at hsq
      refine Γ.ball_mem_range_thickMap v ?_ ?_
      · nlinarith [sq_nonneg (g 1 q 2), Γ.width_le]
      · exact abs_lt_of_sq_lt_sq (by nlinarith [sq_nonneg (g 1 q 0), sq_nonneg (g 1 q 1)]) hw.le
  · have hnot : (x : M) ∈ (⋃ v, Γ.ball v '' closedBall 0 d)ᶜ := fun h => by
      obtain ⟨v, q, hq, he⟩ := mem_iUnion.1 h
      obtain ⟨s', hs', -, -⟩ := Γ.eq_portMap_of_ball_eq_tube v e q (hsub hq) p hp (he.trans hxp)
      have habs : endSign s' * p 0 ≤ |p 0| :=
        (le_abs_self _).trans (by rw [abs_mul, (endSign_sq s').2, one_mul])
      linarith
    have hcl : IsClosed (⋃ v, Γ.ball v '' closedBall 0 d) := isClosed_iUnion_of_finite fun v =>
      ((isCompact_closedBall _ _).image (hemb v).continuous).isClosed
    filter_upwards [continuous_subtype_val.continuousAt.preimage_mem_nhds
      (hcl.isOpen_compl.mem_nhds hnot)] with y hy
    exact Subtype.ext ((hval s y).trans (hout s y fun v hv => hy (mem_iUnion.2 ⟨v, hv⟩)))

end Canon.Skein.GraphModel
