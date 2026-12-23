import Canon.Other.Proofs.Lemmas.Skein.WritheForm.StrandLinking

/-!
# Writhes of links that differ in a chart

Two links with agreeing directions that differ in a slab of a chart, where both lie on the floor,
have equal writhes. If the first is a crossing there its writhe exceeds that of the flat one by
the product of the signs of its strands.
-/

noncomputable section

open Set Filter Function Bundle
open scoped Manifold ContDiff Topology RealInnerProductSpace Real

namespace Canon.Skein.WritheForm

open FrameParity

variable {φ : E3 → E3} {χ : E3 → ℝ} {ε : ℝ} {K : Set (TangentBundle (𝓡 3) E3)} {S S' : Set E3}
  {L N : FramedLink (𝓡 3) E3} {σ : Fin L.numComponents → ℤˣ} {σ' : Fin N.numComponents → ℤˣ}

/-- The writhe of a link exceeds that of a flat one by the linking of the shifts with any loop in
the slab through what the first has off the floor. -/
lemma orientedWrithe_eq_add (hφ : IsPositiveEmbedding (standardOrientation 3) φ)
    (hχ1 : ∀ q ∈ slab (9 / 10) (6 / 10), χ (φ q) = 1)
    (hL : AgreesWith φ K S L) (hN : AgreesWith φ K S' N)
    (hz : ∀ q ∈ S ∩ modelBox, 0 ≤ q 2 ∧ q 2 ≤ 1 / 16) (hz' : ∀ q ∈ S' ∩ modelBox, q 2 = 0)
    (hd : (S ∩ modelBox) \ slab (3 / 4) (1 / 2) = (S' ∩ modelBox) \ slab (3 / 4) (1 / 2))
    (hdir : ∀ p ∈ N.image, p ∉ φ '' slab (3 / 4) (1 / 2) →
      0 < ⟪velocityField L σ p, velocityField N σ' p⟫)
    (hgL : IsGoodShift φ χ (S := S) L ε) (hgN : IsGoodShift φ χ (S := S') N ε)
    {d : ℝ → E3} (hdC : ∀ s, d s ∈ slab (3 / 4) (1 / 2)) (e : ℤˣ)
    (hDj : ∀ j, AreDisjointLoops (fun s => φ (d s))
      fun t => modifiedPush φ χ ε (L.band j t))
    (hLd : ∀ i t q, q ∈ slab (3 / 4) (1 / 2) → φ q = L.curve i t → q 2 ≠ 0 →
      ∃ u : ℝ → ℝ, φ (d (u t)) = L.curve i t ∧ DifferentiableAt ℝ u t ∧
        (∀ᶠ x in 𝓝 t, L.curve i x = φ (d (u x))) ∧
        0 < ((σ i : ℤ) : ℝ) * ((e : ℤ) : ℝ) * deriv u t)
    (hdL : ∀ s, d s 2 ≠ 0 → φ (d s) ∈ L.image) (hdp : Periodic d 1)
    (hdinj : ∀ s s', d s 2 ≠ 0 → d s = d s' → ∃ n : ℤ, s' = s + n) :
    orientedWrithe L σ =
      orientedWrithe N σ' + (e : ℤ) * ∑ j, (σ j : ℤ) * linkingNumber (hDj j) := by
  have hNj : ∀ j k, AreDisjointLoops (N.curve k) fun t => modifiedPush φ χ ε (L.band j t) :=
    fun j k => ⟨(contDiff_curve N k).of_le (by simp), (hDj j).contDiff_right, N.periodic_curve k,
      (hDj j).periodic_right, fun s t => ne_modifiedPush hφ hN hL (fun q hq => (hz q hq).1) hz' hd
        hgL (FramedLink.mem_image.2 ⟨k, s, rfl⟩) j t⟩
  have h1 := fun j => sum_linkingMatrix_eq_add_loop hφ hL hN hz hz' hd hdir hgL j (hNj j) hdC
    (hDj j) e hLd hdL hdp hdinj
  have h2 := fun k => sum_linkingNumber_shift_eq hφ hχ1 hL hN hz hz' hd hdir hgL hgN k
    fun j => hNj j k
  calc orientedWrithe L σ
      = ∑ j, (σ j : ℤ) * ∑ i, (σ i : ℤ) * (toSpatial L).linkingMatrix i j := by
        rw [orientedWrithe, Finset.sum_comm]
        exact Finset.sum_congr rfl fun j _ => by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
    _ = (∑ k, (σ' k : ℤ) * ∑ j, (σ j : ℤ) * linkingNumber (hNj j k)) +
          (e : ℤ) * ∑ j, (σ j : ℤ) * linkingNumber (hDj j) := by
        simp only [h1, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
        rw [Finset.sum_comm]
        exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => by
          ring) (Finset.sum_congr rfl fun j _ => by ring)
    _ = orientedWrithe N σ' + (e : ℤ) * ∑ j, (σ j : ℤ) * linkingNumber (hDj j) := by
        rw [Finset.sum_congr rfl fun k _ => congrArg ((σ' k : ℤ) * ·) (h2 k), orientedWrithe]
        refine congrArg (· + _) (Finset.sum_congr rfl fun k _ => ?_)
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun l _ => by ring

/-- Flat links that differ in the slab, with agreeing directions, have equal writhes. -/
theorem orientedWrithe_eq_of_flat (hφ : IsPositiveEmbedding (standardOrientation 3) φ)
    (hL : AgreesWith φ K S L) (hN : AgreesWith φ K S' N)
    (hz : ∀ q ∈ S ∩ modelBox, q 2 = 0) (hz' : ∀ q ∈ S' ∩ modelBox, q 2 = 0)
    (hd : (S ∩ modelBox) \ slab (3 / 4) (1 / 2) = (S' ∩ modelBox) \ slab (3 / 4) (1 / 2))
    (hdir : ∀ p ∈ N.image, p ∉ φ '' slab (3 / 4) (1 / 2) →
      0 < ⟪velocityField L σ p, velocityField N σ' p⟫) :
    orientedWrithe L σ = orientedWrithe N σ' := by
  obtain ⟨χ, hχ, hsupp, hχ1⟩ := exists_cutoff hφ
  obtain ⟨ε, hgL, hgN⟩ := ((eventually_isGoodShift hφ hL hχ hsupp hχ1).and
    (eventually_isGoodShift hφ hN hχ hsupp hχ1)).exists
  have h0 : (0 : E3) ∈ slab (3 / 4) (1 / 2) := ⟨by norm_num, by norm_num, by norm_num⟩
  have hDj : ∀ j, AreDisjointLoops (fun _ : ℝ => φ 0)
      fun t => modifiedPush φ χ ε (L.band j t) := fun j => by
    obtain ⟨h, -⟩ := hgL.linking j j
    refine ⟨contDiff_const, h.contDiff_right, fun _ => rfl, h.periodic_right, fun _ t e => ?_⟩
    obtain ⟨p, hp, hpS, -, hqp⟩ := hgL.chart j t 0 (slab_mono (by norm_num) le_rfl h0) e.symm
    have h1 := hz p ⟨hpS, slab_subset_modelBox (by norm_num) (by norm_num) hp⟩
    have h2 := congrArg (· 2) hqp
    simp [h1, vertical] at h2
    linarith [hgL.pos]
  rw [orientedWrithe_eq_add hφ hχ1 hL hN (fun q hq => by rw [hz q hq]; norm_num) hz' hd hdir hgL
    hgN (d := fun _ => 0) (fun _ => h0) 1 hDj
    (fun i t q hq hqe hne => absurd (hz q
      ⟨mem_piece_of_mem hφ hL (slab_subset_modelBox (by norm_num) (by norm_num) hq)
        (hqe ▸ FramedLink.mem_image.2 ⟨i, t, rfl⟩),
        slab_subset_modelBox (by norm_num) (by norm_num) hq⟩) hne)
    (fun s h => absurd rfl h) (fun _ => rfl) fun s _ h => absurd rfl h]
  have hzero : ∀ j, linkingNumber (hDj j) = 0 := fun j =>
    linkingNumber_eq_of_eq_intCast _ (by simp [gaussLinkingIntegral, Matrix.det_fin_three])
  simp [hzero]

/-- Off the floor the loop over a crossing is the upper strand, run through upwards of it. -/
lemma spanLoop_eq_over {s : ℝ} (h : spanLoop s 2 ≠ 0) :
    spanLoop s = modelPoint (spanLoop s 0) 0 (bend (spanLoop s 0 ^ 2)) ∧
      0 < Real.sin (2 * π * s) ∧ |spanLoop s 0| < 1 / 2 := by
  simp only [spanLoop, modelPoint_two, modelPoint_zero, mul_ne_zero_iff] at h ⊢
  obtain ⟨hb, hs⟩ := h
  have hx : |3 / 4 * Real.cos (2 * π * s)| < 1 / 2 := by
    by_contra hle
    push Not at hle
    exact hb (bend_eq_zero (by
      nlinarith [sq_abs (3 / 4 * Real.cos (2 * π * s)), abs_nonneg (3 / 4 * Real.cos (2 * π * s))]))
  have hpos : 0 < Real.sin (2 * π * s) := by
    by_contra hle
    exact hs (Real.smoothTransition.zero_of_nonpos (by linarith))
  refine ⟨?_, hpos, by rwa [neg_mul, abs_neg]⟩
  have hsq := Real.sin_sq_add_cos_sq (2 * π * s)
  rw [Real.smoothTransition.one_of_one_le (by
    nlinarith [sq_abs (3 / 4 * Real.cos (2 * π * s)), abs_nonneg (3 / 4 * Real.cos (2 * π * s))]),
    mul_one, neg_mul, neg_sq]

/-- A crossing has the writhe of a flat link with agreeing directions, and the product of the
signs of its strands. -/
theorem orientedWrithe_crossing (hφ : IsPositiveEmbedding (standardOrientation 3) φ)
    (hL : AgreesWith φ K crossingModel L) (hN : AgreesWith φ K S' N)
    (hz' : ∀ q ∈ S' ∩ modelBox, q 2 = 0)
    (hd : (crossingModel ∩ modelBox) \ slab (3 / 4) (1 / 2) =
      (S' ∩ modelBox) \ slab (3 / 4) (1 / 2))
    (hdir : ∀ p ∈ N.image, p ∉ φ '' slab (3 / 4) (1 / 2) →
      0 < ⟪velocityField L σ p, velocityField N σ' p⟫)
    (e e' : ℤˣ)
    (he : ∀ x ∈ Ioo (-1 : ℝ) 1, 0 < ((e : ℤ) : ℝ) *
      ⟪deriv (fun y => φ (modelPoint y 0 (bend (y ^ 2)))) x,
        velocityField L σ (φ (modelPoint x 0 (bend (x ^ 2))))⟫)
    (he' : ∀ x ∈ Ioo (-1 : ℝ) 1, 0 < ((e' : ℤ) : ℝ) *
      ⟪deriv (fun y => φ (modelPoint 0 y 0)) x, velocityField L σ (φ (modelPoint 0 x 0))⟫) :
    orientedWrithe L σ = orientedWrithe N σ' + (e : ℤ) * e' := by
  obtain ⟨χ, hχ, hsupp, hχ1⟩ := exists_cutoff hφ
  obtain ⟨ε, hgL, hgN⟩ := ((eventually_isGoodShift hφ hL hχ hsupp hχ1).and
    (eventually_isGoodShift hφ hN hχ hsupp hχ1)).exists
  have hsm := contDiff_of_isPositiveEmbedding hφ
  have hDj : ∀ j, AreDisjointLoops (fun s => φ (spanLoop s))
      fun t => modifiedPush φ χ ε (L.band j t) := fun j => by
    obtain ⟨h, -⟩ := hgL.linking j j
    refine ⟨(hsm.comp contDiff_spanLoop).of_le (by simp), h.contDiff_right,
      periodic_spanLoop.comp φ, h.periodic_right, fun s t => ?_⟩
    simpa [shrunkSpan] using modifiedPush_ne_shrunkSpan hgL
      (τ := 1) ⟨one_pos, le_rfl⟩ s j t
  rw [orientedWrithe_eq_add hφ hχ1 hL hN (fun q hq => crossingModel_height hq.1) hz' hd hdir hgL
    hgN spanLoop_mem_slab e hDj ?_ ?_ periodic_spanLoop ?_,
    sum_linkingNumber_spanLoop hφ hL hgL hχ1 e' he' hDj]
  · -- off the floor the link runs along the upper strand
    intro i t q hq hqe hne
    have hqb := slab_subset_modelBox (by norm_num) (by norm_num) hq
    obtain ⟨v, d, hv0, hv, hev, -⟩ := tangent_of_eventually_chart hφ hqe
    let g : ℝ → ℝ := fun x => v x 0
    have hg : HasDerivAt g (d 0) t :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).hasFDerivAt.comp_hasDerivAt t hv
    have hnear : ∀ᶠ x in 𝓝 t, |g x| < 1 / 2 ∧
        L.curve i x = φ (modelPoint (g x) 0 (bend (g x ^ 2))) := by
      have hcont : ContinuousAt (fun x => v x 2) t :=
        ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.continuousAt).comp hv.continuousAt
      filter_upwards [hev, hcont.eventually_ne (by rw [hv0]; exact hne),
        hv.continuousAt.eventually_mem (isOpen_modelBox.mem_nhds (by rw [hv0]; exact hqb))]
        with x hx hx2 hxb
      rcases mem_piece_of_mem hφ hL hxb (hx ▸ FramedLink.mem_image.2 ⟨i, x, rfl⟩) with
        ⟨h1, h2⟩ | ⟨-, h2⟩
      · refine ⟨?_, hx.symm.trans (congrArg φ (eq_modelPoint_iff.2 ⟨rfl, h1, h2⟩))⟩
        by_contra hle
        exact hx2 (h2.trans (bend_eq_zero (by
          nlinarith [sq_abs (g x), abs_nonneg (g x), not_lt.1 hle])))
      · exact absurd h2 hx2
    let u : ℝ → ℝ := fun x => Real.arccos (-(4 / 3) * g x) / (2 * π)
    have hspan : ∀ x, |g x| < 1 / 2 → spanLoop (u x) = modelPoint (g x) 0 (bend (g x ^ 2)) :=
      fun x hx => by
        obtain ⟨l1, l2⟩ := abs_lt.1 hx
        have e1 : 2 * π * u x = Real.arccos (-(4 / 3) * g x) := by simp only [u]; field_simp
        have hs : 1 / 2 ≤ √(1 - (-(4 / 3) * g x) ^ 2) :=
          (Real.le_sqrt (by norm_num) (by nlinarith)).2 (by nlinarith)
        rw [spanLoop, e1, Real.cos_arccos (by linarith) (by linarith), Real.sin_arccos,
          Real.smoothTransition.one_of_one_le (by linarith)]
        ring_nf
    obtain ⟨hy, hct⟩ := hnear.self_of_nhds
    obtain ⟨ly1, ly2⟩ := abs_lt.1 hy
    have hu : HasDerivAt u
        (-(1 / √(1 - (-(4 / 3) * g t) ^ 2)) * (-(4 / 3) * d 0) / (2 * π)) t :=
      ((Real.hasDerivAt_arccos (x := -(4 / 3) * g t) (by linarith) (by linarith)).comp t
        (hg.const_mul _)).div_const _
    refine ⟨u, ?_, hu.differentiableAt, hnear.mono fun x hx => by rw [hspan x hx.1, hx.2], ?_⟩
    · rw [hspan t hy, ← hct]
    · rw [hu.deriv]
      have hh := he (g t) ⟨by linarith, by linarith⟩
      have hvel : deriv (L.curve i) t =
          d 0 • deriv (fun z => φ (modelPoint z 0 (bend (z ^ 2)))) (g t) := by
        have hc : L.curve i =ᶠ[𝓝 t] (fun z => φ (modelPoint z 0 (bend (z ^ 2)))) ∘ g :=
          hnear.mono fun x hx => hx.2
        have hf : HasDerivAt (fun z => φ (modelPoint z 0 (bend (z ^ 2))))
            (deriv (fun z => φ (modelPoint z 0 (bend (z ^ 2)))) (g t)) (g t) :=
          ((hsm.comp (contDiff_modelPoint contDiff_id contDiff_const
            (contDiff_bend.comp (contDiff_id.pow 2)))).differentiable (by simp) (g t)).hasDerivAt
        rw [hc.deriv_eq, (hf.scomp t hg).deriv]
      rw [← hct, velocityField_curve, show tangent L i t = deriv (L.curve i) t from rfl, hvel,
        real_inner_smul_right, real_inner_smul_right, real_inner_self_eq_norm_sq] at hh
      have hpos : 0 < 1 / √(1 - (-(4 / 3) * g t) ^ 2) := by
        have : 0 < 1 - (-(4 / 3) * g t) ^ 2 := by nlinarith
        positivity
      have h1 : 0 < ((σ i : ℤ) : ℝ) * ((e : ℤ) : ℝ) * d 0 := by
        by_contra hle
        nlinarith [sq_nonneg ‖deriv (fun z => φ (modelPoint z 0 (bend (z ^ 2)))) (g t)‖]
      calc (0 : ℝ) < ((σ i : ℤ) : ℝ) * ((e : ℤ) : ℝ) * d 0 *
            (4 / 3 * (1 / √(1 - (-(4 / 3) * g t) ^ 2))) / (2 * π) :=
            div_pos (mul_pos h1 (by positivity)) (by positivity)
        _ = _ := by ring
  · intro s hs
    rw [image_of_agreesWith hL]
    obtain ⟨e1, -, e2⟩ := spanLoop_eq_over hs
    refine .inr ⟨spanLoop s, ⟨?_, slab_subset_modelBox (by norm_num) (by norm_num)
      (spanLoop_mem_slab s)⟩, rfl⟩
    exact .inl ⟨spanLoop_one s, congrArg (· 2) e1⟩
  · intro s s' hs h
    obtain ⟨-, h1, -⟩ := spanLoop_eq_over hs
    obtain ⟨-, h2, -⟩ := spanLoop_eq_over (h ▸ hs)
    have hc : Real.cos (2 * π * s) = Real.cos (2 * π * s') := by
      simpa [spanLoop] using congrArg (· 0) h
    have hs' : Real.sin (2 * π * s) = Real.sin (2 * π * s') := by
      have ha := Real.sin_sq_add_cos_sq (2 * π * s)
      have hb := Real.sin_sq_add_cos_sq (2 * π * s')
      rw [hc] at ha
      exact (sq_eq_sq₀ h1.le h2.le).1 (by linarith)
    obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1
      (Real.Angle.cos_sin_inj hc.symm hs'.symm)
    exact ⟨k, by apply mul_left_cancel₀ (show (2 * π) ≠ 0 by positivity); linarith⟩

end Canon.Skein.WritheForm

end
