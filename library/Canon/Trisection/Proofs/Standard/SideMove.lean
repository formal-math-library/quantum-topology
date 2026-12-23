/-
Isotopies of a three-manifold which keep a side, made in copies of space astride its frontier.
-/
import Canon.Bridge.Proofs.Heegaard.Stable.FlatSide
import Canon.Bridge.Proofs.Waldhausen.Sweep.DiscFlattening
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.Displacement
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.PushForward
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.Splitting.BirthStabilisation
import Canon.Trisection.Proofs.Standard.HalfSpace

/-!
# Moves of a side

A side move is a diffeomorphism isotopic to the identity with compact support which carries the
side onto itself. A copy of space which meets the side in a half-space turns diffeotopies of
space keeping the half-space into side moves. So side moves carry any frontier point to any
other, and any two such copies with one centre and one sense agree, after a side move, on a
given ball.

## Main definitions

* `HandleCalculus.Bends.IsSideMove U h`;
* `HandleCalculus.Bends.IsHalfEmbedding U e`.

## Main results

* `HandleCalculus.Bends.exists_isSideMove_apply_eq`: transitivity on the frontier;
* `HandleCalculus.Bends.exists_isSideMove_ball`: copies agree on a ball after a side move.
-/

noncomputable section

open Set Filter Function Metric
open scoped Manifold ContDiff Topology

namespace HandleCalculus.Bends

open Canon

variable {M : Type*} [TopologicalSpace M] [ChartedSpace R3 M]

/-- A diffeomorphism isotopic to the identity with compact support which keeps the set. -/
def IsSideMove (U : Set M) (h : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M) : Prop :=
  IsCompactlyIsotopicToId (𝓡 3) h ∧ h '' U = U

/-- Side moves compose. -/
theorem IsSideMove.trans {U : Set M} {h k : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M} (hh : IsSideMove U h)
    (hk : IsSideMove U k) : IsSideMove U (h.trans k) :=
  ⟨(hk.1.isIsotopicToIdIn_univ.comp hh.1.isIsotopicToIdIn_univ).isCompactlyIsotopicToId, by
    rw [Diffeomorph.coe_trans, image_comp, hh.2, hk.2]⟩

/-- The inverse of a side move is one. -/
theorem IsSideMove.symm {U : Set M} {h : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M} (hh : IsSideMove U h) :
    IsSideMove U h.symm := by
  obtain ⟨g, hg, hl, -⟩ := hh.1.isIsotopicToIdIn_univ.exists_inverse
  have e : g = h.symm := funext fun x => by
    conv_lhs => rw [← h.apply_symm_apply x]
    exact hl _
  refine ⟨e ▸ hg.isCompactlyIsotopicToId, ?_⟩
  conv_lhs => rw [← hh.2]
  simp [image_image]

/-- An injective local diffeomorphism of space into the manifold in which the set is the
half-space of negative zeroth coordinate. -/
structure IsHalfEmbedding (U : Set M) (e : R3 → M) : Prop where
  /-- It is a local diffeomorphism. -/
  isLocalDiffeomorph : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ e
  /-- It is injective. -/
  injective : Injective e
  /-- The set is the half-space. -/
  mem_iff : ∀ q, e q ∈ U ↔ q 0 < 0

namespace IsHalfEmbedding

variable {U : Set M} {e : R3 → M}

/-- Composed with a diffeomorphism of space keeping the half-space it is one again. -/
theorem comp (h : IsHalfEmbedding U e) (T : R3 ≃ₘ⟮𝓡 3, 𝓡 3⟯ R3)
    (hT : ∀ q, T q 0 < 0 ↔ q 0 < 0) : IsHalfEmbedding U (e ∘ T) :=
  ⟨fun q => (T.isLocalDiffeomorph q).comp _ _ (h.isLocalDiffeomorph (T q)),
    h.injective.comp T.injective, fun q => (h.mem_iff (T q)).trans (hT q)⟩

/-- A diffeomorphism keeping the set carries it to one. -/
theorem map (h : IsHalfEmbedding U e) (f : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M) (hf : f '' U = U) :
    IsHalfEmbedding U (f ∘ e) :=
  ⟨fun q => (h.isLocalDiffeomorph q).comp _ _ (f.isLocalDiffeomorph (e q)),
    f.injective.comp h.injective, fun q => by
      conv_lhs => rw [← hf]
      exact f.injective.mem_set_image.trans (h.mem_iff q)⟩

/-- The points of the plane go to the frontier. -/
theorem mem_frontier (h : IsHalfEmbedding U e) {q : R3} (hq : q 0 = 0) : e q ∈ frontier U := by
  have hc : Continuous fun t : ℝ => e (q - t • EuclideanSpace.single 0 1) :=
    h.isLocalDiffeomorph.contMDiff.continuous.comp (by fun_prop)
  refine ⟨mem_closure_of_tendsto (((hc.tendsto' 0 (e q) (by simp)).mono_left nhdsWithin_le_nhds :
    Tendsto _ (𝓝[>] (0 : ℝ)) _)) ?_, fun hi => ?_⟩
  · filter_upwards [self_mem_nhdsWithin] with t ht
    rw [h.mem_iff]
    simpa [hq] using (ht : (0 : ℝ) < t)
  · have := (h.mem_iff q).1 (interior_subset hi)
    linarith

variable [T2Space M] [IsManifold (𝓡 3) ∞ M]

omit [IsManifold (𝓡 3) ∞ M] in
/-- A diffeotopy of space keeping the half-space gives a side move supported in the image. -/
theorem exists_isSideMove (h : IsHalfEmbedding U e) {G : R3 → R3} (hG : IsHalfDiffeotopic G) :
    ∃ H : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M, IsSideMove U H ∧ ∀ q, H (e q) = e (G q) := by
  obtain ⟨g, C, hC, hg, hgC, hg0, rfl, hgi, hgd, hgs⟩ := hG
  have hgt : ∀ t, ContDiff ℝ ∞ (g t) := fun t => hg.comp (contDiff_const.prodMk contDiff_id)
  obtain ⟨ψ, hψ, hψg, hgψ⟩ := exists_inverse_family hg
    (fun t => ⟨hgi t, surjective_of_eq_id_outside (hgt t) (hgd t) hC (hgC t)⟩) hgd
  have hiso := isIsotopicToIdIn_extendById (e := e) h.isLocalDiffeomorph
    (hC.image h.isLocalDiffeomorph.contMDiff.continuous) hg hψ hψg hgψ hg0
    (fun t a b hab => by rw [h.injective hab]) (fun t a b hab => by rw [h.injective hab]) hgC
    (subset_univ _)
  obtain ⟨H, hH⟩ := hiso.exists_diffeomorph
  have happ : ∀ q, H (e q) = e (g 1 q) := fun q => by
    rw [hH]
    exact extendById_apply h.injective _ q
  have hmem : ∀ x, H x ∈ U ↔ x ∈ U := fun x => by
    by_cases hx : x ∈ range e
    · obtain ⟨q, rfl⟩ := hx
      rw [happ, h.mem_iff, h.mem_iff, hgs]
    · rw [hH, extendById_of_notMem_range hx]
  refine ⟨H, ⟨hH ▸ hiso.isCompactlyIsotopicToId, Set.ext fun x => ⟨?_, fun hx => ?_⟩⟩, happ⟩
  · rintro ⟨y, hy, rfl⟩
    exact (hmem y).2 hy
  · exact ⟨H.symm x, (hmem _).1 (by rwa [H.apply_symm_apply]), H.apply_symm_apply x⟩

end IsHalfEmbedding

variable [T2Space M] [IsManifold (𝓡 3) ∞ M] {U : Set M}

omit [T2Space M] [IsManifold (𝓡 3) ∞ M] in
/-- About a frontier point of a flat side there is a copy of space meeting it in a half-space. -/
theorem exists_isHalfEmbedding (hU : Bridge.Stable.IsFlatSide U) {x : M} (hx : x ∈ frontier U) :
    ∃ e : R3 → M, IsHalfEmbedding U e ∧ e 0 = x := by
  obtain ⟨c, hc, hxc, hcx, hside⟩ := hU.2 x hx
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 c.open_target 0 (hcx ▸ c.map_source hxc)
  set β := OpenPartialHomeomorph.univBall (0 : R3) r
  have hβt : β.target = ball 0 r := OpenPartialHomeomorph.univBall_target 0 hr
  have hβs : β.source = univ := OpenPartialHomeomorph.univBall_source 0 r
  have hmap : ∀ q, β q ∈ ball (0 : R3) r := fun q => hβt ▸ β.map_source (hβs ▸ mem_univ q)
  have hβ : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ β := fun q => by
    refine ⟨⟨β.toPartialEquiv, β.open_source, β.open_target, ?_, ?_⟩, by simp [hβs],
      fun _ _ => rfl⟩
    · exact OpenPartialHomeomorph.contDiff_univBall.contMDiff.contMDiffOn
    · exact (OpenPartialHomeomorph.contDiffOn_univBall_symm.mono hβt.le).contMDiffOn
  refine ⟨fun q => c.symm (β q), ⟨fun q => (hβ q).comp _ _
    (isLocalDiffeomorphAt_symm_of_mem_maximalAtlas hc (hball (hmap q))), fun a b hab => ?_,
    fun q => ?_⟩, ?_⟩
  · exact β.injOn (hβs ▸ mem_univ a) (hβs ▸ mem_univ b)
      (c.symm.injOn (hball (hmap a)) (hball (hmap b)) hab)
  · rw [hside _ (c.map_target (hball (hmap q))), c.right_inv (hball (hmap q))]
    have := univBall_zero_symm_apply_neg_iff hr (hmap q) 0
    rwa [β.left_inv (hβs ▸ mem_univ q), iff_comm] at this
  · simp only [β, OpenPartialHomeomorph.univBall_apply_zero]
    rw [← hcx, c.left_inv hxc]

/-- A short translation along the plane is the end of a diffeotopy keeping the half-space. -/
theorem eventually_exists_isHalfDiffeotopic_translate :
    ∀ᶠ v : R3 in 𝓝 0, v 0 = 0 → ∃ G, IsHalfDiffeotopic G ∧ G 0 = v := by
  let χ : ContDiffBump (0 : R3) := ⟨1, 2, one_pos, one_lt_two⟩
  obtain ⟨C, hC⟩ := ((χ.contDiff (n := ⊤)).continuous_fderiv
    (by simp)).bounded_above_of_compact_support (χ.hasCompactSupport.fderiv ℝ)
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  filter_upwards [closedBall_mem_nhds (0 : R3)
    (show (0 : ℝ) < 1 / (2 * (C + 1)) by positivity)] with v hv hv0
  rw [mem_closedBall_zero_iff] at hv
  refine ⟨_, isHalfDiffeotopic_add (X := fun q => χ q • v) (χ.contDiff.smul contDiff_const)
    (fun q => ?_) χ.hasCompactSupport.smul_right (fun q _ => by simp [hv0]), ?_⟩
  · rw [← NNReal.coe_le_coe, coe_nnnorm, fderiv_smul_const (χ.contDiffAt (n := ⊤)
      |>.differentiableAt (by simp)), ContinuousLinearMap.norm_smulRight_apply]
    calc ‖fderiv ℝ χ q‖ * ‖v‖ ≤ (C + 1) * (1 / (2 * (C + 1))) :=
          mul_le_mul ((hC q).trans (by linarith)) hv (norm_nonneg _) (by positivity)
      _ = ((1 / 2 : NNReal) : ℝ) := by push_cast; field_simp
  · simp [χ.one_of_mem_closedBall (mem_closedBall_self zero_le_one)]

omit [IsManifold (𝓡 3) ∞ M] in
/-- Side moves act transitively on the frontier of a flat side. -/
theorem exists_isSideMove_apply_eq (hU : Bridge.Stable.IsFlatSide U) {x y : M}
    (hx : x ∈ frontier U) (hy : y ∈ frontier U) :
    ∃ h : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M, IsSideMove U h ∧ h x = y := by
  refine hU.1.induction₂ (fun a b => ∃ h : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M, IsSideMove U h ∧ h a = b)
    (fun a ha => ?_) ?_ ?_ hx hy
  · obtain ⟨e, he, rfl⟩ := exists_isHalfEmbedding hU ha
    obtain ⟨t, ht, hto, h0t⟩ := _root_.eventually_nhds_iff.1
      eventually_exists_isHalfDiffeotopic_translate
    filter_upwards [mem_nhdsWithin_of_mem_nhds
      ((he.isLocalDiffeomorph.isOpenMap.image_mem_nhds (hto.mem_nhds h0t))),
      self_mem_nhdsWithin] with b hb hbU
    obtain ⟨v, hv, rfl⟩ := hb
    have hv0 : v 0 = 0 := by
      rcases lt_trichotomy (v 0) 0 with h | h | h
      · exact absurd (mem_interior_iff_mem_nhds.2 (mem_of_superset
          (he.isLocalDiffeomorph.isOpenMap.image_mem_nhds
            ((isOpen_lt (f := fun p : R3 => p 0) (g := fun _ => (0 : ℝ)) (by fun_prop)
              continuous_const).mem_nhds h))
          (image_subset_iff.2 fun p hp => (he.mem_iff p).2 hp))) hbU.2
      · exact h
      · have hn : Uᶜ ∈ 𝓝 (e v) := mem_of_superset (he.isLocalDiffeomorph.isOpenMap.image_mem_nhds
            ((isOpen_lt (f := fun _ : R3 => (0 : ℝ)) (g := fun p => p 0) continuous_const
              (by fun_prop)).mem_nhds h))
          (image_subset_iff.2 fun p (hp : 0 < p 0) hpU => by
            linarith [(he.mem_iff p).1 hpU])
        exact absurd hbU.1 (by rwa [← mem_interior_iff_mem_nhds, interior_compl] at hn)
    obtain ⟨G, hG, hG0⟩ := ht v hv hv0
    obtain ⟨H, hH, hHe⟩ := he.exists_isSideMove hG
    exact ⟨H, hH, by rw [hHe, hG0]⟩
  · rintro a b c - - - ⟨h, hh, rfl⟩ ⟨k, hk, rfl⟩
    exact ⟨h.trans k, hh.trans hk, rfl⟩
  · rintro a b - - ⟨h, hh, rfl⟩
    exact ⟨h.symm, hh.symm, h.symm_apply_apply a⟩

omit [T2Space M] [IsManifold (𝓡 3) ∞ M] in
/-- The change between two copies of space with one centre, near the centre. -/
theorem exists_transition {e₁ e₂ : R3 → M} (h₁ : IsHalfEmbedding U e₁)
    (h₂ : IsHalfEmbedding U e₂) (h0 : e₁ 0 = e₂ 0) :
    ∃ (f : R3 → R3) (O : Set R3), IsOpen O ∧ (0 : R3) ∈ O ∧ ContDiffOn ℝ ∞ f O ∧ f 0 = 0 ∧
      (∀ q ∈ O, e₁ (f q) = e₂ q) ∧
      (∀ q ∈ O, (f q 0 < 0 ↔ q 0 < 0) ∧ (q 0 = 0 → f q 0 = 0)) ∧
      LinearMap.det (fderiv ℝ f 0).toLinearMap ≠ 0 := by
  set P := h₁.isLocalDiffeomorph.toPartialDiffeomorphOfInjective h₁.injective
  set f : R3 → R3 := fun q => invFun e₁ (e₂ q)
  set O := e₂ ⁻¹' range e₁
  have hc₂ := h₂.isLocalDiffeomorph.contMDiff.continuous
  have hO : IsOpen O := h₁.isLocalDiffeomorph.isOpen_range.preimage hc₂
  have h0O : (0 : R3) ∈ O := ⟨0, h0⟩
  have hinv : ContMDiffOn (𝓡 3) (𝓡 3) ∞ (invFun e₁) (range e₁) := P.contMDiffOn_invFun
  have hf : ContDiffOn ℝ ∞ f O := contMDiffOn_iff_contDiffOn.1
    (hinv.comp h₂.isLocalDiffeomorph.contMDiff.contMDiffOn fun q hq => hq)
  have hef : ∀ q ∈ O, e₁ (f q) = e₂ q := fun q hq => invFun_eq hq
  have hneg : ∀ q ∈ O, f q 0 < 0 ↔ q 0 < 0 := fun q hq => by
    rw [← h₁.mem_iff, hef q hq, h₂.mem_iff]
  have hf0 : f 0 = 0 := by
    show invFun e₁ (e₂ 0) = 0
    rw [← h0, leftInverse_invFun h₁.injective]
  refine ⟨f, O, hO, h0O, hf, hf0, hef, fun q hq => ⟨hneg q hq, fun hq0 => ?_⟩, fun hdet => ?_⟩
  · have hge : 0 ≤ f q 0 := not_lt.1 fun h => by linarith [(hneg q hq).1 h]
    refine le_antisymm ?_ hge
    have hc : Continuous fun t : ℝ => q - t • (EuclideanSpace.single 0 1 : R3) := by fun_prop
    have ht : Tendsto (fun t : ℝ => f (q - t • EuclideanSpace.single 0 1) 0) (𝓝[>] 0)
        (𝓝 (f q 0)) :=
      ((EuclideanSpace.proj 0 : R3 →L[ℝ] ℝ).continuous.continuousAt.tendsto.comp
        ((hf.continuousOn.continuousAt (hO.mem_nhds hq)).tendsto.comp
          (hc.tendsto' 0 q (by simp)))).mono_left nhdsWithin_le_nhds
    refine le_of_tendsto ht ?_
    filter_upwards [self_mem_nhdsWithin, ((hc.tendsto' 0 q (by simp)).eventually_mem
      (hO.mem_nhds hq)).filter_mono nhdsWithin_le_nhds] with t (ht : 0 < t) htO
    exact ((hneg _ htO).2 (by simpa [hq0] using ht)).le
  · have hd : DifferentiableAt ℝ f 0 :=
      (hf.contDiffAt (hO.mem_nhds h0O)).differentiableAt (by simp)
    have hev : (fun q => e₁ (f q)) =ᶠ[𝓝 0] e₂ := eventually_of_mem (hO.mem_nhds h0O) hef
    have h3 : mfderiv (𝓡 3) (𝓡 3) e₂ 0 =
        (mfderiv (𝓡 3) (𝓡 3) e₁ (f 0)).comp (mfderiv (𝓡 3) (𝓡 3) f 0) := by
      rw [← hev.mfderiv_eq]
      exact mfderiv_comp (0 : R3) (h₁.isLocalDiffeomorph.contMDiff.mdifferentiableAt (by simp))
        (mdifferentiableAt_iff_differentiableAt.2 hd)
    have hinj : Injective (fderiv ℝ f 0) := fun v w hvw => by
      refine (bijective_differential (h₂.isLocalDiffeomorph 0) (by simp)).1 ?_
      show mfderiv (𝓡 3) (𝓡 3) e₂ 0 v = mfderiv (𝓡 3) (𝓡 3) e₂ 0 w
      rw [h3, mfderiv_eq_fderiv]
      exact congrArg (mfderiv (𝓡 3) (𝓡 3) e₁ (f 0)) hvw
    exact (LinearEquiv.ofInjectiveEndo (fderiv ℝ f 0).toLinearMap hinj).isUnit_det'.ne_zero hdet

omit [IsManifold (𝓡 3) ∞ M] in
/-- Two copies of space with one centre and one sense agree on a ball after a side move. -/
theorem exists_isSideMove_ball {e₁ e₂ : R3 → M} (h₁ : IsHalfEmbedding U e₁)
    (h₂ : IsHalfEmbedding U e₂) {f : R3 → R3} {O : Set R3} (hO : IsOpen O) (h0O : (0 : R3) ∈ O)
    (hf : ContDiffOn ℝ ∞ f O) (hf0 : f 0 = 0) (hef : ∀ q ∈ O, e₁ (f q) = e₂ q)
    (hside : ∀ q ∈ O, (f q 0 < 0 ↔ q 0 < 0) ∧ (q 0 = 0 → f q 0 = 0))
    (hdet : 0 < LinearMap.det (fderiv ℝ f 0).toLinearMap) (R : ℝ) :
    ∃ H : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M, IsSideMove U H ∧
      ∀ x ∈ closedBall (0 : R3) R, H (e₂ x) = e₁ x := by
  set R' := max R 1
  have hR' : 0 < R' := lt_of_lt_of_le one_pos (le_max_right _ _)
  obtain ⟨ρ, hρ, hρO⟩ := Metric.isOpen_iff.1 hO 0 h0O
  obtain ⟨δ, ⟨⟨G, hG, hGf⟩, hδ0 : 0 < δ⟩, hδ : δ < ρ / R'⟩ :=
    (((exists_isHalfDiffeotopic_germ hO h0O hf hf0 hside hdet hR').and self_mem_nhdsWithin).and
      (mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (show 0 < ρ / R' by positivity)))).exists
  have hlin : δ • ContinuousLinearMap.id ℝ R3 ∈ halfExtendable := by
    refine mem_halfExtendable_of_det_pos hδ0 (fun q => by simp) ?_
    rw [show (δ • ContinuousLinearMap.id ℝ R3).toLinearMap = δ • LinearMap.id from rfl,
      LinearMap.det_smul, LinearMap.det_id, mul_one]
    exact pow_pos hδ0 _
  obtain ⟨L, hL, hLe⟩ := hlin R'
  obtain ⟨A, hA, hAe⟩ := h₂.exists_isSideMove hL
  obtain ⟨B, hB, hBe⟩ := h₁.exists_isSideMove hG
  refine ⟨A.trans B.symm, hA.trans hB.symm, fun x hx => ?_⟩
  have hx' : x ∈ closedBall (0 : R3) R' := closedBall_subset_closedBall (le_max_left _ _) hx
  have hδx : δ • x ∈ O := hρO (mem_ball_zero_iff.2 (by
    rw [norm_smul, Real.norm_of_nonneg hδ0.le]
    exact (mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.1 hx') hδ0.le).trans_lt
      ((lt_div_iff₀ hR').1 hδ)))
  rw [Diffeomorph.coe_trans, comp_apply, hAe, hLe x hx', smul_apply,
    ContinuousLinearMap.id_apply, ← hef _ hδx, ← hGf x hx', ← hBe, B.symm_apply_apply]

end HandleCalculus.Bends

end
