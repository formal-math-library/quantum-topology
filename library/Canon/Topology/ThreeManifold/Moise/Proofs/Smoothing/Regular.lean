import Canon.Topology.ThreeManifold.Moise.Proofs.Smoothing.Weights
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-!
# Maps smooth and regular on each closed tetrahedron

A map to space is regular at a point when on each closed tetrahedron at the point it is, near it, a
smooth function of the weights with differential injective on the directions of the tetrahedron.
Two regular charts have smooth change of coordinates at the points of the open tetrahedra, and at
any point where one is a smooth function of the other.

## Main definitions

* `Manifold3.Weights.IsRegularAt`

## Main results

* `Manifold3.Weights.fderiv_eq_of_eventuallyEq`: two models agree on the directions of a face.
* `Manifold3.Weights.contDiffAt_trans_of_tetrahedron`
* `Manifold3.Weights.contDiffAt_trans_of_comp`
-/

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace Manifold3.Weights

variable {M : Type*} [TopologicalSpace M] {V : Type*} (W : Weights M V)

/-- On each closed tetrahedron at `p` the map is near `p` a smooth function of the weights with
differential injective on the directions of the tetrahedron. -/
def IsRegularAt (g : M → EuclideanSpace ℝ (Fin 3)) (p : M) : Prop :=
  ∀ t ∈ W.faces, t.card = 4 → W.carrier p ⊆ t →
    ∃ G : (t → ℝ) → EuclideanSpace ℝ (Fin 3), (∀ᶠ x in 𝓝 (W.wt t p), ContDiffAt ℝ ∞ G x) ∧
      (∀ d : t → ℝ, ∑ u, d u = 0 → fderiv ℝ G (W.wt t p) d = 0 → d = 0) ∧
      ∀ᶠ q in 𝓝[W.closedFace t] p, g q = G (W.wt t q)

variable {W} {g : M → EuclideanSpace ℝ (Fin 3)} {p : M} {s t : Finset V}

theorem IsRegularAt.congr (h : W.IsRegularAt g p) {g' : M → EuclideanSpace ℝ (Fin 3)}
    (he : g' =ᶠ[𝓝 p] g) : W.IsRegularAt g' p := fun t ht hc hp => by
  obtain ⟨G, hG, hinj, heq⟩ := h t ht hc hp
  exact ⟨G, hG, hinj, ((he.filter_mono nhdsWithin_le_nhds).and heq).mono fun q hq =>
    hq.1.trans hq.2⟩

/-- A map which on every tetrahedron is one and the same smooth function of the weights with
injective differential is regular. -/
theorem isRegularAt_of_formula
    (h : ∀ t ∈ W.faces, t.card = 4 → W.carrier p ⊆ t →
      ∃ G : (t → ℝ) → EuclideanSpace ℝ (Fin 3), ContDiff ℝ ∞ G ∧
        (∀ d : t → ℝ, ∑ u, d u = 0 → fderiv ℝ G (W.wt t p) d = 0 → d = 0) ∧
        ∀ q ∈ W.closedFace t, g q = G (W.wt t q)) : W.IsRegularAt g p := fun t ht hc hp => by
  obtain ⟨G, hG, hinj, heq⟩ := h t ht hc hp
  exact ⟨G, Eventually.of_forall fun _ => hG.contDiffAt, hinj,
    eventually_nhdsWithin_of_forall heq⟩

section Directions

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Two functions of the weights which agree along a face near a point have the same differential
there on the directions of the face. -/
theorem fderiv_eq_of_eventuallyEq (ht : t ∈ W.faces) (hs : s ⊆ t) (hps : W.carrier p ⊆ s)
    {G G' : (t → ℝ) → F} (hG : DifferentiableAt ℝ G (W.wt t p))
    (hG' : DifferentiableAt ℝ G' (W.wt t p))
    (he : ∀ᶠ q in 𝓝[W.closedFace s] p, G (W.wt t q) = G' (W.wt t q)) {d : t → ℝ}
    (hd : ∑ u, d u = 0) (hds : ∀ u : t, (u : V) ∉ s → d u = 0) :
    fderiv ℝ G (W.wt t p) d = fderiv ℝ G' (W.wt t p) d := by
  classical
  set b := W.wt t p
  set D := fderiv ℝ G b - fderiv ℝ G' b
  -- the directions towards the vertices of the face
  have hvert : ∀ u : t, (u : V) ∈ s → D (Pi.single u 1 - b) = 0 := by
    intro u hus
    set e : t → ℝ := Pi.single u 1 - b
    have hcurve : ∀ τ ∈ Icc (0 : ℝ) 1, ∃ q ∈ W.closedFace s, W.wt t q = b + τ • e := by
      intro τ hτ
      let w : V → ℝ := fun k => (1 - τ) * W.weight k p + if k = u then τ else 0
      obtain ⟨q, hq⟩ := W.exists_point s (W.mono t ht s hs ⟨u, hus⟩) w
        (fun k _ => add_nonneg (mul_nonneg (sub_nonneg.2 hτ.2) (W.weight_nonneg k p)) (by
          split_ifs
          exacts [hτ.1, le_rfl]))
        (by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, sum_eq_one hps, Finset.sum_ite_eq' s,
            if_pos hus]
          ring)
      refine ⟨q, fun k hk => ?_, funext fun k => ?_⟩
      · by_contra hks
        have h := W.mem_carrier.1 hk
        rw [hq k, indicator_of_notMem (fun h => hks (Finset.mem_coe.1 h))] at h
        exact lt_irrefl _ h
      · show W.weight k q = b k + τ * ((Pi.single u 1 : t → ℝ) k - b k)
        by_cases hks : (k : V) ∈ s
        · rw [hq k, indicator_of_mem (Finset.mem_coe.2 hks)]
          by_cases hku : k = u
          · subst hku
            simp [w, b, wt]
            ring
          · have : (k : V) ≠ u := fun h => hku (Subtype.ext h)
            simp [w, b, wt, this, hku]
            ring
        · have hku : k ≠ u := fun h => hks (h ▸ hus)
          rw [hq k, indicator_of_notMem (fun h => hks (Finset.mem_coe.1 h)),
            Pi.single_eq_of_ne hku, show b k = 0 from weight_eq_zero fun h => hks (hps h)]
          ring
    have : Nonempty M := ⟨p⟩
    choose! c hcs hc using hcurve
    have hI : ∀ᶠ τ in 𝓝[Icc (0 : ℝ) 1] (0 : ℝ), c τ ∈ W.closedFace t :=
      eventually_nhdsWithin_of_forall fun τ hτ => (hcs τ hτ).trans hs
    have hwt : Tendsto (fun τ => W.wt t (c τ)) (𝓝[Icc (0 : ℝ) 1] 0) (𝓝 b) := by
      refine Tendsto.congr' (eventually_nhdsWithin_of_forall fun τ hτ => (hc τ hτ).symm) ?_
      have : Tendsto (fun τ : ℝ => b + τ • e) (𝓝 0) (𝓝 (b + (0 : ℝ) • e)) :=
        ((continuous_const.add (continuous_id.smul continuous_const))).tendsto 0
      simpa using this.mono_left nhdsWithin_le_nhds
    have hct : Tendsto c (𝓝[Icc (0 : ℝ) 1] 0) (𝓝[W.closedFace s] p) :=
      tendsto_nhdsWithin_iff.2 ⟨(tendsto_of_wt ht (hps.trans hs) hI hwt).mono_right
        nhdsWithin_le_nhds, eventually_nhdsWithin_of_forall hcs⟩
    have hline : HasDerivWithinAt (fun τ : ℝ => b + τ • e) e (Icc 0 1) 0 := by
      simpa using ((hasDerivWithinAt_id (0 : ℝ) (Icc 0 1)).smul_const e).const_add b
    have h1 := hG.hasFDerivAt.comp_hasDerivWithinAt_of_eq (0 : ℝ) hline (by simp [b])
    have h2 := hG'.hasFDerivAt.comp_hasDerivWithinAt_of_eq (0 : ℝ) hline (by simp [b])
    have heq : (G' ∘ fun τ : ℝ => b + τ • e) =ᶠ[𝓝[Icc (0 : ℝ) 1] 0]
        G ∘ fun τ : ℝ => b + τ • e := by
      filter_upwards [hct.eventually he, self_mem_nhdsWithin] with τ hτ hτI
      simp only [Function.comp_apply, ← hc τ hτI, hτ]
    have := (uniqueDiffOn_Icc_zero_one 0 (left_mem_Icc.2 zero_le_one)).eq_deriv _ h1
      (h2.congr_of_eventuallyEq heq.symm (by simpa [b] using he.self_of_nhdsWithin hps))
    show (fderiv ℝ G b - fderiv ℝ G' b) e = 0
    exact sub_eq_zero.2 this
  have hdec : d = ∑ u, d u • (Pi.single u 1 - b) := by
    simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hd, zero_smul, sub_zero]
    exact (pi_eq_sum_univ' d).trans (by simp)
  refine sub_eq_zero.1 ?_
  show D d = 0
  rw [hdec, map_sum]
  refine Finset.sum_eq_zero fun u _ => ?_
  rw [map_smul]
  by_cases hu : (u : V) ∈ s
  · rw [hvert u hu, smul_zero]
  · rw [hds u hu, zero_smul]

end Directions

/-- Where the differential is injective on the directions of the tetrahedron, a smooth function of
its weights has a smooth left inverse on the weights adding up to one. -/
theorem exists_leftInverse_model (ht : t.card = 4) {G : (t → ℝ) → EuclideanSpace ℝ (Fin 3)}
    {b : t → ℝ} (hb : ∑ u, b u = 1) (hG : ContDiffAt ℝ ∞ G b)
    (hinj : ∀ d : t → ℝ, ∑ u, d u = 0 → fderiv ℝ G b d = 0 → d = 0) :
    (∀ y, ∃ d : t → ℝ, ∑ u, d u = 0 ∧ fderiv ℝ G b d = y) ∧
      ∃ Γ : EuclideanSpace ℝ (Fin 3) → (t → ℝ), ContDiffAt ℝ ∞ Γ (G b) ∧
        ∀ᶠ w in 𝓝 b, ∑ u, w u = 1 → Γ (G w) = w := by
  let σ : (t → ℝ) →L[ℝ] ℝ := ∑ u, ContinuousLinearMap.proj u
  have hσ : ∀ w, σ w = ∑ u, w u := fun w => by simp [σ]
  let H : (t → ℝ) → EuclideanSpace ℝ (Fin 3) × ℝ := fun w => (G w, σ w)
  let L : (t → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 3) × ℝ := (fderiv ℝ G b).prod σ
  have hL : Function.Injective L := by
    refine (injective_iff_map_eq_zero L).2 fun d hd => ?_
    obtain ⟨h1, h2⟩ := Prod.mk.inj hd
    exact hinj d ((hσ d).symm.trans h2) h1
  have hdim : Module.finrank ℝ (t → ℝ) = Module.finrank ℝ (EuclideanSpace ℝ (Fin 3) × ℝ) := by
    simp [ht]
  let L' : (t → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin 3) × ℝ :=
    (LinearEquiv.ofInjectiveOfFinrankEq L.toLinearMap hL hdim).toContinuousLinearEquiv
  have hH : ContDiffAt ℝ ∞ H b := hG.prodMk σ.contDiff.contDiffAt
  have hH' : HasFDerivAt H (L' : (t → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 3) × ℝ) b := by
    have : (L' : (t → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 3) × ℝ) = L :=
      ContinuousLinearMap.ext fun _ => rfl
    rw [this]
    exact (hG.differentiableAt (by simp)).hasFDerivAt.prodMk σ.hasFDerivAt
  refine ⟨fun y => ⟨L'.symm (y, 0), ?_⟩, fun y => (hH.localInverse hH' (by simp)) (y, 1), ?_, ?_⟩
  · obtain ⟨h1, h2⟩ := Prod.mk.inj (L'.apply_symm_apply (y, 0))
    exact ⟨(hσ _).symm.trans h2, h1⟩
  · have h : ContDiffAt ℝ ∞ (hH.localInverse hH' (by simp)) (G b, 1) := by
      have := hH.to_localInverse hH' (by simp)
      simpa only [H, hσ, hb] using this
    exact h.comp (G b) (contDiffAt_id.prodMk contDiffAt_const)
  · filter_upwards [(hH.hasStrictFDerivAt' hH' (by simp)).eventually_left_inverse] with w hw hw1
    have : hH.localInverse hH' (by simp) (H w) = w := hw
    simpa only [H, hσ, hw1] using this

variable {φ ψ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3))}

/-- Two regular charts have smooth change of coordinates at a point of an open tetrahedron. -/
theorem contDiffAt_trans_of_tetrahedron (P : VertexMaps W) (hpφ : p ∈ φ.source)
    (hc : (W.carrier p).card = 4) (hφ : W.IsRegularAt φ p) (hψ : W.IsRegularAt ψ p) :
    ContDiffAt ℝ ∞ (ψ ∘ φ.symm) (φ p) := by
  set t := W.carrier p
  have hnhds : W.closedFace t ∈ 𝓝 p := by
    refine mem_of_superset (openStar_carrier_mem_nhds (W := W) p) fun q hq => ?_
    exact (Finset.eq_of_subset_of_card_le hq
      ((P.card_le_four (W.carrier_mem q)).trans hc.ge)).ge
  obtain ⟨G, hGev, hinj, he⟩ := hφ t (W.carrier_mem p) hc subset_rfl
  obtain ⟨G', hGev', -, he'⟩ := hψ t (W.carrier_mem p) hc subset_rfl
  have hG := hGev.self_of_nhds
  have hG' := hGev'.self_of_nhds
  rw [nhdsWithin_eq_nhds.2 hnhds] at he he'
  have hpt : p ∈ W.closedFace t := mem_closedFace.2 subset_rfl
  obtain ⟨-, Γ, hΓ, hΓG⟩ := exists_leftInverse_model hc (sum_wt hpt) hG hinj
  have hp0 : G (W.wt t p) = φ p := he.self_of_nhds.symm
  have hΓp : Γ (φ p) = W.wt t p := hp0 ▸ hΓG.self_of_nhds (sum_wt hpt)
  refine ((hΓp.symm ▸ hG').comp (φ p) (hp0 ▸ hΓ)).congr_of_eventuallyEq ?_
  have hall : ∀ᶠ q in 𝓝 p, ψ q = G' (Γ (φ q)) := by
    filter_upwards [he, he', ((continuous_wt t).tendsto p).eventually hΓG, hnhds]
      with q h1 h2 h3 h4
    rw [h2, h1, h3 (sum_wt h4)]
  have hsymm : Tendsto φ.symm (𝓝 (φ p)) (𝓝 p) := by
    simpa [φ.left_inv hpφ] using (φ.continuousAt_symm (φ.map_source hpφ)).tendsto
  filter_upwards [hsymm.eventually hall, φ.open_target.mem_nhds (φ.map_source hpφ)] with y hy hyt
  simp only [Function.comp_apply, hy, φ.right_inv hyt]

/-- When a regular chart is a smooth function of another near a point, both changes of
coordinates are smooth there. -/
theorem contDiffAt_trans_of_comp [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] (P : VertexMaps W)
    (hpφ : p ∈ φ.source) (hpψ : p ∈ ψ.source)
    (hφ : W.IsRegularAt φ p) (hψ : W.IsRegularAt ψ p)
    {T : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} (hT : ContDiffAt ℝ ∞ T (φ p))
    (hTe : ∀ᶠ q in 𝓝 p, ψ q = T (φ q)) :
    ContDiffAt ℝ ∞ (ψ ∘ φ.symm) (φ p) ∧ ContDiffAt ℝ ∞ (φ ∘ ψ.symm) (ψ p) := by
  have hsymm : ∀ χ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3)), p ∈ χ.source →
      Tendsto χ.symm (𝓝 (χ p)) (𝓝 p) := fun χ h =>
    by simpa [χ.left_inv h] using (χ.continuousAt_symm (χ.map_source h)).tendsto
  refine ⟨hT.congr_of_eventuallyEq ?_, ?_⟩
  · filter_upwards [(hsymm φ hpφ).eventually hTe, φ.open_target.mem_nhds (φ.map_source hpφ)]
      with y hy hyt
    simp only [Function.comp_apply, hy, φ.right_inv hyt]
  obtain ⟨t, htf, hpt, htc⟩ := P.exists_tetrahedron (W.carrier_mem p)
  obtain ⟨G, hGev, hinj, he⟩ := hφ t htf htc hpt
  obtain ⟨G', hGev', hinj', he'⟩ := hψ t htf htc hpt
  have hG := hGev.self_of_nhds
  have hG' := hGev'.self_of_nhds
  have hp0 : G (W.wt t p) = φ p := (he.self_of_nhdsWithin hpt).symm
  set A := fderiv ℝ T (φ p)
  have hcomp : HasFDerivAt (T ∘ G) (A.comp (fderiv ℝ G (W.wt t p))) (W.wt t p) :=
    ((hp0.symm ▸ hT.differentiableAt (by simp) :
      DifferentiableAt ℝ T (G (W.wt t p))).hasFDerivAt.comp _
        (hG.differentiableAt (by simp)).hasFDerivAt).congr_fderiv (by rw [hp0])
  have hA : Function.Injective A := by
    refine (injective_iff_map_eq_zero A).2 fun y hy => ?_
    obtain ⟨d, hd, rfl⟩ := (exists_leftInverse_model htc (sum_wt hpt) hG hinj).1 y
    suffices d = 0 by simp [this]
    refine hinj' d hd ?_
    rw [fderiv_eq_of_eventuallyEq htf subset_rfl hpt (hG'.differentiableAt (by simp))
      hcomp.differentiableAt ?_ hd fun u hu => absurd u.2 hu, hcomp.fderiv]
    · exact hy
    · filter_upwards [he, he', nhdsWithin_le_nhds hTe] with q h1 h2 h3
      simp only [Function.comp_apply, ← h1, ← h2, h3]
  let A' := (LinearEquiv.ofInjectiveOfFinrankEq A.toLinearMap hA rfl).toContinuousLinearEquiv
  have hTA : HasFDerivAt T (A' : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) (φ p) :=
    (hT.differentiableAt (by simp)).hasFDerivAt.congr_fderiv
      (ContinuousLinearMap.ext fun _ => rfl)
  have hψp : T (φ p) = ψ p := hTe.self_of_nhds.symm
  refine ((hψp ▸ hT.to_localInverse hTA (by simp))).congr_of_eventuallyEq ?_
  have hleft := (hT.hasStrictFDerivAt' hTA (by simp)).eventually_left_inverse
  have hall : ∀ᶠ q in 𝓝 p, hT.localInverse hTA (by simp) (ψ q) = φ q := by
    filter_upwards [hTe, (φ.continuousAt hpφ).eventually hleft] with q h1 h2
    rw [h1]
    exact h2
  filter_upwards [(hsymm ψ hpψ).eventually hall, ψ.open_target.mem_nhds (ψ.map_source hpψ)]
    with y hy hyt
  simp only [Function.comp_apply]
  rw [← hy, ψ.right_inv hyt]

end Manifold3.Weights
