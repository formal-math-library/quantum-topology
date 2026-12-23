import Canon.Other.Proofs.Lemmas.Manifold.Meridian.Chart
import Canon.Other.Proofs.Lemmas.Skein.RibbonLinking.Placement
import Canon.Other.Proofs.Manifold.RibbonGraphCover
import Canon.Other.Proofs.TQFT.Bordism

/-!
# Meridians in a piece of a glued graph

Where a graph is the image of a graph in a piece, with the same coupons and strand data, a
meridian of one of its strands about a point of that piece is homologous in the complement to
the image of a meridian of a strand of the piece with the same colour.

## Main results

* `Canon.IsMeridianLoop.exists_lift`
-/

noncomputable section

open Set Filter Function Topology
open scoped Manifold ContDiff

namespace Canon

universe u v

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}
  {M : Type} [TopologicalSpace M]
  [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin 2)) (EuclideanHalfSpace 1)) M]
  [IsManifold (collarModel 2) ∞ M]
  {N : Type} [TopologicalSpace N]
  [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin 2)) (EuclideanHalfSpace 1)) N]
  [IsManifold (collarModel 2) ∞ N]

private lemma curve_smooth (G : EmbeddedRibbonGraph κ Coupon (collarModel 2) M) (e : G.Strand) :
    ContMDiffOn 𝓘(ℝ) (collarModel 2) ∞ (G.curve e) (G.domain e) := by
  rcases e with i | i
  · exact ((Bundle.contMDiff_proj (n := ∞) (IB := collarModel 2) (TangentSpace _)).comp
      (G.isFramedLinkBand.smooth i)).contMDiffOn
  · exact (Bundle.contMDiff_proj (n := ∞) (IB := collarModel 2) (TangentSpace _)).comp_contMDiffOn
      (G.smooth_edge i)

private lemma velocity_ne_zero (G : EmbeddedRibbonGraph κ Coupon (collarModel 2) M) {e : G.Strand}
    {t : ℝ} (ht : t ∈ G.domain e) : G.velocity e t ≠ 0 := by
  rcases e with i | i
  · have h := (G.isFramedLinkBand.independent i t).ne_zero 0
    show mfderivWithin 𝓘(ℝ) (collarModel 2) _ univ t (1 : ℝ) ≠ 0
    rw [mfderivWithin_univ]
    exact h
  · exact (G.independent_edge i t ht).ne_zero 0

/-- A meridian of a strand of `H` about a point off the closed set `C` is homologous to the image
under `j` of a meridian of a strand of `G` of the same colour, if off `C` the map `j` is an
orientation-preserving local diffeomorphism onto and `H` has there the data of `G`. -/
theorem IsMeridianLoop.exists_lift {oM : ManifoldOrientation (collarModel 2) M}
    {oN : ManifoldOrientation (collarModel 2) N}
    {G : EmbeddedRibbonGraph κ Coupon (collarModel 2) M}
    {H : EmbeddedRibbonGraph κ Coupon (collarModel 2) N} {j : M → N} {C : Set N}
    (hC : IsClosed C) (hi : Injective j) (hjC : Cᶜ ⊆ range j)
    (hl : ∀ x, j x ∉ C → IsLocalDiffeomorphAt (collarModel 2) (collarModel 2) ∞ j x)
    (ho : ∀ x, j x ∉ C → PreservesOrientationAt oM oN j x)
    (hK : ∀ x, j x ∈ H.image ↔ x ∈ G.image)
    (hfree : ∀ i b e, G.endpoint (i, b) = Sum.inr e →
      (G.edge i ((b : ℕ) : ℝ)).proj ∈ (collarModel 2).boundary M)
    (hcp : ∀ c, ∀ p ∈ Icc (0 : ℝ × ℝ) 1, ∃ c', ∃ p' ∈ Icc (0 : ℝ × ℝ) 1,
      j (G.coupon c p) = H.coupon c' p')
    (hs : ∀ q ∈ H.strandsAlong (collarModel 2) id univ, q.2.1.proj ∉ C →
      q ∈ G.strandsAlong (collarModel 2) j univ)
    {e : H.Strand} {φ : EuclideanSpace ℝ (Fin 3) → N} {s : ℝ → ℝ}
    (hφ : ∀ x, IsLocalDiffeomorphAt (𝓡 3) (collarModel 2) ∞ φ x) (hinj : Injective φ)
    (hor : IsOrientationPreserving (standardOrientation 3) oN φ)
    (haxis : ∀ x, φ x ∈ H.image ↔ x 0 = 0 ∧ x 1 = 0) (hsm : StrictMono s) (hsc : Continuous s)
    (hsa : ∀ z, s z ∈ H.domain e ∧ φ !₂[0, 0, z] = H.curve e (s z))
    {z₀ : ℝ} (hz₀ : φ !₂[0, 0, z₀] ∉ C) {γ : C(Circle, ↥H.imageᶜ)}
    (hw : ∀ w : Circle, (γ w : N) = φ !₂[(w : ℂ).re, (w : ℂ).im, 0])
    (f : C(↥G.imageᶜ, ↥H.imageᶜ)) (hf : ∀ p, (f p : N) = j p.1) :
    ∃ (e₁ : G.Strand) (γ₁ : C(Circle, ↥G.imageᶜ)), G.strandColour e₁ = H.strandColour e ∧
      IsMeridianLoop oM G.image (G.curve e₁) (G.domain e₁) γ₁ ∧
      loopHomologyClass (f.comp γ₁) = loopHomologyClass γ := by
  classical
  set p := φ !₂[0, 0, z₀] with hp
  set t₀ := s z₀
  have ht₀ : t₀ ∈ H.domain e := (hsa z₀).1
  have hpt : p = H.curve e t₀ := (hsa z₀).2
  -- the parameter is inner, so the point is off the coupons and off the boundary
  have hdom : H.domain e ∈ 𝓝 t₀ := by
    obtain i | i := e
    · exact univ_mem
    · exact mem_of_superset
        (Icc_mem_nhds (hsm (by linarith) : s (z₀ - 1) < t₀) (hsm (by linarith) : t₀ < s (z₀ + 1)))
        (Icc_subset_Icc (hsa (z₀ - 1)).1.1 (hsa (z₀ + 1)).1.2)
  have hcoupon : ∀ c, p ∉ H.coupon c '' Icc (0 : ℝ × ℝ) 1 := fun c => by
    rw [hpt]
    obtain i | i := e
    · exact H.loop_notMem_coupon i _ c
    · exact H.edge_notMem_coupon i _ ((interior_Icc (a := (0 : ℝ)) (b := 1)).subset
        (mem_interior_iff_mem_nhds.2 hdom)) c
  obtain ⟨x₀, hx₀⟩ := hjC hz₀
  have : Nonempty M := ⟨x₀⟩
  obtain ⟨e₁, u₀, hu₀, -, hq⟩ := hs _ ⟨e, t₀, ht₀, mem_univ _, rfl⟩ (hpt ▸ hz₀)
  have hcol : G.strandColour e₁ = H.strandColour e := (congrArg Prod.fst hq).symm
  have hpu : p = j (G.curve e₁ u₀) := hpt.trans (congrArg (fun q => q.2.1.proj) hq)
  have hu₀C : j (G.curve e₁ u₀) ∉ C := hpu ▸ hz₀
  have hint : ¬(collarModel 2).IsBoundaryPoint (G.curve e₁ u₀) := fun hb => by
    have h1 := ((hl _ hu₀C).isBoundaryPoint_iff (by simp)).1 hb
    rw [← hpu, hp, ← (hφ _).isBoundaryPoint_iff (by simp)] at h1
    exact (ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint _).1
      BoundarylessManifold.isInteriorPoint h1
  have hdom₁ : G.domain e₁ ∈ 𝓝 u₀ := by
    obtain i | i := e₁
    · exact univ_mem
    have hend : ∀ b : Fin 2, u₀ ≠ ((b : ℕ) : ℝ) := fun b hb => by
      rcases h : G.endpoint (i, b) with ⟨c, q⟩ | k
      · obtain ⟨c', p', hp', h'⟩ := hcp c _ ((G.label c).portPoint_mem q)
        refine hcoupon c' ⟨p', hp', ?_⟩
        rw [← h', ← (G.attached i b c q h).2.2.1, hpu, hb]
        rfl
      · exact hint (by rw [hb]; exact hfree i b k h)
    exact Icc_mem_nhds (lt_of_le_of_ne hu₀.1 (by simpa using (hend 0).symm))
      (lt_of_le_of_ne hu₀.2 (by simpa using hend 1))
  -- heights along the axis
  set inv : N → E3 := invFun φ
  have hinvl : ∀ x, inv (φ x) = x := leftInverse_invFun hinj
  have hrange : ∀ x, range φ ∈ 𝓝 (φ x) ∧ ContMDiffAt (collarModel 2) (𝓡 3) ∞ inv (φ x) ∧
      IsLocalDiffeomorphAt (collarModel 2) (𝓡 3) ∞ inv (φ x) := fun x => by
    have hN : (hφ x).localInverse.source ∈ 𝓝 (φ x) :=
      (hφ x).localInverse.open_source.mem_nhds (hφ x).localInverse_mem_source
    have he : inv =ᶠ[𝓝 (φ x)] (hφ x).localInverse := by
      filter_upwards [hN] with y hy
      exact (congrArg inv ((hφ x).localInverse_right_inv hy).symm).trans (hinvl _)
    exact ⟨mem_of_superset hN fun y hy => ⟨_, (hφ x).localInverse_right_inv hy⟩,
      (hφ x).localInverse_contMDiffAt.congr_of_eventuallyEq he,
      (hφ x).localInverse_isLocalDiffeomorphAt.congr_of_eventuallyEq he⟩
  have hpj : ∀ {y : N}, y ∈ range φ → y ∈ H.image → φ !₂[0, 0, inv y 2] = y := by
    rintro _ ⟨x, rfl⟩ hy
    obtain ⟨h0, h1⟩ := (haxis x).1 hy
    rw [hinvl]
    congr 1
    ext k; fin_cases k <;> simp [h0, h1]
  have hder : ∀ (c : ℝ → N) (u : ℝ), c u = p → ContMDiffAt 𝓘(ℝ) (collarModel 2) ∞ c u →
      ContDiffAt ℝ ∞ (inv ∘ c) u ∧ HasDerivAt (inv ∘ c)
        (differential (collarModel 2) (𝓡 3) inv p (mfderiv 𝓘(ℝ) (collarModel 2) c u (1 : ℝ)))
        u := by
    intro c u hcu hc
    have h1 : ContMDiffAt (collarModel 2) (𝓡 3) ∞ inv (c u) := by
      rw [hcu, hp]; exact (hrange _).2.1
    have h2 : ContMDiffAt 𝓘(ℝ) (𝓡 3) ∞ (inv ∘ c) u := h1.comp u hc
    refine ⟨contMDiffAt_iff_contDiffAt.1 h2, ?_⟩
    have h3 : mfderiv 𝓘(ℝ) (𝓡 3) (inv ∘ c) u =
        (mfderiv (collarModel 2) (𝓡 3) inv (c u)).comp (mfderiv 𝓘(ℝ) (collarModel 2) c u) :=
      mfderiv_comp u (h1.mdifferentiableAt (by simp)) (hc.mdifferentiableAt (by simp))
    rw [hcu, mfderiv_eq_fderiv] at h3
    have h4 := (contMDiffAt_iff_contDiffAt.1 h2).differentiableAt (by simp) |>.hasFDerivAt
    exact (h3 ▸ h4).hasDerivAt
  -- along the strand of `H`
  have hcH : ContMDiffAt 𝓘(ℝ) (collarModel 2) ∞ (H.curve e) t₀ :=
    (curve_smooth H e).contMDiffAt hdom
  let d : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1) →L[ℝ] E3 :=
    differential (collarModel 2) (𝓡 3) inv p
  let vH : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1) :=
    mfderiv 𝓘(ℝ) (collarModel 2) (H.curve e) t₀ (1 : ℝ)
  have hg : HasDerivAt (inv ∘ H.curve e) (d vH) t₀ := (hder _ t₀ hpt.symm hcH).2
  have hvH : vH = H.velocity e t₀ := by
    show _ = mfderivWithin 𝓘(ℝ) (collarModel 2) (H.curve e) (H.domain e) t₀ (1 : ℝ)
    rw [mfderivWithin_of_mem_nhds hdom]
  have hgs : ∀ᶠ t in 𝓝 t₀, ∃ z, s z = t ∧ inv (H.curve e t) = !₂[0, 0, z] := by
    filter_upwards [Ioo_mem_nhds (hsm (by linarith) : s (z₀ - 1) < t₀)
      (hsm (by linarith) : t₀ < s (z₀ + 1))] with t ht
    obtain ⟨z, -, rfl⟩ := intermediate_value_Ioo (show z₀ - 1 ≤ z₀ + 1 by linarith)
      hsc.continuousOn ht
    exact ⟨z, rfl, by rw [← (hsa z).2, hinvl]⟩
  have hzero : d vH 0 = 0 ∧ d vH 1 = 0 := by
    constructor <;>
    · refine ((EuclideanSpace.proj (𝕜 := ℝ) _).hasFDerivAt.comp_hasDerivAt t₀ hg).unique
        ((hasDerivAt_const t₀ (0 : ℝ)).congr_of_eventuallyEq (hgs.mono fun t ⟨z, _, hz⟩ => ?_))
      simp [hz]
  have hg2 : HasDerivAt (fun t => inv (H.curve e t) 2) (d vH 2) t₀ :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).hasFDerivAt.comp_hasDerivAt t₀ hg :)
  have hpos : 0 < d vH 2 := by
    refine lt_of_le_of_ne ?_ fun h0 => ?_
    · refine ge_of_tendsto ((hasDerivAt_iff_tendsto_slope.1 hg2).mono_left
        (nhdsWithin_mono t₀ (s := Ioi t₀) fun t (ht : t₀ < t) => ht.ne')) ?_
      filter_upwards [hgs.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with t ⟨z, hz, hzt⟩
        (ht : t₀ < t)
      rw [slope_def_field, hzt, ← hpt, hp, hinvl]
      refine div_nonneg ?_ (by linarith)
      have : z₀ < z := hsm.lt_iff_lt.1 (hz ▸ ht)
      simp; linarith
    · have hd0 : d vH = 0 := by
        ext k; fin_cases k <;> simp [hzero.1, hzero.2, ← h0]
      exact velocity_ne_zero H ht₀ (hvH.symm.trans
        ((injective_iff_map_eq_zero _).1
          (bijective_differential (hp ▸ (hrange _).2.2) (by simp)).1 _ hd0))
  -- along the strand of `G`
  set c₁ : ℝ → N := fun u => j (G.curve e₁ u)
  have hcG := (curve_smooth G e₁).contMDiffAt hdom₁
  obtain ⟨hh, hh'⟩ := hder c₁ u₀ hpu.symm ((hl _ hu₀C).contMDiffAt.comp u₀ hcG)
  obtain ⟨k, hk, hkv⟩ : ∃ k : ℝ, 0 < k ∧
      mfderiv 𝓘(ℝ) (collarModel 2) c₁ u₀ (1 : ℝ) = k • vH := by
    have h1 := congrArg (fun q => q.2.2) hq
    obtain ⟨a, ha, hae⟩ := h1.symm.subset ⟨(1 : ℝ), mem_Ioi.2 one_pos, rfl⟩
    refine ⟨a, ha, ?_⟩
    simp only [one_smul] at hae
    have hc : mfderiv 𝓘(ℝ) (collarModel 2) c₁ u₀ (1 : ℝ) =
        differential (collarModel 2) (collarModel 2) j (G.curve e₁ u₀) (G.velocity e₁ u₀) := by
      show mfderiv 𝓘(ℝ) (collarModel 2) (j ∘ G.curve e₁) u₀ (1 : ℝ) = _
      rw [mfderiv_comp u₀ ((hl _ hu₀C).mdifferentiableAt (by simp))
        (hcG.mdifferentiableAt (by simp))]
      exact congrArg (mfderiv (collarModel 2) (collarModel 2) j (G.curve e₁ u₀))
        (DFunLike.congr_fun (mfderivWithin_of_mem_nhds hdom₁).symm (1 : ℝ))
    rw [hc, ← hae, hvH]
    have hid : ∀ (x : N) v, (differential (collarModel 2) (collarModel 2) id x v :
        EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1)) = v := fun x v => by
      rw [differential, mfderiv_id]
      rfl
    exact congrArg (a • ·) (hid _ _)
  set h : ℝ → ℝ := fun u => inv (c₁ u) 2
  have hhc : ContDiffAt ℝ 1 h u₀ :=
    (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff.contDiffAt.comp u₀ (hh.of_le (by simp))
  have hhd : deriv h u₀ = k * d vH 2 := by
    refine ((EuclideanSpace.proj (𝕜 := ℝ) 2).hasFDerivAt.comp_hasDerivAt u₀ hh').deriv.trans ?_
    rw [hkv]
    show d (k • vH) 2 = _
    rw [map_smul]
    rfl
  have hh0 : h u₀ = z₀ := by simp [h, c₁, ← hpu, hp, hinvl]
  obtain ⟨V, hV, hVc⟩ := hhc.contDiffOn le_rfl (by simp)
  obtain ⟨V', hV'V, hV'o, hV'u⟩ := mem_nhds_iff.1 hV
  have hgood : ∀ᶠ u in 𝓝 u₀, u ∈ V' ∧ 0 < deriv h u ∧ u ∈ G.domain e₁ ∧ c₁ u ∈ range φ := by
    refine (hV'o.eventually_mem hV'u).and
      (Eventually.and ?_ ((show ∀ᶠ u in 𝓝 u₀, u ∈ G.domain e₁ from hdom₁).and ?_))
    · exact (((hVc.mono hV'V).continuousOn_deriv_of_isOpen hV'o le_rfl).continuousAt
        (hV'o.mem_nhds hV'u)).eventually (lt_mem_nhds (hhd ▸ mul_pos hk hpos))
    · exact ((hl _ hu₀C).contMDiffAt.continuousAt.comp hcG.continuousAt).eventually
        (show range φ ∈ 𝓝 (j (G.curve e₁ u₀)) by rw [← hpu, hp]; exact (hrange _).1)
  obtain ⟨ε₁, hε₁, hball⟩ := Metric.nhds_basis_closedBall.eventually_iff.1 hgood
  simp only [Real.closedBall_eq_Icc] at hball
  set J := Icc (u₀ - ε₁) (u₀ + ε₁)
  have hJc : ContinuousOn h J := (hVc.mono hV'V).continuousOn.mono fun u hu => (hball hu).1
  have hJm : StrictMonoOn h J := strictMonoOn_of_deriv_pos (convex_Icc _ _) hJc fun u hu =>
    (hball (interior_subset hu)).2.1
  have hl₀ : h (u₀ - ε₁) < z₀ :=
    hh0 ▸ hJm ⟨le_rfl, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith)
  have hr₀ : z₀ < h (u₀ + ε₁) :=
    hh0 ▸ hJm ⟨by linarith, by linarith⟩ ⟨by linarith, le_rfl⟩ (by linarith)
  set ε := min (z₀ - h (u₀ - ε₁)) (h (u₀ + ε₁) - z₀)
  have hε : 0 < ε := lt_min (by linarith) (by linarith)
  have hsurj : ∀ y, |y - z₀| < ε → y ∈ h '' J := fun y hy => by
    rw [abs_lt] at hy
    exact intermediate_value_Icc (by linarith) hJc
      ⟨by linarith [min_le_left (z₀ - h (u₀ - ε₁)) (h (u₀ + ε₁) - z₀)],
        by linarith [min_le_right (z₀ - h (u₀ - ε₁)) (h (u₀ + ε₁) - z₀)]⟩
  -- a small copy of space about the point
  set A : Set E3 := {x | x 0 = 0 ∧ x 1 = 0}
  set C' : Set E3 := φ ⁻¹' C ∪ {x | ε ≤ |x 2 - z₀|}
  have hφc : Continuous φ := continuous_iff_continuousAt.2 fun x => (hφ x).contMDiffAt.continuousAt
  have hC' : IsClosed C' := (hC.preimage hφc).union
    (isClosed_le continuous_const (by fun_prop))
  set T : E3 → E3 := fun x => !₂[0, 0, z₀] + x
  have hTl : ∀ x, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ T x := fun x => by
    let Φ : E3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ E3 :=
      { toEquiv := Equiv.addLeft !₂[0, 0, z₀]
        contMDiff_toFun := (contDiff_const.add contDiff_id).contMDiff
        contMDiff_invFun := (contDiff_const.add contDiff_id).contMDiff }
    exact Φ.isLocalDiffeomorph x
  have hT : IsMeridianChart (standardOrientation 3) A (fun t => !₂[0, 0, t]) T
      (fun z => z₀ + z) := by
    refine ⟨hTl, add_right_injective _, fun x => ?_, fun x => ?_,
      fun a b hab => by simpa using hab, by fun_prop, fun z => ?_⟩
    · refine (preservesOrientation_self_iff_det_pos _ _).2 ?_
      have hd : HasFDerivAt T (ContinuousLinearMap.id ℝ E3) x := (hasFDerivAt_id x).const_add _
      rw [differential, mfderiv_eq_fderiv, hd.fderiv]
      simp
    · simp [T, A]
    · ext k; fin_cases k <;> simp [T]
  obtain ⟨φ', s', hch, hs'0, c, hcc, hc⟩ := hT.exists_union hC' (by
    rintro (h' | h')
    · exact hz₀ (by simpa [T] using h')
    · exact not_lt.2 (show ε ≤ |(T 0) 2 - z₀| from h') (by simpa [T] using hε))
  have hout : ∀ x, φ' x ∉ C' := fun x => by
    rw [(hc x).2.1]
    exact (hc x).2.2 _ ⟨(hc x).1.le, le_rfl⟩
  have hax' : ∀ x, φ' x ∈ A ↔ x 0 = 0 ∧ x 1 = 0 := fun x =>
    (or_iff_left (hout x)).symm.trans (hch.mem_iff x)
  have hw' : ∀ z, |s' z - z₀| < ε := fun z => not_le.1 fun h' => hout !₂[0, 0, z] (Or.inr (by
    show ε ≤ |(φ' _) 2 - z₀|
    rw [hch.axis]
    simpa using h'))
  set ψ : E3 → M := fun x => invFun j (φ (φ' x))
  have hjψ : ∀ x, j (ψ x) = φ (φ' x) := fun x => invFun_eq (hjC fun h' => hout x (Or.inl h'))
  have hψC : ∀ x, j (ψ x) ∉ C := fun x h' => hout x (Or.inl (show φ (φ' x) ∈ C from hjψ x ▸ h'))
  have hcomp : ∀ x, IsLocalDiffeomorphAt (𝓡 3) (collarModel 2) ∞ (φ ∘ φ') x := fun x =>
    (hch.localDiffeomorph x).comp (K := collarModel 2) (P := N) (hφ _)
  have hψl : ∀ x, IsLocalDiffeomorphAt (𝓡 3) (collarModel 2) ∞ ψ x := fun x => by
    have hL := hl _ (hψC x)
    have h1 : IsLocalDiffeomorphAt (𝓡 3) (collarModel 2) ∞ (hL.localInverse ∘ (φ ∘ φ')) x :=
      (hcomp x).comp (K := collarModel 2) (P := M)
        (show IsLocalDiffeomorphAt (collarModel 2) (collarModel 2) ∞ hL.localInverse
          ((φ ∘ φ') x) by
          rw [comp_apply, ← hjψ]; exact hL.localInverse_isLocalDiffeomorphAt)
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [(hcomp x).contMDiffAt.continuousAt.preimage_mem_nhds
      (show hL.localInverse.source ∈ 𝓝 ((φ ∘ φ') x) by
        rw [comp_apply, ← hjψ]
        exact hL.localInverse.open_source.mem_nhds hL.localInverse_mem_source)] with y hy
    exact hi ((hjψ y).trans (hL.localInverse_right_inv hy).symm)
  set s₁ : ℝ → ℝ := fun z => invFunOn h J (s' z)
  have hs₁ : ∀ z, s₁ z ∈ J ∧ h (s₁ z) = s' z := fun z =>
    ⟨invFunOn_mem (hsurj _ (hw' z)), invFunOn_eq (hsurj _ (hw' z))⟩
  have hcont : ContinuousOn (invFunOn h J) (h '' J) := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hce := (continuousOn_iff_continuous_domRestrict.1 hJc).isClosedEmbedding
      fun a b hab => Subtype.ext (hJm.injOn a.2 b.2 hab)
    let E := hce.isEmbedding.toHomeomorph
    refine (continuous_subtype_val.comp (E.symm.continuous.comp
      (Continuous.subtype_mk continuous_subtype_val fun y => ?_))).congr fun y => ?_
    · obtain ⟨u, hu, hy⟩ := y.2
      exact ⟨⟨u, hu⟩, hy⟩
    · obtain ⟨_, u, hu, rfl⟩ := y
      show (E.symm ⟨h u, _⟩ : ℝ) = invFunOn h J (h u)
      rw [hJm.injOn.leftInvOn_invFunOn hu]
      exact congrArg Subtype.val (E.symm_apply_apply ⟨u, hu⟩)
  have hcirc : ∀ w : Circle, ψ !₂[(w : ℂ).re, (w : ℂ).im, 0] ∉ G.image := fun w h' => by
    have h1 := (haxis _).1 (hjψ _ ▸ (hK _).2 h')
    obtain ⟨h0, h1⟩ := (hax' _).1 h1
    exact Circle.coe_ne_zero w (Complex.ext (by simpa using h0) (by simpa using h1))
  have hψc : Continuous ψ := continuous_iff_continuousAt.2 fun x =>
    (hψl x).contMDiffAt.continuousAt
  have hcirc_cont : Continuous fun w : Circle => (!₂[(w : ℂ).re, (w : ℂ).im, 0] : E3) :=
    (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => by fin_cases i <;> simp <;> fun_prop)
  let γ₁ : C(Circle, ↥G.imageᶜ) := ⟨fun w => ⟨_, hcirc w⟩,
    (hψc.comp hcirc_cont).subtype_mk hcirc⟩
  refine ⟨e₁, γ₁, hcol, ⟨ψ, hψl, fun x y hxy => hch.injective (hinj ?_), fun x => ?_,
    fun x => ?_, ⟨s₁, fun a b hab => ?_, hcont.comp_continuous hch.continuous_param
      fun z => hsurj _ (hw' z), fun z => ⟨(hball (hs₁ z).1).2.2.1, ?_⟩⟩, fun w => rfl⟩, ?_⟩
  · rw [← hjψ, ← hjψ, hxy]
  · refine PreservesOrientationAt.of_comp_left (g := j) (f := ψ) (ho _ (hψC x)) ?_
      ((hl _ (hψC x)).mdifferentiableAt (by simp)) ((hψl x).mdifferentiableAt (by simp))
    exact (PreservesOrientationAt.comp (hor _) (hch.oriented x) ((hφ _).mdifferentiableAt (by simp))
      ((hch.localDiffeomorph x).mdifferentiableAt (by simp))).congr (Eventually.of_forall hjψ)
  · rw [← hK, hjψ, haxis]
    exact hax' x
  · have h1 : h (s₁ a) < h (s₁ b) := by rw [(hs₁ a).2, (hs₁ b).2]; exact hch.strictMono hab
    exact lt_of_not_ge fun hle => h1.not_ge (hJm.monotoneOn (hs₁ b).1 (hs₁ a).1 hle)
  · refine hi ((hjψ _).trans ?_)
    rw [hch.axis]
    show φ !₂[0, 0, s' z] = c₁ (s₁ z)
    rw [← (hs₁ z).2]
    exact hpj (hball (hs₁ z).1).2.2.2 ((hK _).2
      (Or.inl (mem_iUnion.2 ⟨e₁, s₁ z, (hball (hs₁ z).1).2.2.1, rfl⟩)))
  · -- slide and grow back to the given meridian
    let q : Circle → E3 := fun w => !₂[(w : ℂ).re, (w : ℂ).im, 0]
    have hF : ∀ u : unitInterval × Circle,
        φ ((u.1 : ℝ) • !₂[0, 0, z₀] + ((1 - (u.1 : ℝ)) + u.1 * c (q u.2)) • q u.2) ∈
          H.imageᶜ := fun ⟨u, w⟩ h' => by
      have hr : 0 < (1 - (u : ℝ)) + u * c (q w) := by
        rcases u.2.2.lt_or_eq with hu | hu
        · have := mul_nonneg u.2.1 (hc (q w)).1.le
          linarith
        · rw [hu]; simpa using (hc (q w)).1
      obtain ⟨h0, h1⟩ := (haxis _).1 h'
      simp [q, hr.ne'] at h0 h1
      exact Circle.coe_ne_zero w (Complex.ext h0 h1)
    let F : C(unitInterval × Circle, ↥H.imageᶜ) := ⟨fun u => ⟨_, hF u⟩,
      (hφc.comp (((continuous_subtype_val.comp continuous_fst).smul continuous_const).add
        (((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).add
          ((continuous_subtype_val.comp continuous_fst).mul
            (hcc.comp (hcirc_cont.comp continuous_snd)))).smul
              (hcirc_cont.comp continuous_snd)))).subtype_mk hF⟩
    have hhom : γ.Homotopic (f.comp γ₁) := ⟨{ toContinuousMap := F
                                              map_zero_left := fun w => Subtype.ext (by
                                                show φ _ = (γ w : N)
                                                rw [hw]
                                                simp [q])
                                              map_one_left := fun w => Subtype.ext (by
                                                show φ _ = (f (γ₁ w) : N)
                                                rw [hf]
                                                show φ _ = j (ψ (q w))
                                                rw [hjψ, (hc (q w)).2.1]
                                                simp [T]) }⟩
    rw [loopHomologyClass_eq_map (f.comp γ₁), loopHomologyClass_eq_map γ]
    exact (Manifold.CollarGluing.singularHomologyMap_eq_of_homotopic hhom _).symm

end Canon

end
