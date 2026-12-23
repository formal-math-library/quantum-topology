import Canon.Other.Proofs.Lemmas.Analysis.SmoothTransition
import Canon.Other.Proofs.Lemmas.Knot.Linking.MeridianLoop
import Canon.Other.Proofs.Lemmas.Manifold.Graph.Meridians
import Canon.Other.Proofs.Lemmas.Manifold.Loop.LinkingClass
import Canon.Other.Proofs.Lemmas.Skein.RibbonLinking.FlowSet

/-!
# The class of the flow on the complement of a graph

The pairing of closed curves with the flow of a closed balanced graph is a homomorphism on the
first homology of the complement of the graph. On a meridian of a strand it is the degree of its
colour: as the meridian shrinks, only the core through its centre still contributes, and this core
closes up to a loop that the meridian links once.

## Main results

* `Canon.Skein.RibbonLinking.exists_flowLinkingClass`
-/

noncomputable section

open Set Filter Function
open scoped Manifold ContDiff Topology Real

namespace Canon.Skein.RibbonLinking

open ChainLinking RibbonTangle GaussIntegral

universe u v

/-- Each value strictly between `0` and `1` is taken once by the resting change of time, and
continuously in the value. -/
private lemma exists_flat_inverse :
    ∃ g : ℝ → ℝ, Continuous g ∧
      ∀ a ∈ Ioo (0 : ℝ) 1, g a ∈ Ioo (0 : ℝ) 1 ∧ flat (g a) = a ∧ ∀ x, flat x = a → x = g a := by
  let f : Icc (0 : ℝ) 1 → Icc (0 : ℝ) 1 := fun x =>
    ⟨Real.smoothTransition x, Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  have hinj : Injective f := fun x y h =>
    Subtype.ext (smoothTransition_strictMonoOn.injOn x.2 y.2 (congrArg Subtype.val h))
  have hsur : Surjective f := fun a => by
    obtain ⟨x, hx, e⟩ := intermediate_value_Icc zero_le_one
      Real.smoothTransition.continuous.continuousOn (show (a : ℝ) ∈ Icc (Real.smoothTransition 0)
        (Real.smoothTransition 1) by simp)
    exact ⟨⟨x, hx⟩, Subtype.ext e⟩
  let H := Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f ⟨hinj, hsur⟩)
    ((Real.smoothTransition.continuous.comp continuous_subtype_val).subtype_mk _)
  refine ⟨fun a => ((H.symm (projIcc 0 1 zero_le_one a) : ℝ) + 1) / 3,
    ((continuous_subtype_val.comp (H.symm.continuous.comp continuous_projIcc)).add
      continuous_const).div_const 3, fun a ha => ?_⟩
  set y := H.symm (projIcc 0 1 zero_le_one a)
  have hy : Real.smoothTransition y = a :=
    (congrArg Subtype.val (H.apply_symm_apply (projIcc 0 1 zero_le_one a))).trans
      (congrArg Subtype.val (projIcc_of_mem _ (Ioo_subset_Icc_self ha)))
  have hy0 := y.2.1
  have hy1 := y.2.2
  refine ⟨⟨by linarith, by linarith⟩,
    by rw [flat, show 3 * (((y : ℝ) + 1) / 3) - 1 = y by ring, hy], fun x hx => ?_⟩
  have h0 : 0 ≤ 3 * x - 1 := by
    by_contra h
    rw [flat, Real.smoothTransition.zero_of_nonpos (le_of_not_ge h)] at hx
    exact ha.1.ne hx
  have h1 : 3 * x - 1 ≤ 1 := by
    by_contra h
    rw [flat, Real.smoothTransition.one_of_one_le (le_of_not_ge h)] at hx
    exact ha.2.ne' hx
  have : 3 * x - 1 = y := smoothTransition_strictMonoOn.injOn ⟨h0, h1⟩ y.2 (hx.trans hy.symm)
  linarith

/-- The turn of space that lays the model meridians about the upright axis. -/
private def turnUp : V →L[ℝ] V :=
  LinearMap.toContinuousLinearMap
    { toFun := fun p => !₂[-p 0, p 2, p 1]
      map_add' := fun p q => by ext i; fin_cases i <;> simp [add_comm]
      map_smul' := fun c p => by ext i; fin_cases i <;> simp }

private lemma turnUp_apply (p : V) : turnUp p = !₂[-p 0, p 2, p 1] := rfl

/-- An orientation preserving embedding of space, turned, shrunk and moved along the axis, is a
positive embedding. -/
private lemma isPositiveEmbedding_moved {φ : V → V} (hs : ContDiff ℝ ∞ φ) (hinj : Injective φ)
    (hor : IsOrientationPreserving (standardOrientation 3) (standardOrientation 3) φ) {δ : ℝ}
    (hδ : 0 < δ) (c : V) :
    IsPositiveEmbedding (standardOrientation 3) fun p => φ (δ • turnUp p + c) := by
  set A : V → V := fun p => δ • turnUp p + c
  have hA : ContDiff ℝ ∞ A := (turnUp.contDiff.const_smul δ).add contDiff_const
  have hd : ∀ p, fderiv ℝ A p = δ • turnUp := fun p =>
    ((δ • turnUp).hasFDerivAt.add_const c).fderiv
  have hAi : Injective A := fun p q e => by
    have h := smul_right_injective V hδ.ne' (add_right_cancel e)
    have h0 := congrArg (fun v : V => v 0) h
    have h1 := congrArg (fun v : V => v 1) h
    have h2 := congrArg (fun v : V => v 2) h
    simp [turnUp_apply] at h0 h1 h2
    ext i; fin_cases i
    exacts [h0, h2, h1]
  have hL : Injective (δ • turnUp) := fun p q e => hAi (congrArg (· + c) e)
  have hAo : IsOrientationPreserving (standardOrientation 3) (standardOrientation 3) A := by
    intro x
    refine PreservesOrientationAt.of_isPreconnected (s := univ) isPreconnected_univ
      (fun y _ => hA.contMDiff.contMDiffAt.of_le (by simp)) (fun y _ => ?_) (mem_univ x) ?_
      (mem_univ x)
    · rw [differential, mfderiv_eq_fderiv, hd]
      exact ⟨hL, (LinearMap.injective_iff_surjective (f := (δ • turnUp).toLinearMap)).1 hL⟩
    · refine (preservesOrientation_self_iff_det_pos _ _).2 ?_
      rw [differential, mfderiv_eq_fderiv, hd]
      rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis,
        Matrix.det_fin_three]
      simp [LinearMap.toMatrix_apply, turnUp_apply]
      positivity
  exact isPositiveEmbedding_of_isOrientationPreserving (hs.comp hA).contMDiff (hinj.comp hAi)
    (IsOrientationPreserving.comp hor hAo
      (fun y => ((hs.differentiable (by simp)) y).mdifferentiableAt)
      fun y => ((hA.differentiable (by simp)) y).mdifferentiableAt)

/-- As a family of curves shrinks to a point off a fixed curve, its Gauss integral with the curve
tends to zero. -/
private lemma tendsto_gauss_shrink {Γ : ℝ → ℝ → V} (hΓ : ContDiff ℝ 1 (uncurry Γ)) {q : V}
    (h0 : ∀ t, Γ 0 t = q) {δ : ℝ → V} (hδ : ContDiff ℝ 1 δ)
    (hev : ∀ᶠ η in 𝓝 (0 : ℝ), ∀ s t, Γ η s ≠ δ t) :
    Tendsto (fun η => gaussLinkingIntegral (Γ η) δ) (𝓝 0) (𝓝 0) := by
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hev
  set B := Metric.ball (0 : ℝ) ε
  have hd : ∀ x t : ℝ, deriv (Γ x) t = fderiv ℝ (uncurry Γ) (x, t) (0, 1) := fun x t =>
    (((hΓ.differentiable one_ne_zero) (x, t)).hasFDerivAt.comp_hasDerivAt t
      ((hasDerivAt_const t x).prodMk (hasDerivAt_id t))).deriv
  have hden : Continuous fun p : (B × ℝ) × ℝ => density (Γ p.1.1) δ p.2 p.1.2 := by
    have h1 : Continuous fun p : (B × ℝ) × ℝ => deriv (Γ p.1.1) p.2 := by
      simp only [hd]
      exact ((hΓ.continuous_fderiv one_ne_zero).comp ((continuous_subtype_val.comp
        (continuous_fst.comp continuous_fst)).prodMk continuous_snd)).clm_apply continuous_const
    have h2 : Continuous fun p : (B × ℝ) × ℝ => deriv δ p.1.2 :=
      (hδ.continuous_deriv le_rfl).comp (continuous_snd.comp continuous_fst)
    have h3 : Continuous fun p : (B × ℝ) × ℝ => Γ p.1.1 p.2 :=
      hΓ.continuous.comp
        ((continuous_subtype_val.comp (continuous_fst.comp continuous_fst)).prodMk continuous_snd)
    have h4 : Continuous fun p : (B × ℝ) × ℝ => δ p.1.2 :=
      hδ.continuous.comp (continuous_snd.comp continuous_fst)
    simp only [density, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val]
    refine Continuous.div (by fun_prop) ((h3.sub h4).norm.pow 3) fun p => ?_
    exact pow_ne_zero _ (norm_ne_zero_iff.2 (sub_ne_zero.2 (hball (Metric.mem_ball.1 p.1.1.2) _ _)))
  have hinner : Continuous fun p : B × ℝ => ∫ s in (0 : ℝ)..1, density (Γ p.1) δ s p.2 :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun (p : B × ℝ) s => density (Γ p.1) δ s p.2) hden 0 1
  have hc : Continuous fun x : B => gaussLinkingIntegral (Γ x) δ := by
    simp only [gaussLinkingIntegral_eq_density]
    exact (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun (x : B) t => ∫ s in (0 : ℝ)..1, density (Γ x) δ s t) hinner 0 1).const_mul _
  have := (continuousOn_iff_continuous_domRestrict.2 hc).continuousAt
    (f := fun η => gaussLinkingIntegral (Γ η) δ) (Metric.ball_mem_nhds 0 hε)
  have e : gaussLinkingIntegral (Γ 0) δ = 0 := by
    rw [show Γ 0 = fun _ => q from funext h0]
    simp [gaussLinkingIntegral, Matrix.det_fin_three]
  simpa [ContinuousAt, e] using this

/-- A small family of closed curves about a point keeps off a closed set without the point. -/
private lemma eventually_shrink_notMem {Γ : ℝ → ℝ → V} (hΓ : Continuous (uncurry Γ))
    (hp : ∀ η, Periodic (Γ η) 1) {q : V} (h0 : ∀ t, Γ 0 t = q) {K : Set V} (hK : IsClosed K)
    (hq : q ∉ K) : ∀ᶠ η in 𝓝 (0 : ℝ), ∀ t, Γ η t ∉ K := by
  have h : ∀ᶠ η in 𝓝 (0 : ℝ), ∀ t ∈ Icc (0 : ℝ) 1, Γ η t ∉ K :=
    isCompact_Icc.eventually_forall_of_forall_eventually fun t _ =>
      hΓ.continuousAt.eventually (hK.isOpen_compl.mem_nhds (by simpa [h0] using hq))
  filter_upwards [h] with η hη t
  obtain ⟨t', ht', e⟩ := (hp η).exists_mem_Ico₀ one_pos t
  rw [e]
  exact hη t' (Ico_subset_Icc_self ht')

/-- Two points off a third are joined by a compact curve off it. -/
private lemma exists_closing_curve {q a b : V} (ha : a ≠ q) (hb : b ≠ q) :
    ∃ β : ℝ → V, ContDiff ℝ 1 β ∧ β 0 = a ∧ β 1 = b ∧ IsCompact (range β) ∧ q ∉ range β := by
  obtain ⟨w, hw⟩ : ∃ w, w ∉ Submodule.span ℝ (range ![a - q, b - q]) := by
    by_contra h
    push Not at h
    have h1 := finrank_range_le_card (R := ℝ) ![a - q, b - q]
    rw [Set.finrank, Submodule.eq_top_iff'.2 h, finrank_top, finrank_euclideanSpace_fin] at h1
    simp at h1
  refine ⟨fun x => (1 - flat x) • a + flat x • b + (flat x * (1 - flat x)) • w,
    ((((contDiff_const.sub contDiff_flat).smul contDiff_const)).add
      (contDiff_flat.smul contDiff_const)).add
      ((contDiff_flat.mul (contDiff_const.sub contDiff_flat)).smul contDiff_const),
    by simp [flat_of_le (by norm_num : (0 : ℝ) ≤ 1 / 3)],
    by simp [flat_of_ge (by norm_num : (2 / 3 : ℝ) ≤ 1)], ?_, ?_⟩
  · rw [show range (fun x => (1 - flat x) • a + flat x • b + (flat x * (1 - flat x)) • w) =
        (fun y => (1 - y) • a + y • b + (y * (1 - y)) • w) '' range flat by
      rw [← range_comp]; rfl]
    refine IsCompact.image ?_ (by fun_prop)
    have e : range flat = Icc 0 1 := by
      refine subset_antisymm (range_subset_iff.2 flat_mem_Icc) fun y hy => ?_
      obtain ⟨x, -, hx⟩ := intermediate_value_Icc (zero_le_one (α := ℝ))
        contDiff_flat.continuous.continuousOn (show y ∈ Icc (flat 0) (flat 1) by
          rwa [flat_of_le (by norm_num), flat_of_ge (by norm_num)])
      exact ⟨x, hx⟩
    rw [e]
    exact isCompact_Icc
  · rintro ⟨x, hx⟩
    simp only at hx
    set y := flat x
    rcases eq_or_ne (y * (1 - y)) 0 with h | h
    · rcases mul_eq_zero.1 h with h' | h'
      · exact ha (by simpa [h'] using hx)
      · exact hb (by simpa [show y = 1 by linarith] using hx)
    · refine hw ((Submodule.smul_mem_iff _ h).1 ?_)
      rw [show (y * (1 - y)) • w = -((1 - y) • (a - q) + y • (b - q)) by
        rw [eq_neg_iff_add_eq_zero]; rw [← sub_eq_zero] at hx; rw [← hx]; module]
      exact neg_mem (add_mem (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩)))

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}
  {T : Tangle κ Coupon}

/-- The flow of a graph lies on the graph. -/
lemma flowSet_subset_image (T : Tangle κ Coupon) : flowSet T ⊆ T.image := by
  rintro _ hx
  obtain ⟨e | x, s, hs, rfl⟩ := mem_iUnion.1 hx
  · refine .inl (mem_iUnion.2 ⟨e, s, ?_, rfl⟩)
    rcases e with i | i
    exacts [mem_univ _, hs]
  · exact .inr (mem_iUnion.2 ⟨x.1, _, spoke_mem _ (portPoint_mem _ _) hs, rfl⟩)

private lemma curve_flat_mem_image (T : Tangle κ Coupon) (i : FlowPiece T) (s : ℝ) :
    (ownPlacement T).curve i (flat s) ∈ T.image :=
  flowSet_subset_image T (mem_iUnion.2 ⟨i, _, flat_mem_Icc s, rfl⟩)

private lemma pairing_single_flowChain (T : Tangle κ Coupon) (deg : κ → ℤ) (γ : ℝ → V) :
    pairing (Finsupp.single γ 1) ((ownPlacement T).flowChain deg) =
      ∑ i, (flowWeight T deg i : ℝ) *
        gaussLinkingIntegral γ fun s => (ownPlacement T).curve i (flat s) := by
  simp [pairing, family, Placement.flowChain, zsmul_eq_mul]

/-- Pairing with the flow is a homomorphism on the first homology of the complement. -/
private lemma exists_hom_pairing_flowChain (hT : T.numEnds = 0) (deg : κ → ℤ)
    (hbal : IsBalanced T deg) :
    ∃ χ : singularHomology 1 ↥T.imageᶜ →+ ℝ, ∀ (γ₀ : ℝ → V) (γ : C(Circle, ↥T.imageᶜ)),
      ContDiff ℝ 1 γ₀ → (∀ t : ℝ, (γ (Circle.exp (2 * π * t)) : V) = γ₀ t) →
        χ (loopHomologyClass γ) =
          pairing (Finsupp.single γ₀ 1) ((ownPlacement T).flowChain deg) := by
  have := isPathConnected_iff_pathConnectedSpace.1 T.isPathConnected_compl_image
  have hm : boundary (family (flowWeight T deg)
      fun i s => (ownPlacement T).curve i (flat s)) = 0 :=
    Placement.boundary_flowChain hT ownPlacement_isEmbedded ownPlacement_isAttached deg hbal
  obtain ⟨n, L, hL, hLp, hLr, hLs⟩ := exists_loops hm (contDiff_curve_flat T)
  have hoff : ∀ (x : ↥T.imageᶜ) k s, L k s ≠ (x : V) := fun x k s e => by
    obtain ⟨i, s', hs⟩ := mem_iUnion.1 (hLr k (mem_range_self s))
    exact x.2 (e ▸ hs ▸ curve_flat_mem_image T i s')
  choose χ hχ using fun k => exists_hom_gaussLinkingIntegral (hL k) (hLp k)
    (⟨Subtype.val, continuous_subtype_val⟩ : C(↥T.imageᶜ, V)) fun x s => hoff x k s
  refine ⟨(AddMonoidHom.mulLeft ((period (flowWeight T deg) : ℝ)⁻¹)).comp (∑ k, χ k),
    fun γ₀ γ hγ₀ hγ => ?_⟩
  have hne : ∀ i s t, (ownPlacement T).curve i (flat s) ≠ γ₀ t := fun i s t e =>
    (γ (Circle.exp (2 * π * t))).2 (by rw [hγ, ← e]; exact curve_flat_mem_image T i s)
  have hsum := hLs id γ₀ contDiff_id hγ₀ hne
  simp only [id_comp] at hsum
  show (period (flowWeight T deg) : ℝ)⁻¹ * (∑ k, χ k) (loopHomologyClass γ) = _
  rw [AddMonoidHom.finsetSum_apply, Finset.sum_congr rfl fun k _ => hχ k γ₀ γ hγ₀ hγ, ← hsum,
    inv_mul_cancel_left₀ (Nat.cast_ne_zero.2 (period_pos _).ne'), pairing_single_flowChain]
  exact Finset.sum_congr rfl fun i _ => congrArg _
    (gauss_comm (contDiff_curve_flat T i) hγ₀ (hne i)).symm

/-- The unit circle of a chart about a strand pairs with the flow to the degree of the colour. -/
private lemma pairing_chartCircle (hT : T.numEnds = 0) (deg : κ → ℤ) (hbal : IsBalanced T deg)
    (e : T.Strand) {φ : V → V} (hφs : ContDiff ℝ ∞ φ) (hinj : Injective φ)
    (hor : IsOrientationPreserving (standardOrientation 3) (standardOrientation 3) φ)
    (hK : ∀ x, φ x ∈ T.image ↔ x 0 = 0 ∧ x 1 = 0) {s : ℝ → ℝ} (hsm : StrictMono s)
    (hsc : Continuous s) (hsa : ∀ z, s z ∈ T.domain e ∧ φ !₂[0, 0, z] = T.curve e (s z)) :
    pairing (Finsupp.single (fun t : ℝ => φ !₂[Real.cos (2 * π * t), Real.sin (2 * π * t), 0]) 1)
      ((ownPlacement T).flowChain deg) = deg (T.strandColour e) := by
  -- a height about which the strand runs strictly inside one period
  obtain ⟨z₀, δ, k, hδ, hin, hcur⟩ : ∃ (z₀ δ : ℝ) (k : ℤ), 0 < δ ∧
      (∀ v ∈ Icc (-1 : ℝ) 1, s (z₀ + δ * v) - k ∈ Ioo (0 : ℝ) 1) ∧
      ∀ t, T.curve e (t - k) = T.curve e t := by
    rcases e with i | i
    · have hcont : ∀ᶠ z in 𝓝[>] (0 : ℝ), s z < ⌊s 0⌋ + 1 :=
        nhdsWithin_le_nhds (hsc.continuousAt.eventually_lt continuousAt_const
          (Int.lt_floor_add_one _))
      obtain ⟨z₁, hz₁, hz0⟩ := (hcont.and self_mem_nhdsWithin).exists
      have hmem : s z₁ ∈ Ioo (⌊s 0⌋ : ℝ) (⌊s 0⌋ + 1) :=
        ⟨(Int.floor_le _).trans_lt (hsm hz0), hz₁⟩
      obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 (isOpen_Ioo.preimage hsc) z₁ hmem
      refine ⟨z₁, r / 2, ⌊s 0⌋, half_pos hr, fun v hv => ?_, fun t => ?_⟩
      · have hd : z₁ + r / 2 * v ∈ Metric.ball z₁ r := by
          rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_mul,
            abs_of_pos (half_pos hr)]
          calc r / 2 * |v| ≤ r / 2 * 1 := by gcongr; exact abs_le.2 hv
            _ < r := by linarith
        obtain ⟨h1, h2⟩ := hball hd
        constructor <;> linarith
      · have hper : Periodic (T.curve (.inl i)) 1 := periodic_curve T i
        exact hper.sub_int_mul_eq (n := ⌊s 0⌋) |>.symm.trans (by simp) |>.symm
    · refine ⟨0, 1, 0, one_pos, fun v _ => ?_, fun t => by simp⟩
      have h1 : (0 : ℝ) ≤ s (v - 1) := (hsa (v - 1)).1.1
      have h2 : s (v + 1) ≤ 1 := (hsa (v + 1)).1.2
      have h3 := hsm (show v - 1 < v by linarith)
      have h4 := hsm (show v < v + 1 by linarith)
      simp only [zero_add, one_mul, Int.cast_zero, sub_zero]
      constructor <;> linarith
  -- the chart about that height and its meridians
  set c₀ : V := !₂[0, 0, z₀]
  set ψ : V → V := fun p => φ (δ • turnUp p + c₀) with hψdef
  have hψ : IsPositiveEmbedding (standardOrientation 3) ψ :=
    isPositiveEmbedding_moved hφs hinj hor hδ c₀
  let R : ℝ × ℝ × ℝ → V := fun p =>
    φ !₂[p.1 * Real.cos (2 * π * p.2.2), p.1 * Real.sin (2 * π * p.2.2), p.2.1]
  have hR : ContDiff ℝ 1 R := (hφs.comp (contDiff_piLp' 2 fun i => by
    fin_cases i <;> simp <;> fun_prop)).of_le (by simp)
  have hRp : ∀ r z, Periodic (fun t => R (r, z, t)) 1 := fun r z t => by simp [R, mul_add]
  have hRax : ∀ {r z t : ℝ}, R (r, z, t) ∈ T.image → r = 0 := fun {r z t} hm => by
    obtain ⟨h0, h1⟩ := (hK _).1 hm
    simp at h0 h1
    rcases h0 with h0 | h0
    · exact h0
    · refine h1.resolve_right fun h1 => ?_
      simpa [h0, h1] using Real.sin_sq_add_cos_sq (2 * π * t)
  let Γ : ℝ → ℝ → V := fun η t => R (δ * η, z₀, t)
  have hΓ : ContDiff ℝ 1 (uncurry Γ) :=
    hR.comp ((contDiff_const.mul contDiff_fst).prodMk (contDiff_const.prodMk contDiff_snd))
  have hΓψ : ∀ η, ψ ∘ LinkingForm.meridian η = Γ η := fun η => funext fun t => congrArg φ (by
    ext i
    fin_cases i <;> simp [c₀, turnUp_apply, LinkingForm.meridian, mul_assoc])
  have hax : ∀ v, ψ (modelPoint 0 v 0) = T.curve e (s (z₀ + δ * v) - k) := fun v => by
    rw [hcur, ← (hsa _).2]
    refine congrArg φ ?_
    ext i
    fin_cases i <;> simp [c₀, turnUp_apply, add_comm]
  have h00 : (0 : V) = modelPoint 0 0 0 := by ext i; fin_cases i <;> rfl
  set q := ψ 0 with hqdef
  have hq : q = T.curve e (s z₀ - k) := by
    rw [hqdef, h00, hax, mul_zero, add_zero]
  have hΓ0 : ∀ t, Γ 0 t = q := fun t => by
    rw [← hΓψ]
    exact congrArg ψ (by ext i; fin_cases i <;> simp [LinkingForm.meridian])
  have ha₀ : s z₀ - k ∈ Ioo (0 : ℝ) 1 := by simpa using hin 0 (by simp)
  have hcore : ∀ x ∈ Icc (0 : ℝ) 1, ∀ e', T.curve e' x = q → e' = e ∧ x = s z₀ - k :=
    fun x hx e' h => by
    obtain ⟨he, h' | ⟨i, -, h'⟩⟩ :=
      (ownPlacement_isEmbedded (T := T)).core_eq e' e x hx _ (Ioo_subset_Icc_self ha₀) (h.trans hq)
    · exact ⟨he, h'⟩
    · rcases h' with ⟨-, h'⟩ | ⟨-, h'⟩
      exacts [absurd h' ha₀.2.ne, absurd h' ha₀.1.ne']
  -- the strand closed up off the centre
  set c : ℝ → V := fun x => (ownPlacement T).curve (.inl e) (flat x) with hcdef
  have hends : ∀ y : ℝ, y = 0 ∨ y = 1 → T.curve e y ≠ q := fun y hy h => by
    have hy' : y ∈ Icc (0 : ℝ) 1 := by rcases hy with rfl | rfl <;> simp
    have := (hcore y hy' e h).2
    rcases hy with rfl | rfl <;> linarith [ha₀.1, ha₀.2]
  obtain ⟨β, hβ, hβ0, hβ1, hβc, hβq⟩ :=
    exists_closing_curve (a := c 1) (b := c 0) (q := q)
      (hends _ (.inr (flat_of_ge (by norm_num)))) (hends _ (.inl (flat_of_le (by norm_num))))
  let p : ℤ → ℝ → V := fun j => if Even j then c else β
  have hpc : ∀ j, ContDiff ℝ 1 (p j) := fun j => by
    simp only [p]; split_ifs
    exacts [contDiff_curve_flat T _, hβ]
  have hpj : ∀ j, p j 1 = p (j + 1) 0 := fun j => by
    by_cases h : Even j
    · simp [p, if_pos h, if_neg (Int.not_even_iff_odd.2 h.add_one), hβ0]
    · simp [p, if_neg h, if_pos (Int.not_even_iff_odd.1 h).add_one, hβ1]
  have hpp : ∀ j, p (j + ((2 : ℕ) : ℤ)) = p j := fun j => by simp [p, parity_simps]
  set α := concat 2 p with hαdef
  have hαc : ContDiff ℝ 1 α := contDiff_concat hpc hpj
  have hαp : Periodic α 1 := periodic_concat hpp
  -- the time of the closed curve at each height
  obtain ⟨g₀, hg₀c, hg₀⟩ := exists_flat_inverse
  let g : ℝ → ℝ := fun v => g₀ (g₀ (s (z₀ + δ * v) - k)) / 2
  have hgc : Continuous g :=
    (hg₀c.comp (hg₀c.comp ((hsc.comp (by fun_prop)).sub continuous_const))).div_const 2
  have hgI : ∀ v ∈ Icc (-1 : ℝ) 1, 2 * g v ∈ Ioo (0 : ℝ) 1 ∧
      flat (flat (2 * g v)) = s (z₀ + δ * v) - k ∧
        ∀ x, flat (flat x) = s (z₀ + δ * v) - k → x = 2 * g v := fun v hv => by
    obtain ⟨h1, h2, h3⟩ := hg₀ _ (hin v hv)
    obtain ⟨h4, h5, h6⟩ := hg₀ _ h1
    rw [show 2 * g v = g₀ (g₀ (s (z₀ + δ * v) - k)) by simp [g]; ring]
    exact ⟨h4, by rw [h5, h2], fun x hx => h6 x (h3 _ hx)⟩
  have hgmono : ∀ v ∈ Icc (-1 : ℝ) 1, ∀ w ∈ Icc (-1 : ℝ) 1, v < w → g v < g w :=
    fun v hv w hw hvw => by
    by_contra hle
    have hmono : Monotone flat := fun a b hab =>
      Real.smoothTransition.monotone (by linarith)
    have h := hmono (hmono (show 2 * g w ≤ 2 * g v by linarith [not_lt.1 hle]))
    rw [(hgI v hv).2.1, (hgI w hw).2.1] at h
    linarith [hsm (show z₀ + δ * v < z₀ + δ * w by nlinarith)]
  have hαg : ∀ v ∈ Icc (-1 : ℝ) 1, α (g v) = ψ (modelPoint 0 v 0) := fun v hv => by
    obtain ⟨hI, he, -⟩ := hgI v hv
    have hf : ⌊((2 : ℕ) : ℝ) * g v⌋ = 0 :=
      Int.floor_eq_iff.2 ⟨by push_cast; linarith [hI.1], by push_cast; linarith [hI.2]⟩
    rw [hαdef, concat, Int.fract, hf, hax]
    simp only [p, Even.zero, if_true, Int.cast_zero, sub_zero]
    show T.curve e (flat (flat _)) = _
    push_cast
    rw [he]
  have hfree : ∀ t ∈ Icc (g 1) (g (-1) + 1), α t ≠ q := fun t ht h => by
    rw [hαdef, concat] at h
    by_cases hev : Even ⌊((2 : ℕ) : ℝ) * t⌋
    · simp only [p, if_pos hev] at h
      have hx := (hcore _ (flat_mem_Icc _) e h).2
      have h0 := (hgI 0 (by simp)).2.2 _ (by rw [mul_zero, add_zero]; exact hx)
      obtain ⟨m, hm⟩ := hev
      rw [Int.fract, hm] at h0
      push_cast at h0
      have htm : t = (m : ℝ) + g 0 := by linarith
      have h1 := hgmono 0 (by simp) 1 (by simp) one_pos
      have h2 := hgmono (-1) (by simp) 0 (by simp) (by norm_num)
      have h3 : (0 : ℝ) < m := by linarith [ht.1]
      have h4 : (m : ℝ) < 1 := by linarith [ht.2]
      norm_cast at h3 h4
      omega
    · simp only [p, if_neg hev] at h
      exact hβq ⟨_, h⟩
  have hQs : ∀ u ∈ Icc (1 / 6 : ℝ) (1 / 3),
      ψ (LinkingForm.crossingLoop u) = α (g (-2 * Real.cos (2 * π * u))) := fun u hu => by
    obtain ⟨he, hb⟩ := LinkingForm.crossingLoop_eq_modelPoint hu
    rw [he, hαg _ ⟨neg_le_of_abs_le hb, (le_abs_self _).trans hb⟩]
  have hg1 : g 1 ≤ g (-1) + 1 := by
    linarith [(hgI 1 (by simp)).1.2, (hgI (-1) (by simp)).1.1]
  have hlink := eventually_linkingNumber_chart_meridian hψ hαc.continuous hαp hgc hQs hg1 hfree
  -- small circles are off the closed curve and only the strand still contributes
  have hΓp : ∀ η, Periodic (Γ η) 1 := fun η => hRp _ _
  have hclear : ∀ {K : Set V}, IsClosed K → q ∉ K → ∀ᶠ η in 𝓝 (0 : ℝ), ∀ t, Γ η t ∉ K :=
    fun hK hqK => eventually_shrink_notMem hΓ.continuous hΓp hΓ0 hK hqK
  have hne : ∀ {r z : ℝ}, r ≠ 0 → ∀ i u t,
      R (r, z, u) ≠ (ownPlacement T).curve i (flat t) := fun {r z} hr i u t h =>
    hr (hRax (h ▸ curve_flat_mem_image T i t))
  have hother : ∀ i : FlowPiece T, i ≠ .inl e →
      Tendsto (fun η => gaussLinkingIntegral (Γ η) fun x => (ownPlacement T).curve i (flat x))
        (𝓝 0) (𝓝 0) := fun i hi => by
    refine tendsto_gauss_shrink hΓ hΓ0 (contDiff_curve_flat T i) ?_
    have hcl : IsClosed ((ownPlacement T).curve i '' Icc 0 1) := by
      refine (isCompact_Icc.image_of_continuousOn ?_).isClosed
      rcases i with e' | x
      · exact (ownPlacement_isEmbedded.smooth_core e').continuousOn
      · exact (ownPlacement_isEmbedded.smooth_square x.1).continuousOn.comp
          (by unfold spoke; fun_prop) fun u hu => spoke_mem _ (portPoint_mem _ _) hu
    refine (hclear hcl ?_).mono fun η h u t h' => h u (h'.symm ▸ ⟨_, flat_mem_Icc t, rfl⟩)
    rintro ⟨x, hx, hxq⟩
    rcases i with e' | y
    · exact hi (congrArg Sum.inl (hcore x hx e' hxq).1)
    · obtain ⟨j, -, hj⟩ := (ownPlacement_isEmbedded (T := T)).core_eq_square e _
        (Ioo_subset_Icc_self ha₀) y.1 _ (spoke_mem _ (portPoint_mem _ _) hx) (hxq.trans hq).symm
      rcases hj with hj | hj <;> linarith [ha₀.1, ha₀.2]
  have hβev : ∀ᶠ η in 𝓝 (0 : ℝ), ∀ u t, Γ η u ≠ β t :=
    (hclear hβc.isClosed hβq).mono fun η h u t h' => h u ⟨t, h'.symm⟩
  have hstrand : Tendsto (fun η => gaussLinkingIntegral (Γ η) c) (𝓝[>] 0) (𝓝 1) := by
    have h := (tendsto_const_nhds (x := (1 : ℝ))).sub
      ((tendsto_gauss_shrink hΓ hΓ0 hβ hβev).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ))))
    rw [sub_zero] at h
    refine h.congr' ?_
    filter_upwards [nhdsWithin_le_nhds hβev, hlink, self_mem_nhdsWithin]
      with η hβη hη (hη0 : 0 < η)
    have hΓη : ContDiff ℝ 1 (Γ η) := hΓ.comp (contDiff_const.prodMk contDiff_id)
    have hcη : ∀ u t, Γ η u ≠ c t := fun u t => hne (mul_pos hδ hη0).ne' _ u t
    have hp' : ∀ j t u, p j t ≠ Γ η u := fun j t u h' => by
      simp only [p] at h'
      split_ifs at h'
      exacts [hcη u t h'.symm, hβη u t h'.symm]
    have hd : AreDisjointLoops (ψ ∘ LinkingForm.meridian η) α := by
      rw [hΓψ]
      exact ⟨hΓη, hαc, hΓp η, hαp, fun u t h' => by
        obtain ⟨j, hj⟩ := mem_iUnion.1 (range_concat_subset (mem_range_self (f := α) t))
        obtain ⟨t', ht'⟩ := hj
        exact hp' j t' u (ht'.trans h'.symm)⟩
    have h1 := linkingNumber_cast hd
    rw [hη.2 hd, Int.cast_one, hΓψ, gauss_comm hαc hΓη fun t u h' => hd.apply_ne u t
      (by rw [hΓψ]; exact h'.symm), gauss_concat two_pos hpc hpj hΓη hp',
      (show Finset.range 2 = {0, 1} from by decide), Finset.sum_pair zero_ne_one] at h1
    simp only [p, Nat.cast_zero, Nat.cast_one, Even.zero, if_true,
      if_neg (show ¬Even (1 : ℤ) by decide)] at h1
    rw [gauss_comm hΓη (contDiff_curve_flat T (.inl e)) hcη, gauss_comm hΓη hβ hβη] at h1
    show 1 - _ = _
    linarith
  have hlim : Tendsto (fun η => pairing (Finsupp.single (Γ η) 1)
      ((ownPlacement T).flowChain deg)) (𝓝[>] 0) (𝓝 (deg (T.strandColour e) : ℝ)) := by
    simp only [pairing_single_flowChain]
    rw [show (deg (T.strandColour e) : ℝ) =
      ∑ i : FlowPiece T, (flowWeight T deg i : ℝ) * if i = .inl e then 1 else 0 by
        simp [flowWeight]]
    refine tendsto_finsetSum _ fun i _ => Tendsto.const_mul _ ?_
    split_ifs with hi
    · subst hi; exact hstrand
    · exact (hother i hi).mono_left nhdsWithin_le_nhds
  -- all these circles pair alike
  have hconst : ∀ η > 0, pairing (Finsupp.single (Γ η) 1) ((ownPlacement T).flowChain deg) =
      pairing (Finsupp.single (fun t => R (1, 0, t)) 1) ((ownPlacement T).flowChain deg) :=
    fun η hη => by
    let r : ℝ → ℝ := fun u => 1 - u + u * (δ * η)
    have hr : ∀ u : Icc (0 : ℝ) 1, 0 < r u := fun u => by
      rcases u.2.1.eq_or_lt with h | h
      · simp [r, ← h]
      · nlinarith [mul_pos h (mul_pos hδ hη), u.2.2]
    have hd : ∀ a b t : ℝ, deriv (fun t => R (a, b, t)) t = fderiv ℝ R (a, b, t) (0, 0, 1) :=
      fun a b t => ((hR.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt t
        ((hasDerivAt_const t a).prodMk ((hasDerivAt_const t b).prodMk (hasDerivAt_id t)))).deriv
    have hcu : Continuous fun z : Icc (0 : ℝ) 1 × ℝ =>
        (r (z.1 : ℝ), (z.1 : ℝ) * z₀, z.2) := by fun_prop
    have := isPreconnected_iff_preconnectedSpace.1 (isPreconnected_Icc (a := (0 : ℝ)) (b := 1))
    have key := pairing_eq_of_homotopy (X := Icc (0 : ℝ) 1) (m := fun _ : Unit => (1 : ℤ))
      (n := flowWeight T deg) (Γ := fun u _ t => R (r u, (u : ℝ) * z₀, t))
      (Δ := fun _ i t => (ownPlacement T).curve i (flat t))
      (fun _ => hR.continuous.comp hcu)
      (fun _ => by
        simp only [hd]
        exact ((hR.continuous_fderiv one_ne_zero).comp hcu).clm_apply continuous_const)
      (fun i => (contDiff_curve_flat T i).continuous.comp continuous_snd)
      (fun i => ((contDiff_curve_flat T i).continuous_deriv le_rfl).comp continuous_snd)
      (fun u _ => hR.comp (contDiff_const.prodMk (contDiff_const.prodMk contDiff_id)))
      (fun _ i => contDiff_curve_flat T i)
      (fun u => by
        have := hRp (r u) ((u : ℝ) * z₀) 0
        simp only [zero_add] at this
        simp [boundary_family, this])
      (fun _ => Placement.boundary_flowChain hT ownPlacement_isEmbedded ownPlacement_isAttached
        deg hbal)
      (fun u _ i x t => hne (hr u).ne' i x t) ⟨1, right_mem_Icc.2 zero_le_one⟩
      ⟨0, left_mem_Icc.2 zero_le_one⟩
    have hfam : ∀ γ : ℝ → V, family (fun _ : Unit => (1 : ℤ)) (fun _ => γ) = Finsupp.single γ 1 :=
      fun γ => by simp [family]
    simpa [r, hfam, Γ, Placement.flowChain] using key
  have hR1 : (fun t => R (1, 0, t)) =
      fun t => φ !₂[Real.cos (2 * π * t), Real.sin (2 * π * t), 0] := funext fun t => by simp [R]
  rw [← hR1]
  refine tendsto_nhds_unique (tendsto_const_nhds.congr' ?_) hlim
  filter_upwards [self_mem_nhdsWithin] with η (hη : 0 < η) using (hconst η hη).symm

/-- The pairing with the flow of a closed balanced graph is a class on its complement, and its
value on a meridian of a strand is the degree of the colour of the strand. -/
theorem exists_flowLinkingClass (hT : T.numEnds = 0) (deg : κ → ℤ) (hbal : IsBalanced T deg) :
    ∃ χ : singularHomology 1 ↥T.imageᶜ →+ ℝ,
      (∀ (γ₀ : ℝ → V) (γ : C(Circle, ↥T.imageᶜ)), ContDiff ℝ ∞ γ₀ → Periodic γ₀ 1 →
        (∀ t : ℝ, (γ (Circle.exp (2 * π * t)) : V) = γ₀ t) →
        χ (loopHomologyClass γ) =
          pairing (Finsupp.single γ₀ 1) ((ownPlacement T).flowChain deg)) ∧
      ∀ (e : T.Strand) (μ : C(Circle, ↥T.imageᶜ)),
        IsMeridianLoop (standardOrientation 3) T.image (T.curve e) (T.domain e) μ →
          χ (loopHomologyClass μ) = deg (T.strandColour e) := by
  obtain ⟨χ, hχ⟩ := exists_hom_pairing_flowChain hT deg hbal
  refine ⟨χ, fun γ₀ γ hγ₀ _ hγ => hχ γ₀ γ (hγ₀.of_le (by simp)) hγ, ?_⟩
  rintro e μ ⟨φ, hloc, hinj, hor, hK, ⟨s, hsm, hsc, hsa⟩, hw⟩
  have hφs : ContDiff ℝ ∞ φ := contMDiff_iff_contDiff.1 fun x => (hloc x).contMDiffAt
  rw [hχ (fun t => φ !₂[Real.cos (2 * π * t), Real.sin (2 * π * t), 0]) μ
    ((hφs.comp (contDiff_piLp' 2 fun i => by fin_cases i <;> simp <;> fun_prop)).of_le (by simp))
    fun t => (hw _).trans (by
      rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im])]
  exact pairing_chartCircle hT deg hbal e hφs hinj hor hK hsm hsc hsa

end Canon.Skein.RibbonLinking
