/-
Half turns lifted along upright pieces of glueings of standard spheres.
-/
import Canon.TopologicalTheories.ConformalBlocks.AndersenUeno.Proofs.Comparison.BlockArcs
import Canon.TopologicalTheories.ConformalBlocks.AndersenUeno.Proofs.Comparison.BlockMotion
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Comparison.BlockFrames
import Canon.Lemmas.Bordism.GlueingComparison

/-!
# Half turns of block glueings

Let the collapse of a glueing of two standard spheres be an upright diffeomorphism near the arc
of the equator between two neighbouring standard points.  Then the half turn of the two points of
the piece glues to the half turn of the two points of the glued sphere: a thin exchange along the
arc, carried over by the diffeomorphism, ends on both spheres at their half turns.

## Main results

* `FarTopology.ConformalBlocks.BlockModel.exists_halfTurn_pair`: the two half turns at once.
* `FarTopology.ConformalBlocks.BlockModel.liftsLeft_at`,
  `FarTopology.ConformalBlocks.BlockModel.liftsRight_at`: the lifts.
-/

open scoped Manifold ContDiff Topology
open Filter Set BordismB BordismB.MarkedSurface
open FarTopology.ConformalBlocks.PlanarMotion

attribute [local instance] Manifold.fact_finrank_euclideanSpace_succ

noncomputable section

namespace FarTopology.ConformalBlocks.BlockModel

/-- The next point, below the last. -/
theorem mk_add_one {n : ℕ} [NeZero n] (i : ℕ) (h : i + 1 < n) :
    (⟨i, Nat.lt_of_succ_lt h⟩ : Fin n) + 1 = ⟨i + 1, h⟩ := by
  ext
  rw [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (show 1 < n by omega),
    Nat.mod_eq_of_lt h]

/-- In the chart opposite the gap the coordinates between those of two points are the arc between
them. -/
theorem standardAngle_le_of_gapCoord {n : ℕ} (l l' : Fin n) {t : ℝ}
    (ht : t ∈ Icc (gapCoord n l) (gapCoord n l')) :
    gapAngle n + 2 * Real.arctan t ∈ Icc (standardAngle n l) (standardAngle n l') := by
  have e : ∀ m, 2 * Real.arctan (gapCoord n m) = standardAngle n m - gapAngle n := fun m => by
    obtain ⟨h1, h2⟩ := half_standardAngle_sub_gapAngle_mem n m
    rw [gapCoord, Real.arctan_tan h1 h2]
    ring
  have h1 := Real.arctan_strictMono.monotone ht.1
  have h2 := Real.arctan_strictMono.monotone ht.2
  exact ⟨by linarith [e l], by linarith [e l']⟩

/-- **Two half turns at once.**  An upright diffeomorphism `Ψ` carries two neighbouring standard
points of one sphere to two of another; on an open set `S` round the arc between them it meets
none of the standard points except as images of standard points and misses one beside the two.
Then there are diffeomorphisms isotopic to the two half turns which `Ψ` intertwines, the first
being the identity off `S`. -/
theorem exists_halfTurn_pair {N p : ℕ} [NeZero N] [NeZero p] (hN : 2 ≤ N) (hp : 2 ≤ p)
    (i : Fin N) (hi : (i : ℕ) + 1 < N) (i' : Fin p) (hi' : (i' : ℕ) + 1 < p) (k : Fin p)
    (hk : (k : ℕ) < i' ∨ (i' : ℕ) + 1 < k)
    {Ψ : (ClosedOrientedManifold.sphere 2).carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯
      (ClosedOrientedManifold.sphere 2).carrier} (hΨ : IsUpright Ψ)
    (h0 : Ψ (standardPoint N i) = standardPoint p i')
    (h1 : Ψ (standardPoint N (i + 1)) = standardPoint p (i' + 1))
    {S : Set (ClosedOrientedManifold.sphere 2).carrier} (hS : IsOpen S)
    (hseg : ∀ θ ∈ Icc (standardAngle N i) (standardAngle N (i + 1)), equatorChart θ 0 ∈ S)
    (hcut : ∀ q ∈ S, Ψ q ≠ standardPoint p k)
    (hmark : ∀ q ∈ S, ∀ l, Ψ q = standardPoint p l → ∃ l', q = standardPoint N l') :
    ∃ (φN : Morphism.MarkedDiffeo (standardSphere N) (standardSphere N))
      (φp : Morphism.MarkedDiffeo (standardSphere p) (standardSphere p)),
      Morphism.Isotopic φN (halfTurn N hN i) ∧ Morphism.Isotopic φp (halfTurn p hp i') ∧
      (∀ q, Ψ (φN.1 q) = φp.1 (Ψ q)) ∧ (∀ q ∉ S, φN.1 q = q) ∧ ∀ q ∈ S, φN.1 q ∈ S := by
  set β := gapAngle N with hβ
  set γ := gapAngle p with hγ
  set x := gapCoord N i with hx
  set y := gapCoord N (i + 1) with hy
  set X := gapCoord p i' with hX
  set Y := gapCoord p (i' + 1) with hY
  have hiv : ((i + 1 : Fin N) : ℕ) = (i : ℕ) + 1 :=
    congrArg Fin.val (mk_add_one (n := N) i hi)
  have hiv' : ((i' + 1 : Fin p) : ℕ) = (i' : ℕ) + 1 :=
    congrArg Fin.val (mk_add_one (n := p) i' hi')
  have hxy : x < y := strictMono_gapCoord N (by rw [Fin.lt_def, hiv]; omega)
  have hXY : X < Y := strictMono_gapCoord p (by rw [Fin.lt_def, hiv']; omega)
  set cN : ℂ → (ClosedOrientedManifold.sphere 2).carrier := equatorChart β
  have hcN : Continuous cN := (contMDiff_equatorChart β).continuous
  set g : ℂ → ℂ := fun u => equatorCoord γ (Ψ (cN u)).1 with hgdef
  -- the segment
  have hsegS : ∀ t ∈ Icc x y, cN t ∈ S := fun t ht => by
    show equatorChart β (t : ℂ) ∈ S
    rw [equatorChart_real]
    exact hseg _ (standardAngle_le_of_gapCoord i (i + 1) ht)
  have hxN : cN x = standardPoint N i := equatorChart_gapCoord N i
  have hyN : cN y = standardPoint N (i + 1) := equatorChart_gapCoord N (i + 1)
  have hgap : ∀ t ∈ Icc x y, Ψ (cN t) ∈ range (equatorChart γ) := by
    refine mem_range_equatorChart_of_marks (Z := gapCoord p k) hXY ?_
      (Ψ.continuous.comp (hcN.comp Complex.continuous_ofReal)) ?_ (fun t ht => ?_)
      (show Ψ (cN x) = _ by rw [hxN, h0]; exact (equatorChart_gapCoord p i').symm)
      (show Ψ (cN y) = _ by rw [hyN, h1]; exact (equatorChart_gapCoord p (i' + 1)).symm)
      (fun t ht e => hcut _ (hsegS t ht) (e.trans (equatorChart_gapCoord p k)))
    · rcases hk with h | h
      · exact .inl (strictMono_gapCoord p h)
      · exact .inr (strictMono_gapCoord p (by rw [Fin.lt_def, hiv']; omega))
    · exact fun s _ t _ e =>
        Complex.ofReal_injective (injective_equatorChart β (Ψ.injective e))
    · obtain ⟨β', z, c, g₀, D, -, -, hz, -, -, he⟩ := hΨ.chart β t
      show (Ψ (equatorChart β (t : ℂ))).1 0 = 0
      rw [show Ψ (equatorChart β (t : ℂ)) = equatorChart β' (g₀ t) from he.eq_of_nhds, hz,
        equatorChart_apply_zero_eq_zero_iff, Complex.ofReal_im]
  -- an open set round the segment
  set O₁ : Set ℂ := cN ⁻¹' S ∩ (fun u => Ψ (cN u)) ⁻¹' range (equatorChart γ) ∩
    {u | ∀ l : Fin N, l ≠ i → l ≠ i + 1 → cN u ≠ standardPoint N l} with hO₁def
  have hO₁ : IsOpen O₁ := by
    refine ((hS.preimage hcN).inter ((isOpenEmbedding_equatorChart γ).isOpen_range.preimage
      (Ψ.continuous.comp hcN))).inter ?_
    simp only [ofPred_forall]
    exact isOpen_iInter_of_finite fun l => isOpen_iInter_of_finite fun _ =>
      isOpen_iInter_of_finite fun _ => isOpen_ne_fun hcN continuous_const
  have hsegO₁ : ∀ t ∈ Icc x y, (t : ℂ) ∈ O₁ := fun t ht => by
    refine ⟨⟨hsegS t ht, hgap t ht⟩, fun l hl hl' e => ?_⟩
    have e' : t = gapCoord N l := Complex.ofReal_injective
      (injective_equatorChart β (e.trans (equatorChart_gapCoord N l).symm))
    rw [e'] at ht
    have a1 := (strictMono_gapCoord N).le_iff_le.1 ht.1
    have a2 := (strictMono_gapCoord N).le_iff_le.1 ht.2
    rw [Fin.le_def] at a1 a2
    rw [hiv] at a2
    rcases Nat.eq_or_lt_of_le a1 with h | h
    · exact hl (Fin.ext h.symm)
    · exact hl' (Fin.ext (by rw [hiv]; omega))
  have hgC : ∀ u ∈ O₁, ContDiffAt ℝ ∞ g u := fun u hu => contDiffAt_coord_comp hu.1.2
  have hge : ∀ u ∈ O₁, equatorChart γ (g u) = Ψ (cN u) := fun u hu => equatorChart_coord hu.1.2
  set O₂ : Set ℂ := O₁ ∩ (fun u => (fderiv ℝ g u Complex.I).im) ⁻¹' Ioi 0 with hO₂def
  have hgOn : ContDiffOn ℝ ∞ g O₁ := fun u hu => (hgC u hu).contDiffWithinAt
  have hO₂ : IsOpen O₂ :=
    (Complex.continuous_im.comp_continuousOn (((hgOn.continuousOn_fderiv_of_isOpen hO₁
      (by simp)).clm_apply continuousOn_const))).isOpen_inter_preimage hO₁ isOpen_Ioi
  -- upward on the segment
  have hDI : ∀ t : ℝ, (t : ℂ) ∈ O₁ →
      ∃ c : ℝ, 0 < c ∧ fderiv ℝ g t Complex.I = c • Complex.I := fun t ht => by
    obtain ⟨⟨c, D, hc, hD, hd⟩, -⟩ :=
      exists_hasFDerivAt_upright (β := β) (γ := γ) hΨ (t := t) ht.1.2
    exact ⟨c, hc, by rw [show fderiv ℝ g (t : ℂ) = D from hd.fderiv, hD]⟩
  set Rr : Set ℝ := interior {s : ℝ | (g s).im = 0} with hRr
  set O₃ : Set ℂ := O₂ ∩ Complex.re ⁻¹' Rr with hO₃def
  have hO₃ : IsOpen O₃ := hO₂.inter (isOpen_interior.preimage Complex.continuous_re)
  have hsegO₃ : ∀ t ∈ Icc x y, (t : ℂ) ∈ O₃ := fun t ht => by
    refine ⟨⟨hsegO₁ t ht, ?_⟩, ?_⟩
    · obtain ⟨c, hc, e⟩ := hDI t (hsegO₁ t ht)
      show 0 < (fderiv ℝ g t Complex.I).im
      simp [e, hc]
    · show (t : ℂ).re ∈ Rr
      rw [Complex.ofReal_re]
      exact mem_interior_iff_mem_nhds.2
        (exists_hasFDerivAt_upright (β := β) (γ := γ) hΨ (t := t) (hgap t ht)).2
  obtain ⟨δ, hδ, hsub⟩ := ((isCompact_Icc (a := x) (b := y)).image
    Complex.continuous_ofReal).exists_thickening_subset_open hO₃ (by
      rintro _ ⟨t, ht, rfl⟩
      exact hsegO₃ t ht)
  set O : Set ℂ := Complex.re ⁻¹' Ioo (x - δ / 2) (y + δ / 2) ∩
    Complex.im ⁻¹' Ioo (-(δ / 2)) (δ / 2) with hOdef
  have hO : IsOpen O :=
    (isOpen_Ioo.preimage Complex.continuous_re).inter (isOpen_Ioo.preimage Complex.continuous_im)
  have hsegO : ∀ t ∈ Icc x y, (t : ℂ) ∈ O := fun t ht => by
    simp only [hOdef, mem_inter_iff, mem_preimage, Complex.ofReal_re, Complex.ofReal_im, mem_Ioo]
    exact ⟨⟨by linarith [ht.1], by linarith [ht.2]⟩, by linarith, by linarith⟩
  have hOsub : O ⊆ O₃ := fun u hu => by
    refine hsub (Metric.mem_thickening_iff.2
      ⟨((max x (min u.re y) : ℝ) : ℂ), mem_image_of_mem _ ⟨le_max_left _ _,
        max_le hxy.le (min_le_right _ _)⟩, ?_⟩)
    rw [dist_eq_norm]
    refine lt_of_le_of_lt (Complex.norm_le_abs_re_add_abs_im _) ?_
    simp only [Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, sub_zero]
    have h2 : |u.im| < δ / 2 := abs_lt.2 hu.2
    have h3 : |u.re - max x (min u.re y)| ≤ δ / 2 := by
      rw [abs_le]
      rcases le_total u.re y with h | h
      · rw [min_eq_left h]
        rcases le_total x u.re with h' | h'
        · rw [max_eq_right h']; constructor <;> linarith
        · rw [max_eq_left h']; constructor <;> linarith [hu.1.1]
      · rw [min_eq_right h, max_eq_right hxy.le]
        constructor <;> linarith [hu.1.2]
    linarith
  -- the half planes are kept
  have hmono : ∀ u ∈ O, (u.im ≤ 0 → (g u).im ≤ 0) ∧ (0 ≤ u.im → 0 ≤ (g u).im) := fun u hu => by
    let φ : ℝ → ℝ := fun s => (g ((u.re : ℂ) + s • Complex.I)).im
    have hin : ∀ s ∈ Ioo (-(δ / 2)) (δ / 2), (u.re : ℂ) + s • Complex.I ∈ O := fun s hs =>
      ⟨by simpa using hu.1, by simpa using hs⟩
    have hd : ∀ s ∈ Ioo (-(δ / 2)) (δ / 2), HasDerivAt φ
        (fderiv ℝ g ((u.re : ℂ) + s • Complex.I) Complex.I).im s := fun s hs => by
      have h1 : HasDerivAt (fun s : ℝ => (u.re : ℂ) + s • Complex.I) Complex.I s := by
        simpa using ((hasDerivAt_id s).smul_const Complex.I).const_add (u.re : ℂ)
      exact Complex.imCLM.hasFDerivAt.comp_hasDerivAt s
        ((((hgC _ (hOsub (hin s hs)).1.1).differentiableAt (by simp)).hasFDerivAt).comp_hasDerivAt
          s h1)
    have hsm : StrictMonoOn φ (Ioo (-(δ / 2)) (δ / 2)) := by
      refine strictMonoOn_of_deriv_pos (convex_Ioo _ _)
        (fun s hs => (hd s hs).continuousAt.continuousWithinAt) fun s hs => ?_
      rw [interior_Ioo] at hs
      rw [(hd s hs).deriv]
      exact (hOsub (hin s hs)).1.2
    have hz : φ 0 = 0 := by
      have := interior_subset (hOsub hu).2
      simpa [φ] using this
    have hv : φ u.im = (g u).im := by
      show (g ((u.re : ℂ) + u.im • Complex.I)).im = _
      rw [Complex.real_smul, Complex.re_add_im]
    have h0 : (0 : ℝ) ∈ Ioo (-(δ / 2)) (δ / 2) := ⟨by linarith, by linarith⟩
    refine ⟨fun h => ?_, fun h => ?_⟩
    · rw [← hv, ← hz]
      exact hsm.monotoneOn hu.2 h0 h
    · rw [← hv, ← hz]
      exact hsm.monotoneOn h0 hu.2 h
  -- the motion on the first sphere
  obtain ⟨Θ, hΘ, hΘim, hΘx, hΘy, hΘd⟩ := exists_thinSwap hxy hO hsegO
  obtain ⟨-, hΘ0, ⟨Θ', hΘ's, hΘinv⟩, C, hC, hCO, hfixC⟩ := id hΘ
  have hF : IsPlaneFamily Θ := by
    obtain ⟨R, hR⟩ := hC.isBounded.exists_norm_le
    exact ⟨hΘ.1, ⟨Θ', hΘ's, fun t z => (hΘinv t z).1, fun t z => (hΘinv t z).2⟩, R + 1,
      fun t z hz => hfixC t z fun hzC => by linarith [hR z hzC]⟩
  have hrestO : ∀ l, l ≠ i → l ≠ i + 1 → (gapCoord N l : ℂ) ∉ O := fun l hl hl' h =>
    (hOsub h).1.1.2 l hl hl' (equatorChart_gapCoord N l)
  have hrestN : ∀ τ l, l ≠ i → l ≠ i + 1 → Θ τ =ᶠ[𝓝 (gapCoord N l : ℂ)] id :=
    fun τ l hl hl' => eventuallyEq_of_mem
      (hC.isClosed.isOpen_compl.mem_nhds fun h => hrestO l hl hl' (hCO h))
      fun z hz => hfixC τ z hz
  have hDN : ∀ τ l, HasFDerivAt (Θ τ) (ContinuousLinearMap.id ℝ ℂ) (gapCoord N l : ℂ) :=
    fun τ l => by
      by_cases hl : l = i
      · exact hl ▸ (hΘd τ).1
      by_cases hl' : l = i + 1
      · exact hl' ▸ (hΘd τ).2
      exact (hasFDerivAt_id _).congr_of_eventuallyEq (hrestN τ l hl hl')
  have hendN : ∀ l, Θ 1 (gapCoord N l) = gapCoord N (_root_.Equiv.swap i (i + 1) l) := fun l => by
    by_cases hl : l = i
    · rw [hl, _root_.Equiv.swap_apply_left]; exact hΘx
    by_cases hl' : l = i + 1
    · rw [hl', _root_.Equiv.swap_apply_right]; exact hΘy
    rw [_root_.Equiv.swap_apply_of_ne_of_ne hl hl']
    exact (hrestN 1 l hl hl').eq_of_nhds
  obtain ⟨φN, hφN, hisoN⟩ := exists_isotopic_halfTurn_of_frames hN i hi hF hΘ0
    (fun τ _ l => by simp [(hDN τ l).fderiv])
    (fun l => ⟨1, one_pos, by simp [(hDN 1 l).fderiv]⟩)
    (fun τ l hl hl' => (hrestN τ l hl hl').eq_of_nhds)
    (fun t => (hΘim t).1) (fun t => (hΘim t).2) hendN
  -- the motion on the second sphere
  obtain ⟨Φ, hΦ, hΦe, hΦ0, -, hΦr⟩ := exists_chartExtension β hF hΘ0
  have hΦfix : ∀ τ q, q ∉ cN '' C → Φ τ q = q := fun τ q hq => by
    rcases eq_centre_or_mem_range β q with rfl | ⟨z, rfl⟩
    · exact (hΦ0 τ).self_of_nhds
    · rw [hΦe, hfixC τ z fun h => hq ⟨z, h, rfl⟩]
  let Ξ : ℝ → (ClosedOrientedManifold.sphere 2).carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯
      (ClosedOrientedManifold.sphere 2).carrier := fun τ => Ψ.symm.trans ((Φ τ).trans Ψ)
  have hΞa : ∀ τ q, Ξ τ (Ψ q) = Ψ (Φ τ q) := fun τ q => by
    show Ψ (Φ τ (Ψ.symm (Ψ q))) = _
    rw [Ψ.symm_apply_apply]
  have hΞs : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 2) ∞
      (fun q : ℝ × (ClosedOrientedManifold.sphere 2).carrier => Ξ q.1 q.2) :=
    Ψ.contMDiff.comp (hΦ.comp (contMDiff_fst.prodMk (Ψ.symm.contMDiff.comp contMDiff_snd)))
  set K : Set (ClosedOrientedManifold.sphere 2).carrier := Ψ '' (cN '' C) with hK
  have hKc : IsClosed K := ((hC.image hcN).image Ψ.continuous).isClosed
  have hgapK : equatorChart (γ - Real.pi) 0 ∉ K := by
    rintro ⟨_, ⟨z, hz, rfl⟩, e⟩
    exact antipode_notMem_range γ (e ▸ (hOsub (hCO hz)).1.1.1.2)
  have hΞfix : ∀ τ, ∀ q ∈ Kᶜ, Ξ τ q = q := fun τ q hq => by
    show Ψ (Φ τ (Ψ.symm q)) = q
    rw [hΦfix τ _ fun h => hq ⟨_, h, Ψ.apply_symm_apply q⟩, Ψ.apply_symm_apply]
  obtain ⟨G, hG, hGe⟩ := exists_chartRestriction γ Ξ hΞs (hKc.isOpen_compl.mem_nhds hgapK) hΞfix
  have hG0 : ∀ z, G 0 z = z := fun z => injective_equatorChart γ (by
    rw [← hGe]
    show Ψ (Φ 0 (Ψ.symm _)) = _
    rw [hΦr, Ψ.apply_symm_apply])
  -- the chart intertwines the motions
  have hGg : ∀ τ, ∀ u ∈ O, G τ (g u) = g (Θ τ u) := fun τ u hu => injective_equatorChart γ (by
    rw [← hGe, hge u (hOsub hu).1.1, hge _ (hOsub (hΘ.mapsTo τ hu)).1.1, hΞa]
    show Ψ (Φ τ (equatorChart β u)) = Ψ (equatorChart β (Θ τ u))
    rw [hΦe])
  have hgx : g x = X := by
    show equatorCoord γ (Ψ (cN x)).1 = _
    rw [hxN, h0, ← equatorChart_gapCoord p i']
    exact equatorCoord_chartVec γ _
  have hgy : g y = Y := by
    show equatorCoord γ (Ψ (cN y)).1 = _
    rw [hyN, h1, ← equatorChart_gapCoord p (i' + 1)]
    exact equatorCoord_chartVec γ _
  have hxO : (x : ℂ) ∈ O := hsegO x ⟨le_rfl, hxy.le⟩
  have hyO : (y : ℂ) ∈ O := hsegO y ⟨hxy.le, le_rfl⟩
  -- upward frames at the moving points
  have hDG : ∀ τ (t : ℝ) (ht : (t : ℂ) ∈ O) (T : ℝ), g t = T →
      HasFDerivAt (Θ τ) (ContinuousLinearMap.id ℝ ℂ) (t : ℂ) →
      ∃ c : ℝ, 0 < c ∧ fderiv ℝ (G τ) (T : ℂ) Complex.I = c⁻¹ • fderiv ℝ g (Θ τ t) Complex.I := by
    intro τ t ht T hT hd
    obtain ⟨c, hc, hI⟩ := hDI t (hOsub ht).1.1
    refine ⟨c, hc, ?_⟩
    have hgt := ((hgC _ (hOsub ht).1.1).differentiableAt (by simp)).hasFDerivAt
    have hgΘ := ((hgC _ (hOsub (hΘ.mapsTo τ ht)).1.1).differentiableAt (by simp)).hasFDerivAt
    have hev : (fun u => G τ (g u)) =ᶠ[𝓝 (t : ℂ)] fun u => g (Θ τ u) :=
      eventuallyEq_of_mem (hO.mem_nhds ht) (hGg τ)
    have e1 := (hT.symm ▸ (hG.differentiable τ (T : ℂ)).hasFDerivAt).comp (t : ℂ) hgt
    have e2 := (hgΘ.comp (t : ℂ) hd).congr_of_eventuallyEq hev
    have := DFunLike.congr_fun (e1.unique e2) Complex.I
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at this
    rw [hI, map_smul] at this
    rw [← this, smul_smul, inv_mul_cancel₀ hc.ne', one_smul, hT]
  have hrestp : ∀ τ l, l ≠ i' → l ≠ i' + 1 → G τ =ᶠ[𝓝 (gapCoord p l : ℂ)] id := fun τ l hl hl' => by
    have hnK : standardPoint p l ∉ K := by
      rintro ⟨_, ⟨z, hz, rfl⟩, e⟩
      obtain ⟨l', hl''⟩ := hmark _ (hOsub (hCO hz)).1.1.1.1 l e
      by_cases h₁ : l' = i
      · exact hl (standardPoint_injective p ((e.symm.trans (by rw [hl'', h₁])).trans h0))
      by_cases h₂ : l' = i + 1
      · exact hl' (standardPoint_injective p ((e.symm.trans (by rw [hl'', h₂])).trans h1))
      exact (hOsub (hCO hz)).1.1.2 l' h₁ h₂ hl''
    filter_upwards [((contMDiff_equatorChart γ).continuous.tendsto' _ _
      (equatorChart_gapCoord p l)).eventually (hKc.isOpen_compl.mem_nhds hnK)] with w hw
    exact injective_equatorChart γ ((hGe τ w).symm.trans (hΞfix τ _ hw))
  have hendp : ∀ l, G 1 (gapCoord p l) = gapCoord p (_root_.Equiv.swap i' (i' + 1) l) := fun l => by
    by_cases hl : l = i'
    · rw [hl, _root_.Equiv.swap_apply_left, ← hX, ← hgx, hGg 1 _ hxO, hΘx, hgy]
    by_cases hl' : l = i' + 1
    · rw [hl', _root_.Equiv.swap_apply_right, ← hY, ← hgy, hGg 1 _ hyO, hΘy, hgx]
    rw [_root_.Equiv.swap_apply_of_ne_of_ne hl hl']
    exact (hrestp 1 l hl hl').eq_of_nhds
  obtain ⟨φp, hφp, hisop⟩ := exists_isotopic_halfTurn_of_frames hp i' hi' hG hG0
    (fun τ _ l => by
      by_cases hl : l = i'
      · subst hl
        obtain ⟨c, hc, e⟩ := hDG τ x hxO X hgx (hΘd τ).1
        rw [← hX, e, Complex.mem_slitPlane_iff]
        left
        have := (hOsub (hΘ.mapsTo τ hxO)).1.2
        simpa using mul_pos (inv_pos.2 hc) this
      by_cases hl' : l = i' + 1
      · subst hl'
        obtain ⟨c, hc, e⟩ := hDG τ y hyO Y hgy (hΘd τ).2
        rw [← hY, e, Complex.mem_slitPlane_iff]
        left
        have := (hOsub (hΘ.mapsTo τ hyO)).1.2
        simpa using mul_pos (inv_pos.2 hc) this
      rw [(hrestp τ l hl hl').fderiv_eq]
      simp)
    (fun l => by
      by_cases hl : l = i'
      · subst hl
        obtain ⟨c, hc, e⟩ := hDG 1 x hxO X hgx (hΘd 1).1
        obtain ⟨d, hd, e'⟩ := hDI y (hOsub hyO).1.1
        exact ⟨c⁻¹ * d, by positivity, by rw [← hX, e, hΘx, e', smul_smul]⟩
      by_cases hl' : l = i' + 1
      · subst hl'
        obtain ⟨c, hc, e⟩ := hDG 1 y hyO Y hgy (hΘd 1).2
        obtain ⟨d, hd, e'⟩ := hDI x (hOsub hxO).1.1
        exact ⟨c⁻¹ * d, by positivity, by rw [← hY, e, hΘy, e', smul_smul]⟩
      exact ⟨1, one_pos, by rw [(hrestp 1 l hl hl').fderiv_eq]; simp⟩)
    (fun τ l hl hl' => (hrestp τ l hl hl').eq_of_nhds)
    (fun t => by
      rw [← hX, ← hgx, hGg t _ hxO]
      exact (hmono _ (hΘ.mapsTo t hxO)).1 (hΘim t).1)
    (fun t => by
      rw [← hY, ← hgy, hGg t _ hyO]
      exact (hmono _ (hΘ.mapsTo t hyO)).2 (hΘim t).2)
    hendp
  -- the two diffeomorphisms are the ends of the families
  have hN1 : ∀ q, φN.1 q = Φ 1 q := fun q => by
    rcases eq_centre_or_mem_range β q with rfl | ⟨z, rfl⟩
    · exact hφN.1.trans (hΦ0 1).self_of_nhds.symm
    · exact (hφN.2 z).trans (hΦe 1 z).symm
  have hp1 : ∀ q, φp.1 q = Ξ 1 q := fun q => by
    rcases eq_centre_or_mem_range γ q with rfl | ⟨z, rfl⟩
    · exact hφp.1.trans (hΞfix 1 _ hgapK).symm
    · exact (hφp.2 z).trans (hGe 1 z).symm
  refine ⟨φN, φp, hisoN, hisop,
    fun q => (congrArg Ψ (hN1 q)).trans ((hΞa 1 q).symm.trans (hp1 (Ψ q)).symm),
    fun q hq => (hN1 q).trans
      (hΦfix 1 q fun ⟨z, hz, e⟩ => hq (e ▸ (hOsub (hCO hz)).1.1.1.1)), fun q hq => ?_⟩
  refine (hN1 q).symm ▸ ?_
  by_cases h : q ∈ cN '' C
  · obtain ⟨z, hz, rfl⟩ := h
    show Φ 1 (equatorChart β z) ∈ S
    rw [hΦe]
    exact (hOsub (hΘ.mapsTo 1 (hCO hz))).1.1.1.1
  · rwa [hΦfix 1 q h]

variable {m n : ℕ} {c : BlockMap m n}

/-- **A half turn of the first piece glues to that of the same points**, when near the arc between
the two points the collapse is an upright diffeomorphism into the first piece. -/
theorem liftsLeft_at (G : BlockGlueing m n c) (i : ℕ) (hi : i + 1 < m)
    {Ψ : (ClosedOrientedManifold.sphere 2).carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯
      (ClosedOrientedManifold.sphere 2).carrier} (hΨ : IsUpright Ψ)
    (h0 : Ψ (standardPoint (m + n) ⟨i, by omega⟩) = standardPoint (m + 1) ⟨i, by omega⟩)
    (h1 : Ψ (standardPoint (m + n) ⟨i + 1, by omega⟩) = standardPoint (m + 1) ⟨i + 1, by omega⟩)
    (harc : ∀ θ ∈ Icc (standardAngle (m + n) ⟨i, by omega⟩)
        (standardAngle (m + n) ⟨i + 1, by omega⟩),
      equatorChart θ 0 ∉ range G.seam ∧
        G.collapse =ᶠ[𝓝 (equatorChart θ 0)] fun q => Sum.inl (Ψ q)) :
    haveI : NeZero (m + n) := ⟨by omega⟩
    Glueing.IsGluedMorphism G G
      (Morphism.sum ⟨Quot.mk _ (halfTurn (m + 1) (by omega) ⟨i, by omega⟩), 0⟩
        (Morphism.id (standardSphere (n + 1))))
      ⟨Quot.mk _ (halfTurn (m + n) (by omega) ⟨i, by omega⟩), 0⟩ := by
  have : NeZero (m + n) := ⟨by omega⟩
  have e0 := mk_add_one (n := m + n) i (by omega)
  have e1 := mk_add_one (n := m + 1) i (by omega)
  set S : Set (ClosedOrientedManifold.sphere 2).carrier :=
    (range G.seam)ᶜ ∩ {q | ∀ᶠ z in 𝓝 q, G.collapse z = Sum.inl (Ψ z)} with hSdef
  have hS : IsOpen S := G.isClosed_range_seam.isOpen_compl.inter isOpen_setOfPred_eventually_nhds
  have hSc : ∀ q ∈ S, G.collapse q = Sum.inl (Ψ q) := fun q hq => hq.2.self_of_nhds
  have hcut : ∀ q ∈ S, Ψ q ≠ standardPoint (m + 1) (Fin.last m) := fun q hq e =>
    G.bijOn_collapse.mapsTo hq.1 (Or.inl (by rw [hSc q hq, e]; rfl))
  obtain ⟨φN, φp, hN, hp, hcomm, hfix, hmaps⟩ := exists_halfTurn_pair (p := m + 1) (by omega)
    (by omega) (⟨i, by omega⟩ : Fin (m + n)) (by simp; omega) ⟨i, by omega⟩ (by simp; omega)
    (Fin.last m) (Or.inr (by simp; omega)) hΨ h0 (by rw [e0, e1]; exact h1) hS
    (fun θ hθ => ⟨(harc θ (by rwa [e0] at hθ)).1, (harc θ (by rwa [e0] at hθ)).2⟩) hcut
    (fun q hq l e => by
      have hmem : q ∈ (standardSphere (m + n)).points := by
        refine (G.mem_points_iff q).2 ⟨hq.1, ?_⟩
        exact ((hSc q hq).trans (congrArg Sum.inl e)).symm ▸
          Finset.inl_mem_disjSum.2 (standardNumbering (m + 1) l).2
      obtain ⟨l', -, hl'⟩ := Finset.mem_map.1 hmem
      exact ⟨l', hl'.symm⟩)
  have hpfix : ∀ a, Ψ.symm a ∉ S → φp.1 a = a := fun a ha =>
    (congrArg φp.1 (Ψ.apply_symm_apply a)).symm.trans
      ((hcomm _).symm.trans ((congrArg Ψ (hfix _ ha)).trans (Ψ.apply_symm_apply a)))
  refine ⟨(add_zero (0 : ℤ)).symm, φp.sum ⟨Diffeomorph.refl _ _ ∞,
      Morphism.isMarkedDiffeo_refl (standardSphere (n + 1))⟩, φN,
    Quot.sound (Morphism.Isotopic.sum hp (Morphism.Isotopic.refl _)), Quot.sound hN, ?_, rfl,
    fun y hy => ?_⟩
  · show Sum.inl (φp.1 (standardPoint (m + 1) (Fin.last m))) = _
    rw [hpfix _ fun h => hcut _ h (Ψ.apply_symm_apply _)]
    rfl
  · by_cases hyS : y ∈ S
    · rw [hSc _ (hmaps y hyS), hSc y hyS]
      exact congrArg Sum.inl (hcomm y)
    · rw [hfix y hyS]
      cases ha : G.collapse y with
      | inl a =>
        show _ = Sum.inl (φp.1 a)
        rw [hpfix a fun h => hyS (G.bijOn_collapse.injOn h.1 hy ((hSc _ h).trans
          ((congrArg Sum.inl (Ψ.apply_symm_apply a)).trans ha.symm)) ▸ h)]
      | inr b => rfl

/-- **A half turn of the second piece glues to that of its points**, when near the arc between
the two points the collapse is an upright diffeomorphism into the second piece. -/
theorem liftsRight_at (G : BlockGlueing m n c) (i : ℕ) (hi : i + 1 < n)
    {Ψ : (ClosedOrientedManifold.sphere 2).carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯
      (ClosedOrientedManifold.sphere 2).carrier} (hΨ : IsUpright Ψ)
    (h0 : Ψ (standardPoint (m + n) ⟨m + i, by omega⟩) = standardPoint (n + 1) ⟨i + 1, by omega⟩)
    (h1 : Ψ (standardPoint (m + n) ⟨m + i + 1, by omega⟩) =
      standardPoint (n + 1) ⟨i + 1 + 1, by omega⟩)
    (harc : ∀ θ ∈ Icc (standardAngle (m + n) ⟨m + i, by omega⟩)
        (standardAngle (m + n) ⟨m + i + 1, by omega⟩),
      equatorChart θ 0 ∉ range G.seam ∧
        G.collapse =ᶠ[𝓝 (equatorChart θ 0)] fun q => Sum.inr (Ψ q)) :
    haveI : NeZero (m + n) := ⟨by omega⟩
    Glueing.IsGluedMorphism G G
      (Morphism.sum (Morphism.id (standardSphere (m + 1)))
        ⟨Quot.mk _ (halfTurn (n + 1) (by omega) ⟨i + 1, by omega⟩), 0⟩)
      ⟨Quot.mk _ (halfTurn (m + n) (by omega) ⟨m + i, by omega⟩), 0⟩ := by
  have : NeZero (m + n) := ⟨by omega⟩
  have e0 := mk_add_one (n := m + n) (m + i) (by omega)
  have e1 := mk_add_one (n := n + 1) (i + 1) (by omega)
  set S : Set (ClosedOrientedManifold.sphere 2).carrier :=
    (range G.seam)ᶜ ∩ {q | ∀ᶠ z in 𝓝 q, G.collapse z = Sum.inr (Ψ z)} with hSdef
  have hS : IsOpen S := G.isClosed_range_seam.isOpen_compl.inter isOpen_setOfPred_eventually_nhds
  have hSc : ∀ q ∈ S, G.collapse q = Sum.inr (Ψ q) := fun q hq => hq.2.self_of_nhds
  have hcut : ∀ q ∈ S, Ψ q ≠ standardPoint (n + 1) 0 := fun q hq e =>
    G.bijOn_collapse.mapsTo hq.1 (Or.inr (by rw [hSc q hq, e]; rfl))
  obtain ⟨φN, φp, hN, hp, hcomm, hfix, hmaps⟩ := exists_halfTurn_pair (p := n + 1) (by omega)
    (by omega) (⟨m + i, by omega⟩ : Fin (m + n)) (by simp; omega) ⟨i + 1, by omega⟩
    (by simp; omega) 0 (Or.inl (by simp)) hΨ h0 (by rw [e0, e1]; exact h1) hS
    (fun θ hθ => ⟨(harc θ (by rwa [e0] at hθ)).1, (harc θ (by rwa [e0] at hθ)).2⟩) hcut
    (fun q hq l e => by
      have hmem : q ∈ (standardSphere (m + n)).points := by
        refine (G.mem_points_iff q).2 ⟨hq.1, ?_⟩
        exact ((hSc q hq).trans (congrArg Sum.inr e)).symm ▸
          Finset.inr_mem_disjSum.2 (standardNumbering (n + 1) l).2
      obtain ⟨l', -, hl'⟩ := Finset.mem_map.1 hmem
      exact ⟨l', hl'.symm⟩)
  have hpfix : ∀ a, Ψ.symm a ∉ S → φp.1 a = a := fun a ha =>
    (congrArg φp.1 (Ψ.apply_symm_apply a)).symm.trans
      ((hcomm _).symm.trans ((congrArg Ψ (hfix _ ha)).trans (Ψ.apply_symm_apply a)))
  refine ⟨(zero_add (0 : ℤ)).symm, Morphism.MarkedDiffeo.sum ⟨Diffeomorph.refl _ _ ∞,
      Morphism.isMarkedDiffeo_refl (standardSphere (m + 1))⟩ φp, φN,
    Quot.sound (Morphism.Isotopic.sum (Morphism.Isotopic.refl _) hp), Quot.sound hN, rfl, ?_,
    fun y hy => ?_⟩
  · show Sum.inr (φp.1 (standardPoint (n + 1) 0)) = _
    rw [hpfix _ fun h => hcut _ h (Ψ.apply_symm_apply _)]
    rfl
  · by_cases hyS : y ∈ S
    · rw [hSc _ (hmaps y hyS), hSc y hyS]
      exact congrArg Sum.inr (hcomm y)
    · rw [hfix y hyS]
      cases ha : G.collapse y with
      | inl a => rfl
      | inr b =>
        show _ = Sum.inr (φp.1 b)
        rw [hpfix b fun h => hyS (G.bijOn_collapse.injOn h.1 hy ((hSc _ h).trans
          ((congrArg Sum.inr (Ψ.apply_symm_apply b)).trans ha.symm)) ▸ h)]

end FarTopology.ConformalBlocks.BlockModel

end
