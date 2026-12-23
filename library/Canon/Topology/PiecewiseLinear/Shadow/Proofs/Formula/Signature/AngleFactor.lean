/-
The turning factor of an angle round a triangle.
-/
import Canon.Topology.PiecewiseLinear.Shadow.Proofs.Formula.Signature.RimTurns

/-!
# The factor of an angle

An angle round a triangle turns on the square around in a product chart a fixed number `d` of
times for each turn of its coordinate.  So round the triangle the values of its turnings are `d`
times those of the coordinate along the broken segments through the centres of the chains, and
`d` is not zero when the turnings are not exact.

## Main results

* `ShadowSignature.exists_loop_factor`: functions on the punctured square.
* `ShadowSignature.exists_turning_roundValue`: the factor and the values.
-/

noncomputable section

open Set Geometry Geometry.SimplicialComplex Canon Canon.Ends
open Canon.GluingSpines (chainSet restrict fullSet mem_chainSet_iff)
open Canon.MarkedSphere (toComplex)
open HandleCalculus HandleCalculus.LineField SimplicialCochain
open scoped Real

namespace ShadowSignature

/-- **Loops in the punctured square.**  A function without zeros turns along each loop a fixed
number of times for each turn of the loop. -/
theorem exists_loop_factor {F : ℂ → ℂ}
    (hF : ContinuousOn F {z | toComplex.symm z ∈ plBall 2 ∧ z ≠ 0})
    (h0 : ∀ z ∈ {z : ℂ | toComplex.symm z ∈ plBall 2 ∧ z ≠ 0}, F z ≠ 0) :
    ∃ d : ℝ, ∀ w : unitInterval → ℂ, Continuous w → (∀ t, toComplex.symm (w t) ∈ plBall 2) →
      (∀ t, w t ≠ 0) → w 1 = w 0 →
        (Complex.logChange fun t => F (w t)).im = d * (Complex.logChange w).im := by
  let s : ℂ → ℝ := fun ζ => (max 1 ‖toComplex.symm (Complex.exp ζ)‖)⁻¹
  let ψ : ℂ → ℂ := fun ζ => s ζ • Complex.exp ζ
  have hs : ∀ ζ, 0 < s ζ := fun ζ => inv_pos.2 (lt_max_of_lt_left one_pos)
  have hψ : ∀ ζ, toComplex.symm (ψ ζ) ∈ plBall 2 ∧ ψ ζ ≠ 0 := fun ζ =>
    ⟨fun i => by
      rw [map_smul, Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos (hs ζ),
        inv_mul_le_iff₀ (lt_max_of_lt_left one_pos), mul_one]
      exact ((Real.norm_eq_abs _).symm.le.trans
        (norm_le_pi_norm (toComplex.symm (Complex.exp ζ)) i)).trans (le_max_right _ _),
      smul_ne_zero (hs ζ).ne' (Complex.exp_ne_zero ζ)⟩
  have hψc : Continuous ψ := ((continuous_const.max
    (toComplex.symm.continuous.comp Complex.continuous_exp).norm).inv₀
      fun ζ => (lt_max_of_lt_left one_pos).ne').smul Complex.continuous_exp
  obtain ⟨l, hl, hle⟩ := Complex.exists_continuousOn_log_of_starConvex (A := univ) (a₀ := (0 : ℂ))
    (convex_univ.starConvex (mem_univ _)) (mem_univ _) (F := fun ζ => F (ψ ζ))
    (hF.comp hψc.continuousOn fun ζ _ => hψ ζ) fun ζ _ => h0 _ (hψ ζ)
  have hlc : Continuous l := continuousOn_univ.1 hl
  have hexp : ∀ ζ : ℂ, Complex.exp (ζ + 2 * π * Complex.I) = Complex.exp ζ := fun ζ => by
    rw [Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  set δ := l (0 + 2 * π * Complex.I) - l 0
  have hper : Function.Periodic (fun ζ => l ζ - ζ * (δ / (2 * π * Complex.I)))
      (2 * π * Complex.I) := fun ζ => by
    have := Complex.eq_of_continuous_of_forall_exists_int_mul
      (g := fun ζ => l (ζ + 2 * π * Complex.I) - l ζ)
      ((hlc.comp (continuous_add_const (2 * π * Complex.I : ℂ))).sub hlc) (fun ζ => by
        rw [← Complex.exp_eq_one_iff, Complex.exp_sub, hle _ (mem_univ _), hle _ (mem_univ _)]
        have e : ψ (ζ + 2 * π * Complex.I) = ψ ζ := by simp only [ψ, s, hexp]
        rw [e, div_self (h0 _ (hψ ζ))]) ζ 0
    have h2 := div_mul_cancel₀ δ Complex.two_pi_I_ne_zero
    beta_reduce at this ⊢
    linear_combination this - h2
  refine ⟨δ.im / (2 * π), fun w hw hwb hw0 hwl => ?_⟩
  obtain ⟨ζ, hζ, hζe⟩ := Complex.exists_continuous_log_of_ne_zero hw hw0
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.1 ((hζe 1).trans (hwl.trans (hζe 0).symm))
  have hψw : ∀ t, ψ (ζ t) = w t := fun t => by
    have h : ‖toComplex.symm (w t)‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).2 (hwb t)
    simp only [ψ, s, hζe, max_eq_left h, inv_one, one_smul]
  rw [Complex.logChange_eq hζ hζe, Complex.logChange_eq (ℓ := fun t => l (ζ t)) (hlc.comp hζ)
    fun t => by rw [hle _ (mem_univ _), hψw], hk]
  have h := hper.int_mul k (ζ 0)
  have hkδ : l (ζ 0 + k * (2 * π * Complex.I)) - l (ζ 0) = k * δ := by
    beta_reduce at h
    linear_combination h + (k : ℂ) * div_mul_cancel₀ δ Complex.two_pi_I_ne_zero
  rw [hkδ]
  simp [Complex.mul_im]
  field_simp

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]
  [FiniteDimensional ℝ E] {K : SimplicialComplex ℝ E} {c c₁ : Finset E → E}
  {hc : IsCentreMap K c} {X : Set E} {σ : Finset E} {hc₁ : IsCentreMap (derived K c hc) c₁}
  {g : (Fin 4 → ℝ) → E} {α β : (Fin 2 → ℝ) → E} {Φ : E → ℂ}
  {hD : (derived K c hc).faces.Finite} (hdim : ∀ s ∈ K.faces, s.card ≤ 5)
  {ω : (derived K c hc).Orientation 4}
  (hbdry : ∀ s ∈ ((derived K c hc).boundary 4).faces, ∀ x ∈ s, x ∉ centresIn K c X)
  (h3 : ∀ r ∈ (restrict K X).faces, r.card ≤ 3)
include hdim hbdry h3

/-- **The factor of an angle.** -/
theorem exists_turning_roundValue (hfull : fullSet K X = X) (hσ : σ ∈ K.faces) (hσX : ↑σ ⊆ X)
    (hσ3 : σ.card = 3) (hg : IsTriangleChart hc₁ X σ g α β)
    (hΦc : ContinuousOn Φ (beyondSet K c σ)) (hΦ0 : ∀ x ∈ beyondSet K c σ, Φ x ≠ 0)
    (hΦex : ¬IsExactOn (derived K c hc) (centresBeyond K c σ) (Complex.segTurn Φ)) :
    ∃ d : ℝ, (∀ w : unitInterval → ℂ, Continuous w → (∀ t, toComplex.symm (w t) ∈ plBall 2) →
      (∀ t, w t ≠ 0) → w 1 = w 0 →
        (Complex.logChange fun t => Φ (β (toComplex.symm (w t)))).im =
          d * (Complex.logChange w).im) ∧ d ≠ 0 ∧
    ∀ t ∈ ({t ∈ fronts hD (centreColour K c) (centresIn K c X) | t 2 = c σ} : Finset _),
      roundValue hD ω.toFun (centreColour K c) (Complex.segTurn Φ) t = d *
        ∑ w ∈ listings 4 hD with centreColour K c ∘ w = id ∧ ![w 0, w 1, w 2] = t,
          (ω.toFun w : ℝ) *
            (Complex.segTurn (squareCoord β) (c₁ {c σ, w 3}) (c₁ {c σ, w 3, w 4}) +
              Complex.segTurn (squareCoord β) (c₁ {c σ, w 3, w 4}) (c₁ {c σ, w 4})) := by
  classical
  set P := {z : ℂ | toComplex.symm z ∈ plBall 2 ∧ z ≠ 0}
  have hball : ∀ z ∈ P, β (toComplex.symm z) ∈ beyondSet K c σ := fun z hz => by
    rw [← hg.sheet_zero hσ hz.1]
    have hq := sheetCoord_symm_mem (u := 0) (by simp [plBall]) hz.1
    exact mem_beyondSet_of_block hc₁ hfull hσ hσX (hg.bijOn.bijOn.mapsTo hq) fun h =>
      hz.2 (by simpa [normalCoord_sheetCoord_symm] using (hg.mem_iff _ hq).1 h)
  have hβc : ContinuousOn (fun z => β (toComplex.symm z)) P :=
    hg.bijOn_up.isPiecewiseAffineOn.1.comp toComplex.symm.continuous.continuousOn fun z hz => hz.1
  obtain ⟨d, hd⟩ := exists_loop_factor (F := fun z => Φ (β (toComplex.symm z)))
    (hΦc.comp hβc hball) fun z hz => hΦ0 _ (hball z hz)
  -- a potential on the square around
  set S := (fun z => β (toComplex.symm z)) '' P
  have hcoord : ∀ y ∈ S, squareCoord β y ∈ P ∧ β (toComplex.symm (squareCoord β y)) = y := by
    rintro _ ⟨z, hz, rfl⟩
    simp only [squareCoord, hg.bijOn_up.bijOn.injOn.leftInvOn_invFunOn hz.1,
      ContinuousLinearEquiv.apply_symm_apply]
    exact ⟨hz, trivial⟩
  have hinv : ContinuousOn (squareCoord β) (β '' plBall 2) :=
    toComplex.continuous.comp_continuousOn (Jordan.continuousOn_invFunOn
      (by rw [plBall_eq_closedBall]; exact isCompact_closedBall 0 1)
      hg.bijOn_up.isPiecewiseAffineOn.1 hg.bijOn_up.bijOn.injOn)
  have hSsub : S ⊆ β '' plBall 2 := by rintro _ ⟨z, hz, rfl⟩; exact mem_image_of_mem β hz.1
  obtain ⟨f, hf⟩ := Complex.exists_segTurn_potential
    (isPathConnected_puncturedSquare.image' hβc) (hinv.mono hSsub) (fun y hy => (hcoord y hy).1.2)
    (hΦc.mono (by rintro _ ⟨z, hz, rfl⟩; exact hball z hz))
    (fun y hy => hΦ0 y (by obtain ⟨z, hz, rfl⟩ := hy; exact hball z hz)) (κ := d)
    fun γ hγ hγS hγl => by
      refine (congrArg (fun F => (Complex.logChange F).im) (funext fun t =>
        congrArg Φ (hcoord _ (hγS t)).2.symm)).trans ?_
      exact hd _ (hinv.comp_continuous hγ fun t => hSsub (hγS t))
        (fun t => (hcoord _ (hγS t)).1.1) (fun t => (hcoord _ (hγS t)).1.2)
        (congrArg (squareCoord β) hγl)
  -- between the centres and those of the chains
  let u' : E → E → ℝ := fun x y =>
    Complex.segTurn (squareCoord β) (c₁ {c σ, x}) (c₁ {c σ, x, y}) +
      Complex.segTurn (squareCoord β) (c₁ {c σ, x, y}) (c₁ {c σ, y})
  have hex : IsExactOn (derived K c hc) (offCentres K c X σ)
      fun x y => Complex.segTurn Φ x y - d * u' x y := by
    refine ⟨fun x => f (c₁ {c σ, x}) - Complex.segTurn Φ x (c₁ {c σ, x}),
      fun s hs hsV x hx y hy => ?_⟩
    have ht := union_mem_derived (X := X) (r := σ) (C₀ := {σ})
      ⟨fun t ht => by rwa [Finset.mem_singleton.1 ht], fun t ht u hu =>
        .inl (by rw [Finset.mem_singleton.1 ht, Finset.mem_singleton.1 hu])⟩
      (fun t ht => (Finset.mem_singleton.1 ht).subset) hs hsV
    set d₀ : Finset E := {c σ, x, y}
    have hd₀ : d₀ ∈ (derived K c hc).faces := (derived K c hc).down_closed ht (by
      refine Finset.insert_subset (by simp) (Finset.insert_subset ?_ (Finset.singleton_subset_iff.2 ?_))
      exacts [Finset.mem_union_right _ hx, Finset.mem_union_right _ hy]) (Finset.insert_nonempty _ _)
    have hr : ∀ r : Finset E, r ⊆ d₀ → c σ ∈ r → r ∈ upChains K c σ := fun r hr hσr =>
      ⟨hσr, fun τ hτ hm => by
        have h := hr hm
        simp only [d₀, Finset.mem_insert, Finset.mem_singleton] at h
        rcases h with h | h | h
        · exact (hc.injOn hτ hσ h).ge
        · obtain ⟨q, ⟨hq, hσq, -⟩, e⟩ := hsV hx
          exact hc.injOn hτ hq (h.trans e.symm) ▸ hσq.subset
        · obtain ⟨q, ⟨hq, hσq, -⟩, e⟩ := hsV hy
          exact hc.injOn hτ hq (h.trans e.symm) ▸ hσq.subset⟩
    have hcb : ∀ r : Finset E, r ⊆ d₀ → ∀ z ∈ r, z ∈ offCentres K c X σ → ∀ p ∈ openFace r,
        p ∈ convexHull ℝ (d₀ : Set E) ∩ beyondSet K c σ := fun r hr z hz hzV p hp => by
      obtain ⟨C, hC, hne, rfl⟩ :=
        mem_derived.1 ((derived K c hc).down_closed hd₀ hr ⟨z, hz⟩)
      refine ⟨convexHull_mono (Finset.coe_subset.2 hr) (openFace_subset_convexHull _ hp),
        (isSubdivision_derived hc).space_eq ▸ (derived K c hc).convexHull_subset_space
          ((derived K c hc).down_closed hd₀ hr ⟨z, hz⟩) (openFace_subset_convexHull _ hp),
        fun h => ?_⟩
      obtain ⟨q, ⟨hq, hσq, -⟩, rfl⟩ := hzV
      obtain ⟨q', hq', e⟩ := Finset.mem_image.1 hz
      obtain rfl := hc.injOn (hC.1 q' hq') hq e
      exact (mem_chainSet_iff hc hC hne hp).1 h hq' hσq
    have hxV := hsV hx
    have hyV := hsV hy
    have hx₀ := hcb {x} (by simp [d₀]) x (by simp) hxV x (by simp [openFace_singleton])
    have hy₀ := hcb {y} (by simp [d₀]) y (by simp) hyV y (by simp [openFace_singleton])
    have hxr : ({c σ, x} : Finset E) ⊆ d₀ := by simp [d₀, Finset.insert_subset_iff]
    have hyr : ({c σ, y} : Finset E) ⊆ d₀ := by simp [d₀, Finset.insert_subset_iff]
    have hzx := hcb _ hxr x (by simp) hxV _
      (hc₁ _ ((derived K c hc).down_closed hd₀ hxr (Finset.insert_nonempty _ _)))
    have hzy := hcb _ hyr y (by simp) hyV _
      (hc₁ _ ((derived K c hc).down_closed hd₀ hyr (Finset.insert_nonempty _ _)))
    have hzxy := hcb d₀ subset_rfl x (by simp [d₀]) hxV _ (hc₁ _ hd₀)
    have hseg : ∀ r : Finset E, r ⊆ d₀ → c σ ∈ r →
        c₁ r ∈ convexHull ℝ (d₀ : Set E) ∩ beyondSet K c σ →
        segment ℝ (c₁ r) (c₁ d₀) ⊆ S := fun r hrd hσr hrm p hp => by
      have hU : p ∈ chainSet (derived K c hc) c₁ (upChains K c σ) := by
        refine mem_iUnion₂.2 ⟨{r, d₀}, ⟨⟨?_, ?_⟩, ?_⟩,
          segment_subset_convexHull (by simp) (by simp) hp⟩
        · simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
          exact ⟨(derived K c hc).down_closed hd₀ hrd ⟨_, hσr⟩, hd₀⟩
        · simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
          exact ⟨⟨.inl subset_rfl, .inl hrd⟩, .inr hrd, .inl subset_rfl⟩
        · simp only [Finset.coe_insert, Finset.coe_singleton, Set.insert_subset_iff,
            Set.singleton_subset_iff]
          exact ⟨hr r hrd hσr, hr d₀ subset_rfl (by simp [d₀])⟩
      obtain ⟨q, hq, rfl⟩ := hg.bijOn_up.bijOn.surjOn hU
      refine ⟨toComplex q, ⟨by simpa using hq, fun e => ?_⟩, by simp⟩
      have hb : β q ∈ beyondSet K c σ :=
        ((convex_inter_beyondSet hc hd₀).segment_subset hrm hzxy hp).2
      rw [(map_eq_zero_iff _ toComplex.injective).1 e, hg.up_zero] at hb
      refine hb.2 ?_
      exact mem_iUnion₂.2 ⟨{σ}, ⟨⟨by simpa using hσ, by simp⟩, by simp⟩,
        subset_convexHull ℝ _ (by simp)⟩
    have hs1 := hseg _ hxr (by simp) hzx
    have hs2 := hseg _ hyr (by simp) hzy
    have e1 := hf _ _ hs1
    have e2 := hf _ _ (segment_symm ℝ (c₁ d₀) (c₁ {c σ, y}) ▸ hs2)
    obtain ⟨L, -, -, hL⟩ := Complex.exists_log_segTurn (convex_inter_beyondSet hc hd₀)
      (hΦc.mono inter_subset_right) fun p hp => hΦ0 p hp.2
    rw [hL _ hzx _ hzxy] at e1
    rw [hL _ hzxy _ hzy] at e2
    simp only [u', d₀] at *
    rw [hL _ hx₀ _ hy₀, hL _ hx₀ _ hzx, hL _ hy₀ _ hzy]
    linear_combination e1 + e2
  refine ⟨d, hd, fun h => hΦex ?_, fun t ht =>
    roundValue_eq_mul hdim hbdry h3 hσ hσX hσ3 hex (Finset.mem_filter.1 ht).2⟩
  rw [centresBeyond_triangle h3 hσ3]
  exact hex.congr fun _ _ _ x _ y _ => by simp [h]

end ShadowSignature
