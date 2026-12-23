import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.FigureEight.Shapes.DevelopedEnd
import Canon.WRT.FigureEightSurgeryAsymptotics.Proofs.Volume.CuspEnd

/-!
# The developing map of deformed shapes with an exact end

At the end of a path of positive pairs the developing map of the two tetrahedra, composed with an
equivariant bijection of hyperbolic space which moves only deep points of the cusp, is a
developing pair whose end is exactly the bent and sheared model. So everything developed by this
pair is developed by the tetrahedra themselves.

## Main results

* `WRT.FigureEightAsymptotics.exists_reparametrization`
-/

noncomputable section

open Matrix Set Filter Topology
open scoped MatrixGroups
open Canon Canon.UpperHalfSpace3 Canon.UpperHalfSpace3.FigureEight
open Canon.UpperHalfSpace3.FigureEight.Parameters

namespace WRT.FigureEightAsymptotics

open Canon.DeformedEnd Canon.LatticeCusp EisensteinInt

/-- An equivariant map of the deep points of the cusp extends by the identity to an equivariant
map of hyperbolic space. -/
theorem exists_equivariant_extension {f : UpperHalfSpace3 → UpperHalfSpace3} {e : ℝ}
    (he : e ≤ sliceBound) (hequiv : ∀ p ∈ deepSet e, ∀ n j : ℤ,
      f (toGroup (cuspShift n j) • p) = toGroup (cuspShift n j) • f p) :
    ∃ φ : UpperHalfSpace3 → UpperHalfSpace3, EqOn φ f (deepSet e) ∧
      (∀ x, e ≤ depth x → φ x = x) ∧
        ∀ (γ : figureEightGroup) (x : UpperHalfSpace3), φ (γ • x) = γ • φ x := by
  classical
  have hex : ∀ {x}, depth x < e → ∃ γ : figureEightGroup, γ • x ∈ deepSet e := fun {x} h => by
    obtain ⟨γ, hγ⟩ := exists_smul_mem_cuspSet (h.trans_le he)
    exact ⟨γ, hγ, by rwa [depth_smul]⟩
  let φ : UpperHalfSpace3 → UpperHalfSpace3 := fun x =>
    if h : depth x < e then (hex h).choose⁻¹ • f ((hex h).choose • x) else x
  have hwell : ∀ {x} {γ : figureEightGroup}, γ • x ∈ deepSet e → φ x = γ⁻¹ • f (γ • x) := by
    intro x γ hγ
    have h : depth x < e := by rw [← depth_smul γ]; exact hγ.2
    simp only [φ, dif_pos h]
    set δ := (hex h).choose
    have hδ : δ • x ∈ deepSet e := (hex h).choose_spec
    obtain ⟨n, j, hnj⟩ := eq_cuspShift_of_height (γ := δ * γ⁻¹) (one_lt_two.trans hγ.1.1)
      (by rw [mul_smul, inv_smul_smul]; exact one_lt_two.trans hδ.1.1)
    rw [show δ • x = (δ * γ⁻¹) • γ • x by rw [mul_smul, inv_smul_smul], hnj, hequiv _ hγ, ← hnj,
      ← mul_smul, inv_mul_cancel_left]
  refine ⟨φ, fun p hp => ?_, fun x hx => dif_neg (not_lt.2 hx), fun γ x => ?_⟩
  · rw [hwell (γ := 1) (by rwa [one_smul]), inv_one, one_smul, one_smul]
  by_cases h : depth x < e
  · obtain ⟨δ, hδ⟩ := hex h
    rw [hwell hδ, hwell (γ := δ * γ⁻¹) (by rwa [mul_smul, inv_smul_smul]), mul_smul,
      inv_smul_smul, _root_.mul_inv_rev, inv_inv, mul_smul]
  · simp only [φ, depth_smul, dif_neg h]

variable {Q : ℝ → Parameters} {u w : ℝ → ℂ}

/-- **The developing map with an exact end.** At the end of a path of positive pairs there is an
equivariant bijection `φ` of hyperbolic space such that the developing map after `φ` is a
developing pair which high in the cusp is a bent and sheared model. -/
theorem exists_reparametrization (hQ : IsEndPath Q u w) :
    ∃ (φ : UpperHalfSpace3 ≃ UpperHalfSpace3) (D : HyperbolicDevelopingPair figureEightGroup)
      (k : SL(2, ℂ)) (T : ℂ) (H₀ : ℝ), T.im ≠ 0 ∧ u 1 * T = w 1 ∧
        D.holonomy = (Q 1).holonomy ∧
        (∀ (γ : figureEightGroup) (x : UpperHalfSpace3), φ (γ • x) = γ • φ x) ∧
        (∀ x, D.developingMap x = (Q 1).developing (φ x)) ∧
        ∀ p : UpperHalfSpace3, H₀ < p.height →
          D.developingMap p = k • endModel (toComplex longitude) T (u 1) p := by
  obtain ⟨K, T, hK⟩ := hQ.exists_endCoordinate
  obtain ⟨Ψ, H₀, hΨc, hΨi, hΨs, hΨlow, hΨhigh⟩ := hK.exists_straightening hQ
  have hpos := hQ.isPositive 1
  have hP : (Q 1).IsRiley := hpos.toIsRiley
  set c := endScale (u 1)
  have hc0 : c ≠ 0 := hQ.endScale_ne_zero 1
  have hu0 : u 1 ≠ 0 := fun h => hQ.length_ne_zero 1 one_pos (by rw [h, Complex.exp_zero])
  obtain ⟨a, ha⟩ := IsAlgClosed.exists_pow_nat_eq c two_pos
  have ha0 : a ≠ 0 := fun h => hc0 (by rw [← ha, h]; simp)
  set A := dilationMatrix (Units.mk0 a ha0)
  have hA : ∀ y : UpperHalfSpace3, (A • y).base = c * y.base ∧ (A • y).height = ‖c‖ * y.height :=
    fun y => by
      rw [dilationMatrix_smul_base, dilationMatrix_smul_height, Units.val_mk0,
        Complex.normSq_eq_norm_sq, ← norm_pow, ha]
      exact ⟨rfl, rfl⟩
  have hB : (0 : ℝ) < sliceBound := by norm_num [sliceBound]
  have hdom : ∀ p ∈ cuspSet, depth p ∈ Ioo 0 sliceBound ∧ slicePoint (depth p) p.base = p :=
    fun p hp => ⟨⟨depth_pos p, hp.2⟩, slicePoint_eq hp.1 hp.2⟩
  have hshift : ∀ {p}, p ∈ cuspSet → ∀ n j : ℤ, toGroup (cuspShift n j) • p ∈ cuspSet :=
    fun hp n j => ⟨by rw [toGroup_cuspShift_smul, translationMatrix_smul_height]; exact hp.1,
      by rw [depth_smul]; exact hp.2⟩
  -- the bent coordinate
  let Ψ₀ : UpperHalfSpace3 → UpperHalfSpace3 := fun p => ⟨K (1, depth p, p.base),
    endHeight Q u K (1, depth p, p.base), IsEndCoordinate.endHeight_pos hQ _⟩
  have hbend0 : ∀ p ∈ cuspSet, bend (u 1) (Ψ₀ p) = A • (Q 1).developing p := fun p hp => by
    have hs : sliceImage Q 1 (depth p) p.base = (Q 1).developing p := by
      rw [sliceImage, (hdom p hp).2]
    refine UpperHalfSpace3.ext ?_ ?_
    · rw [(hA _).1, ← hs]
      exact hK.bendBase_eq 1 _ (hdom p hp).1 p.base
    · rw [(hA _).2, ← hs]
      simp only [bend, Ψ₀, endHeight]
      field_simp
      ring
  have h0c : ContinuousOn Ψ₀ cuspSet := by
    have htriple : ContinuousOn (fun p : UpperHalfSpace3 => ((1 : ℝ), depth p, p.base)) cuspSet :=
      (continuous_const.prodMk (continuous_depth.prodMk continuous_base)).continuousOn
    have hmaps : MapsTo (fun p : UpperHalfSpace3 => ((1 : ℝ), depth p, p.base)) cuspSet
        endDomain := fun p hp => ⟨trivial, (hdom p hp).1, trivial⟩
    rw [continuousOn_iff_continuous_domRestrict]
    exact continuous_mk (hK.continuousOn.comp htriple hmaps).domRestrict
      ((IsEndCoordinate.continuousOn_endHeight hQ hK.continuousOn).comp htriple hmaps).domRestrict _
  have h0i : InjOn Ψ₀ cuspSet := fun p hp q hq hpq => by
    have hb : K (1, depth p, p.base) = K (1, depth q, q.base) := congrArg UpperHalfSpace3.base hpq
    have hh : endHeight Q u K (1, depth p, p.base) = endHeight Q u K (1, depth q, q.base) :=
      congrArg UpperHalfSpace3.height hpq
    rcases lt_trichotomy (depth p) (depth q) with h | h | h
    · exact absurd hh (hK.endHeight_lt hQ 1 (hdom p hp).1 (hdom q hq).1 h hb).ne'
    · rw [← h] at hb
      rw [← (hdom p hp).2, ← (hdom q hq).2, h, (hK.bijective hQ 1 (hdom p hp).1).1 hb]
    · exact absurd hh (hK.endHeight_lt hQ 1 (hdom q hq).1 (hdom p hp).1 h hb.symm).ne
  have h0s : ∀ p ∈ cuspSet, ∀ n j : ℤ,
      Ψ₀ (toGroup (cuspShift n j) • p) = translationMatrix (n * 1 + j * T 1) • Ψ₀ p := by
    intro p hp n j
    have hd : depth (toGroup (cuspShift n j) • p) = depth p := depth_smul _ _
    have hb : (toGroup (cuspShift n j) • p).base = p.base + (n * 1 + j * toComplex longitude) := by
      rw [toGroup_cuspShift_smul, translationMatrix_smul_base]
    refine UpperHalfSpace3.ext ?_ ?_
    · rw [translationMatrix_smul_base]
      show K (1, depth _, _) = _
      rw [hd, hb]
      exact hK.add_lattice 1 (hdom p hp).1 _ n j
    · rw [translationMatrix_smul_height]
      show endHeight Q u K (1, depth _, _) = endHeight Q u K (1, depth p, p.base)
      rw [hd, hb, endHeight_add_lattice hQ hK (hdom p hp).1]
  -- where the straightening develops, it differs from the coordinate by a period
  set L : Set UpperHalfSpace3 := {p ∈ cuspSet | depth p ∈ Ioo (3 * sliceBound / 4) sliceBound}
  have hsubI : Ioo (3 * sliceBound / 4) sliceBound ⊆ Ioo 0 sliceBound :=
    Ioo_subset_Ioo_left (by linarith)
  have hLc : IsPreconnected L := by
    rw [show L = _ from (image_slicePoint hsubI).symm]
    exact (isPreconnected_Ioo.prod isPreconnected_univ).image _
      (continuousOn_slicePoint.mono (prod_mono hsubI subset_rfl))
  have hlowbend : ∀ p ∈ L, bend (u 1) (Ψ p) = bend (u 1) (Ψ₀ p) := fun p hp => by
    obtain ⟨h1, h2⟩ := hΨlow p hp.1 hp.2.1
    rw [hbend0 p hp.1]
    exact UpperHalfSpace3.ext (h1.trans (hA _).1.symm) (h2.trans (hA _).2.symm)
  set d : UpperHalfSpace3 → ℂ := fun p => u 1 * ((Ψ p).base - (Ψ₀ p).base)
  have hdint : ∀ p ∈ L, ∃ m : ℤ, d p = m * (2 * Real.pi * Complex.I) := fun p hp => by
    have h := congrArg UpperHalfSpace3.base (hlowbend p hp)
    replace h := congrArg (fun z => u 1 * z) h
    simp only [bend, mul_bendBase, sub_left_inj, Complex.exp_eq_exp_iff_exists_int] at h
    obtain ⟨m, hm⟩ := h
    exact ⟨m, by simp only [d, mul_sub, hm]; ring⟩
  set r : UpperHalfSpace3 → ℝ := fun p => (d p).im / (2 * Real.pi)
  have hr : ∀ p ∈ L, ∀ m : ℤ, d p = m * (2 * Real.pi * Complex.I) → r p = m := fun p _ m hm => by
    simp [r, hm]
  have hrc : ContinuousOn r L := by
    have hb : ∀ {F : UpperHalfSpace3 → UpperHalfSpace3}, ContinuousOn F cuspSet →
        ContinuousOn (fun p => (F p).base) L := fun hF =>
      continuous_base.comp_continuousOn (hF.mono fun p hp => hp.1)
    exact (Complex.continuous_im.comp_continuousOn
      (continuousOn_const.mul ((hb hΨc).sub (hb h0c)))).div_const _
  obtain ⟨m₀, hm₀⟩ : ∃ m₀ : ℤ, ∀ p ∈ L, d p = m₀ * (2 * Real.pi * Complex.I) := by
    rcases L.eq_empty_or_nonempty with h | ⟨q, hq⟩
    · exact ⟨0, fun p hp => absurd hp (h ▸ notMem_empty p)⟩
    obtain ⟨m₀, hm₀⟩ := hdint q hq
    refine ⟨m₀, fun p hp => ?_⟩
    obtain ⟨m, hm⟩ := hdint p hp
    suffices m = m₀ by rw [hm, this]
    by_contra hne
    -- a half integer between the two values would be attained
    have key : ∀ {x y : UpperHalfSpace3} {i j : ℤ}, x ∈ L → y ∈ L →
        d x = i * (2 * Real.pi * Complex.I) → d y = j * (2 * Real.pi * Complex.I) → i < j →
        False := by
      intro x y i j hx hy hdx hdy hij
      have h1 : (i : ℝ) + 1 ≤ j := by exact_mod_cast hij
      obtain ⟨z, hz, hzr⟩ := hLc.intermediate_value hx hy hrc
        (show (i : ℝ) + 1 / 2 ∈ Icc (r x) (r y) by
          rw [hr x hx i hdx, hr y hy j hdy]; constructor <;> linarith)
      obtain ⟨n, hn⟩ := hdint z hz
      rw [hr z hz n hn] at hzr
      have : (2 * n : ℤ) = 2 * i + 1 := by
        have h2 : (2 * n : ℝ) = 2 * i + 1 := by linarith
        exact_mod_cast h2
      omega
    rcases lt_or_gt_of_ne hne with h | h
    exacts [key hp hq hm hm₀ h, key hq hp hm₀ hm h]
  set π₀ : ℂ := m₀ * (2 * Real.pi * Complex.I) / u 1
  have hπ₀ : u 1 * π₀ = m₀ * (2 * Real.pi * Complex.I) := mul_div_cancel₀ _ hu0
  have hperiod : ∀ y : UpperHalfSpace3,
      bend (u 1) (translationMatrix (-π₀) • y) = bend (u 1) y := by
    intro y
    have he : Complex.exp (u 1 * (translationMatrix (-π₀) • y).base) =
        Complex.exp (u 1 * y.base) := by
      rw [translationMatrix_smul_base, mul_add, Complex.exp_add, mul_neg, Complex.exp_neg, hπ₀,
        Complex.exp_int_mul_two_pi_mul_I, inv_one, mul_one]
    refine UpperHalfSpace3.ext (mul_left_cancel₀ hu0 ?_) ?_
    · simp only [bend]
      rw [mul_bendBase, mul_bendBase, he]
    · simp only [bend]
      rw [← Complex.norm_exp, he, Complex.norm_exp, translationMatrix_smul_height]
  set Ψ₁ : UpperHalfSpace3 → UpperHalfSpace3 := fun p => translationMatrix (-π₀) • Ψ p
  have h1c : ContinuousOn Ψ₁ cuspSet :=
    (continuous_const_smul (translationMatrix (-π₀))).comp_continuousOn hΨc
  have h1i : InjOn Ψ₁ cuspSet := fun p hp q hq h =>
    hΨi hp hq (MulAction.injective (translationMatrix (-π₀)) h)
  have h1s : ∀ p ∈ cuspSet, ∀ n j : ℤ,
      Ψ₁ (toGroup (cuspShift n j) • p) = translationMatrix (n * 1 + j * T 1) • Ψ₁ p := by
    intro p hp n j
    simp only [Ψ₁, hΨs p hp n j]
    ext1 <;> simp [translationMatrix_smul_base, translationMatrix_smul_height, add_right_comm]
  have hsame : ∀ p ∈ L, Ψ₁ p = Ψ₀ p := fun p hp => by
    have hb : (Ψ₁ p).base = (Ψ₀ p).base := by
      refine mul_left_cancel₀ hu0 ?_
      simp only [Ψ₁, translationMatrix_smul_base]
      have h := hm₀ p hp
      rw [← hπ₀] at h
      linear_combination h
    refine UpperHalfSpace3.ext hb ?_
    have h := congrArg UpperHalfSpace3.height ((hperiod (Ψ p)).trans (hlowbend p hp))
    simp only [bend] at h
    rw [show translationMatrix (-π₀) • Ψ p = Ψ₁ p from rfl, hb] at h
    exact mul_left_cancel₀ (Real.exp_ne_zero _) h
  -- the graph of the slice of depth seven eighths of the bound
  obtain ⟨e, he8⟩ : ∃ e, e = 7 * sliceBound / 8 := ⟨_, rfl⟩
  have he : e ∈ Ioo 0 sliceBound := ⟨by linarith, by linarith⟩
  obtain ⟨Z, hZc, hZ⟩ := hK.exists_inverse hQ
  set g : ℂ → ℝ := fun ζ => endHeight Q u K (1, e, Z (1, e, ζ)) with hgdef
  have hg : Continuous g :=
    (IsEndCoordinate.continuousOn_endHeight hQ hK.continuousOn).comp_continuous
      (continuous_const.prodMk (continuous_const.prodMk
        (hZc.comp_continuous (by fun_prop) fun ζ => ⟨trivial, he, trivial⟩)))
      fun ζ => ⟨trivial, he, trivial⟩
  obtain ⟨G, hG⟩ : ∃ G, ∀ z, endHeight Q u K (1, e, z) ≤ G := by
    obtain ⟨B, hBc, hcov⟩ := exists_compact_fundamental
    have hc : Continuous fun z => endHeight Q u K (1, e, z) :=
      (IsEndCoordinate.continuousOn_endHeight hQ hK.continuousOn).comp_continuous
        (f := fun z : ℂ => ((1 : ℝ), e, z)) (by fun_prop) fun _ => ⟨trivial, he, trivial⟩
    obtain ⟨G, hG⟩ := hBc.bddAbove_image hc.continuousOn
    refine ⟨G, fun z => ?_⟩
    obtain ⟨y, hy, n, j, rfl⟩ := hcov z
    rw [endHeight_add_lattice hQ hK he]
    exact hG ⟨y, hy, rfl⟩
  have hslice : Ψ₀ '' {p ∈ cuspSet | depth p = e} = {q | q.height = g q.base} := by
    refine Subset.antisymm ?_ fun q hq => ?_
    · rintro _ ⟨p, ⟨hp, hd⟩, rfl⟩
      show endHeight Q u K (1, depth p, p.base) = g (K (1, depth p, p.base))
      rw [hd, hgdef]
      simp only
      rw [(hK.bijective hQ 1 he).1 (a₁ := Z (1, e, K (1, e, p.base))) (a₂ := p.base) (hZ 1 e he _)]
    · obtain ⟨h3, hb, hd⟩ := slicePoint_spec he (Z (1, e, q.base))
      refine ⟨_, ⟨⟨by linarith, by rw [hd]; exact he.2⟩, hd⟩, UpperHalfSpace3.ext ?_ ?_⟩
      · show K (1, depth _, _) = _
        rw [hd, hb, hZ 1 e he]
      · show endHeight Q u K (1, depth _, _) = _
        rw [hd, hb]
        exact hq.symm
  have hL : ∀ {p}, p ∈ cuspSet → e ≤ depth p → p ∈ L := fun hp hd =>
    ⟨hp, by linarith, hp.2⟩
  have him0 : Ψ₀ '' deepSet e = {q | g q.base < q.height} :=
    image_deepSet (hK.im_modulus_ne_zero hQ 1) hg (fun _ => IsEndCoordinate.endHeight_pos hQ _)
      (fun _ => hG _) he
      h0c h0i h0s (fun M => by
        obtain ⟨δ, hδ, h⟩ := exists_lt_endHeight hQ hK M
        exact ⟨δ, hδ, fun p hp hd => h _ (hdom p hp).1 hd _⟩) hslice
  have him1 : Ψ₁ '' deepSet e = {q | g q.base < q.height} := by
    refine image_deepSet (hK.im_modulus_ne_zero hQ 1) hg
      (fun _ => IsEndCoordinate.endHeight_pos hQ _)
      (fun _ => hG _) he h1c h1i h1s (fun M => ?_) ((Set.EqOn.image_eq fun p hp =>
        hsame p (hL hp.1 hp.2.ge)).trans hslice)
    set R := max (max M H₀) 3
    refine ⟨1 / (4 * (R ^ 2 + 1)), by positivity, fun p hp hd => ?_⟩
    have hR : R < p.height := by
      by_contra h
      push Not at h
      have h1 := le_depth hp.1
      have h2 : 1 / (4 * (R ^ 2 + 1)) ≤ 1 / (4 * (p.height ^ 2 + 1)) := by
        refine one_div_le_one_div_of_le (by positivity) ?_
        nlinarith [p.height_pos]
      linarith
    have hM : M ≤ R ∧ H₀ ≤ R :=
      ⟨(le_max_left _ _).trans (le_max_left _ _), (le_max_right _ _).trans (le_max_left _ _)⟩
    have hh : (Ψ₁ p).height = p.height := by
      show (translationMatrix (-π₀) • Ψ p).height = _
      rw [translationMatrix_smul_height, (hΨhigh p (hM.2.trans_lt hR)).2]
      rfl
    linarith
  -- the bijection of the deep points
  have hdeepshift : ∀ {p}, p ∈ deepSet e → ∀ n j : ℤ, toGroup (cuspShift n j) • p ∈ deepSet e :=
    fun hp n j => ⟨hshift hp.1 n j, by rw [depth_smul]; exact hp.2⟩
  have hext : ∀ F G : UpperHalfSpace3 → UpperHalfSpace3, InjOn G cuspSet →
      (∀ p ∈ cuspSet, ∀ n j : ℤ,
        F (toGroup (cuspShift n j) • p) = translationMatrix (n * 1 + j * T 1) • F p) →
      (∀ p ∈ cuspSet, ∀ n j : ℤ,
        G (toGroup (cuspShift n j) • p) = translationMatrix (n * 1 + j * T 1) • G p) →
      F '' deepSet e ⊆ G '' deepSet e →
      ∃ φ : UpperHalfSpace3 → UpperHalfSpace3, (∀ x, e ≤ depth x → φ x = x) ∧
        (∀ (γ : figureEightGroup) (x : UpperHalfSpace3), φ (γ • x) = γ • φ x) ∧
        ∀ p ∈ deepSet e, φ p ∈ deepSet e ∧ G (φ p) = F p := by
    intro F G hGi hFs hGs hsub
    classical
    set f : UpperHalfSpace3 → UpperHalfSpace3 := fun p => Function.invFunOn G (deepSet e) (F p)
    have hf : ∀ p ∈ deepSet e, f p ∈ deepSet e ∧ G (f p) = F p := fun p hp =>
      ⟨Function.invFunOn_mem (hsub ⟨p, hp, rfl⟩), Function.invFunOn_eq (hsub ⟨p, hp, rfl⟩)⟩
    obtain ⟨φ, hφf, hφ0, hφs⟩ := exists_equivariant_extension he.2.le (f := f) fun p hp n j => by
      obtain ⟨h1, h2⟩ := hf p hp
      obtain ⟨h3, h4⟩ := hf _ (hdeepshift hp n j)
      refine hGi h3.1 (hshift h1.1 n j) ?_
      rw [h4, hFs p hp.1, hGs _ h1.1, h2]
    exact ⟨φ, hφ0, hφs, fun p hp => by rw [hφf hp]; exact hf p hp⟩
  obtain ⟨φ, hφ0, hφs, hφd⟩ := hext Ψ₁ Ψ₀ h0i h1s h0s (him1.trans him0.symm).le
  obtain ⟨φ', hφ0', hφs', hφd'⟩ := hext Ψ₀ Ψ₁ h1i h0s h1s (him0.trans him1.symm).le
  have hinv : ∀ (α β : UpperHalfSpace3 → UpperHalfSpace3), (∀ x, e ≤ depth x → α x = x) →
      (∀ x, e ≤ depth x → β x = x) →
      (∀ (γ : figureEightGroup) (x : UpperHalfSpace3), α (γ • x) = γ • α x) →
      (∀ (γ : figureEightGroup) (x : UpperHalfSpace3), β (γ • x) = γ • β x) →
      (∀ p ∈ deepSet e, β (α p) = p) → ∀ x, β (α x) = x := by
    intro α β hα0 hβ0 hαs hβs h x
    rcases le_or_gt e (depth x) with hx | hx
    · rw [hα0 x hx, hβ0 x hx]
    · obtain ⟨γ, hγ⟩ := exists_smul_mem_cuspSet (hx.trans he.2)
      have := h _ ⟨hγ, by rwa [depth_smul]⟩
      rw [hαs, hβs] at this
      exact MulAction.injective γ this
  have hleft : ∀ x, φ' (φ x) = x := hinv φ φ' hφ0 hφ0' hφs hφs' fun p hp => by
    obtain ⟨h1, h2⟩ := hφd p hp
    obtain ⟨h3, h4⟩ := hφd' _ h1
    exact h1i h3.1 hp.1 (h4.trans h2)
  have hright : ∀ x, φ (φ' x) = x := hinv φ' φ hφ0' hφ0 hφs' hφs fun p hp => by
    obtain ⟨h1, h2⟩ := hφd' p hp
    obtain ⟨h3, h4⟩ := hφd _ h1
    exact h0i h3.1 hp.1 (h4.trans h2)
  -- the developing map after the bijection, in the cusp
  set dev : UpperHalfSpace3 → UpperHalfSpace3 := fun x => (Q 1).developing (φ x)
  have hcusp : ∀ p ∈ cuspSet, dev p = A⁻¹ • bend (u 1) (Ψ₁ p) := fun p hp => by
    rw [eq_inv_smul_iff]
    rcases le_or_gt e (depth p) with hd | hd
    · rw [show dev p = (Q 1).developing p from congrArg (Q 1).developing (hφ0 p hd),
        hsame p (hL hp hd),
        hbend0 p hp]
    · obtain ⟨h1, h2⟩ := hφd p ⟨hp, hd⟩
      rw [← h2, hbend0 _ h1.1]
  have hequiv : ∀ (γ : figureEightGroup) (x : UpperHalfSpace3),
      dev (γ • x) = (Q 1).holonomy γ (dev x) := fun γ x => by
    simp only [dev, hφs, developing_smul hP]
  have hlocal : ∀ x, ∃ N ∈ 𝓝 x, ContinuousAt dev x ∧ InjOn dev N := by
    intro x
    by_cases h : depth x < sliceBound
    · obtain ⟨γ, hγ⟩ := exists_smul_mem_cuspSet h
      have hγc : Continuous fun y : UpperHalfSpace3 => γ • y := continuous_const_smul γ
      have hnhd : (fun y => γ • y) ⁻¹' cuspSet ∈ 𝓝 x := (isOpen_cuspSet.preimage hγc).mem_nhds hγ
      have hΨat : ContinuousAt (fun y => Ψ₁ (γ • y)) x :=
        ContinuousAt.comp (g := Ψ₁) (h1c.continuousAt (isOpen_cuspSet.mem_nhds hγ))
          hγc.continuousAt
      obtain ⟨W, hWo, hxW, hWinj⟩ :=
        (isLocalHomeomorph_bend (u 1)).isLocallyInjective (Ψ₁ (γ • x))
      have hform : ∀ y, γ • y ∈ cuspSet →
          dev y = (Q 1).holonomy γ⁻¹ (A⁻¹ • bend (u 1) (Ψ₁ (γ • y))) := fun y hy => by
        rw [← hcusp _ hy, ← hequiv, inv_smul_smul]
      refine ⟨(fun y => γ • y) ⁻¹' cuspSet ∩ (fun y => Ψ₁ (γ • y)) ⁻¹' W,
        Filter.inter_mem hnhd (hΨat (hWo.mem_nhds hxW)), ?_, ?_⟩
      · refine (((Q 1).holonomy γ⁻¹).continuous.continuousAt.comp
          ((continuous_const_smul A⁻¹).continuousAt.comp
            ((isLocalHomeomorph_bend (u 1)).continuous.continuousAt.comp hΨat))).congr ?_
        filter_upwards [hnhd] with y hy using (hform y hy).symm
      · rintro y ⟨hy, hyW⟩ z ⟨hz, hzW⟩ hyz
        rw [hform y hy, hform z hz] at hyz
        exact MulAction.injective γ (h1i hy hz
          (hWinj hyW hzW (MulAction.injective A⁻¹ (((Q 1).holonomy γ⁻¹).injective hyz))))
    · have hlow : ∀ {y}, e < depth y → dev y = (Q 1).developing y := fun hy =>
        congrArg (Q 1).developing (hφ0 _ hy.le)
      have hnhd : {y | e < depth y} ∈ 𝓝 x :=
        (isOpen_lt continuous_const continuous_depth).mem_nhds (he.2.trans_le (not_lt.1 h))
      obtain ⟨W, hWo, hxW, hWinj⟩ := hpos.isLocalHomeomorph_developing.isLocallyInjective x
      refine ⟨_ ∩ W, Filter.inter_mem hnhd (hWo.mem_nhds hxW), ?_, fun y hy z hz hyz =>
        hWinj hy.2 hz.2 (by rwa [hlow hy.1, hlow hz.1] at hyz)⟩
      refine hpos.isLocalHomeomorph_developing.continuous.continuousAt.congr ?_
      filter_upwards [hnhd] with y hy using (hlow hy).symm
  have hloc : IsLocalHomeomorph dev :=
    isLocalHomeomorph_of_locallyInjective isOpenEmbedding_toEuclidean isOpenEmbedding_toEuclidean
      (continuous_iff_continuousAt.2 fun x => (hlocal x).choose_spec.2.1) fun x =>
        ⟨_, (hlocal x).choose_spec.1, (hlocal x).choose_spec.2.2⟩
  refine ⟨⟨φ, φ', hleft, hright⟩,
    ⟨dev, (Q 1).holonomy, isUniformizingGroup_figureEightGroup, hloc, hequiv⟩, A⁻¹, T 1, H₀,
    hK.im_modulus_ne_zero hQ 1, hK.mul_modulus 1, rfl, hφs, fun _ => rfl, fun p hp => ?_⟩
  obtain ⟨hmem, hΨp⟩ := hΨhigh p hp
  show dev p = _
  rw [hcusp p hmem, hperiod, endModel, hΨp]

end WRT.FigureEightAsymptotics

end
