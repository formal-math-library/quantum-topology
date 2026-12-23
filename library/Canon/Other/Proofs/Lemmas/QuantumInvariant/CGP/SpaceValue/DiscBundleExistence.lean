import Canon.Other.Proofs.Lemmas.Manifold.FullTwist
import Canon.Other.Proofs.Lemmas.Manifold.Radial.Stretch
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.SlabAvoidance
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SpaceValue.DiscStraightening

/-!
# Making a graph a bundle of vertical strands through a disc

A closed ribbon graph off the wall of the twist about the unit disc becomes a bundle over the
disc by an isotopy with compact support off the wall: the shell about the wall that the graph
misses is widened, the graph is straightened next to a regular level, that level is shifted to
zero inside the column, and the layer about it is stretched. The twist carries such an isotopy to
another one.

## Main results

* `Canon.ClosedEmbeddedRibbonGraph.exists_isDiscBundle`
* `Canon.exists_isIsotopicToIdIn_fullTwist`
-/

noncomputable section

open Set Filter Function
open scoped Manifold ContDiff Topology

namespace Canon

universe u v

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}

/-- An isotopy of space has injective differentials. -/
private lemma injective_mfderiv_of_isotopic {U : Set (EuclideanSpace ℝ (Fin 3))}
    {h : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hh : IsIsotopicToIdIn (𝓡 3) U h) (x : EuclideanSpace ℝ (Fin 3)) :
    Injective (mfderiv (𝓡 3) (𝓡 3) h x) := by
  obtain ⟨φ, hφ⟩ := hh.exists_diffeomorph
  rw [← hφ]
  exact (φ.mfderivToContinuousLinearEquiv (by simp) x).injective

/-- A closed graph off the wall becomes, by an isotopy off the wall, one that meets the cylinder
of radius `R` over the levels from `-3` to `3` only inside a smaller disc than the unit one. -/
theorem ClosedEmbeddedRibbonGraph.exists_clearShell
    (T : ClosedEmbeddedRibbonGraph κ Coupon (𝓡 3) (EuclideanSpace ℝ (Fin 3)))
    (hT : Disjoint T.1.image twistWall) (R : ℝ) :
    ∃ (h : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
      (hh : IsIsotopicToIdIn (𝓡 3) twistWallᶜ h) (a : ℝ), 1 / 2 ≤ a ∧ a < 1 ∧
      ∀ x ∈ (T.1.map hh.contMDiff hh.bijective.injective (injective_mfderiv_of_isotopic hh)).image,
        |x 2| ≤ 3 → x 0 ^ 2 + x 1 ^ 2 ≤ R ^ 2 → x 0 ^ 2 + x 1 ^ 2 < a := by
  -- the shell about the wall
  obtain ⟨e, he, he1, heT⟩ : ∃ e : ℝ, 0 < e ∧ e ≤ 1 / 4 ∧ ∀ x ∈ T.1.image, |x 2| ≤ 1 + e →
      x 0 ^ 2 + x 1 ^ 2 ≤ 1 + e → x 0 ^ 2 + x 1 ^ 2 < 1 - e := by
    obtain ⟨d, hd, hle⟩ := T.1.isCompact_image.exists_forall_le'
      (f := fun x : EuclideanSpace ℝ (Fin 3) => |x 0 ^ 2 + x 1 ^ 2 - 1| + max (|x 2| - 1) 0)
      (by fun_prop) (a := 0) fun x hx => by
        refine lt_of_le_of_ne (by positivity) fun h0 => ?_
        obtain ⟨h1, h2⟩ :=
          (add_eq_zero_iff_of_nonneg (abs_nonneg _) (le_max_right _ _)).1 h0.symm
        exact Set.disjoint_left.1 hT hx
          ⟨by linarith [abs_eq_zero.1 h1], by linarith [le_max_left (|x 2| - 1) 0]⟩
    refine ⟨min (d / 3) (1 / 4), by positivity, min_le_right _ _, fun x hx hz hr => ?_⟩
    by_contra! hcon
    have h1 : |x 0 ^ 2 + x 1 ^ 2 - 1| ≤ d / 3 := abs_le.2
      ⟨by linarith [min_le_left (d / 3) (1 / 4)], by linarith [min_le_left (d / 3) (1 / 4)]⟩
    have h2 : max (|x 2| - 1) 0 ≤ d / 3 :=
      max_le (by linarith [min_le_left (d / 3) (1 / 4)]) (by linarith)
    linarith [hle x hx]
  -- widening the shell outwards
  obtain ⟨W, hW, hW2, hWfix, hWout⟩ := exists_radialStretch (a := 1 + e / 2) (b := 1 + e)
    (R := R ^ 2 + 1) (H := 1 + e) (by linarith) (by linarith) (by linarith)
  have hW' : IsIsotopicToIdIn (𝓡 3) twistWallᶜ W := hW.mono fun x hx hw => by
    have h1 : 1 + e / 2 ≤ x 0 ^ 2 + x 1 ^ 2 := hx
    linarith [hw.1]
  -- widening it upwards and downwards
  obtain ⟨g, M, hM, hg, hgd, hgfix, hgT, hgT'⟩ := exists_layerStretch
    (c := 1 + e / 2) (d := 1 + e) (T := 3) (by linarith) (by linarith) (by norm_num)
  set β : ℝ → ℝ := fun u => Real.smoothTransition (R ^ 2 + 1 - u)
  have hβ : ∀ u, u ≤ R ^ 2 → β u = 1 := fun u hu =>
    Real.smoothTransition.one_of_one_le (by linarith)
  obtain ⟨V, hV, hVx⟩ := exists_isIsotopicToIdIn_verticalMove (β := β) (g := g)
    (R := R ^ 2 + 1) (Real.smoothTransition.contDiff.comp (by fun_prop))
    (fun u => ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩)
    (fun u hu => Real.smoothTransition.zero_of_nonpos (by linarith)) hg hgd
    ((isCompact_Icc (a := -M) (b := -(1 + e / 2))).union
      (isCompact_Icc (a := 1 + e / 2) (b := M)))
    (fun z hz => by
      refine hgfix z ?_
      by_contra! hcon
      obtain ⟨h3, h4⟩ := abs_lt.1 hcon.2
      rcases lt_abs.1 hcon.1 with h | h
      · exact hz (.inr ⟨h.le, h4.le⟩)
      · exact hz (.inl ⟨h3.le, by linarith⟩))
    (U := twistWallᶜ) fun x _ hx hw => by
      obtain ⟨h1, h2⟩ := abs_le.1 hw.2
      rcases hx with h | h <;> linarith [h.1, h.2]
  refine ⟨V ∘ W, hV.comp hW', 1 - e, by linarith, by linarith, fun x hx hz hr => ?_⟩
  rw [EmbeddedRibbonGraph.image_map] at hx
  obtain ⟨y, hy, rfl⟩ := hx
  have hmono := strictMono_of_deriv_pos hgd
  have e0 : V (W y) 0 = W y 0 := by simp [hVx]
  have e1 : V (W y) 1 = W y 1 := by simp [hVx]
  simp only [comp_apply, e0, e1] at hz hr ⊢
  have hz' : |y 2| ≤ 1 + e := by
    rw [hVx] at hz
    simp [hβ _ hr, hW2] at hz
    obtain ⟨h1, h2⟩ := abs_le.1 hz
    refine abs_le.2 ⟨not_lt.1 fun h => ?_, not_lt.1 fun h => ?_⟩
    · linarith [hmono h]
    · linarith [hmono h]
  rcases le_or_gt (1 + e) (y 0 ^ 2 + y 1 ^ 2) with hb | hb
  · linarith [hWout y hz' hb]
  · rw [hWfix y (by linarith [heT y hy hz' hb.le])]
    exact heT y hy hz' hb.le

namespace EmbeddedRibbonGraph

/-- A straight window stretched vertically over the levels from `-2` to `2`, with the rest of the
graph kept out of the cylinder, is a bundle. -/
theorem IsStraightWindow.isDiscBundle_map
    {S : EmbeddedRibbonGraph κ Coupon (𝓡 3) (EuclideanSpace ℝ (Fin 3))} {R t δ ρ : ℝ}
    {s : List (TangleEnd κ)} (h : S.IsStraightWindow (R ^ 2) t δ s) (hR : 1 < R) (hρ : 1 / 4 ≤ ρ)
    {P : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hP : ContMDiff (𝓡 3) (𝓡 3) ∞ P) (hi : Injective P)
    (hm : ∀ x, Injective (mfderiv (𝓡 3) (𝓡 3) P x)) {G : ℝ → ℝ} (hG : ContDiff ℝ ∞ G)
    (hGd : ∀ z, 0 < deriv G z) (hδ : 0 ≤ δ) (hG1 : G (t - δ) ≤ -2) (hG2 : 2 ≤ G (t + δ))
    (hlift : ∀ x : EuclideanSpace ℝ (Fin 3), x 0 ^ 2 + x 1 ^ 2 < ρ →
      P x = !₂[x 0, x 1, G (x 2)])
    (hkey : ∀ x ∈ S.image, P x ∈ bundleCylinder R →
      |x 2 - t| ≤ δ ∧ x 0 ^ 2 + x 1 ^ 2 < ρ ∧ x 0 ^ 2 + x 1 ^ 2 ≤ R ^ 2) :
    (S.map hP hi hm).IsDiscBundle R s := by
  have hlane : ∀ j : Fin s.length, Skein.lanePlace s.length j ^ 2 < ρ := fun j => by
    obtain ⟨h1, h2⟩ := abs_lt.1 (Skein.abs_lanePlace_lt s.length j)
    nlinarith
  refine ⟨hR, fun c p hp hmem => ?_, fun (a : S.Strand) u hu hmem => ?_, fun j z hz => ?_⟩
  · obtain ⟨hz, -, hr⟩ := hkey _ (.inr (mem_iUnion.2 ⟨c, p, hp, rfl⟩)) hmem
    exact h.coupon_notMem c p hp hz hr
  · rw [curve_map] at hmem
    obtain ⟨hz, hr, hr'⟩ := hkey _ (.inl (mem_iUnion.2 ⟨a, u, hu, rfl⟩)) hmem
    obtain ⟨j, h0, h1, hcol, v, w, hvw, hv', hvel, hband⟩ := h.exists_place a u hu hz hr'
    set x := S.curve a u
    set D := deriv G (x 2)
    have hGG : HasDerivAt G D (x 2) := ((hG.differentiable (by simp)) _).hasDerivAt
    have he : P =ᶠ[𝓝 x] fun y => !₂[y 0, y 1, G (y 2)] := by
      have hc : Continuous fun y : EuclideanSpace ℝ (Fin 3) => y 0 ^ 2 + y 1 ^ 2 := by fun_prop
      filter_upwards [hc.continuousAt.preimage_mem_nhds (Iio_mem_nhds hr)] with y hy
      exact hlift y hy
    have hPd : DifferentiableAt ℝ P x :=
      (contMDiff_iff_contDiff.1 hP).differentiable (by simp) x
    have hd : ∀ (i : Fin 3) (w : ℝ) (c : ℝ),
        (HasDerivAt (fun r : ℝ => !₂[(x + r • EuclideanSpace.single i (1 : ℝ)) 0,
          (x + r • EuclideanSpace.single i (1 : ℝ)) 1,
          G ((x + r • EuclideanSpace.single i (1 : ℝ)) 2)]) (c • EuclideanSpace.single i 1) 0) →
        mfderiv (𝓡 3) (𝓡 3) P x (w • EuclideanSpace.single i 1) =
          (w * c) • EuclideanSpace.single i 1 := fun i w c hc => by
      rw [mfderiv_eq_fderiv]
      refine (map_smul _ _ _).trans ?_
      refine (congrArg (fun z : EuclideanSpace ℝ (Fin 3) => w • z)
        ((hPd.hasFDerivAt.hasLineDerivAt _).unique (hc.congr_of_eventuallyEq ?_))).trans
        (smul_smul w c _)
      have hl : Continuous fun r : ℝ => x + r • EuclideanSpace.single i (1 : ℝ) := by fun_prop
      exact (hl.tendsto' 0 x (by simp)).eventually he
    refine ⟨j, ?_, ?_, hcol, v * D, w, ?_, ?_, ?_, ?_⟩
    · rw [curve_map, hlift _ hr]; simpa using h0
    · rw [curve_map, hlift _ hr]; simpa using h1
    · nlinarith [mul_neg_of_pos_of_neg (hGd (x 2)) hvw]
    · have := mul_pos hv' (hGd (x 2))
      cases hb : (s.get j).2 <;> simp only [hb, cond_true, cond_false] at this ⊢ <;> linarith
    · refine (S.velocity_map hP hi hm a hu).trans ?_
      rw [hvel]
      refine (hd 2 v D ?_).trans rfl
      have hd' : HasDerivAt (fun r : ℝ => G (x 2 + r)) D 0 :=
        HasDerivAt.comp_const_add (x 2) 0 (by rwa [add_zero])
      refine (((hd'.sub_const (G (x 2))).smul_const
        (EuclideanSpace.single (2 : Fin 3) (1 : ℝ))).const_add !₂[x 0, x 1, G (x 2)]
        ).congr_of_eventuallyEq (.of_forall fun r => ?_)
      ext m; fin_cases m <;> simp
    · refine (congrArg (fun z : TangentBundle (𝓡 3) (EuclideanSpace ℝ (Fin 3)) =>
        (z.2 : EuclideanSpace ℝ (Fin 3))) (S.band_map hP hi hm a u)).trans ?_
      show mfderiv (𝓡 3) (𝓡 3) P x (S.band a u).2 = _
      rw [hband]
      refine (hd 0 w 1 ?_).trans (by rw [mul_one]; rfl)
      rw [one_smul]
      refine ((((hasDerivAt_id' (0 : ℝ)).smul_const (EuclideanSpace.single (0 : Fin 3) (1 : ℝ))
        ).const_add !₂[x 0, x 1, G (x 2)]).congr_deriv (one_smul _ _)).congr_of_eventuallyEq
        (.of_forall fun r => ?_)
      ext m; fin_cases m <;> simp
  · obtain ⟨r, hr, hrz⟩ := intermediate_value_Icc (show t - δ ≤ t + δ by linarith)
      hG.continuous.continuousOn (show z ∈ Icc (G (t - δ)) (G (t + δ)) from
        ⟨hG1.trans hz.1, hz.2.trans hG2⟩)
    obtain ⟨a, u, hu, hau⟩ := h.exists_param j r hr
    refine ⟨a, u, hu, (S.curve_map hP hi hm a u).trans ?_⟩
    rw [hau, hlift _ (by simpa using hlane j), ← hrz]
    simp

end EmbeddedRibbonGraph

/-- A closed graph off the wall of the twist is carried, by an isotopy with compact support off
the wall, to a bundle of vertical framed strands over the disc, of any radius greater than
one. -/
theorem ClosedEmbeddedRibbonGraph.exists_isDiscBundle
    (T : ClosedEmbeddedRibbonGraph κ Coupon (𝓡 3) (EuclideanSpace ℝ (Fin 3)))
    (hT : Disjoint T.1.image twistWall) {R : ℝ} (hR : 1 < R) :
    ∃ (h : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
      (hs : ContMDiff (𝓡 3) (𝓡 3) ∞ h) (hi : Injective h)
      (hm : ∀ x, Injective (mfderiv (𝓡 3) (𝓡 3) h x)) (s : List (TangleEnd κ)),
      IsIsotopicToIdIn (𝓡 3) twistWallᶜ h ∧ (T.1.map hs hi hm).IsDiscBundle R s := by
  obtain ⟨h₀, hh₀, a, ha, ha1, hclear₀⟩ := T.exists_clearShell hT R
  set T₀ : ClosedEmbeddedRibbonGraph κ Coupon (𝓡 3) (EuclideanSpace ℝ (Fin 3)) :=
    ⟨T.1.map hh₀.contMDiff hh₀.bijective.injective (injective_mfderiv_of_isotopic hh₀), T.2⟩
  have hR2 : 1 < R ^ 2 := one_lt_pow₀ hR two_ne_zero
  obtain ⟨h₁, hs₁, hi₁, hm₁, t, g₁, hh₁, ht, hclear, hcoupon, hreg, hg₁, hg₁d, hg₁out, hg₁in⟩ :=
    T₀.exists_regularDiscLevel (η := 3) (by norm_num) hclear₀
  obtain ⟨h₂, hs₂, hi₂, hm₂, ρ, δ, s, hh₂, ⟨haρ, hρ, hδ, hδ'⟩, hclear₂, hwin⟩ :=
    (T₀.1.map hs₁ hi₁ hm₁).exists_isStraightWindow ha ha1 hR2 (η := 3) (by norm_num) ht hclear
      hcoupon hreg
  obtain ⟨ht1, ht2⟩ := abs_le.1 ht
  -- the two vertical moves inside the column
  set ρ₁ := (1 + 2 * ρ) / 3 with hρ₁
  set ρ₂ := (2 + ρ) / 3 with hρ₂
  have h12 : 0 < ρ₂ - ρ₁ := by linarith
  set β : ℝ → ℝ := fun u => Real.smoothTransition ((ρ₂ - u) / (ρ₂ - ρ₁))
  have hβ : ∀ u, u ≤ ρ₁ → β u = 1 := fun u hu =>
    Real.smoothTransition.one_of_one_le (by rw [le_div_iff₀ h12]; linarith)
  have hU : ∀ x : EuclideanSpace ℝ (Fin 3), x 0 ^ 2 + x 1 ^ 2 ≤ ρ₂ → x ∈ twistWallᶜ :=
    fun x hx hw => by linarith [hw.1]
  have hβs : ContDiff ℝ ∞ β := Real.smoothTransition.contDiff.comp (by fun_prop)
  have hβ01 : ∀ u, β u ∈ Icc (0 : ℝ) 1 := fun u =>
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  have hβ0 : ∀ u, ρ₂ ≤ u → β u = 0 := fun u hu => Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (by linarith) h12.le)
  obtain ⟨V₁, hV₁, hV₁x⟩ := exists_isIsotopicToIdIn_verticalMove hβs hβ01 hβ0 hg₁ hg₁d
    (isCompact_Icc (a := (-3 : ℝ)) (b := 3))
    (fun z hz => hg₁out z (le_of_lt (not_le.1 fun h => hz (abs_le.1 h))))
    (U := twistWallᶜ) fun x hx _ => hU x hx
  obtain ⟨g₂, M, hM, hg₂, hg₂d, hg₂fix, hg₂T, hg₂T'⟩ :=
    exists_layerStretch (c := δ / 2) (d := δ) (T := 2) (by linarith) (by linarith) (by norm_num)
  obtain ⟨V₂, hV₂, hV₂x⟩ := exists_isIsotopicToIdIn_verticalMove hβs hβ01 hβ0 hg₂ hg₂d
    (isCompact_Icc (a := -M) (b := M))
    (fun z hz => hg₂fix z (.inr (le_of_lt (not_le.1 fun h => hz (abs_le.1 h)))))
    (U := twistWallᶜ) fun x hx _ => hU x hx
  have hmono₁ := strictMono_of_deriv_pos hg₁d
  have hmono₂ := strictMono_of_deriv_pos hg₂d
  have hg₁t : g₁ (t - δ) = -δ ∧ g₁ (t + δ) = δ := by
    constructor <;> rw [hg₁in _ (abs_le.2 ⟨by linarith, by linarith⟩)] <;> ring
  have hP : IsIsotopicToIdIn (𝓡 3) twistWallᶜ (V₂ ∘ V₁) := hV₂.comp hV₁
  have hh₂' : IsIsotopicToIdIn (𝓡 3) twistWallᶜ h₂ := hh₂.mono fun x hx hw => by
    have h1 : x 0 ^ 2 + x 1 ^ 2 < 1 := hx
    linarith [hw.1]
  have hh₁' : IsIsotopicToIdIn (𝓡 3) twistWallᶜ h₁ := hh₁.mono fun x hx hw =>
    hx ⟨hw.2.trans (by norm_num), by rw [hw.1]; exact ha1.le, by rw [hw.1]; exact hR2.le⟩
  have hh := hP.comp (hh₂'.comp (hh₁'.comp hh₀))
  refine ⟨_, hh.contMDiff, hh.bijective.injective, injective_mfderiv_of_isotopic hh, s, hh, ?_⟩
  -- the bundle
  have hb := hwin.isDiscBundle_map hR (ρ := ρ₁) (by linarith) hP.contMDiff hP.bijective.injective
    (injective_mfderiv_of_isotopic hP) (G := g₂ ∘ g₁) (hg₂.comp hg₁) (fun z => by
      rw [deriv_comp z ((hg₂.differentiable (by simp)) _) ((hg₁.differentiable (by simp)) _)]
      exact mul_pos (hg₂d _) (hg₁d _))
    hδ.le (by rw [comp_apply, hg₁t.1]; exact hg₂T') (by rw [comp_apply, hg₁t.2]; exact hg₂T)
    (fun x hx => by
      have h1 : β (x 0 ^ 2 + x 1 ^ 2) = 1 := hβ _ hx.le
      ext m; fin_cases m <;> simp [hV₁x, hV₂x, h1])
    (fun x hx hmem => by
      obtain ⟨hr, hz⟩ := hmem
      set y := V₁ x
      have hy0 : y 0 = x 0 ∧ y 1 = x 1 := by simp [y, hV₁x]
      have hy2 : y 2 = x 2 + β (x 0 ^ 2 + x 1 ^ 2) * (g₁ (x 2) - x 2) := by simp [y, hV₁x]
      have hP0 : (V₂ ∘ V₁) x 0 = x 0 ∧ (V₂ ∘ V₁) x 1 = x 1 ∧
          (V₂ ∘ V₁) x 2 = y 2 + β (x 0 ^ 2 + x 1 ^ 2) * (g₂ (y 2) - y 2) := by
        simp [y, hV₂x, hy0.1, hy0.2]
      rw [hP0.1, hP0.2.1] at hr
      rw [hP0.2.2] at hz
      obtain ⟨hβ0', hβ1'⟩ := hβ01 (x 0 ^ 2 + x 1 ^ 2)
      obtain ⟨hz1, hz2⟩ := abs_le.1 hz
      have hy3 : |y 2| ≤ 3 := by
        refine abs_le.2 ⟨not_lt.1 fun h => ?_, not_lt.1 fun h => ?_⟩
        · have hg := hmono₂ (show y 2 < -δ by linarith)
          have h3 := mul_nonneg hβ0' (show 0 ≤ -2 - g₂ (y 2) by linarith)
          rcases hβ1'.lt_or_eq with h4 | h4
          · nlinarith [mul_pos (sub_pos.2 h4) (show 0 < -2 - y 2 by linarith)]
          · rw [h4] at hz1; linarith
        · have hg := hmono₂ (show δ < y 2 by linarith)
          have h3 := mul_nonneg hβ0' (show 0 ≤ g₂ (y 2) - 2 by linarith)
          rcases hβ1'.lt_or_eq with h4 | h4
          · nlinarith [mul_pos (sub_pos.2 h4) (show 0 < y 2 - 2 by linarith)]
          · rw [h4] at hz2; linarith
      have hx3 : |x 2| ≤ 3 := by
        by_contra! hcon
        rw [hy2, hg₁out _ hcon.le, sub_self, mul_zero, add_zero] at hy3
        linarith
      have hxρ := hclear₂ x hx hx3 hr
      refine ⟨?_, by linarith, hr⟩
      rw [hβ _ (by linarith), one_mul, add_sub_cancel] at hz1 hz2 hy2
      obtain ⟨ha1', ha2'⟩ : -δ ≤ y 2 ∧ y 2 ≤ δ :=
        ⟨not_lt.1 fun h => by linarith [hmono₂ h], not_lt.1 fun h => by linarith [hmono₂ h]⟩
      refine abs_le.2 ⟨not_lt.1 fun h => ?_, not_lt.1 fun h => ?_⟩
      · linarith [hmono₁ (show x 2 < t - δ by linarith), hg₁t.1]
      · linarith [hmono₁ (show t + δ < x 2 by linarith), hg₁t.2])
  have hb₂ := EmbeddedRibbonGraph.IsDiscBundle.of_map_map hs₂ hi₂ hm₂ hP.contMDiff
    hP.bijective.injective (injective_mfderiv_of_isotopic hP) (hP.comp hh₂').contMDiff
    (hP.comp hh₂').bijective.injective (injective_mfderiv_of_isotopic (hP.comp hh₂')) hb
  have hb₁ := EmbeddedRibbonGraph.IsDiscBundle.of_map_map hs₁ hi₁ hm₁ (hP.comp hh₂').contMDiff
    (hP.comp hh₂').bijective.injective (injective_mfderiv_of_isotopic (hP.comp hh₂'))
    ((hP.comp hh₂').comp hh₁').contMDiff ((hP.comp hh₂').comp hh₁').bijective.injective
    (injective_mfderiv_of_isotopic ((hP.comp hh₂').comp hh₁')) hb₂
  exact EmbeddedRibbonGraph.IsDiscBundle.of_map_map hh₀.contMDiff hh₀.bijective.injective
    (injective_mfderiv_of_isotopic hh₀) ((hP.comp hh₂').comp hh₁').contMDiff
    ((hP.comp hh₂').comp hh₁').bijective.injective
    (injective_mfderiv_of_isotopic ((hP.comp hh₂').comp hh₁')) hh.contMDiff
    hh.bijective.injective (injective_mfderiv_of_isotopic hh) hb₁

/-- The twist carries an isotopy off the wall to an isotopy off the wall. -/
theorem exists_isIsotopicToIdIn_fullTwist (k : ℤ)
    {h : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hh : IsIsotopicToIdIn (𝓡 3) twistWallᶜ h) :
    ∃ H, IsIsotopicToIdIn (𝓡 3) twistWallᶜ H ∧
      ∀ x, x ∉ twistWall → H (fullTwist k x) = fullTwist k (h x) := by
  have hU : IsOpen twistWallᶜ :=
    ((isClosed_eq
      (by fun_prop : Continuous fun x : EuclideanSpace ℝ (Fin 3) => x 0 ^ 2 + x 1 ^ 2)
      continuous_const).inter (isClosed_le
        (by fun_prop : Continuous fun x : EuclideanSpace ℝ (Fin 3) => |x 2|)
        continuous_const)).isOpen_compl
  have hinj : InjOn (fullTwist k) twistWallᶜ := fun x _ y _ h => by
    simpa [fullTwist_fullTwist] using congrArg (fullTwist (-k)) h
  have hld : ∀ x ∈ twistWallᶜ, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ (fullTwist k) x := fun x hx =>
    isLocalDiffeomorphAt_of_bijective_mfderiv hU (fun y hy =>
      (contDiffAt_fullTwist k hy).contMDiffAt.contMDiffWithinAt) hx (by
      rw [mfderiv_eq_fderiv]
      exact ⟨fderiv_fullTwist_injective k hx, LinearMap.surjective_of_injective
        (f := (fderiv ℝ (fullTwist k) x).toLinearMap) (fderiv_fullTwist_injective k hx)⟩)
  obtain ⟨H, hH, hHf⟩ := hh.exists_push hU hld hinj
  refine ⟨H, hH.mono ?_, hHf⟩
  rintro _ ⟨x, hx, rfl⟩
  exact (fullTwist_mem_twistWall_iff k x).not.2 hx

end Canon
