import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.Extended.ModificationHomExt
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.Extended.ModificationTurns
import Canon.Other.Proofs.Lemmas.Manifold.Meridian.Transfer
import Canon.Other.Proofs.Lemmas.Manifold.RibbonGraph.Sublevel

/-!
# A class on the graph of a modification

The complement of the new graph maps to that of the old one by the straightening of the box, and
to the circle by the equation of the loop through the two short legs. The old class pulled back by
the first and a multiple of the turn pulled back by the second make a compatible class: it takes
the degree of `V` round the left short leg and the rest of the old value round the right one.

## Main results

* `Canon.ColouredTriple.IsModificationBox.exists_compatible_of_eq`
-/

noncomputable section

open CategoryTheory Set Filter Topology Function
open scoped Manifold ContDiff

namespace Canon.ColouredTriple

open ModifiedStrand UnrolledWeightModule SlicedTangle

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-! ### Maps given in the coordinates and outside the box -/

/-- The map that is `F` in the coordinates `ψ` and `out` off their range. -/
private def patched {M Y : Type} (ψ : E3 → M) (F : E3 → Y) (out : M → Y) (y : M) : Y :=
  open scoped Classical in if y ∈ range ψ then F (invFun ψ y) else out y

private lemma patched_apply {M Y : Type} {ψ : E3 → M} (hψi : Injective ψ) (F : E3 → Y)
    (out : M → Y) (x : E3) : patched ψ F out (ψ x) = F x := by
  rw [patched, if_pos (mem_range_self x), leftInverse_invFun hψi x]

private lemma patched_of_notMem {M Y : Type} {ψ : E3 → M} (hψi : Injective ψ) {F : E3 → Y}
    {out : M → Y} (h : ∀ x, x ∉ boxNear 0 → F x = out (ψ x)) {y : M}
    (hy : y ∉ ψ '' boxNear 0) : patched ψ F out y = out y := by
  unfold patched
  split_ifs with hy'
  · obtain ⟨x, rfl⟩ := hy'
    rw [leftInverse_invFun hψi x, h x fun hx => hy ⟨x, hx, rfl⟩]
  · rfl

private lemma continuous_patched {M Y : Type} [TopologicalSpace M] [T2Space M] [TopologicalSpace Y]
    [ChartedSpace E3 M] [IsManifold (𝓡 3) ∞ M] {ψ : E3 → M}
    (hψ : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ ψ) (hψi : Injective ψ) {F : E3 → Y} (hF : Continuous F)
    {out : M → Y} (hout : Continuous out) (h : ∀ x, x ∉ boxNear 0 → F x = out (ψ x)) :
    Continuous (patched ψ F out) := continuous_iff_continuousAt.2 fun y => by
  by_cases hy : y ∈ range ψ
  · refine ((hF.comp_continuousOn
      (hψ.toPartialDiffeomorphOfInjective hψi).contMDiffOn_invFun.continuousOn).continuousAt
        (hψ.isOpen_range.mem_nhds hy)).congr ?_
    filter_upwards [hψ.isOpen_range.mem_nhds hy] with z hz
    exact (if_pos hz).symm
  · have hB : IsClosed (ψ '' boxNear 0) :=
      ((isCompact_boxNear 0).image hψ.contMDiff.continuous).isClosed
    refine hout.continuousAt.congr ?_
    filter_upwards [hB.isOpen_compl.mem_nhds fun hy' => hy (image_subset_range _ _ hy')] with z hz
    exact (patched_of_notMem hψi h hz).symm

/-! ### Loops in the circle -/

/-- A circle-valued loop with the signs of the coordinates of another is homologous to it. -/
private lemma loopHomologyClass_eq_of_signs {u c : C(Circle, Circle)} {v : C(Circle, ℂ)}
    (hv : ∀ w, v w ≠ 0) (hu : ∀ w, (u w : ℂ) = v w / (‖v w‖ : ℂ))
    (hc : ∀ w, (c w : ℂ).im = (w : ℂ).im)
    (him : ∀ w : Circle, 0 ≤ (w : ℂ).im * (v w).im)
    (hre : ∀ w : Circle, (w : ℂ).im = 0 → 0 < (c w : ℂ).re * (v w).re) :
    loopHomologyClass u = loopHomologyClass c := by
  set m : unitInterval × Circle → ℂ :=
    fun p => (1 - (p.1 : ℂ)) * v p.2 + (p.1 : ℂ) * c p.2
  have hm : ∀ p, m p ≠ 0 := by
    rintro ⟨⟨t, ht0, ht1⟩, w⟩ e
    have ei : (1 - t) * (v w).im + t * (w : ℂ).im = 0 := by
      simpa [m, hc w] using congrArg Complex.im e
    have er : (1 - t) * (v w).re + t * (c w : ℂ).re = 0 := by
      simpa [m] using congrArg Complex.re e
    rcases ht0.eq_or_lt with rfl | ht
    · exact hv w (by simpa [m] using e)
    by_cases hw : (w : ℂ).im = 0
    · have h1 := hre w hw
      have h2 : (1 - t) * ((c w : ℂ).re * (v w).re) + t * ((c w : ℂ).re * (c w : ℂ).re) = 0 := by
        linear_combination (c w : ℂ).re * er
      nlinarith [mul_nonneg (sub_nonneg.2 ht1) h1.le,
        mul_pos ht (mul_self_pos.2 (left_ne_zero_of_mul h1.ne'))]
    · have h2 : (1 - t) * ((w : ℂ).im * (v w).im) + t * ((w : ℂ).im * (w : ℂ).im) = 0 := by
        linear_combination (w : ℂ).im * ei
      nlinarith [mul_nonneg (sub_nonneg.2 ht1) (him w), mul_pos ht (mul_self_pos.2 hw)]
  have hmc : Continuous m := by fun_prop
  refine loopHomologyClass_eq_of_homotopic ⟨
    { toFun := fun p => ⟨m p / (‖m p‖ : ℂ), mem_sphere_zero_iff_norm.2 (by simp [hm p])⟩
      continuous_toFun := (hmc.div₀ (by fun_prop) fun p => by simp [hm p]).subtype_mk _
      map_zero_left := fun w => Subtype.ext (by simp [m, hu w])
      map_one_left := fun w => Subtype.ext (by simp [m, Circle.norm_coe]) }⟩

/-- Turning the circle through half a turn does not change the class of the inverse turn. -/
private lemma loopHomologyClass_flip :
    loopHomologyClass (⟨fun w => Circle.exp Real.pi * w⁻¹, by fun_prop⟩ : C(Circle, Circle)) =
      -loopHomologyClass (ContinuousMap.id Circle) := by
  rw [← loopHomologyClass_inv (ContinuousMap.id Circle)]
  refine (loopHomologyClass_eq_of_homotopic ⟨
    { toFun := fun p => Circle.exp (Real.pi * (p.1 : ℝ)) * p.2⁻¹
      continuous_toFun := by fun_prop
      map_zero_left := fun w => by simp
      map_one_left := fun w => by simp }⟩).symm

variable {r : ℕ} [r.AtLeastTwo] {X : ColouredTriple r}
  {φ : E3 → X.manifold.carrier} {P V W : UnrolledWeightModule r}
  {f : CouponColour (UnrolledWeightModule r) [(P, true)] [(V, true), (W, true)]}
  {g : CouponColour (UnrolledWeightModule r) [(V, true), (W, true)] [(P, true)]}
  {G : EmbeddedRibbonGraph (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r))
    (𝓡 3) X.manifold.carrier}

variable (h : X.IsModificationBox P φ)
  (hs : G.strandsAlong (𝓡 3) id (φ '' modificationBox) =
    placeStrand φ '' (modificationDiagram f g).drawnStrands)
  (hc : G.strandsAlong (𝓡 3) id (φ '' modificationBox)ᶜ =
    X.graph.strandsAlong (𝓡 3) id (φ '' modificationBox)ᶜ)
  (hk : G.couponsAlong id = X.graph.couponsAlong id ∪
    (fun q ↦ (q.1, φ ∘ q.2)) '' (modificationDiagram f g).drawnCoupons)

include h hs hc hk in
/-- The straightening of the box and the equation of the loop, as maps of the complement. -/
private lemma exists_maps :
    ∃ (F : C(↥G.imageᶜ, ↥X.graph.imageᶜ)) (U : C(↥G.imageᶜ, Circle)),
      (∀ (p : ↥G.imageᶜ) x, (p : X.manifold.carrier) = boxCoordinates φ x →
        (F p : X.manifold.carrier) = boxCoordinates φ (straighten x) ∧
          loopEquation x ≠ 0 ∧ (U p : ℂ) = loopEquation x / (‖loopEquation x‖ : ℂ)) ∧
      ∀ p : ↥G.imageᶜ, (p : X.manifold.carrier) ∉ φ '' modificationBox →
        (F p : X.manifold.carrier) = p ∧ U p = 1 := by
  set ψ := boxCoordinates φ
  have hψ := h.isLocalDiffeomorph_coordinates
  have hψi := h.injective_coordinates
  have hB : ψ '' boxNear 0 = φ '' modificationBox := boxCoordinates_image φ
  have hout : ∀ x, x ∉ boxNear 0 → ψ (straighten x) = id (ψ x) := fun x hx => by
    rw [straighten_of_notMem hx]; rfl
  set T := patched ψ (ψ ∘ straighten) id
  set L := patched ψ loopEquation fun _ => ((1 / 12 : ℝ) : ℂ)
  have hin : ∀ x ∈ boxNear 0,
      ((∃ q ∈ legs P V W 1, q.2.1 = x) ∨ ∃ k, x ∈ box k '' Icc 0 1) → ψ x ∈ G.image :=
    fun x hx hl => (h.mem_image_iff_of_eq hs hk hx).2 (hl.imp_right fun ⟨k, p, hp, e⟩ =>
      ⟨k, p, hp, e⟩)
  have hT : ∀ p : ↥G.imageᶜ, T p ∈ X.graph.imageᶜ := by
    rintro ⟨y, hy⟩ hmem
    by_cases hy' : y ∈ ψ '' boxNear 0
    · obtain ⟨x, hx, rfl⟩ := hy'
      rw [show T (ψ x) = _ from patched_apply hψi _ _ x, Function.comp_apply] at hmem
      obtain ⟨-, e⟩ := h.eq_segment (straighten_mem hx) hmem
      exact hy (hin x hx (exists_of_straighten_eq P V W hx e))
    · rw [show T y = y from patched_of_notMem hψi hout hy'] at hmem
      exact hy ((image_diff_of_eq hc hk).ge ⟨hmem, hB ▸ hy'⟩).1
  have hL : ∀ p : ↥G.imageᶜ, L p ≠ 0 := by
    rintro ⟨y, hy⟩ e
    by_cases hy' : y ∈ ψ '' boxNear 0
    · obtain ⟨x, hx, rfl⟩ := hy'
      rw [show L (ψ x) = _ from patched_apply hψi _ _ x] at e
      exact hy (hin x hx (exists_of_loopEquation_eq P V W e))
    · rw [show L y = _ from patched_of_notMem hψi (fun x => loopEquation_of_notMem) hy'] at e
      simp at e
  have hTc : Continuous T := continuous_patched hψ hψi
    (hψ.contMDiff.continuous.comp continuous_straighten) continuous_id hout
  have hLc : Continuous L := continuous_patched hψ hψi continuous_loopEquation continuous_const
    fun x => loopEquation_of_notMem
  refine ⟨⟨fun p => ⟨T p, hT p⟩, (hTc.comp continuous_subtype_val).subtype_mk _⟩,
    ⟨fun p => ⟨L p / (‖L p‖ : ℂ), mem_sphere_zero_iff_norm.2 (by simp [hL p])⟩,
      ((hLc.comp continuous_subtype_val).div₀ (by fun_prop) fun p => by simp [hL p]).subtype_mk _⟩,
    fun p x hp => ?_, fun p hp => ?_⟩
  · have e : L p = loopEquation x := by rw [hp]; exact patched_apply hψi _ _ x
    refine ⟨(congrArg T hp).trans (patched_apply hψi _ _ x), e ▸ hL p, ?_⟩
    show L p / (‖L p‖ : ℂ) = _
    rw [e]
  · have hp' : (p : X.manifold.carrier) ∉ ψ '' boxNear 0 := hB ▸ hp
    refine ⟨patched_of_notMem hψi hout hp', Subtype.ext ?_⟩
    have e : L p = ((1 / 12 : ℝ) : ℂ) := patched_of_notMem hψi (fun x => loopEquation_of_notMem) hp'
    show L p / (‖L p‖ : ℂ) = ((1 : Circle) : ℂ)
    simp [e]

include h in
/-- A meridian of the strand through the middle of the box, in the level two. -/
private lemma exists_turn :
    ∃ (e : X.graph.Strand) (A B : C(Circle, ℝ)) (μ : C(Circle, ↥X.graph.imageᶜ)),
      IsSmallTurn A B ∧
      boxCoordinates φ !₂[1, 0, 2] ∈ X.graph.curve e '' X.graph.domain e ∧
      IsMeridianLoop X.manifold.orientation X.graph.image (X.graph.curve e) (X.graph.domain e) μ ∧
      ∀ w, (μ w : X.manifold.carrier) = boxCoordinates φ !₂[1 + A w, B w, 2] := by
  obtain ⟨e, a, b, η, c, w, hb⟩ := h.exists_boxStrand
  obtain ⟨S, hS, hIS, hcS, -⟩ := hb.smooth
  have hη := hb.eta_pos
  have hd : ∀ t ∈ Icc a b, HasDerivAt (fun u => c u 2) (deriv c t 2) t := fun t ht =>
    (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).hasFDerivAt.comp_hasDerivAt t
      ((hcS.contDiffAt (hS.mem_nhds (hIS ht))).differentiableAt (by simp)).hasDerivAt
  have hzc : ContinuousOn (fun u => c u 2) (Icc a b) := fun t ht =>
    (hd t ht).continuousAt.continuousWithinAt
  have hzm : StrictMonoOn (fun u => c u 2) (Icc a b) :=
    strictMonoOn_of_deriv_pos (convex_Icc a b) hzc fun t ht => by
      rw [(hd t (interior_subset ht)).deriv]
      exact hb.rising t (interior_subset ht)
  have hdom : ∀ t ∈ Icc a b, t ∈ X.graph.domain e := fun t ht =>
    interior_subset (hb.mem_interior t ht)
  obtain ⟨t, ht, htz⟩ := intermediate_value_Icc hb.lt.le hzc
    (show (2 : ℝ) ∈ Icc (c a 2) (c b 2) from ⟨by linarith [hb.below], by linarith [hb.above]⟩)
  have hline : ∀ u ∈ Icc a b, |c u 2 - 2| < 1 / 12 →
      X.graph.curve e u = boxCoordinates φ !₂[1, 0, c u 2] := fun u hu hz => by
    obtain ⟨z1, z2⟩ := abs_lt.1 hz
    rw [hb.curve_eq u hu]
    exact congrArg _ (hb.straight u hu ⟨by linarith, by linarith⟩).1
  obtain ⟨μ, hμ, hμe⟩ := exists_isMeridianLoop_profile (o := X.manifold.orientation)
    h.isLocalDiffeomorph_coordinates h.injective_coordinates h.isOrientationPreserving_coordinates
    (g := fun _ => 1) contDiff_const (z₀ := 2) (δ := 1 / 12) (by norm_num) (K := X.graph.image)
    (fun u v z hu hv hz => by
      obtain ⟨u1, u2⟩ := abs_lt.1 hu
      obtain ⟨v1, v2⟩ := abs_lt.1 hv
      obtain ⟨z1, z2⟩ := abs_lt.1 hz
      refine ⟨fun hmem => ?_, ?_⟩
      · obtain ⟨-, e⟩ := h.eq_segment (x := !₂[1 + u, v, z])
          (by simp [boxNear]; exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩,
            by linarith, by linarith⟩) hmem
        exact ⟨by simpa using congrArg (fun p : E3 => p 0) e,
          by simpa using congrArg (fun p : E3 => p 1) e⟩
      · rintro ⟨rfl, rfl⟩
        obtain ⟨e', t', ht', he'⟩ := h.exists_param (z := z) ⟨by linarith, by linarith⟩
        exact .inl (mem_iUnion.2 ⟨e', t', ht', by simpa using he'⟩))
    (a := X.graph.curve e) (D := X.graph.domain e) (zf := fun u => c u 2) hb.lt.le hzc hzm
    (by linarith [hb.below]) (by linarith [hb.above]) hdom hline
  refine ⟨e, _, _, μ, isSmallTurn_arctan (δ := 1 / 12) (by norm_num) le_rfl,
    ⟨t, hdom t ht, ?_⟩, hμ, fun w => hμe w⟩
  simp only at htz
  rw [hline t ht (by norm_num [htz]), htz]

variable {d' : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)}

namespace IsModificationBox

include h hs hc hk in
/-- The graph of a modification carries a compatible class that agrees with the old one outside
the box, if the old one is compatible, `V` has a degree `d'` and `W` has the rest of the old
value on the strand through the box. -/
theorem exists_compatible_of_eq (hX : X.IsCompatible) (hG : G.numEnds = 0)
    (hV : weightDegree d' V)
    (hW : ∀ (e : X.graph.Strand) (γ : C(Circle, ↥X.graph.imageᶜ)),
      boxCoordinates φ !₂[1, 0, 2] ∈ X.graph.curve e '' X.graph.domain e →
        IsMeridianLoop X.manifold.orientation X.graph.image (X.graph.curve e) (X.graph.domain e)
          γ → weightDegree (X.omega (loopHomologyClass γ) - d') W) :
    ∃ ω' : singularHomology 1 ↥G.imageᶜ →+ ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ),
      (∃ hG, IsCompatible ⟨X.manifold, G, hG, ω'⟩) ∧
        X.AgreesOutside G ω' (φ '' modificationBox) := by
  set ψ := boxCoordinates φ
  have hψ := h.isLocalDiffeomorph_coordinates
  have hψi := h.injective_coordinates
  set B := φ '' modificationBox
  have hB : ψ '' boxNear 0 = B := boxCoordinates_image φ
  have hBc : IsClosed B := hB ▸ ((isCompact_boxNear 0).image hψ.contMDiff.continuous).isClosed
  obtain ⟨F, U, hin, hout⟩ := exists_maps h hs hc hk
  obtain ⟨e₀, A₀, B₀, μ₀, hAB₀, hmid, hμ₀, hμ₀e⟩ := exists_turn h
  have hW₀ := hW e₀ μ₀ hmid hμ₀
  set d := X.omega (loopHomologyClass μ₀)
  set ω' : singularHomology 1 ↥G.imageᶜ →+ ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ) :=
    X.omega.comp (singularHomologyMap 1 F) +
      (GreatCircle.circleClass (d - d')).comp (singularHomologyMap 1 U) with hω'
  have hval : ∀ γ, ω' (loopHomologyClass γ) = X.omega (loopHomologyClass (F.comp γ)) +
      GreatCircle.circleClass (d - d') (loopHomologyClass (U.comp γ)) := fun γ => by
    simp [hω', singularHomologyMap_loopHomologyClass]
  have hdiff : G.image \ B = X.graph.image \ B := image_diff_of_eq hc hk
  refine ⟨ω', ⟨hG, fun e γ hγ => ?_⟩, ?_⟩
  -- one meridian of each strand has the right value
  · suffices ∃ μ : C(Circle, ↥G.imageᶜ),
        IsMeridianLoop X.manifold.orientation G.image (G.curve e) (G.domain e) μ ∧
          weightDegree (ω' (loopHomologyClass μ)) (G.strandColour e) by
      obtain ⟨μ, hμ, hdeg⟩ := this
      show weightDegree (ω' (loopHomologyClass γ)) _
      rwa [G.loopHomologyClass_meridian_eq e hγ hμ]
    by_cases hall : ∀ t ∈ interior (G.domain e), G.curve e t ∈ B
    -- the strand stays in the box: it is an arc and runs through height two
    · have hup : ∀ t ∈ interior (G.domain e), ∃ x ∈ boxNear 0, G.curve e t = ψ x ∧
          ∃ s, 0 < s ∧ HasDerivAt (fun u => invFun ψ (G.curve e u) 2) s t ∧
            (x 2 ∈ Ioo (4 / 3 : ℝ) (8 / 3) → x 2 ∈ Icc (5 / 3 : ℝ) (7 / 3)) := fun t ht => by
        obtain ⟨x, hx, hxe⟩ := hB.ge (hall t ht)
        obtain ⟨q, hq, -, hqx, a, ha, hv⟩ := h.exists_leg hs (interior_subset ht) hx hxe.symm
        exact ⟨x, hx, hxe.symm, _, mul_pos ha (legs_rising hq),
          (h.hasDerivAt_height ht hxe.symm hv).2,
          fun hz => hqx ▸ (legs_middle hq (hqx.symm ▸ hz)).1⟩
      rcases e with i | i
      · exfalso
        have hmono : StrictMono fun u => invFun ψ (G.curve (.inl i) u) 2 :=
          strictMono_of_deriv_pos fun u => by
            obtain ⟨-, -, -, s, hs, hd, -⟩ := hup u (by simp [EmbeddedRibbonGraph.domain])
            rw [hd.deriv]
            exact hs
        have := hmono (zero_lt_one' ℝ)
        simp [EmbeddedRibbonGraph.curve, EmbeddedRibbonGraph.band,
          ((G.isFramedLinkBand.periodic i).eq)] at this
      · have hI : interior (G.domain (.inr i)) = Ioo (0 : ℝ) 1 := interior_Icc
        have hcc : ContinuousOn (G.curve (.inr i)) (Icc 0 1) :=
          (G.contMDiffOn_curve (.inr i)).continuousOn
        have hin' : ∀ t ∈ Icc (0 : ℝ) 1, G.curve (.inr i) t ∈ B := fun t ht => by
          have hm := (image_subset_iff (s := Ioo (0 : ℝ) 1) (t := B)).2 fun u hu => hall u (hI ▸ hu)
          rw [← closure_Ioo (zero_ne_one' ℝ)] at ht hcc
          exact closure_minimal hm hBc (hcc.image_closure (mem_image_of_mem _ ht))
        set c : ℝ → E3 := fun u => invFun ψ (G.curve (.inr i) u)
        have hce : ∀ t ∈ Icc (0 : ℝ) 1, G.curve (.inr i) t = ψ (c t) ∧ c t ∈ boxNear 0 := by
          intro t ht
          obtain ⟨x, hx, hxe⟩ := hB.ge (hin' t ht)
          have : c t = x := by simp only [c]; rw [← hxe]; exact leftInverse_invFun hψi x
          exact ⟨this ▸ hxe.symm, this ▸ hx⟩
        have hzc : ContinuousOn (fun u => c u 2) (Icc 0 1) :=
          (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.comp_continuousOn
            ((hψ.toPartialDiffeomorphOfInjective hψi).contMDiffOn_invFun.continuousOn.comp hcc
              fun t ht => ⟨_, (hce t ht).1.symm⟩)
        have hinner : ∀ t ∈ Ioo (0 : ℝ) 1, (∃ s, 0 < s ∧ HasDerivAt (fun u => c u 2) s t) ∧
            (c t 2 ∈ Ioo (4 / 3 : ℝ) (8 / 3) → c t 2 ∈ Icc (5 / 3 : ℝ) (7 / 3)) := fun t ht => by
          obtain ⟨x, -, hxe, s, hs, hd, hh⟩ := hup t (hI ▸ ht)
          have : c t = x := by simp only [c, hxe]; exact leftInverse_invFun hψi x
          exact ⟨⟨s, hs, hd⟩, this ▸ hh⟩
        have hzm : StrictMonoOn (fun u => c u 2) (Icc 0 1) :=
          strictMonoOn_of_deriv_pos (convex_Icc 0 1) hzc fun t ht => by
            obtain ⟨⟨s, hs, hd⟩, -⟩ := hinner t (interior_Icc.subset ht)
            rw [hd.deriv]
            exact hs
        have hend : ∀ j : Fin 2, c (j : ℕ) 2 ∈ Icc (4 / 3 : ℝ) (5 / 3) ∪ Icc (7 / 3) (8 / 3) := by
          intro j
          have hj : ((j : ℕ) : ℝ) ∈ Icc (0 : ℝ) 1 := by fin_cases j <;> norm_num
          exact h.height_of_end hk hG i j (hce _ hj).2 (hce _ hj).1
        have h0 : c 0 2 ∈ Icc (4 / 3 : ℝ) (5 / 3) ∪ Icc (7 / 3) (8 / 3) := by simpa using hend 0
        have h1 : c 1 2 ∈ Icc (4 / 3 : ℝ) (5 / 3) ∪ Icc (7 / 3) (8 / 3) := by simpa using hend 1
        have hhalf : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
        have hl := hzm (left_mem_Icc.2 zero_le_one) (Ioo_subset_Icc_self hhalf) hhalf.1
        have hr := hzm (Ioo_subset_Icc_self hhalf) (right_mem_Icc.2 zero_le_one) hhalf.2
        have hh := (hinner _ hhalf).2
        simp only at hl hr
        have hlo : c 0 2 < 2 := by
          rcases h0 with h0 | h0
          · linarith [h0.2]
          · rcases h1 with h1 | h1
            · linarith [h0.1, h1.2]
            · linarith [(hh ⟨by linarith [h0.1], by linarith [h1.2]⟩).2, h0.1]
        have hhi : 2 < c 1 2 := by
          rcases h1 with h1 | h1
          · rcases h0 with h0 | h0
            · linarith [(hh ⟨by linarith [h0.1], by linarith [h1.2]⟩).1, h1.2]
            · linarith [h0.1, h1.2]
          · linarith [h1.1]
        obtain ⟨t, ht, htz⟩ := intermediate_value_Ioo zero_le_one hzc ⟨hlo, hhi⟩
        obtain ⟨hte, htb⟩ := hce t (Ioo_subset_Icc_self ht)
        obtain ⟨m, hm, -, A, Bt, μ, hAB, hμ, hμe⟩ :=
          h.exists_middle_meridian hs hk (hI.symm ▸ ht : t ∈ interior _) htb hte htz
        refine ⟨μ, hμ, ?_⟩
        rw [hval]
        have hz : ∀ w, straighten !₂[m + A w, Bt w, 2] = !₂[m + A w, Bt w, 2] := fun w => by
          refine straighten_of_push_eq_zero ?_
          simp [push_of_mem (z := 2) (sd := true) (by norm_num), short, shortLeft_two]
        have hF : ∀ w, (F (μ w) : X.manifold.carrier) = ψ !₂[m + A w, Bt w, 2] := fun w =>
          (hin _ _ (hμe w)).1.trans (congrArg ψ (hz w))
        let v : C(Circle, ℂ) := ⟨fun w => loopEquation !₂[m + A w, Bt w, 2],
          continuous_loopEquation.comp ((PiLp.continuous_toLp 2 _).comp
            (continuous_pi fun i => by fin_cases i <;> simp <;> fun_prop))⟩
        have hsigns : ∀ w : Circle, 0 ≤ (w : ℂ).im * (v w).im ∧ ((w : ℂ).im = 0 →
            ((m = 1 → (v w).re = -A w) ∧ (m = 2 → (v w).re = A w))) := fun w => by
          obtain ⟨a, b⟩ := abs_lt.1 (hAB.lt w).1
          refine ⟨?_, fun hw => ?_⟩
          · have hn : 0 ≤ (w : ℂ).im * Bt w := by
              by_cases hw : (w : ℂ).im = 0
              · simp [hw]
              · exact (hAB.im_pos w hw).le
            simp [v, loopEquation, ← mul_assoc]
            exact mul_nonneg hn (le_max_left _ _)
          · constructor <;> rintro rfl <;>
              simp [v, loopEquation, depth, shortLeft_two, shortRight_two, (hAB.re_pos w hw).1] <;>
              norm_num
            · rw [min_eq_left (show A w ≤ 2 - (1 + A w) by linarith),
                min_eq_left (show A w ≤ 1 / 3 by linarith),
                min_eq_left (show -A w ≤ 1 / 12 by linarith)]
            · rw [min_eq_right (show -A w ≤ 2 + A w - 1 by linarith),
                min_eq_left (show -A w ≤ 1 / 3 by linarith), neg_neg,
                min_eq_left (show A w ≤ 1 / 12 by linarith)]
        have hvne : ∀ w, v w ≠ 0 := fun w => (hin _ _ (hμe w)).2.1
        have hvu : ∀ w, (U (μ w) : ℂ) = v w / (‖v w‖ : ℂ) := fun w => (hin _ _ (hμe w)).2.2
        rcases hm with ⟨rfl, hcol⟩ | ⟨rfl, hcol⟩
        · have e₁ : X.omega (loopHomologyClass (F.comp μ)) = d := congrArg X.omega
            (loopHomologyClass_eq_of_smallTurn hψ.contMDiff.continuous
              (fun a b ha hb hab => h.notMem_image_turn (.inl rfl) ha hb hab) hAB hAB₀ hF hμ₀e)
          have e₂ : loopHomologyClass (U.comp μ) = -loopHomologyClass (ContinuousMap.id Circle) :=
            (loopHomologyClass_eq_of_signs hvne hvu (fun w => by simp [Circle.coe_exp])
              (fun w => (hsigns w).1) fun w hw => by
                rw [((hsigns w).2 hw).1 rfl]
                simpa [Circle.coe_exp] using (hAB.re_pos w hw).2).trans loopHomologyClass_flip
          rw [e₁, e₂, map_neg, GreatCircle.circleClass_turn, hcol]
          simpa using hV
        · have e₁ : loopHomologyClass (F.comp μ) = 0 := by
            have hS : ∀ p : unitInterval × Circle,
                ψ !₂[2 + (1 - (p.1 : ℝ)) * A p.2, (1 - (p.1 : ℝ)) * Bt p.2, 2] ∈
                  X.graph.imageᶜ := fun p hmem => by
              obtain ⟨⟨a, a'⟩, b, b'⟩ := And.imp abs_lt.1 abs_lt.1 (hAB.lt p.2)
              obtain ⟨t0, t1⟩ := p.1.2
              obtain ⟨-, e⟩ := h.eq_segment (by
                simp [boxNear]
                exact ⟨⟨by nlinarith, by nlinarith⟩, ⟨by nlinarith, by nlinarith⟩,
                  by norm_num⟩) hmem
              have := congrArg (fun q : E3 => q 0) e
              simp at this
              nlinarith
            exact loopHomologyClass_eq_zero_of_homotopic_const
              (c := ⟨ψ !₂[2, 0, 2], by simpa using hS (1, 1)⟩) ⟨
              { toFun := fun p => ⟨_, hS p⟩
                continuous_toFun := Continuous.subtype_mk (hψ.contMDiff.continuous.comp
                  ((PiLp.continuous_toLp 2 _).comp
                    (continuous_pi fun i => by fin_cases i <;> simp <;> fun_prop))) _
                map_zero_left := fun w => Subtype.ext (by simp [hF])
                map_one_left := fun w => Subtype.ext (by simp) }⟩
          have e₂ : loopHomologyClass (U.comp μ) = loopHomologyClass (ContinuousMap.id Circle) :=
            loopHomologyClass_eq_of_signs hvne hvu (fun w => rfl) (fun w => (hsigns w).1)
              fun w hw => by
                rw [((hsigns w).2 hw).2 rfl]
                exact (hAB.re_pos w hw).2
          rw [e₁, e₂, map_zero, zero_add, GreatCircle.circleClass_turn, hcol]
          exact hW₀
    -- the strand meets the outside, where it is covered by one of the old graph
    · obtain ⟨t, ht, htB⟩ : ∃ t ∈ interior (G.domain e), G.curve e t ∉ B := by
        by_contra hne
        exact hall fun t ht => by_contra fun htB => hne ⟨t, ht, htB⟩
      obtain ⟨χ, s, hχ, -, hU, hsi⟩ :=
        G.exists_meridianChart X.manifold.orientation ht (hBc.isOpen_compl.mem_nhds htB)
      have hmem : ∀ x, χ x ∈ X.graph.image ↔ x 0 = 0 ∧ x 1 = 0 := fun x => by
        rw [← hχ.mem_iff]
        exact ⟨fun hx => (hdiff.ge ⟨hx, hU ⟨x, rfl⟩⟩).1, fun hx => (hdiff.le ⟨hx, hU ⟨x, rfl⟩⟩).1⟩
      have hoff : ∀ w : Circle, ¬((!₂[(w : ℂ).re, (w : ℂ).im, 0] : E3) 0 = 0 ∧
          (!₂[(w : ℂ).re, (w : ℂ).im, 0] : E3) 1 = 0) := fun w hw => by
        simp at hw
        exact Circle.coe_ne_zero w (Complex.ext hw.1 hw.2)
      have hcont : Continuous fun w : Circle => χ !₂[(w : ℂ).re, (w : ℂ).im, 0] :=
        (IsLocalDiffeomorph.contMDiff fun x => hχ.localDiffeomorph x).continuous.comp
          ((PiLp.continuous_toLp 2 _).comp
            (continuous_pi fun i => by fin_cases i <;> simp <;> fun_prop))
      let μ : C(Circle, ↥G.imageᶜ) :=
        ⟨fun w => ⟨_, fun hw => hoff w ((hχ.mem_iff _).1 hw)⟩, hcont.subtype_mk _⟩
      let μ' : C(Circle, ↥X.graph.imageᶜ) :=
        ⟨fun w => ⟨_, fun hw => hoff w ((hmem _).1 hw)⟩, hcont.subtype_mk _⟩
      have hμ : IsMeridianLoop X.manifold.orientation G.image (G.curve e) (G.domain e) μ :=
        ⟨χ, hχ.localDiffeomorph, hχ.injective, hχ.oriented, hχ.mem_iff, ⟨s, hχ.strictMono,
          hχ.continuous_param, fun z => ⟨interior_subset (hsi z), hχ.axis z⟩⟩, fun w => rfl⟩
      have hμ' : IsMeridianLoop X.manifold.orientation X.graph.image (G.curve e)
          {u ∈ G.domain e | G.curve e u ∉ B} μ' :=
        ⟨χ, hχ.localDiffeomorph, hχ.injective, hχ.oriented, hmem, ⟨s, hχ.strictMono,
          hχ.continuous_param, fun z => ⟨⟨interior_subset (hsi z),
            hχ.axis z ▸ hU (mem_range_self _)⟩, hχ.axis z⟩⟩, fun w => rfl⟩
      obtain ⟨e', hcol, hμX⟩ := hμ'.exists_strand_covering (T := X.graph) (fun u hu => hu.1)
        fun u hu => by
          obtain ⟨hu, huB⟩ := hu
          obtain ⟨e', t', ht', -, heq⟩ := X.graph.mem_strandsAlong_id.1
            (hc.le (G.mem_strandsAlong_id.2 ⟨e, u, hu, huB, rfl⟩))
          simp only [Prod.mk.injEq] at heq
          obtain ⟨hcol, hband, hray⟩ := heq
          obtain ⟨a, ha, hav⟩ := hray.le ⟨1, mem_Ioi.2 one_pos, rfl⟩
          exact ⟨e', t', ht', (congrArg (fun q => q.proj) hband).symm, hcol.symm, a, ha,
            by simpa using hav.symm⟩
      refine ⟨μ, hμ, ?_⟩
      have hb : ∀ w, (μ w : X.manifold.carrier) ∉ B := fun w => hU (mem_range_self _)
      have e₁ : F.comp μ = μ' := ContinuousMap.ext fun w => Subtype.ext (hout _ (hb w)).1
      have e₂ : loopHomologyClass (U.comp μ) = 0 :=
        loopHomologyClass_eq_zero_of_homotopic_const (c := 1) (by
          rw [show U.comp μ = ContinuousMap.const _ 1 from
            ContinuousMap.ext fun w => (hout _ (hb w)).2])
      rw [hval, e₁, e₂, map_zero, add_zero, ← hcol]
      exact hX e' μ' hμX
  -- outside the box
  · have hsub : ∀ p : ↥(X.graph.image ∪ B)ᶜ, (p : X.manifold.carrier) ∈ G.imageᶜ := fun p hp =>
      p.2 (.inl (hdiff.le ⟨hp, fun hb => p.2 (.inr hb)⟩).1)
    let j : C(↥(X.graph.image ∪ B)ᶜ, ↥X.graph.imageᶜ) :=
      ⟨fun p => ⟨p, fun hp => p.2 (.inl hp)⟩, continuous_subtype_val.subtype_mk _⟩
    let j' : C(↥(X.graph.image ∪ B)ᶜ, ↥G.imageᶜ) :=
      ⟨fun p => ⟨p, hsub p⟩, continuous_subtype_val.subtype_mk _⟩
    have hb : ∀ p, ((j' p : ↥G.imageᶜ) : X.manifold.carrier) ∉ B := fun p hb => p.2 (.inr hb)
    refine ⟨j, j', fun _ => rfl, fun _ => rfl, fun z => ?_⟩
    have e₁ : F.comp j' = j := ContinuousMap.ext fun p => Subtype.ext (hout _ (hb p)).1
    have e₂ : U.comp j' = (ContinuousMap.const PUnit (1 : Circle)).comp
        (ContinuousMap.const _ PUnit.unit) := ContinuousMap.ext fun p => (hout _ (hb p)).2
    have : Subsingleton (singularHomology 1 PUnit) := ModuleCat.subsingleton_of_isZero
      (AlgebraicTopology.isZero_singularHomologyFunctor_of_totallyDisconnectedSpace
        (ModuleCat.{0} ℤ) 1
        (ModuleCat.of ℤ ℤ) (TopCat.of PUnit) one_ne_zero)
    simp only [hω', AddMonoidHom.add_apply, AddMonoidHom.comp_apply]
    rw [← singularHomologyMap_comp, ← singularHomologyMap_comp, e₁, e₂, singularHomologyMap_comp,
      show singularHomologyMap 1 (ContinuousMap.const (↥(X.graph.image ∪ B)ᶜ) PUnit.unit) z = 0
        from Subsingleton.elim _ _, map_zero, map_zero, add_zero]

end IsModificationBox

end Canon.ColouredTriple

end
