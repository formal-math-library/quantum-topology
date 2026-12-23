/-
Beyond genus one two curves which cross once leave room for a third.
-/
import Canon.Bridge.Proofs.Manifold.SmoothOrientation
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Comparison.CurveChain
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Comparison.CutExistence
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Comparison.CutRank
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.CurveGlueing.OfGlueing
import Canon.Lemmas.Port.Manifold.Surface.Twists.Dual
import Canon.Lemmas.Port.Manifold.Surface.Twists.Sides
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.Duals.Crossings

/-!
# A curve beside two which cross once

On a connected marked surface whose first cohomology has rank more than two, two cuts along curves
which cross once are both disjoint from a third cut with connected cut surface.  A curve which
does not separate the surface cut along the first one pulls back to one beside the first with
connected common complement, so beside a curve crossing the first once; the curves crossing the
first once are carried to one another keeping it, which moves the pulled curve off both.

## Main results

* `FarTopology.ConformalBlocks.hasRankLE_one_of_source`: a cut of rank zero comes from a surface
  of rank at most two.
* `FarTopology.ConformalBlocks.exists_simpleClosedCurve_disjoint`: a curve beside the curve of a
  cut, with connected common complement.
* `FarTopology.ConformalBlocks.exists_disjoint_of_crossesOnce`: the third cut.
-/

open AlgebraicTopology Set Function Filter Topology Manifold Module
open BordismB BordismB.MarkedSurface
open scoped Manifold ContDiff

noncomputable section

namespace FarTopology.ConformalBlocks

/-- The plane. -/
private abbrev E₂ : Type := EuclideanSpace ℝ (Fin 2)

variable {Y : MarkedSurface}

/-- Curves which cross once are transverse, with one common point. -/
theorem meetsOnce_of_crossesOnce {a b : Canon.SimpleClosedCurve (𝓡 2) Y.surface.carrier}
    (h : CrossesOnce a.range b.range) : a.MeetsOnce b := by
  obtain ⟨φ, h0, hinj, hd, ha, hb⟩ := h
  refine ⟨fun s t hst => ?_, h0 ▸ ncard_singleton _⟩
  have hs : a s = φ 0 := h0.subset ⟨⟨s, rfl⟩, t, hst.symm⟩
  obtain ⟨Φ, hΦ0, hΦ⟩ := hd 0
  have ht0 : φ 0 ∈ Φ.target := hΦ hΦ0 ▸ Φ.map_source hΦ0
  have hψ : ∀ y ∈ Φ.target, φ (Φ.symm y) = y := fun y hy =>
    (hΦ (Φ.toPartialEquiv.map_target hy)).trans (Φ.toPartialEquiv.right_inv hy)
  have hψd : MDifferentiableAt (𝓡 2) (𝓡 2) Φ.symm (φ 0) :=
    (Φ.contMDiffOn_invFun.contMDiffAt (Φ.open_target.mem_nhds ht0)).mdifferentiableAt (by simp)
  let L : E₂ →L[ℝ] E₂ := mfderiv (𝓡 2) (𝓡 2) Φ.symm (φ 0)
  have hLinj : Injective L := fun (u v : E₂) huv => by
    have hφd : MDifferentiableAt (𝓡 2) (𝓡 2) φ (Φ.symm (φ 0)) :=
      (hd _).contMDiffAt.mdifferentiableAt (by simp)
    have hcomp := mfderiv_comp (φ 0) hφd hψd
    have hid : φ ∘ Φ.symm =ᶠ[𝓝 (φ 0)] id :=
      eventually_of_mem (Φ.open_target.mem_nhds ht0) hψ
    rw [hid.mfderiv_eq, mfderiv_id] at hcomp
    exact (DFunLike.congr_fun hcomp u).trans ((congrArg _ huv).trans
      (DFunLike.congr_fun hcomp v).symm)
  -- the velocity of a curve which runs along an axis
  have key : ∀ (c : Canon.SimpleClosedCurve (𝓡 2) Y.surface.carrier) (r : ℝ) (i : Fin 2),
      c r = φ 0 → φ ⁻¹' c.range = {v | v i = 0} →
      L (c.velocity r) i = 0 ∧ L (c.velocity r) ≠ 0 := fun c r i hr hc => by
    refine ⟨?_, fun h => c.immersion r (hLinj (h.trans (map_zero _).symm))⟩
    have hcd : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 2) c.toFun r :=
      c.contMDiff_toFun.mdifferentiableAt (by simp)
    have hψc : MDifferentiableAt (𝓡 2) (𝓡 2) Φ.symm (c.toFun r) := hr.symm ▸ hψd
    have hev : ∀ᶠ u in 𝓝 r, (Φ.symm (c u)) i = 0 := by
      filter_upwards [c.contMDiff_toFun.continuous.continuousAt.preimage_mem_nhds
        (Φ.open_target.mem_nhds (show c.toFun r ∈ Φ.target from hr.symm ▸ ht0))] with u hu
      exact (Set.ext_iff.1 hc _).1 ⟨u, (hψ _ hu).symm⟩
    have h1 : HasDerivAt (fun u => Φ.symm (c u)) (L (c.velocity r)) r := by
      have h2 : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 2) (fun u => Φ.symm (c u)) r := hψc.comp r hcd
      have h3 := (mdifferentiableAt_iff_differentiableAt.1 h2).hasDerivAt
      have h4 : deriv (fun u => Φ.symm (c u)) r = L (c.velocity r) := by
        rw [← fderiv_apply_one_eq_deriv, ← mfderiv_eq_fderiv,
          show (fun u => Φ.symm (c u)) = Φ.symm ∘ c.toFun from rfl, mfderiv_comp r hψc hcd]
        show mfderiv (𝓡 2) (𝓡 2) Φ.symm (c.toFun r) _ = mfderiv (𝓡 2) (𝓡 2) Φ.symm (φ 0) _
        rw [hr]
        rfl
      exact h4 ▸ h3
    let π : E₂ →L[ℝ] ℝ := EuclideanSpace.proj i
    have h2 : HasDerivAt (fun u => π (Φ.symm (c u))) 0 r :=
      (hasDerivAt_const r (0 : ℝ)).congr_of_eventuallyEq hev
    exact (π.hasFDerivAt.comp_hasDerivAt r h1).unique h2
  obtain ⟨hu, hu0⟩ := key a s 1 hs ha
  obtain ⟨hw, hw0⟩ := key b t 0 (hst.symm.trans hs) hb
  set u : E₂ := L (a.velocity s)
  set w : E₂ := L (b.velocity t)
  have hu' : u 0 ≠ 0 := fun h => hu0 (by ext i; fin_cases i; exacts [h, hu])
  have hw' : w 1 ≠ 0 := fun h => hw0 (by ext i; fin_cases i; exacts [hw, h])
  refine eq_top_iff.2 fun v _ => Submodule.mem_span_pair.2
    ⟨(L v : E₂) 0 / u 0, (L v : E₂) 1 / w 1, hLinj ?_⟩
  rw [map_add, map_smul, map_smul]
  show ((L v : E₂) 0 / u 0) • u + ((L v : E₂) 1 / w 1) • w = (L v : E₂)
  ext i
  fin_cases i <;> simp [hu, hw, hu', hw']

/-- A curve of the cut surface off the marked points pulls back to a curve off the curve of the
cut. -/
theorem exists_simpleClosedCurve_preimage (D : SurfaceCut Y)
    {f : Y.surface.carrier → D.source.surface.carrier}
    (hd : ∀ y ∉ D.curve, IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ f y) (hinj : InjOn f D.curveᶜ)
    (hsub : (D.source.points : Set D.source.surface.carrier)ᶜ ⊆ f '' D.curveᶜ)
    (e : Port.SimpleClosedCurve (𝓡 2) D.source.surface.carrier)
    (he : e.range ⊆ (D.source.points : Set D.source.surface.carrier)ᶜ) :
    ∃ c : Port.SimpleClosedCurve (𝓡 2) Y.surface.carrier, c.range = f ⁻¹' e.range \ D.curve := by
  choose c hc hce using fun t => hsub (he ⟨t, rfl⟩)
  have hW : IsOpen D.curveᶜ := by
    obtain ⟨γ, hγ, -⟩ := D.exists_simpleClosedCurve
    exact hγ ▸ γ.isCompact_range.isClosed.isOpen_compl
  have hsmooth : ContMDiff 𝓘(ℝ, ℝ) (𝓡 2) ∞ c := fun t => by
    obtain ⟨Φ, htΦ, hΦ⟩ := hd _ (hc t)
    have hVo : IsOpen (Φ.source ∩ D.curveᶜ) := Φ.open_source.inter hW
    have hV : IsOpen (Φ '' (Φ.source ∩ D.curveᶜ)) :=
      Φ.toOpenPartialHomeomorph.isOpen_image_of_subset_source hVo inter_subset_left
    have hmem : e t ∈ Φ '' (Φ.source ∩ D.curveᶜ) :=
      ⟨c t, ⟨htΦ, hc t⟩, (hΦ htΦ).symm.trans (hce t)⟩
    have hev : c =ᶠ[𝓝 t] Φ.symm ∘ e.toFun :=
      eventually_of_mem (e.contMDiff_toFun.continuous.continuousAt.preimage_mem_nhds
        (hV.mem_nhds hmem)) fun u ⟨y, hy, hye⟩ => by
        rw [comp_apply, ← hye, show Φ.symm (Φ y) = y from Φ.toPartialEquiv.left_inv hy.1]
        exact hinj (hc u) hy.2 ((hce u).trans (hye.symm.trans (hΦ hy.1).symm))
    refine ContMDiffAt.congr_of_eventuallyEq ?_ hev
    exact (Φ.contMDiffOn_invFun.contMDiffAt (Φ.open_target.mem_nhds
      (show e.toFun t ∈ Φ.target by
        obtain ⟨y, hy, hye⟩ := hmem
        exact hye ▸ Φ.map_source hy.1))).comp t e.contMDiff_toFun.contMDiffAt
  refine ⟨⟨c, hsmooth,
    fun t => hinj (hc _) (hc _) ((hce _).trans ((e.periodic t).trans (hce t).symm)),
    fun s t h => e.injective_mod s t (by rw [← hce, h, hce]), fun t h0 => e.immersion t ?_⟩, ?_⟩
  · rw [show e.toFun = f ∘ c from funext fun u => (hce u).symm,
      mfderiv_comp t ((hd _ (hc t)).contMDiffAt.mdifferentiableAt (by simp))
        ((hsmooth t).mdifferentiableAt (by simp))]
    exact (congrArg (mfderiv (𝓡 2) (𝓡 2) f (c t)) h0).trans (map_zero _)
  · refine Subset.antisymm (range_subset_iff.2 fun t => ⟨⟨t, (hce t).symm⟩, hc t⟩) ?_
    rintro y ⟨⟨t, ht⟩, hy⟩
    exact ⟨t, hinj (hc t) hy ((hce t).trans ht)⟩

/-- **A surface which a cut turns into a connected one of rank zero has rank at most two**: the
classes of value zero on the circle of the cut are isotropic, so the cup pairing with one class
embeds them in the integers. -/
theorem hasRankLE_one_of_source (D : SurfaceCut Y) [ConnectedSpace D.source.surface.carrier]
    (h : HasRankLE 0 D.source) : HasRankLE 1 Y := by
  refine (hasRankLE_iff D.diffeo 1).2 fun x => ?_
  set M := D.target.surface
  set A := D.source.surface
  have := finite_singularCohomologyB_one_of_compactSpace (𝓡 2) M.carrier
  have := isTorsionFree_singularCohomologyB_one M.carrier
  have := finite_singularCohomologyB_one_of_compactSpace (𝓡 2) A.carrier
  have := isTorsionFree_singularCohomologyB_one A.carrier
  have hA : ∀ a : singularCohomologyB ℤ A.carrier ℤ 1, a = 0 := fun a => by
    have h0 := h (D.fst : A.carrier)
    rw [componentClasses_eq_top_of_connected, finrank_top] at h0
    have : Subsingleton (singularCohomologyB ℤ A.carrier ℤ 1) :=
      Module.finrank_zero_iff.1 (Nat.le_zero.1 h0)
    exact Subsingleton.elim _ _
  obtain ⟨φ, i, ε, hc, hφ, hinj, -, -, -, hi₁, hi₂, -⟩ :=
    CurveGlueing.exists_isCutAlong_of_glueing D.glueing isOpen_univ (subset_univ _) isOpen_univ
      trivial trivial one_lt_two
  have hk : Continuous fun y => pinchMap (i true 0) (i false 0) (D.glueing.collapse y) := by
    rw [hi₁, hi₂]
    exact D.glueing.continuous_pinch
  obtain ⟨ψ, hψ⟩ := hc.exists_linearMap_eq_zero_iff one_lt_two hφ hinj hk
  have hS : ∀ v ∈ Metric.sphere (0 : E₂) 1, (2 : ℝ)⁻¹ < ‖v‖ ∧ ‖v‖ < 2 := fun v hv => by
    rw [mem_sphere_zero_iff_norm.1 hv]
    norm_num
  have hφc : ContinuousOn φ (Metric.sphere 0 1) := fun v hv =>
    ((hφ ⟨v, hS v hv⟩).contMDiffAt.continuousAt).continuousWithinAt
  obtain ⟨β, hβ⟩ := CurveGlueing.exists_isCupPairing_one ℤ A
  obtain ⟨β', hβ'⟩ := CurveGlueing.exists_isCupPairing_one ℤ M
  -- the classes of value zero on the circle are isotropic
  have hiso : ∀ a b, ψ a = 0 → ψ b = 0 → β' a b = 0 := fun a b ha hb => by
    obtain ⟨a', rfl⟩ := (hψ a).1 ha
    obtain ⟨b', rfl⟩ := (hψ b).1 hb
    rw [hc.apply_map_pinch hφc hk hβ hβ',
      hA (singularCohomologyB.map ℤ ℤ 1 (pinchMap (i true 0) (i false 0)) a'), map_zero,
      LinearMap.zero_apply]
  have : ConnectedSpace M.carrier := connectedSpace_of_glueing D.glueing
  rw [componentClasses_eq_top_of_connected, finrank_top]
  have hsum := Submodule.finrank_quotient_add_finrank (LinearMap.ker ψ)
  have hquot : finrank ℤ (singularCohomologyB ℤ M.carrier ℤ 1 ⧸ LinearMap.ker ψ) ≤ 1 := by
    rw [ψ.quotKerEquivRange.finrank_eq]
    exact (Submodule.finrank_le _).trans (finrank_self ℤ).le
  suffices hker : finrank ℤ (LinearMap.ker ψ) ≤ 1 from
    hsum.symm.le.trans (le_trans (Nat.add_le_add hquot hker) le_rfl)
  by_cases h0 : ∀ z, ψ z = 0
  · have hz : ∀ a : singularCohomologyB ℤ M.carrier ℤ 1, a = 0 := fun a =>
      CurveGlueing.eq_zero_of_forall_apply_eq_zero hβ' fun b => hiso a b (h0 a) (h0 b)
    have : Subsingleton (LinearMap.ker ψ) := ⟨fun a b => Subtype.ext ((hz _).trans (hz _).symm)⟩
    rw [finrank_zero_of_subsingleton]
    exact zero_le_one
  obtain ⟨z, hz⟩ := not_forall.1 h0
  refine (LinearMap.finrank_le_finrank_of_injective
    (f := (β'.flip z).comp (LinearMap.ker ψ).subtype) ?_).trans (finrank_self ℤ).le
  refine (injective_iff_map_eq_zero _).2 fun a ha => Subtype.ext ?_
  refine CurveGlueing.eq_zero_of_forall_apply_eq_zero hβ' fun b => ?_
  have hab := hiso a (ψ z • b - ψ b • z) a.2 (by rw [map_sub, map_smul, map_smul, smul_eq_mul,
    smul_eq_mul, mul_comm, sub_self])
  rw [map_sub, map_smul, map_smul, show β' a.1 z = 0 from ha, smul_zero, sub_zero,
    smul_eq_mul] at hab
  exact (mul_eq_zero.1 hab).resolve_left hz

/-- **Beside a non-separating curve there is a second one** with connected common complement, when
the rank is more than two. -/
theorem exists_simpleClosedCurve_disjoint (D : SurfaceCut Y)
    [ConnectedSpace D.source.surface.carrier] (hY : ¬ HasRankLE 1 Y) :
    ∃ c : Port.SimpleClosedCurve (𝓡 2) Y.surface.carrier,
      c.range ⊆ (Y.points : Set Y.surface.carrier)ᶜ ∧ Disjoint D.curve c.range ∧
      IsPreconnected ((Y.points : Set Y.surface.carrier)ᶜ \ (D.curve ∪ c.range)) := by
  obtain ⟨E, hE⟩ := exists_surfaceCut fun h => hY (hasRankLE_one_of_source D h)
  obtain ⟨e, heE, he⟩ := E.exists_simpleClosedCurve
  obtain ⟨f, hd, hinj, hsub, hmem⟩ := D.exists_collapse
  obtain ⟨c, hc⟩ := exists_simpleClosedCurve_preimage D hd hinj hsub e he
  refine ⟨c, hc ▸ fun y hy hyp => he hy.1 ((hmem y hy.2).2 hyp),
    hc ▸ disjoint_right.2 fun y hy => hy.2, ?_⟩
  have h := (D.isPreconnected_preimage_iff hd hinj hsub
    (A := (D.source.points : Set D.source.surface.carrier)ᶜ \ e.range) sdiff_subset).2
    (heE ▸ E.connectedSpace_source_iff.1 hE)
  refine (congrArg IsPreconnected (Set.ext fun y => ?_)).mp h
  rw [hc]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    exact ⟨fun hy => h1 ((hmem y h3).2 hy), fun hy => hy.elim h3 fun hy' => h2 hy'.1⟩
  · rintro ⟨h1, h2⟩
    have h3 : y ∉ D.curve := fun hy => h2 (.inl hy)
    exact ⟨⟨fun hy => h1 ((hmem y h3).1 hy), fun hy => h2 (.inr ⟨hy, h3⟩)⟩, h3⟩

variable [ConnectedSpace Y.surface.carrier]

/-- **Beyond genus one a crossing is avoided by a third curve.** -/
theorem exists_disjoint_of_crossesOnce (D D' : SurfaceCut Y)
    (h : CrossesOnce D.curve D'.curve) (hY : ¬ HasRankLE 1 Y) :
    ∃ D'' : SurfaceCut Y, ConnectedSpace D''.source.surface.carrier ∧
      Disjoint D.curve D''.curve ∧ Disjoint D'.curve D''.curve := by
  let U : Set Y.surface.carrier := (Y.points : Set Y.surface.carrier)ᶜ
  have hU : IsOpen U := Y.points.finite_toSet.isClosed.isOpen_compl
  let o := Y.surface.orientation.toPort
  let other : Port.SimpleClosedCurve (𝓡 2) Y.surface.carrier →
      Canon.SimpleClosedCurve (𝓡 2) Y.surface.carrier := fun γ =>
    ⟨γ.toFun, γ.contMDiff_toFun, γ.periodic, γ.injective_mod, γ.immersion⟩
  obtain ⟨a, haD, haU⟩ := D.exists_simpleClosedCurve
  obtain ⟨b, hbD, hbU⟩ := D'.exists_simpleClosedCurve
  have hba : (other b).MeetsOnce (other a) := by
    obtain ⟨ht, h1⟩ := meetsOnce_of_crossesOnce (a := other a) (b := other b)
      (show CrossesOnce a.range b.range by rw [haD, hbD]; exact h)
    exact ⟨fun s t hst => by rw [pair_comm]; exact ht t s hst.symm, by rwa [inter_comm]⟩
  have hD : ConnectedSpace D.source.surface.carrier := D.connectedSpace_source_iff.2 (haD ▸
    Port.isPreconnected_diff_of_odd o hU
      (connectedSpace_iff_isPreconnected_compl.1 inferInstance) haU hbU
      (fun s t hst => (pair_comm _ _).symm ▸ hba.1 t s hst.symm)
      (by rw [inter_comm, show (b.range ∩ a.range).ncard = 1 from hba.2]; exact odd_one))
  obtain ⟨c, hcU, hac, hc⟩ := exists_simpleClosedCurve_disjoint D hY
  rw [← haD] at hac hc
  obtain ⟨d, hdU, hdt, hd1⟩ := Port.exists_dual o (hU.sdiff c.isCompact_range.isClosed)
    (fun x hx => ⟨haU hx, disjoint_left.1 hac hx⟩) (by rwa [sdiff_sdiff, union_comm])
  have hda : (other d).MeetsOnce (other a) :=
    ⟨fun s t hst => by rw [pair_comm]; exact hdt t s hst.symm,
      show (d.range ∩ a.range).ncard = 1 by rwa [inter_comm]⟩
  obtain ⟨u, hu, g, hg, hga, hgb⟩ := Canon.CarriedKeeping.of_meetsOnce
    Y.surface.orientation.toOther hU (show (other a).range ⊆ U from haU)
    (show (other d).range ⊆ U from fun x hx => (hdU hx).1) (show (other b).range ⊆ U from hbU)
    hda hba
  obtain ⟨hufix, hua⟩ := Canon.toDiffeomorph_keeps hu
  obtain ⟨k, rfl⟩ := hg.exists_diffeomorph
  set T := (Canon.TwistWord.toDiffeomorph u).trans k
  have hTim : ∀ S : Set Y.surface.carrier,
      T '' S = k '' (Canon.TwistWord.toDiffeomorph u '' S) := fun S =>
      (image_image k (Canon.TwistWord.toDiffeomorph u) S).symm
  have hTfix : ∀ x ∉ U, T x = x := fun x hx => by
    show k (Canon.TwistWord.toDiffeomorph u x) = x
    rw [show Canon.TwistWord.toDiffeomorph u x = x from hufix hx]
    exact hg.apply_of_notMem hx
  have hTU : T '' U = U := by
    have hUc : T '' Uᶜ = Uᶜ := (image_congr hTfix).trans (image_id' _)
    exact compl_compl U ▸ (image_compl_eq T.bijective).trans (congrArg (·ᶜ) hUc)
  have hTa : T '' a.range = a.range := by
    rw [hTim]
    exact (congrArg _ hua).trans hga
  have hTd : T '' d.range = b.range := (hTim _).trans hgb
  let c' : Port.SimpleClosedCurve (𝓡 2) Y.surface.carrier :=
    ⟨fun t => T (c t), T.contMDiff.comp c.contMDiff_toFun, fun t => congrArg T (c.periodic t),
      fun s t hst => c.injective_mod s t (T.injective hst), fun t h0 => c.immersion t <| by
        rw [show (fun s => T (c s)) = ⇑T ∘ c.toFun from rfl,
          mfderiv_comp t (T.mdifferentiable (by simp) _)
            (c.contMDiff_toFun.mdifferentiableAt (by simp))] at h0
        exact (T.mfderivToContinuousLinearEquiv (by simp) (c t)).injective
          (h0.trans (map_zero _).symm)⟩
  have hc' : c'.range = T '' c.range := range_comp T c.toFun
  obtain ⟨D'', hD''⟩ := exists_surfaceCut_curve_eq (γ := c')
    (show c'.range ⊆ U by rw [hc', ← hTU]; exact image_mono hcU)
  refine ⟨D'', D''.connectedSpace_source_iff.2 ?_, ?_, ?_⟩
  · show IsPreconnected (U \ D''.curve)
    rw [hD'', hc', ← hTU]
    refine (congrArg IsPreconnected (image_sdiff (f := ⇑T) T.injective U c.range)).mp ?_
    refine IsPreconnected.image ?_ _ T.contMDiff.continuous.continuousOn
    -- the common complement is dense in the complement of the second curve
    obtain ⟨β, hβ, hβ0, -⟩ := Port.exists_annularBand_subset o hU haU
    refine hc.subset_closure (sdiff_subset_sdiff_right subset_union_right) fun x hx => ?_
    by_cases hxa : x ∈ a.range
    · obtain ⟨t, ht⟩ := hβ0.symm ▸ hxa
      have hlim : Tendsto (fun r : ℝ => β (t, r)) (𝓝[≠] 0) (𝓝 x) := by
        rw [← ht]
        exact ((hβ.contMDiff.continuous.comp
          (continuous_const.prodMk continuous_id)).tendsto 0).mono_left nhdsWithin_le_nhds
      refine mem_closure_of_tendsto hlim ?_
      filter_upwards [self_mem_nhdsWithin,
        hlim.eventually ((hU.sdiff c.isCompact_range.isClosed).mem_nhds hx)] with r hr hrx
      refine ⟨hrx.1, fun hrac => hrac.elim (fun hra => ?_) hrx.2⟩
      exact disjoint_left.1 (hβ.disjoint_parallel hr)
        (show β (t, r) ∈ (hβ.parallel r).range from ⟨t, rfl⟩) (hβ0.symm ▸ hra)
    · exact subset_closure ⟨hx.1, fun h => h.elim hxa hx.2⟩
  · rw [hD'', hc', ← haD, ← hTa]
    exact disjoint_image_of_injective T.injective hac
  · rw [hD'', hc', ← hbD, ← hTd]
    exact disjoint_image_of_injective T.injective (disjoint_left.2 fun x hx => (hdU hx).2)

end FarTopology.ConformalBlocks

end
