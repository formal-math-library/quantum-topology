/-
The twists along two curves which cross once.
-/
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Comparison.IsotopyChain
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Comparison.RankZero
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Comparison.SideTwists
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Comparison.SphereComparison
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Comparison.SupportDescent
import Canon.TopologicalTheories.ConformalBlocks.AndersenUeno.Proofs.Comparison.TorusJoin
import Canon.Lemmas.Port.Manifold.Surface.Twists.OnePoint

/-!
# The twists along two curves which cross once

On a connected surface of genus one, let two cuts into spheres have curves which cross once.  The
twists along the two curves, each pushed off its curve to one side, are glued from the cut
surfaces, the second from a turn of a disc round the first new point, and their word carries the
first curve to one isotopic to the second.

## Main results

* `FarTopology.ConformalBlocks.exists_disc`: a marked sphere as a disc glued to a sphere.
* `FarTopology.ConformalBlocks.exists_side_into`: the side of a curve going to the first point.
* `FarTopology.ConformalBlocks.exists_twistFrame`: the twists.
-/

open Set Function Filter Topology AlgebraicTopology Module
open BordismB BordismB.MarkedSurface
open Port (IsAnnularBand IsIsotopicToIdIn)
open scoped Manifold ContDiff

noncomputable section

namespace FarTopology.ConformalBlocks

/-- A connected surface of rank zero has no first cohomology. -/
theorem subsingleton_cohomology_of_hasRankLE {S : MarkedSurface}
    [ConnectedSpace S.surface.carrier] (hS : HasRankLE 0 S) :
    Subsingleton (singularCohomologyB ℤ S.surface.carrier ℤ 1) := by
  obtain ⟨x⟩ : Nonempty S.surface.carrier := inferInstance
  have := finite_singularCohomologyB_one_of_compactSpace (𝓡 2) S.surface.carrier
  have := isTorsionFree_singularCohomologyB_one S.surface.carrier
  have h0 := hS x
  rw [componentClasses_eq_top_of_connected, finrank_top] at h0
  exact Module.finrank_zero_iff.1 (Nat.le_zero.1 h0)

/-- **A marked sphere is a disc round one of its points glued to a sphere.** -/
theorem exists_disc {S : MarkedSurface} [ConnectedSpace S.surface.carrier] (hS : HasRankLE 0 S)
    (x : S.points) :
    ∃ (rest : MarkedSurface) (restPoint : rest.points)
      (c : Module.RaySpace (TangentSpace (𝓡 2)
          (rest.sumInl (standardSphere 2) restPoint :
            (rest.union (standardSphere 2)).surface.carrier)) →
        Module.RaySpace (TangentSpace (𝓡 2)
          (rest.sumInr (standardSphere 2) (standardNumbering 2 0) :
            (rest.union (standardSphere 2)).surface.carrier)))
      (G : (rest.union (standardSphere 2)).Glueing (rest.sumInl (standardSphere 2) restPoint)
        (rest.sumInr (standardSphere 2) (standardNumbering 2 0)) c S),
      G.collapse x = Sum.inr (standardPoint 2 1) := by
  classical
  obtain ⟨m, hm⟩ : ∃ m, Fintype.card S.points = m + 1 :=
    ⟨_, (Nat.succ_pred_eq_of_pos (Fintype.card_pos_iff.2 ⟨x⟩)).symm⟩
  let e₀ : Fin (m + 1) ≃ S.points := (Fintype.equivFinOfCardEq hm).symm
  let e : Fin (m + 1) ≃ S.points :=
    e₀.trans (_root_.Equiv.swap (e₀ (Fin.natAdd m (0 : Fin 1))) x)
  obtain ⟨f, hf⟩ := exists_markedDiffeo_standardSphere hS (m + 1) e
  obtain ⟨c, hc⟩ := StandardSpheres.exists_isGlueingMap_pair (standardPoints (m + 1))
    (standardPoints (1 + 1)) (standardRay (m + 1)) (standardRay (1 + 1))
    (standardNumbering (m + 1) 0) (standardNumbering (1 + 1) 0)
  obtain ⟨G, -, hG⟩ :=
    StandardSpheres.exists_glueing_standardSphere_concat (m := m) (n := 1) 0 0 c hc
  have := subsingleton_cohomology_of_hasRankLE hS
  obtain ⟨G', hG'⟩ := StandardSpheres.exists_glueing_of_markedDiffeo G (symmDiffeo f)
  refine ⟨standardSphere (m + 1), standardNumbering (m + 1) 0, c, G', ?_⟩
  have hx : (x : S.surface.carrier) =
      (symmDiffeo f).1 (standardPoint (m + 1) (Fin.natAdd m 0)) := by
    show (x : S.surface.carrier) = f.1.symm _
    rw [show standardPoint (m + 1) (Fin.natAdd m 0) = f.1 (e (Fin.natAdd m 0)) from (hf _).symm,
      f.1.symm_apply_apply]
    simp [e]
  rw [hx]
  exact (hG' _).trans ((hG 0).trans rfl)

/-- **One side of the core of a band goes near the first point**: for a band about the curve of a
cut there is one with the same twists and a strip on its positive side which collapses into a
given neighbourhood of the first new point. -/
theorem exists_side_into {Y : MarkedSurface} (B : SurfaceCut Y) {β : ℝ × ℝ → Y.surface.carrier}
    (hβ : IsAnnularBand (𝓡 2) β) (hcore : (range fun x => β (x, 0)) = B.curve)
    {O : Set B.source.surface.carrier} (hO : IsOpen O)
    (hfst : (B.fst : B.source.surface.carrier) ∈ O) :
    ∃ (β' : ℝ × ℝ → Y.surface.carrier) (r : ℝ), 0 < r ∧ IsAnnularBand (𝓡 2) β' ∧
      range β' = range β ∧ (∀ n, Port.Band.twist β' n = Port.Band.twist β n) ∧
      ∀ x, ∀ s ∈ Ioo 0 r, B.diffeo.1 (β' (x, s)) ∉ range B.glueing.seam ∧
        B.glueing.collapse (B.diffeo.1 (β' (x, s))) ∈ O := by
  obtain ⟨O₁, O₂, hO₁, hO₂, h₁, h₂, hdisj⟩ := t2_separation
    fun e : (B.fst : B.source.surface.carrier) = B.snd =>
      B.glueing.isGlueingMap.1 (Subtype.ext e)
  set G := B.glueing
  have hcore' : ∀ y, y ∈ B.curve ↔ B.diffeo.1 y ∈ range G.seam := fun y => by
    refine ⟨fun ⟨u, hu, h⟩ => ?_, fun h => ⟨_, h, B.diffeo.1.symm_apply_apply y⟩⟩
    rw [← h, B.diffeo.1.apply_symm_apply]
    exact hu
  -- the points near the curve
  set W : Set Y.surface.carrier :=
    {y | B.diffeo.1 y ∈ range G.seam ∨ G.collapse (B.diffeo.1 y) ∈ O ∩ O₁ ∪ O₂}
  have hWc : ∀ x, β (x, 0) ∈ interior W := fun x => mem_interior_iff_mem_nhds.2 <|
    B.diffeo.1.continuous.continuousAt.eventually
      (eventually_collapse_mem G (hO.inter hO₁) hO₂ ⟨hfst, h₁⟩ h₂
        ((hcore' _).1 (hcore ▸ mem_range_self x))).1
  obtain ⟨r, hr, hrW⟩ := hβ.exists_pos_forall_strip_mem isOpen_interior hWc
  -- a strip on one side collapses into one of the two sets
  have hoff : ∀ x s, s ≠ 0 → B.diffeo.1 (β (x, s)) ∉ range G.seam := fun x s hs h => by
    obtain ⟨x', hx'⟩ := hcore.ge ((hcore' _).2 h)
    exact hs (hβ.injective_mod _ _ hx').1.symm
  have hone : ∀ I : Set ℝ, IsPreconnected I → I ⊆ Icc (-r) r → (0 : ℝ) ∉ I →
      ∀ x₀, ∀ s₀ ∈ I, G.collapse (B.diffeo.1 (β (x₀, s₀))) ∈ O ∩ O₁ →
        ∀ x, ∀ s ∈ I, G.collapse (B.diffeo.1 (β (x, s))) ∈ O ∩ O₁ := by
    intro I hI hIr hI0 x₀ s₀ hs₀ hmem x s hs
    have hne : ∀ {t}, t ∈ I → t ≠ 0 := fun ht h => hI0 (h ▸ ht)
    have hpre : IsPreconnected ((fun q => G.collapse (B.diffeo.1 (β q))) '' (univ ×ˢ I)) :=
      (isPreconnected_univ.prod hI).image _ (G.contMDiffOn_collapse.continuousOn.comp
        (B.diffeo.1.continuous.comp hβ.contMDiff.continuous).continuousOn
        fun q hq => hoff q.1 q.2 (hne hq.2))
    refine hpre.subset_left_of_subset_union (hO.inter hO₁) hO₂
      (hdisj.mono_left inter_subset_right) ?_
      ⟨G.collapse (B.diffeo.1 (β (x₀, s₀))), mem_image_of_mem
        (fun q => G.collapse (B.diffeo.1 (β q))) (mk_mem_prod (mem_univ x₀) hs₀), hmem⟩
      (mem_image_of_mem (fun q => G.collapse (B.diffeo.1 (β q))) (mk_mem_prod (mem_univ x) hs) :
        G.collapse (B.diffeo.1 (β (x, s))) ∈ _)
    rintro _ ⟨q, ⟨-, hq⟩, rfl⟩
    exact (interior_subset (hrW q.1 q.2 (abs_le.2 (hIr hq)))).resolve_left (hoff _ _ (hne hq))
  -- some point of the strip goes near the first point
  obtain ⟨q, hq, hqO⟩ : ∃ q : ℝ × ℝ, |q.2| < r ∧ G.collapse (B.diffeo.1 (β q)) ∈ O ∩ O₁ ∧
      q.2 ≠ 0 := by
    obtain ⟨-, hfreq⟩ := eventually_collapse_mem G (hO.inter hO₁) hO₂ ⟨hfst, h₁⟩ h₂
      ((hcore' _).1 (hcore ▸ mem_range_self (0 : ℝ)))
    have himg : (B.diffeo.1 '' (β '' {q | |q.2| < r})) ∈ 𝓝 (B.diffeo.1 (β (0, 0))) :=
      (B.diffeo.1.toHomeomorph.isOpenMap _ (Port.Band.isOpenMap_band hβ _
        (isOpen_lt continuous_snd.abs continuous_const))).mem_nhds
        ⟨_, ⟨(0, 0), by simpa using hr, rfl⟩, rfl⟩
    obtain ⟨z, ⟨hzs, hzO⟩, _, ⟨q, hq, rfl⟩, rfl⟩ := (hfreq.and_eventually himg).exists
    exact ⟨q, hq, hzO, fun h => hzs ((hcore' _).1 (hcore ▸ ⟨q.1, by rw [← h]⟩))⟩
  rcases lt_or_gt_of_ne hqO.2 with hneg | hpos
  · refine ⟨fun p => β (-p), r, hr, isAnnularBand_comp_neg hβ,
      (_root_.Equiv.neg (ℝ × ℝ)).surjective.range_comp β, fun n => twist_comp_neg hβ n,
      fun x s hs => ⟨hoff _ _ (neg_ne_zero.2 hs.1.ne'),
        (hone (Ioo (-r) 0) isPreconnected_Ioo (fun t ht => ⟨ht.1.le, by linarith [ht.2]⟩)
          (fun h => h.2.ne rfl) q.1 q.2 ⟨(abs_lt.1 hq).1, hneg⟩ hqO.1 (-x) (-s)
          ⟨by linarith [hs.2], by linarith [hs.1]⟩).1⟩⟩
  · exact ⟨β, r, hr, hβ, rfl, fun _ => rfl, fun x s hs => ⟨hoff _ _ hs.1.ne',
      (hone (Ioo 0 r) isPreconnected_Ioo (fun t ht => ⟨by linarith [ht.1], ht.2.le⟩)
        (fun h => h.1.ne rfl) q.1 q.2 ⟨hpos, (abs_lt.1 hq).2⟩ hqO.1 x s hs).1⟩⟩

/-- A twist along a band off a curve and the marked points, as a mapping class of the surface
glued along the curve, with a compact support off the seam and the marked points. -/
theorem exists_supported_twist {Y : MarkedSurface} [ConnectedSpace Y.surface.carrier]
    (D : SurfaceCut Y) {f : ℝ × ℝ → Y.surface.carrier} (hf : IsAnnularBand (𝓡 2) f)
    (hfc : Disjoint (range f) D.curve)
    (hfp : range f ⊆ (Y.points : Set Y.surface.carrier)ᶜ) (n : ℤ) :
    ∃ (u : Morphism.MarkedDiffeo D.target D.target) (K : Set D.target.surface.carrier),
      IsCompact K ∧ Disjoint K (range D.glueing.seam) ∧
        Disjoint K (D.target.points : Set D.target.surface.carrier) ∧
        K ⊆ range (D.diffeo.1 ∘ f) ∧ (∀ x ∉ K, u.1 x = x) ∧
        (∀ y, (conjDiffeo D.diffeo u).1 y = Port.Band.twist f n y) ∧
        ∀ y, (conjDiffeo D.diffeo u).1.symm y = Port.Band.twist f (-n) y := by
  obtain ⟨T, hT, hT'⟩ := exists_twistDiffeo hf n
  set K₀ := f '' (Icc (0 : ℝ) 1 ×ˢ Icc (-(1 / 2) : ℝ) (1 / 2))
  have hK₀ : IsCompact K₀ :=
    (isCompact_Icc.prod isCompact_Icc).image hf.contMDiff.continuous
  have hfix : ∀ x ∉ K₀, T x = x := fun x hx => hT ▸ twist_eq_self_of_notMem hf n hx
  have hsub : K₀ ⊆ range f := image_subset_range _ _
  have hcur : D.diffeo.1.symm (D.glueing.seam (D.source.ray D.fst)) ∈ D.curve :=
    mem_image_of_mem _ (mem_range_self _)
  have hTM : Morphism.IsMarkedDiffeo Y Y T := isMarkedDiffeo_of_support T hK₀
    (disjoint_left.2 fun x hx => hfp (hsub hx))
    ⟨_, fun hx => disjoint_left.1 hfc (hsub hx) hcur⟩ hfix
  refine ⟨((symmDiffeo D.diffeo).trans ⟨T, hTM⟩).trans D.diffeo, D.diffeo.1 '' K₀,
    hK₀.image D.diffeo.1.continuous, disjoint_left.2 ?_, disjoint_left.2 ?_, ?_, ?_,
    fun y => ?_, fun y => ?_⟩
  · rintro _ ⟨x, hx, rfl⟩ hs
    exact disjoint_left.1 hfc (hsub hx) ⟨_, hs, D.diffeo.1.symm_apply_apply x⟩
  · rintro _ ⟨x, hx, rfl⟩ hs
    exact hfp (hsub hx) ((D.diffeo.2.apply_mem_points_iff x).1 hs)
  · rw [range_comp]
    exact image_mono hsub
  · intro x hx
    show D.diffeo.1 (T (D.diffeo.1.symm x)) = x
    rw [hfix _ fun h => hx ⟨_, h, D.diffeo.1.apply_symm_apply x⟩, D.diffeo.1.apply_symm_apply]
  · show D.diffeo.1.symm (D.diffeo.1 (T (D.diffeo.1.symm (D.diffeo.1 y)))) = _
    rw [D.diffeo.1.symm_apply_apply, D.diffeo.1.symm_apply_apply, hT]
  · show D.diffeo.1.symm (D.diffeo.1 (T.symm (D.diffeo.1.symm (D.diffeo.1 y)))) = _
    rw [D.diffeo.1.symm_apply_apply, D.diffeo.1.symm_apply_apply, hT']

/-- **The twists along two curves which cross once on a torus.** -/
theorem exists_twistFrame {Y : MarkedSurface} [ConnectedSpace Y.surface.carrier]
    (hY : HasRankLE 1 Y) (A B : SurfaceCut Y) (hB : HasRankLE 0 B.source)
    (h : CrossesOnce A.curve B.curve) : Nonempty (TwistFrame A B) := by
  obtain ⟨hAc, hBc⟩ := connectedSpace_source_of_crossesOnce A B h
  set U : Set Y.surface.carrier := (Y.points : Set Y.surface.carrier)ᶜ
  have hU : IsOpen U := Y.points.finite_toSet.isClosed.isOpen_compl
  let other : Port.SimpleClosedCurve (𝓡 2) Y.surface.carrier →
      Canon.SimpleClosedCurve (𝓡 2) Y.surface.carrier := fun γ =>
    ⟨γ.toFun, γ.contMDiff_toFun, γ.periodic, γ.injective_mod, γ.immersion⟩
  obtain ⟨a₀, ha₀, ha₀U⟩ := A.exists_simpleClosedCurve
  obtain ⟨b₀, hb₀, hb₀U⟩ := B.exists_simpleClosedCurve
  obtain ⟨ht₀, h1₀⟩ := meetsOnce_of_crossesOnce (a := other a₀) (b := other b₀)
    (show CrossesOnce a₀.range b₀.range by rw [ha₀, hb₀]; exact h)
  obtain ⟨a, b, hra, hrb, h0, ht, h1⟩ :=
    Port.exists_shift_crossing (a := a₀) (b := b₀) (fun s t hst => ht₀ s t hst) h1₀
  rw [ha₀] at hra
  rw [hb₀] at hrb
  obtain ⟨β, β', -, k, k', -, hβ, hβU, hβ0, -, hβ', hβU', hβ0', -, hk, hk', heq⟩ :=
    Port.exists_bands_twist_eq Y.surface.orientation.toPort hU
      (show a.range ⊆ U by rw [hra, ← ha₀]; exact ha₀U)
      (show b.range ⊆ U by rw [hrb, ← hb₀]; exact hb₀U) h0 ht h1
  have hcβ : (range fun x => β (x, 0)) = B.curve := (congrArg range (funext hβ0)).trans hrb
  have hcβ' : (range fun x => β' (x, 0)) = A.curve := (congrArg range (funext hβ0')).trans hra
  -- the twist along the first curve
  obtain ⟨fA, hfA, hfAs, hisoA⟩ := exists_sideBand hβ' hβU' 1 one_half_pos
  have hfAU : range fA ⊆ U := range_subset_iff.2 fun q => by
    obtain ⟨s, -, hq⟩ := hfAs q
    exact hq ▸ hβU' (mem_range_self _)
  have hfAc : Disjoint (range fA) A.curve := by
    rw [← hcβ', disjoint_left]
    rintro _ ⟨q, rfl⟩ ⟨x, hx⟩
    obtain ⟨s, hs, hq⟩ := hfAs q
    obtain ⟨hs0, -⟩ := hβ'.injective_mod _ _ (hx.trans hq)
    have := (abs_lt.1 hs).1
    simp only at hs0
    linarith
  obtain ⟨uA, KA, hKA, hKAs, hKAp, -, huA, hcA, hcA'⟩ :=
    exists_supported_twist A hfA hfAc hfAU 1
  obtain ⟨lA, -, hlAp, hglA⟩ :=
    exists_isGluedMorphism_of_support A.glueing uA hKA hKAs hKAp huA
  -- the disc round the first new point
  obtain ⟨rest, rp, cd, disc, hdisc⟩ := exists_disc hB B.fst
  have hop : IsOpen ((range disc.seam)ᶜ ∩ disc.collapse ⁻¹' range Sum.inr) :=
    disc.contMDiffOn_collapse.continuousOn.isOpen_inter_preimage
      disc.isClosed_range_seam.isOpen_compl isOpen_range_inr
  have hmem : (B.fst : B.source.surface.carrier) ∈
      (range disc.seam)ᶜ ∩ disc.collapse ⁻¹' range Sum.inr := by
    refine ⟨fun hs => ?_, ⟨_, hdisc.symm⟩⟩
    exact Sum.inr_ne_inl (hdisc.symm.trans ((disc.mem_range_seam_iff _).1 hs))
  -- the twist along the second curve
  obtain ⟨β₁, r, hr, hβ₁, hβ₁r, hβ₁t, hβ₁O⟩ := exists_side_into B hβ hcβ hop hmem
  obtain ⟨fB, hfB, hfBs, hisoB⟩ :=
    exists_sideBand hβ₁ (hβ₁r ▸ hβU) (r / 2) (show 0 < r / 4 by linarith)
  have hfBO : ∀ q, B.diffeo.1 (fB q) ∉ range B.glueing.seam ∧
      B.glueing.collapse (B.diffeo.1 (fB q)) ∈
        (range disc.seam)ᶜ ∩ disc.collapse ⁻¹' range Sum.inr := fun q => by
    obtain ⟨s, hs, hq⟩ := hfBs q
    rw [abs_lt] at hs
    exact hq ▸ hβ₁O q.1 s ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hfBU : range fB ⊆ U := range_subset_iff.2 fun q => by
    obtain ⟨s, -, hq⟩ := hfBs q
    exact hq ▸ hβU (hβ₁r ▸ mem_range_self _)
  have hfBc : Disjoint (range fB) B.curve := disjoint_left.2 fun y ⟨q, hq⟩ ⟨u, hu, hy⟩ => by
    refine (hfBO q).1 ?_
    rw [hq, ← hy, B.diffeo.1.apply_symm_apply]
    exact hu
  obtain ⟨uB, KB, hKB, hKBs, hKBp, hKBf, huB, hcB, hcB'⟩ :=
    exists_supported_twist B hfB hfBc hfBU (-1)
  obtain ⟨lB, hlB, -, hglB⟩ :=
    exists_isGluedMorphism_of_support B.glueing uB hKB hKBs hKBp huB
  obtain ⟨hL, -, -⟩ := isCompact_collapse_image B.glueing hKB hKBs
  have hLO : B.glueing.collapse '' KB ⊆
      (range disc.seam)ᶜ ∩ disc.collapse ⁻¹' range Sum.inr := by
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨q, rfl⟩ := hKBf hy
    exact (hfBO q).2
  have hLp : Disjoint (B.glueing.collapse '' KB)
      (B.source.points : Set B.source.surface.carrier) := by
    rw [disjoint_left]
    rintro _ ⟨y, hy, rfl⟩ hyS
    exact disjoint_left.1 hKBp hy
      ((B.glueing.mem_points_iff y).2 ⟨disjoint_left.1 hKBs hy, hyS⟩)
  have : ConnectedSpace (standardSphere 2).surface.carrier :=
    connectedSpace_standardSphere 2
  obtain ⟨turn, hturn, hglT⟩ := exists_isGluedMorphism_of_support_right
    (standardNumbering 2 0) disc lB hL (disjoint_left.2 fun x hx => (hLO hx).1) hLp hlB
    (image_subset_iff.2 fun x hx => (hLO hx).2)
  -- the isotopy from the twisted curve to the second one
  obtain ⟨l, hl, hlk, -⟩ := hk'.exists_inverse
  obtain ⟨Tb, hTb, hTb'⟩ := exists_twistDiffeo hβ (-1)
  obtain ⟨Ta, hTa, hTa'⟩ := exists_twistDiffeo hβ' 1
  have hX : IsIsotopicToIdIn (𝓡 2) U (Tb.symm ∘ (Port.Band.twist fB (-1) ∘
      Port.Band.twist β₁ (- -1)) ∘ Tb) :=
    isIsotopicToIdIn_conj (hisoB (-1)) Tb fun x hx =>
      hTb ▸ Port.Band.twist_of_notMem (fun h => hx (hβU h)) _
  have hg : IsIsotopicToIdIn (𝓡 2) U (Ta.symm ∘ (l ∘ k ∘ (Tb.symm ∘ (Port.Band.twist fB (-1) ∘
      Port.Band.twist β₁ (- -1)) ∘ Tb)) ∘ Ta ∘ Ta.symm ∘
      (Port.Band.twist fA 1 ∘ Port.Band.twist β' (-1)) ∘ Ta) := by
    refine (isIsotopicToIdIn_conj (hl.comp (hk.comp hX)) Ta ?_).comp
      (isIsotopicToIdIn_conj (hisoA 1) Ta ?_) <;>
    exact fun x hx => hTa ▸ Port.Band.twist_of_notMem (fun h => hx (hβU' h)) _
  set g := Ta.symm ∘ (l ∘ k ∘ (Tb.symm ∘ (Port.Band.twist fB (-1) ∘
      Port.Band.twist β₁ (- -1)) ∘ Tb)) ∘ Ta ∘ Ta.symm ∘
      (Port.Band.twist fA 1 ∘ Port.Band.twist β' (-1)) ∘ Ta with hgdef
  have hgx : ∀ x, g (Port.Band.twist fA (-1) (Port.Band.twist fB 1 x)) =
      Port.Band.twist β' (-1) (l (k (Port.Band.twist β 1 x))) := fun x => by
    simp only [hgdef, comp_apply, hTa, hTa', hTb, hTb', hβ₁t, neg_neg, ← Port.Band.twist_add hfA,
      ← Port.Band.twist_add hfB, ← Port.Band.twist_add hβ, ← Port.Band.twist_add hβ',
      add_neg_cancel, neg_add_cancel, Port.Band.twist_zero hfA, Port.Band.twist_zero hfB,
      Port.Band.twist_zero hβ, Port.Band.twist_zero hβ']
  -- the word of the twists
  set e := ((conjDiffeo A.diffeo uA).trans (conjDiffeo B.diffeo uB)).trans
    (conjDiffeo A.diffeo uA)
  have hfixA : ∀ x ∈ A.curve, Port.Band.twist fA (-1) x = x := fun x hx =>
    Port.Band.twist_of_notMem (fun hr => disjoint_left.1 hfAc hr hx) _
  have hcurve : (A.pullback e).curve =
      Port.Band.twist fA (-1) '' (Port.Band.twist fB 1 '' A.curve) := by
    have he : ∀ y, e.1.symm y =
        Port.Band.twist fA (-1) (Port.Band.twist fB 1 (Port.Band.twist fA (-1) y)) := fun y => by
      show (conjDiffeo A.diffeo uA).1.symm ((conjDiffeo B.diffeo uB).1.symm
        ((conjDiffeo A.diffeo uA).1.symm y)) = _
      rw [hcA', hcB', hcA', neg_neg]
    show (fun y => e.1.symm (A.diffeo.1.symm y)) '' range A.glueing.seam = _
    rw [← image_image e.1.symm, show A.diffeo.1.symm '' range A.glueing.seam = A.curve from rfl,
      image_congr fun x _ => he x, ← image_image (Port.Band.twist fA (-1)),
      ← image_image (Port.Band.twist fB 1), image_congr hfixA, image_id']
  have hchain : Relation.ReflTransGen IsLinked (A.pullback e) B := by
    have : ConnectedSpace (A.pullback e).source.surface.carrier := hAc
    refine reflTransGen_isLinked_of_isotopic hY (hg.mono (subset_univ U)) ?_
    rw [hcurve, image_image, image_image, image_congr fun x _ => hgx x, ← hra, ← hrb]
    rw [← image_image (Port.Band.twist β' (-1)), ← image_image l, ← image_image k, heq,
      hlk.image_image]
    refine (LeftInverse.image_image (fun x => ?_) _).symm
    rw [← Port.Band.twist_add hβ', neg_add_cancel, Port.Band.twist_zero hβ']
  exact ⟨{
    upperA := uA
    lowerA := lA
    isGluedA := hglA
    lowerA_apply := hlAp
    upperB := uB
    lowerB := lB
    isGluedB := hglB
    rest := rest
    restPoint := rp
    discMap := cd
    disc := disc
    collapse_fst := hdisc
    turn := turn
    turn_apply := fun j => hturn (standardNumbering 2 j)
    isGluedTurn := hglT
    chain := hchain }⟩

end FarTopology.ConformalBlocks

end
