import Canon.Other.Proofs.Lemmas.Skein.GoodPosition.AdmissibleStep
import Canon.Other.Proofs.Lemmas.Skein.GoodPosition.Graph

/-!
# Reshaped graphs

Reshaping strands that are graphs over a strip gives the strands of a tangle, smooth in the data.
The result is admissible at a level of the strip exactly by the data at that level, and as before at
lines away from it. So a family of data that is admissible at the levels gives an admissible step.
-/

noncomputable section

open Set Filter Bundle Function
open scoped Manifold ContDiff Topology

namespace Canon.Skein

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F] {n m N : ℕ} {b : LevelBand F} {a c a' c' : ℝ} {G : GraphData N}
  {γ : Strands F n m}

/-- The strands reshaped to new data. -/
def reshapeStrands (b : LevelBand F) (a c : ℝ) (G G' : GraphData N) (γ : Strands F n m) :
    Strands F n m :=
  fun k s => reshape b a c G G' (γ k s)

variable (hγ : IsGraphOn b a c γ G) (hG : G.IsProper a c) (hT : IsTangle γ) (ha : a < a')
  (hc : c' < c)
include hγ hG hT ha hc

/-- A family of data, smooth in parameter and level, reshapes the strands to a smooth family. -/
theorem contMDiffOn_reshape {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {H : X → GraphData N} (hP : ∀ j, ContDiff ℝ ∞ fun q : X × ℝ => (H q.1).place j q.2)
    (hw : ∀ j, ContDiff ℝ ∞ fun q : X × ℝ => (H q.1).vector j q.2)
    (hH : ∀ x, G.AgreeOutside (H x) a' c') (k : Fin n ⊕ Fin m) :
    ContMDiffOn 𝓘(ℝ, X × ℝ) thickeningModel.tangent ∞
      (fun q : X × ℝ => reshape b a c G (H q.1) (γ k q.2)) (univ ×ˢ times k) := by
  rintro ⟨x, s⟩ ⟨-, hs⟩
  by_cases h : (γ k s).proj.1 ∈ b.range ∧ b.level (γ k s).proj.1 ∈ Ioo a c
  · obtain ⟨hr, hlev⟩ := h
    obtain ⟨j, hin, -, hev⟩ := hγ.eventually_coords hG hT hs hr hlev
    have hd := b.contDiffAt_coords_comp (hT.contMDiffAt hin) hr
    have hl : ContDiffAt ℝ ∞ (fun q : X × ℝ => b.level (γ k q.2).proj.1) (x, s) :=
      hd.fst.fst.comp (f := fun q : X × ℝ => q.2) (x, s) contDiffAt_snd
    have harg : ContDiffAt ℝ ∞ (fun q : X × ℝ => (q.1, b.level (γ k q.2).proj.1)) (x, s) :=
      contDiffAt_fst.prodMk hl
    have hco : ContDiffAt ℝ ∞ (fun q : X × ℝ => (H q.1).coordsAt j (b.level (γ k q.2).proj.1))
        (x, s) :=
      (hl.prodMk ((hP j).contDiffAt.comp (x, s) harg)).prodMk ((hw j).contDiffAt.comp (x, s) harg)
    refine (((b.contMDiff_point.contMDiffAt.comp (x, s) hco.contMDiffAt)).congr_of_eventuallyEq
      ?_).contMDiffWithinAt
    filter_upwards [(continuous_snd.tendsto (x, s)).eventually hev] with q hq
    exact reshape_of_mem hG hq.2.1 (congrArg (fun e => e.1.2) hq.2.2)
  · have hout : (γ k s).proj.1 ∉ b.strip a' c' := fun hm =>
      h ⟨(b.mem_strip.1 hm).1, ha.trans_le (b.mem_strip.1 hm).2.1,
        (b.mem_strip.1 hm).2.2.trans_lt hc⟩
    have hp : ContinuousWithinAt (fun q : ℝ × ℝ => (γ k q.2).proj.1) (univ ×ˢ times k) (0, s) :=
      continuous_fst.continuousAt.comp_continuousWithinAt
        ((FiberBundle.continuous_proj _ _).continuousAt.comp_continuousWithinAt
          (hT.contMDiffOn_family k (0, s) ⟨trivial, hs⟩).continuousWithinAt)
    have hfam : ContMDiffWithinAt 𝓘(ℝ, X × ℝ) thickeningModel.tangent ∞
        (fun q : X × ℝ => γ k q.2) (univ ×ˢ times k) (x, s) :=
      ((hT.contMDiffOn_family k).comp ((contDiff_const (c := (0 : ℝ))).prodMk
        (contDiff_snd (E := X) (F := ℝ))).contMDiff.contMDiffOn
          fun q hq => ⟨trivial, hq.2⟩) (x, s) ⟨trivial, hs⟩
    refine hfam.congr_of_eventuallyEq ?_ (hγ.reshape_eq_self hG (hH x) hs hout)
    have hc' : ContinuousWithinAt (fun q : X × ℝ => (γ k q.2).proj.1) (univ ×ˢ times k) (x, s) :=
      hp.comp (f := fun q : X × ℝ => ((0 : ℝ), q.2)) (x := (x, s)) (by fun_prop)
        fun q hq => ⟨trivial, hq.2⟩
    filter_upwards [hc'.preimage_mem_nhdsWithin
      ((b.isClosed_strip a' c').isOpen_compl.mem_nhds hout), eventually_mem_nhdsWithin]
      with q hq hqm
    exact hγ.reshape_eq_self hG (hH q.1) hqm.2 hq

variable {G' : GraphData N} (hG' : G'.IsProper a c) (hGG' : G.AgreeOutside G' a' c')
include hG' hGG'

omit ha hc hGG' in
/-- Near a time strictly inside the strip the coordinates of a reshaped strand are those of the new
data at its level, and the level has non-zero velocity. -/
lemma eventually_coords_reshape {k : Fin n ⊕ Fin m} {s : ℝ} (hs : s ∈ times k)
    (hr : (γ k s).proj.1 ∈ b.range) (hlev : b.level (γ k s).proj.1 ∈ Ioo a c) :
    ∃ j, (∀ᶠ u in 𝓝 s, reshapeStrands b a c G G' γ k u =
        b.point (G'.coordsAt j (b.level (γ k u).proj.1))) ∧
      HasDerivAt (fun u => b.level (γ k u).proj.1) (coordVelocity b (γ k) s).1 s ∧
      (coordVelocity b (γ k) s).1 ≠ 0 ∧
      coordVelocity b (reshapeStrands b a c G G' γ k) s = ((coordVelocity b (γ k) s).1,
        (coordVelocity b (γ k) s).1 • deriv (G'.place j) (b.level (γ k s).proj.1)) := by
  obtain ⟨j, hin, -, hev⟩ := hγ.eventually_coords hG hT hs hr hlev
  have hd := b.contDiffAt_coords_comp (hT.contMDiffAt hin) hr
  have hl : HasDerivAt (fun u => b.level (γ k u).proj.1) (coordVelocity b (γ k) s).1 s :=
    (ContinuousLinearMap.fst ℝ ℝ ℂ).hasFDerivAt.comp_hasDerivAt s
      (hd.fst.differentiableAt (by simp)).hasDerivAt
  have he : ∀ᶠ u in 𝓝 s, reshapeStrands b a c G G' γ k u =
      b.point (G'.coordsAt j (b.level (γ k u).proj.1)) :=
    hev.mono fun u hu => reshape_of_mem hG hu.2.1 (congrArg (fun e => e.1.2) hu.2.2)
  refine ⟨j, he, hl, (hγ.covered k s hs (b.mem_strip.2 ⟨hr, Ioo_subset_Icc_self hlev⟩)).1, ?_⟩
  have hd' : HasDerivAt (fun u => (b.coords (reshapeStrands b a c G G' γ k u)).1)
      ((coordVelocity b (γ k) s).1, (coordVelocity b (γ k) s).1 •
        deriv (G'.place j) (b.level (γ k s).proj.1)) s :=
    HasDerivAt.congr_of_eventuallyEq
      (hl.prodMk ((((hG'.contDiff_place j).differentiable (by simp) _).hasDerivAt).scomp s hl))
      (he.mono fun u hu => by simp only [hu, b.coords_point]; rfl)
  exact hd'.deriv

/-- Reshaped strands are smooth. -/
lemma contMDiffOn_reshapeStrands (k : Fin n ⊕ Fin m) :
    ContMDiffOn 𝓘(ℝ) thickeningModel.tangent ∞ (reshapeStrands b a c G G' γ k) (times k) :=
  (contMDiffOn_reshape hγ hG hT ha hc (H := fun _ : ℝ => G')
    (fun j => (hG'.contDiff_place j).comp contDiff_snd)
    (fun j => (hG'.contDiff_vector j).comp contDiff_snd) (fun _ => hGG') k).comp
      (show ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ fun u : ℝ => ((0 : ℝ), u) from
        (contDiff_const.prodMk contDiff_id).contMDiff).contMDiffOn
      fun _ hu => mk_mem_prod (mem_univ _) hu

omit ha hc hG' in
/-- A point outside the moved strip is unchanged nearby. -/
lemma eventually_reshape_eq_self {k : Fin n ⊕ Fin m} {s : ℝ} (hs : s ∈ times k)
    (hm : (γ k s).proj.1 ∉ b.strip a' c') :
    ∀ᶠ u in 𝓝[times k] s, reshapeStrands b a c G G' γ k u = γ k u := by
  have hc' : ContinuousWithinAt (fun u => (γ k u).proj.1) (times k) s :=
    continuous_fst.continuousAt.comp_continuousWithinAt
      ((FiberBundle.continuous_proj _ _).continuousAt.comp_continuousWithinAt
        ((hT.contMDiffOn_family k).comp (show ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ fun u : ℝ => ((0 : ℝ), u)
          from (contDiff_const.prodMk contDiff_id).contMDiff).contMDiffOn
            (fun _ hu => mk_mem_prod (mem_univ _) hu) s hs).continuousWithinAt)
  filter_upwards [hc'.preimage_mem_nhdsWithin
    ((b.isClosed_strip a' c').isOpen_compl.mem_nhds hm), eventually_mem_nhdsWithin] with u hu hus
  exact hγ.reshape_eq_self hG hGG' hus hu

/-- Velocity and vector of a reshaped strand are independent. -/
lemma independent_reshape {k : Fin n ⊕ Fin m} {s : ℝ} (hs : s ∈ innerTimes k) :
    LinearIndependent ℝ
      ![curveVelocity thickeningModel (fun u => (reshapeStrands b a c G G' γ k u).proj) s,
        (reshapeStrands b a c G G' γ k s).2] := by
  set δ := reshapeStrands b a c G G' γ k
  have hst := innerTimes_subset_times k hs
  have hnh : 𝓝[times k] s = 𝓝 s :=
    nhdsWithin_eq_nhds.2 (mem_of_superset ((isOpen_innerTimes k).mem_nhds hs)
      (innerTimes_subset_times k))
  by_cases h : (γ k s).proj.1 ∈ b.range ∧ b.level (γ k s).proj.1 ∈ Ioo a c
  · obtain ⟨hr, hlev⟩ := h
    obtain ⟨j, he, hl, hne, hv⟩ := eventually_coords_reshape hγ hG hT hG' hst hr hlev
    have hδ : ContMDiffAt 𝓘(ℝ) thickeningModel.tangent ∞ δ s :=
      (contMDiffOn_reshapeStrands hγ hG hT ha hc hG' hGG' k).contMDiffAt
        (mem_of_superset ((isOpen_innerTimes k).mem_nhds hs) (innerTimes_subset_times k))
    have hδs : δ s = _ := he.self_of_nhds
    have hδr : (δ s).proj.1 ∈ b.range := by rw [hδs]; exact ⟨_, rfl⟩
    refine (b.linearIndependent_curve_iff hδ hδr).1 ?_
    rw [show deriv (fun u => (b.coords (δ u)).1) s = _ from hv, hδs, b.coords_point]
    refine LinearIndependent.pair_iff.2 fun u v huv => ?_
    have h₁ := congrArg Prod.fst huv
    have h₂ := congrArg Prod.snd huv
    simp only [GraphData.coordsAt, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      smul_eq_mul, Prod.fst_zero, Prod.snd_zero] at h₁ h₂
    set p := deriv (G'.place j) (b.level (γ k s).proj.1)
    set w := G'.vector j (b.level (γ k s).proj.1)
    have h₃ : v • residual 1 p w = 0 := by
      have hu : u * (coordVelocity b (γ k) s).1 = -(v * w.1) := by linarith
      rw [smul_smul, hu] at h₂
      rw [← h₂, residual, div_one]
      module
    obtain rfl : v = 0 := (smul_eq_zero.1 h₃).resolve_right
      (hG'.residual_ne j _ (Ioo_subset_Icc_self hlev))
    exact ⟨(mul_eq_zero.1 (by linarith : u * (coordVelocity b (γ k) s).1 = 0)).resolve_right hne,
      rfl⟩
  · have hout : (γ k s).proj.1 ∉ b.strip a' c' := fun hm => h ⟨(b.mem_strip.1 hm).1,
      ha.trans_le (b.mem_strip.1 hm).2.1, (b.mem_strip.1 hm).2.2.trans_lt hc⟩
    have hev := eventually_reshape_eq_self hγ hG hT hGG' hst hout
    rw [hnh] at hev
    have he : curveVelocity thickeningModel (fun u => (δ u).proj) s =
        curveVelocity thickeningModel (fun u => (γ k u).proj) s := by
      unfold curveVelocity
      rw [(show (fun u => (δ u).proj) =ᶠ[𝓝 s] _ from
        hev.mono fun u hu => congrArg TotalSpace.proj hu).mfderiv_eq]
      rfl
    rw [he]
    show LinearIndependent ℝ (M := EuclideanSpace ℝ (Fin 2) × ℝ)
      ![curveVelocity thickeningModel (fun u => (γ k u).proj) s, (δ s).vector]
    rw [show δ s = γ k s from hev.self_of_nhds]
    exact hT.independent hs

/-- Reshaped strands form a tangle. -/
theorem isTangle_reshape : IsTangle (reshapeStrands b a c G G' γ) := by
  set δ := reshapeStrands b a c G G' γ
  have hsmooth := contMDiffOn_reshapeStrands hγ hG hT ha hc hG' hGG'
  have hend : ∀ i e, δ (.inr i) (endTime e) = γ (.inr i) (endTime e) ∧
      (γ (.inr i) (endTime e)).proj.1 ∉ b.strip a' c' := fun i e => by
    have hni : (γ (.inr i) (endTime e)).proj.1 ∉ b.range := fun hr =>
      ((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint _).1 (b.isInteriorPoint hr)
        (hT.end_boundary i e)
    exact ⟨reshape_of_notMem fun h => hni (b.strip_subset_range _ _ h),
      fun h => hni (b.strip_subset_range _ _ h)⟩
  have hinj : ∀ k k', ∀ s ∈ times k, ∀ s' ∈ times k', (δ k s).proj = (δ k' s').proj →
      SameTime k s k' s' := by
    intro k k' s hs s' hs' e
    by_cases hm : (γ k s).proj.1 ∈ b.strip a c
    · have hm' : (γ k' s').proj.1 ∈ b.strip a c := (hγ.reshape_mem_strip_iff hG hs').1
        (show (δ k' s').proj.1 ∈ _ from e ▸ (hγ.reshape_mem_strip_iff hG hs).2 hm)
      obtain ⟨j, hj, -, hjc⟩ := hγ.coords_reshape hG (G' := G') hs hm
      obtain ⟨i, hi, -, hic⟩ := hγ.coords_reshape hG (G' := G') hs' hm'
      have hec : (b.coords (δ k s)).1 = (b.coords (δ k' s')).1 := congrArg b.thickInv e
      rw [show b.coords (δ k s) = _ from hjc, show b.coords (δ k' s') = _ from hic] at hec
      obtain ⟨hx, hP⟩ := Prod.ext_iff.1 hec
      simp only [GraphData.coordsAt] at hx hP
      rw [← hx] at hP hi
      obtain rfl := hG'.injective _ (b.mem_strip.1 hm).2 hP
      refine hT.sameTime_of_proj_eq hs hs' ?_
      rw [← b.thick_thickInv (b.strip_subset_range _ _ hm),
        ← b.thick_thickInv (b.strip_subset_range _ _ hm')]
      exact congrArg (fun q => b.thick q.1) (hj.trans hi.symm)
    · have hm' : (γ k' s').proj.1 ∉ b.strip a c := fun h => hm
        ((hγ.reshape_mem_strip_iff hG hs).1 (show (δ k s).proj.1 ∈ _ from
          e ▸ (hγ.reshape_mem_strip_iff hG hs').2 h))
      refine hT.sameTime_of_proj_eq hs hs' ?_
      rwa [show δ k s = _ from reshape_of_notMem hm,
        show δ k' s' = _ from reshape_of_notMem hm'] at e
  have hheight : ∀ k, ∀ s ∈ times k, (δ k s).proj.2 ∈ Ioo (0 : ℝ) 1 := by
    intro k s hs
    by_cases hm : (γ k s).proj.1 ∈ b.strip a c
    · obtain ⟨j, -, he, -⟩ := hγ.coords_reshape hG (G' := G') hs hm
      rw [show δ k s = _ from he]
      exact hG'.height_mem j _ (b.mem_strip.1 hm).2
    · rw [show δ k s = _ from reshape_of_notMem hm]
      exact hT.height_mem hs
  have hinterior : ∀ k, ∀ s ∈ times k, (𝓡∂ 2).IsInteriorPoint (γ k s).proj.1 →
      (𝓡∂ 2).IsInteriorPoint (δ k s).proj.1 := by
    intro k s hs hi
    by_cases hm : (γ k s).proj.1 ∈ b.strip a c
    · exact b.isInteriorPoint (b.strip_subset_range a c ((hγ.reshape_mem_strip_iff hG hs).2 hm))
    · rwa [show δ k s = _ from reshape_of_notMem hm]
  have hvel : ∀ i e, arcVelocity (fun u => (δ (.inr i) u).proj) (endTime e) =
      arcVelocity (fun u => (γ (.inr i) u).proj) (endTime e) := fun i e => by
    have hev : (fun u => (δ (.inr i) u).proj) =ᶠ[𝓝[Icc 0 1] endTime e]
        fun u => (γ (.inr i) u).proj :=
      (eventually_reshape_eq_self hγ hG hT hGG' (k := .inr i) (endTime_mem e)
        (hend i e).2).mono fun u hu => congrArg TotalSpace.proj hu
    unfold arcVelocity
    rw [hev.mfderivWithin_eq_of_mem (endTime_mem e)]
    rfl
  refine ⟨⟨fun i => contMDiffOn_univ.1 (hsmooth (.inl i)), fun i u => ?_, fun i i' s t e => ?_,
    fun i t => independent_reshape hγ hG hT ha hc hG' hGG' (k := .inl i) trivial⟩,
    fun i => hsmooth (.inr i), fun i i' s hs t ht e => ?_, fun i i' s t ht e => ?_,
    fun i t => hheight (.inl i) t trivial, fun i t ht => hheight (.inr i) t ht,
    fun i t => hinterior (.inl i) t trivial (hT.loop_interior i t),
    fun i t ht => hinterior (.inr i) t (Ioo_subset_Icc_self ht) (hT.arc_interior i t ht),
    fun i e => by rw [(hend i e).1]; exact hT.end_boundary i e,
    fun i e => by rw [hvel i e]; exact hT.transverse i e,
    fun i t ht => ?_, fun i e => by rw [(hend i e).1]; exact hT.vertical i e,
    fun p q hpq h => ?_⟩
  · exact congrArg (reshape b a c G G') (hT.loops.periodic i u)
  · obtain ⟨h, k, hk, -⟩ := hinj (.inl i) (.inl i') s trivial t trivial e
    exact ⟨Sum.inl_injective h, k, hk⟩
  · obtain ⟨h, k, hk, hk'⟩ := hinj (.inr i) (.inr i') s hs t ht e
    exact ⟨Sum.inr_injective h, by simp [hk, hk' rfl]⟩
  · exact absurd (hinj (.inl i) (.inr i') s trivial t ht e).1 (by simp)
  · by_cases hi : t ∈ Ioo (0 : ℝ) 1
    · rw [arcVelocity, mfderivWithin_of_mem_nhds (Icc_mem_nhds hi.1 hi.2)]
      exact independent_reshape hγ hG hT ha hc hG' hGG' (k := .inr i) hi
    · obtain ⟨e, rfl⟩ : ∃ e, t = endTime e := by
        rcases eq_endpoints_or_mem_Ioo_of_mem_Icc ht with rfl | rfl | h
        exacts [⟨false, rfl⟩, ⟨true, rfl⟩, absurd h hi]
      show LinearIndependent ℝ ![_, (δ (.inr i) (endTime e)).vector]
      rw [hvel i e, (hend i e).1]
      exact IsTangleBand.independent hT i _ (endTime_mem e)
  · rw [show δ (.inr p.1) _ = _ from (hend p.1 p.2).1,
      show δ (.inr q.1) _ = _ from (hend q.1 q.2).1] at h ⊢
    exact hT.heights_ne p q hpq h

end Canon.Skein
