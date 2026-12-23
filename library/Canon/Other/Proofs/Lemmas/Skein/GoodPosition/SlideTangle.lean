import Canon.Other.Proofs.Lemmas.Skein.GoodPosition.Slab

/-!
# Slid strands form a tangle

Strands good for disjoint slabs and slid there are again the strands of a tangle. Families of
strands are slid to smooth families, and the level of every point is kept.
-/

noncomputable section

open Set Filter Bundle Function
open scoped Manifold ContDiff Topology

namespace Canon.Skein

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F] {n m : ℕ} {κ : Type*} [Finite κ] {D : κ → Slab F}

omit [IsManifold (𝓡∂ 2) ∞ F] [Finite κ] in
/-- Reversing the velocity does not change the slid point. -/
lemma Slab.slidCoords_neg (D : Slab F) (l : ℝ) (j : Fin D.numGates) (e : (ℝ × ℂ) × (ℝ × ℂ))
    (v : ℝ × ℂ) : D.slidCoords l j e (-v) = D.slidCoords l j e v := by
  simp only [Slab.slidCoords, slideVector, slideVelocity, residual, Prod.fst_neg, Prod.snd_neg,
    div_neg]
  congr 1
  refine Prod.ext rfl ?_
  simp only
  congr 1
  · module
  · congr 1
    module

omit [IsManifold (𝓡∂ 2) ∞ F] [Finite κ] in
/-- A shift of the parameter shifts the slid strand. -/
lemma slideStrand_comp_add {l : κ → ℝ} {γ : ℝ → FramedPoint F} (a s : ℝ) :
    slideStrand D l (fun u => γ (u + a)) s = slideStrand D l γ (s + a) := by
  have hv : ∀ b : LevelBand F, coordVelocity b (fun u => γ (u + a)) s =
      coordVelocity b γ (s + a) := fun b =>
    deriv_comp_add_const (f := fun x => (b.coords (γ x)).1) a s
  simp only [slideStrand, Slab.slid, Slab.slidBy, hv]

/-- The velocity in the coordinates, as a partial derivative of a family. -/
lemma coordVelocity_slice {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] (b : LevelBand F)
    {G : X × ℝ → FramedPoint F} {z : X × ℝ}
    (hG : ContMDiffAt 𝓘(ℝ, X × ℝ) thickeningModel.tangent ∞ G z) (hz : (G z).proj.1 ∈ b.range) :
    coordVelocity b (fun u => G (z.1, u)) z.2 =
      fderiv ℝ (fun q => (b.coords (G q)).1) z (0, 1) :=
  (((b.contDiffAt_coords_comp hG hz).fst.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt
    (f := fun u => (z.1, u)) z.2 (hasDerivAt_slice z.1 z.2)).deriv

variable (hD : Pairwise (Disjoint on fun k => (D k).region))
include hD

/-- Near a point where a family passes a gate it is slid by that gate alone. -/
lemma eventually_slide_eq_slidBy {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {U : Set X}
    (hU : IsOpen U) {J : Set ℝ} (hJ : IsOpen J) {G : X × ℝ → FramedPoint F}
    (hG : ContMDiffOn 𝓘(ℝ, X × ℝ) thickeningModel.tangent ∞ G (U ×ˢ J)) (L : X → κ → ℝ)
    {z : X × ℝ} (hz : z ∈ U ×ˢ J) {k : κ} {j : Fin (D k).numGates}
    (hk : (G z).proj.1 ∈ (D k).region) (hj : (D k).Passes j ((D k).band.coords (G z))
      (coordVelocity (D k).band (fun u => G (z.1, u)) z.2)) :
    ∀ᶠ q in 𝓝 z, slideStrand D (L q.1) (fun u => G (q.1, u)) q.2 =
      (D k).slidBy (L q.1 k) j (fun u => G (q.1, u)) q.2 ∧
      (G q).proj.1 ∈ (D k).band.range ∧ (D k).Passes j ((D k).band.coords (G q))
        (coordVelocity (D k).band (fun u => G (q.1, u)) q.2) := by
  have hO : IsOpen (U ×ˢ J) := hU.prod hJ
  have hS : ∀ q ∈ U ×ˢ J, ContMDiffAt 𝓘(ℝ, X × ℝ) thickeningModel.tangent ∞ G q := fun q hq =>
    hG.contMDiffAt (hO.mem_nhds hq)
  have hr : (G z).proj.1 ∈ (D k).band.range := (D k).band.strip_subset_range _ _ hk
  have hp : ContinuousAt (fun q => (G q).proj.1) z :=
    (continuous_fst.continuousAt).comp (contMDiffAt_proj_comp (hS z hz)).continuousAt
  have hd := (D k).band.contDiffAt_coords_comp (hS z hz) hr
  have hv : ContinuousAt (fun q => fderiv ℝ (fun q => ((D k).band.coords (G q)).1) q (0, 1)) z :=
    ((hd.fst.fderiv_right (m := ∞) le_rfl).clm_apply contDiffAt_const).continuousAt
  rw [coordVelocity_slice _ (hS z hz) hr] at hj
  have hW : ContinuousAt (fun q => residual (fderiv ℝ (fun q => ((D k).band.coords (G q)).1) q
      (0, 1)).1 (fderiv ℝ (fun q => ((D k).band.coords (G q)).1) q (0, 1)).2
      ((D k).band.coords (G q)).2 / (D k).branch j) z :=
    (hd.continuousAt.snd.snd.sub
      ((hd.continuousAt.snd.fst.div hv.fst hj.2.1).smul hv.snd)).div_const _
  have hreg : ∀ᶠ q in 𝓝 z, ∀ k', k' ≠ k → (G q).proj.1 ∉ (D k').region :=
    eventually_all.2 fun k' => by
      by_cases hne : k' = k
      · exact .of_forall fun q h => absurd hne h
      · exact (hp.eventually_mem ((D k').isClosed_region.isOpen_compl.mem_nhds
          ((hD hne).notMem_of_mem_right hk))).mono fun q hq _ => hq
  filter_upwards [hO.mem_nhds hz, hp.eventually_mem ((D k).band.isOpen_range.mem_nhds hr),
    hd.continuousAt.fst.snd.eventually_mem (((D k).isOpen_gate j).mem_nhds hj.1),
    hv.fst.eventually_ne hj.2.1,
    hW.eventually_mem (Complex.isOpen_slitPlane.mem_nhds hj.2.2), hreg]
    with q hq hqr hqj hqx hqW hqk
  rw [← coordVelocity_slice _ (hS q hq) hqr] at hqx hqW
  refine ⟨?_, hqr, hqj, hqx, hqW⟩
  by_cases hmem : (G q).proj.1 ∈ (D k).region
  · exact slideStrand_of_mem hD (γ := fun u => G (q.1, u)) (s := q.2) hmem hqj
  · rw [slideStrand_of_notMem (γ := fun u => G (q.1, u)) (s := q.2) fun k' => by
      by_cases hne : k' = k
      · exact hne ▸ hmem
      · exact hqk k' hne]
    refine ((D k).slidBy_eq_self (γ := fun u => G (q.1, u)) (s := q.2) hqr
      (fun e => Complex.slitPlane_ne_zero hqW (by rw [e, zero_div])) ?_).symm
    have := (D k).cutoff_eq_zero (x := (D k).band.level (G q).proj.1)
      fun h => hmem ((D k).band.mem_strip.2 ⟨hqr, h⟩)
    exact ⟨mul_eq_zero_of_right _ this.1, mul_eq_zero_of_right _ this.2⟩

/-- A family of strands good for the slabs is slid to a smooth family. -/
theorem contMDiffOn_slide {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {U : Set X}
    (hU : IsOpen U) {G : Fin n ⊕ Fin m → X × ℝ → FramedPoint F}
    (hG : ∀ c, ContMDiffOn 𝓘(ℝ, X × ℝ) thickeningModel.tangent ∞ (G c) (U ×ˢ times c))
    (hT : ∀ x ∈ U, IsTangle fun c u => G c (x, u))
    (hgood : ∀ x ∈ U, ∀ k, (D k).IsGood fun c u => G c (x, u)) {L : X → κ → ℝ}
    (hL : ∀ k, ContDiffOn ℝ ∞ (fun x => L x k) U) (c : Fin n ⊕ Fin m) :
    ContMDiffOn 𝓘(ℝ, X × ℝ) thickeningModel.tangent ∞
      (fun q => slideStrand D (L q.1) (fun u => G c (q.1, u)) q.2) (U ×ˢ times c) := by
  intro z hz
  by_cases h : ∃ k, (G c z).proj.1 ∈ (D k).region
  · obtain ⟨k, hk⟩ := h
    obtain ⟨j, hj⟩ := (hgood z.1 hz.1 k).covered c z.2 hz.2 hk
    have hr : (G c z).proj.1 ∈ (D k).band.range := (D k).band.strip_subset_range _ _ hk
    have hs : z.2 ∈ innerTimes c :=
      (hT z.1 hz.1).mem_innerTimes hz.2 ((D k).band.isInteriorPoint hr)
    have hzI : z ∈ U ×ˢ innerTimes c := ⟨hz.1, hs⟩
    have hO : IsOpen (U ×ˢ innerTimes c) := hU.prod (isOpen_innerTimes c)
    have hGI := (hG c).mono (prod_mono subset_rfl (innerTimes_subset_times c))
    have hd := (D k).band.contDiffAt_coords_comp (hGI.contMDiffAt (hO.mem_nhds hzI)) hr
    have hv : ContDiffAt ℝ ∞
        (fun q => fderiv ℝ (fun q => ((D k).band.coords (G c q)).1) q (0, 1)) z :=
      (hd.fst.fderiv_right (m := ∞) le_rfl).clm_apply contDiffAt_const
    have hl : ContDiffAt ℝ ∞ (fun q : X × ℝ => L q.1 k) z :=
      ((hL k).contDiffAt (hU.mem_nhds hz.1)).comp z contDiffAt_fst
    have hcut : ContDiffAt ℝ ∞ (fun q => (D k).cutoff ((D k).band.coords (G c q)).1.1) z :=
      (D k).cutoff.contDiff.contDiffAt.comp z hd.fst.fst
    have hcut' : ContDiffAt ℝ ∞ (fun q => deriv (D k).cutoff ((D k).band.coords (G c q)).1.1) z :=
      (contDiff_infty_iff_deriv.1 (D k).cutoff.contDiff).2.contDiffAt.comp z hd.fst.fst
    have hev := eventually_slide_eq_slidBy hD hU (isOpen_innerTimes c) hGI L hzI hk hj
    obtain ⟨hj₁, hj₂, hj₃⟩ := hj
    rw [coordVelocity_slice (G := G c) _ (hGI.contMDiffAt (hO.mem_nhds hzI)) hr] at hj₂ hj₃
    have hc : ContDiffAt ℝ ∞ (fun q => (D k).slidCoords (L q.1 k) j ((D k).band.coords (G c q))
        (fderiv ℝ (fun q => ((D k).band.coords (G c q)).1) q (0, 1))) z :=
      (hd.fst.fst.prodMk (contDiffAt_slidePlace _ (hl.mul hcut) hd.fst.snd)).prodMk
        (contDiffAt_slideVector _ _ (hl.mul hcut) (hl.mul hcut') hv.fst hd.fst.snd hv.snd hd.snd
          hj₂ hj₃)
    refine (((D k).band.contMDiff_point.contMDiffAt.comp z hc.contMDiffAt).congr_of_eventuallyEq
      ?_).contMDiffWithinAt
    filter_upwards [hev, hO.mem_nhds hzI] with q hq hqI
    rw [hq.1, Slab.slidBy, coordVelocity_slice (G := G c) _
      (hGI.contMDiffAt (hO.mem_nhds hqI)) hq.2.1]
    rfl
  · rw [not_exists] at h
    have hp : ContinuousWithinAt (fun q => (G c q).proj.1) (U ×ˢ times c) z :=
      continuous_fst.continuousAt.comp_continuousWithinAt
        ((FiberBundle.continuous_proj _ _).continuousAt.comp_continuousWithinAt
          (hG c z hz).continuousWithinAt)
    refine (hG c z hz).congr_of_eventuallyEq ?_
      (slideStrand_of_notMem (γ := fun u => G c (z.1, u)) (s := z.2) h)
    filter_upwards [eventually_all.2 fun k =>
      hp.preimage_mem_nhdsWithin ((D k).isClosed_region.isOpen_compl.mem_nhds (h k))] with q hq
    exact slideStrand_of_notMem (γ := fun u => G c (q.1, u)) (s := q.2) hq

variable {γ : Strands F n m} {l : κ → ℝ}

omit [IsManifold (𝓡∂ 2) ∞ F] [Finite κ] in
/-- A slid point is unchanged outside the slabs, or keeps band, level and gate. -/
lemma slide_cases (hgood : ∀ k, (D k).IsGood γ) {c : Fin n ⊕ Fin m} {s : ℝ} (hs : s ∈ times c) :
    ((∀ k, (γ c s).proj.1 ∉ (D k).region) ∧ slideStrands D l γ c s = γ c s) ∨
    ∃ k j, (γ c s).proj.1 ∈ (D k).region ∧
      (D k).Passes j ((D k).band.coords (γ c s)) (coordVelocity (D k).band (γ c) s) ∧
      slideStrands D l γ c s = (D k).slidBy (l k) j (γ c) s := by
  by_cases h : ∃ k, (γ c s).proj.1 ∈ (D k).region
  · obtain ⟨k, hk⟩ := h
    obtain ⟨j, hj⟩ := (hgood k).covered c s hs hk
    exact .inr ⟨k, j, hk, hj, slideStrand_of_mem hD hk hj.1⟩
  · exact .inl ⟨not_exists.1 h, slideStrand_of_notMem (not_exists.1 h)⟩

omit [IsManifold (𝓡∂ 2) ∞ F] [Finite κ] in
/-- A slid point lies in the strip of a slab exactly when the point does. -/
lemma slide_mem_region_iff (hgood : ∀ k, (D k).IsGood γ) {c : Fin n ⊕ Fin m} {s : ℝ}
    (hs : s ∈ times c) (k : κ) :
    (slideStrands D l γ c s).proj.1 ∈ (D k).region ↔ (γ c s).proj.1 ∈ (D k).region := by
  rcases slide_cases hD (l := l) hgood hs with ⟨_, he⟩ | ⟨k', j, hk', -, he⟩
  · rw [he]
  · obtain ⟨hr, hl⟩ := (D k').level_slidBy (l k') j (γ c) s
    have hm : (slideStrands D l γ c s).proj.1 ∈ (D k').region := by
      rw [he]
      exact (D k').band.mem_strip.2 ⟨hr, hl ▸ ((D k').band.mem_strip.1 hk').2⟩
    by_cases hne : k' = k
    · subst hne
      exact iff_of_true hm hk'
    · exact iff_of_false ((hD hne).notMem_of_mem_left hm) ((hD hne).notMem_of_mem_left hk')

omit hD [Finite κ] in
/-- Strands as a family that does not depend on its parameter. -/
lemma IsTangle.contMDiffOn_family (hT : IsTangle γ) (c : Fin n ⊕ Fin m) :
    ContMDiffOn 𝓘(ℝ, ℝ × ℝ) thickeningModel.tangent ∞ (fun q : ℝ × ℝ => γ c q.2)
      (univ ×ˢ times c) := by
  rcases c with i | i
  · exact ((hT.loops.smooth i).comp contDiff_snd.contMDiff).contMDiffOn
  · exact (hT.smooth i).comp contDiff_snd.contMDiff.contMDiffOn fun q hq => hq.2

/-- Slid strands are smooth. -/
lemma contMDiffOn_slideStrands (hT : IsTangle γ) (hgood : ∀ k, (D k).IsGood γ)
    (c : Fin n ⊕ Fin m) :
    ContMDiffOn 𝓘(ℝ) thickeningModel.tangent ∞ (slideStrands D l γ c) (times c) :=
  (contMDiffOn_slide hD isOpen_univ hT.contMDiffOn_family (fun _ _ => hT) (fun _ _ => hgood)
    (L := fun _ => l) (fun _ => contDiffOn_const) c).comp
      (show ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ fun u : ℝ => ((0 : ℝ), u) from
        (contDiff_const.prodMk contDiff_id).contMDiff).contMDiffOn
      fun _ hu => mk_mem_prod (mem_univ _) hu

/-- Near a time at which a strand passes a gate it is slid by that gate alone. -/
lemma eventually_slideStrands_eq_slidBy (hT : IsTangle γ) {c : Fin n ⊕ Fin m} {s : ℝ}
    (hs : s ∈ innerTimes c) {k : κ} {j : Fin (D k).numGates}
    (hk : (γ c s).proj.1 ∈ (D k).region)
    (hj : (D k).Passes j ((D k).band.coords (γ c s)) (coordVelocity (D k).band (γ c) s)) :
    ∀ᶠ u in 𝓝 s, slideStrands D l γ c u = (D k).slidBy (l k) j (γ c) u :=
  (Continuous.tendsto (f := fun u : ℝ => ((0 : ℝ), u)) (by fun_prop) s).eventually
    ((eventually_slide_eq_slidBy hD isOpen_univ (isOpen_innerTimes c)
      ((hT.contMDiffOn_family c).mono (prod_mono subset_rfl (innerTimes_subset_times c)))
      (fun _ => l) (z := ((0 : ℝ), s)) ⟨trivial, hs⟩ hk hj).mono fun q hq => hq.1)

/-- Velocity and vector of a slid strand are independent wherever it passes a gate. -/
lemma independent_slide (hT : IsTangle γ) (hgood : ∀ k, (D k).IsGood γ) {c : Fin n ⊕ Fin m} {s : ℝ}
    (hs : s ∈ innerTimes c) : LinearIndependent ℝ
      ![curveVelocity thickeningModel (fun u => (slideStrands D l γ c u).proj) s,
        (slideStrands D l γ c s).2] := by
  by_cases h : ∃ k, (γ c s).proj.1 ∈ (D k).region
  · obtain ⟨k, hk⟩ := h
    obtain ⟨j, hj⟩ := (hgood k).covered c s (innerTimes_subset_times c hs) hk
    have hev := eventually_slideStrands_eq_slidBy hD (l := l) hT hs hk hj
    set γ' := slideStrands D l γ c
    have hr : (γ' s).proj.1 ∈ (D k).band.range := by
      rw [hev.self_of_nhds]; exact ((D k).level_slidBy _ _ _ _).1
    have hr₀ : (γ c s).proj.1 ∈ (D k).band.range := (D k).band.strip_subset_range _ _ hk
    have he : curveVelocity thickeningModel (fun u => (γ' u).proj) s =
        curveVelocity thickeningModel (fun u => ((D k).slidBy (l k) j (γ c) u).proj) s := by
      unfold curveVelocity
      rw [(show (fun u => (γ' u).proj) =ᶠ[𝓝 s] _ from
        hev.mono fun u hu => congrArg TotalSpace.proj hu).mfderiv_eq]
      rfl
    set γ'' := (D k).slidBy (l k) j (γ c)
    have hd := (D k).band.contDiffAt_coords_comp (hT.contMDiffAt hs) hr₀
    have hX : HasDerivAt (fun u => ((D k).band.coords (γ c u)).1)
        (coordVelocity (D k).band (γ c) s) s := (hd.fst.differentiableAt (by simp)).hasDerivAt
    set v := coordVelocity (D k).band (γ c) s
    have hsm' : ContDiffAt ℝ ∞ (fun u => (D k).slidCoords (l k) j ((D k).band.coords (γ c u))
        (coordVelocity (D k).band (γ c) u)) s := by
      obtain ⟨-, hj₂, hj₃⟩ := hj
      have hv : ContDiffAt ℝ ∞ (coordVelocity (D k).band (γ c)) s :=
        ((hd.fst.fderiv_right (m := ∞) le_rfl).clm_apply contDiffAt_const).congr_of_eventuallyEq
          (.of_forall fun u => fderiv_apply_one_eq_deriv.symm)
      have hcut : ContDiffAt ℝ ∞ (fun u => (D k).cutoff ((D k).band.coords (γ c u)).1.1) s :=
        (D k).cutoff.contDiff.contDiffAt.comp s hd.fst.fst
      have hcut' : ContDiffAt ℝ ∞ (fun u => deriv (D k).cutoff ((D k).band.coords (γ c u)).1.1) s :=
        (contDiff_infty_iff_deriv.1 (D k).cutoff.contDiff).2.contDiffAt.comp s hd.fst.fst
      exact (hd.fst.fst.prodMk (contDiffAt_slidePlace _ (contDiffAt_const.mul hcut) hd.fst.snd))
        |>.prodMk (contDiffAt_slideVector _ _ (contDiffAt_const.mul hcut)
          (contDiffAt_const.mul hcut') hv.fst hd.fst.snd hv.snd hd.snd hj₂ hj₃)
    have hγ'' : ContMDiffAt 𝓘(ℝ) thickeningModel.tangent ∞ γ'' s :=
      (D k).band.contMDiff_point.contMDiffAt.comp s hsm'.contMDiffAt
    have hβ : HasDerivAt (fun u => l k * (D k).cutoff ((D k).band.coords (γ c u)).1.1)
        (l k * deriv (D k).cutoff ((D k).band.coords (γ c s)).1.1 * v.1) s :=
      ((((D k).cutoff.contDiff.differentiable (n := ∞) (by simp) _).hasDerivAt).comp s
        (hasFDerivAt_fst.comp_hasDerivAt s hX) |>.const_mul (l k)).congr_deriv (by
          simp [mul_assoc])
    have hP : HasDerivAt (fun u => slidePlace (l k * (D k).cutoff ((D k).band.coords (γ c u)).1.1)
        ((D k).target j) ((D k).band.coords (γ c u)).1.2)
        (slideVelocity (l k * (D k).cutoff ((D k).band.coords (γ c s)).1.1)
          (l k * deriv (D k).cutoff ((D k).band.coords (γ c s)).1.1) ((D k).target j) v.1
          ((D k).band.coords (γ c s)).1.2 v.2) s :=
      (((hβ.const_sub 1).smul (hasFDerivAt_snd.comp_hasDerivAt s hX)).add
        (hβ.smul_const ((D k).target j))).congr_deriv (by
          simp only [slideVelocity, Function.comp_apply, ContinuousLinearMap.coe_snd']
          module)
    have hind : LinearIndependent ℝ ![deriv (fun u => ((D k).band.coords (γ'' u)).1) s,
        ((D k).band.coords (γ'' s)).2] := by
      simp only [γ'', Slab.coords_slidBy, Slab.slidCoords]
      have hX₁ : HasDerivAt (fun u => ((D k).band.coords (γ c u)).1.1) v.1 s :=
        (ContinuousLinearMap.fst ℝ ℝ ℂ).hasFDerivAt.comp_hasDerivAt s hX
      have hpos : HasDerivAt (fun u => (((D k).band.coords (γ c u)).1.1,
          slidePlace (l k * (D k).cutoff ((D k).band.coords (γ c u)).1.1) ((D k).target j)
            ((D k).band.coords (γ c u)).1.2)) (v.1, slideVelocity
              (l k * (D k).cutoff ((D k).band.coords (γ c s)).1.1)
              (l k * deriv (D k).cutoff ((D k).band.coords (γ c s)).1.1) ((D k).target j) v.1
              ((D k).band.coords (γ c s)).1.2 v.2) s :=
        hX₁.prodMk hP
      rw [hpos.deriv]
      exact linearIndependent_slide _ _ _ _ hj.2.1 _ _ _
    have h2 := ((D k).band.linearIndependent_curve_iff hγ'' ((D k).level_slidBy _ _ _ _).1).1 hind
    rw [he]
    show LinearIndependent ℝ (M := EuclideanSpace ℝ (Fin 2) × ℝ)
      ![curveVelocity thickeningModel (fun u => (γ'' u).proj) s, (γ' s).vector]
    rw [show γ' s = γ'' s from hev.self_of_nhds]
    exact h2
  · rw [not_exists] at h
    have hc : ContinuousAt (fun u => (γ c u).proj.1) s :=
      continuous_fst.continuousAt.comp (contMDiffAt_proj_comp (hT.contMDiffAt hs)).continuousAt
    have hev : ∀ᶠ u in 𝓝 s, slideStrands D l γ c u = γ c u :=
      (eventually_all.2 fun k => hc.eventually_mem
        ((D k).isClosed_region.isOpen_compl.mem_nhds (h k))).mono fun u hu =>
        slideStrand_of_notMem hu
    have he : curveVelocity thickeningModel (fun u => (slideStrands D l γ c u).proj) s =
        curveVelocity thickeningModel (fun u => (γ c u).proj) s := by
      unfold curveVelocity
      rw [(show (fun u => (slideStrands D l γ c u).proj) =ᶠ[𝓝 s] _ from
        hev.mono fun u hu => congrArg TotalSpace.proj hu).mfderiv_eq]
      rfl
    rw [he]
    show LinearIndependent ℝ (M := EuclideanSpace ℝ (Fin 2) × ℝ)
      ![curveVelocity thickeningModel (fun u => (γ c u).proj) s,
        (slideStrands D l γ c s).vector]
    rw [hev.self_of_nhds]
    exact hT.independent hs

/-- Strands good for disjoint slabs and slid there are a tangle. -/
theorem isTangle_slide (hT : IsTangle γ) (hgood : ∀ k, (D k).IsGood γ)
    (hl : ∀ k, l k ∈ Icc (0 : ℝ) 1) : IsTangle (slideStrands D l γ) := by
  set γ' := slideStrands D l γ
  have hin : ∀ c, ∀ s ∈ times c, ∀ k, (γ c s).proj.1 ∈ (D k).region → s ∈ innerTimes c :=
    fun c s hs k hk => hT.mem_innerTimes hs
      ((D k).band.isInteriorPoint ((D k).band.strip_subset_range _ _ hk))
  have hsmooth : ∀ c, ContMDiffOn 𝓘(ℝ) thickeningModel.tangent ∞ (γ' c) (times c) :=
    contMDiffOn_slideStrands hD hT hgood
  have hout : ∀ c, ∀ s ∈ times c, s ∉ innerTimes c → γ' c s = γ c s := fun c s hs hns =>
    slideStrand_of_notMem fun k hk => hns (hin c s hs k hk)
  have hinj : ∀ c c', ∀ s ∈ times c, ∀ s' ∈ times c', (γ' c s).proj = (γ' c' s').proj →
      SameTime c s c' s' := by
    intro c c' s hs s' hs' e
    rcases slide_cases hD (l := l) hgood hs with ⟨hn, he⟩ | ⟨k, j, hk, hj, he⟩
    · have hn' : ∀ k, (γ c' s').proj.1 ∉ (D k).region := fun k hk => hn k
        ((slide_mem_region_iff hD (l := l) hgood hs k).1 (by
          rw [e]; exact (slide_mem_region_iff hD hgood hs' k).2 hk))
      refine hT.sameTime_of_proj_eq hs hs' ?_
      rwa [show γ' c s = _ from he, show γ' c' s' = γ c' s' from slideStrand_of_notMem hn'] at e
    · have hk' : (γ c' s').proj.1 ∈ (D k).region := (slide_mem_region_iff hD hgood hs' k).1
        (e ▸ (slide_mem_region_iff hD hgood hs k).2 hk)
      obtain ⟨j', hj'⟩ := (hgood k).covered c' s' hs' hk'
      have he' : γ' c' s' = (D k).slidBy (l k) j' (γ c') s' := slideStrand_of_mem hD hk' hj'.1
      have hec : ((D k).band.coords (γ' c s)).1 = ((D k).band.coords (γ' c' s')).1 :=
        congrArg (D k).band.thickInv e
      rw [show γ' c s = _ from he, he', Slab.coords_slidBy, Slab.coords_slidBy] at hec
      obtain ⟨hx, hP⟩ := Prod.ext_iff.1 hec
      obtain rfl : j = j' := (D k).gate_unique
        (slidePlace_mem ((D k).convex_gate j) ((D k).cutoff_mul_mem (hl k) _)
          ((D k).target_mem j) hj.1)
        (by
          simp only [Slab.slidCoords] at hP
          rw [hP]
          exact slidePlace_mem ((D k).convex_gate j') ((D k).cutoff_mul_mem (hl k) _)
            ((D k).target_mem j') hj'.1)
      exact (hgood k).separated c c' s hs s' hs' j hk hk' hj.1 hj'.1 hx
  have hheight : ∀ c, ∀ s ∈ times c, (γ' c s).proj.2 ∈ Ioo (0 : ℝ) 1 := by
    intro c s hs
    rcases slide_cases hD (l := l) hgood hs with ⟨-, he⟩ | ⟨k, j, -, hj, he⟩
    · rw [show γ' c s = γ c s from he]; exact hT.height_mem hs
    · rw [show γ' c s = _ from he]
      exact (D k).height_mem j _
        (slidePlace_mem ((D k).convex_gate j) ((D k).cutoff_mul_mem (hl k) _)
          ((D k).target_mem j) hj.1)
  have hinterior : ∀ c, ∀ s ∈ times c, (𝓡∂ 2).IsInteriorPoint (γ c s).proj.1 →
      (𝓡∂ 2).IsInteriorPoint (γ' c s).proj.1 := by
    intro c s hs hi
    rcases slide_cases hD (l := l) hgood hs with ⟨-, he⟩ | ⟨k, j, -, -, he⟩
    · rwa [show γ' c s = γ c s from he]
    · rw [show γ' c s = _ from he]
      exact (D k).band.isInteriorPoint ((D k).level_slidBy _ _ _ _).1
  have hend : ∀ i b, γ' (.inr i) (endTime b) = γ (.inr i) (endTime b) := fun i b =>
    hout _ _ (endTime_mem b) fun h => by cases b <;> simp [innerTimes, endTime] at h
  have hvel : ∀ i b, arcVelocity (fun u => (γ' (.inr i) u).proj) (endTime b) =
      arcVelocity (fun u => (γ (.inr i) u).proj) (endTime b) := by
    intro i b
    have hc : ContinuousWithinAt (fun u => (γ (.inr i) u).proj.1) (Icc 0 1) (endTime b) :=
      continuous_fst.continuousAt.comp_continuousWithinAt
        ((FiberBundle.continuous_proj _ _).continuousAt.comp_continuousWithinAt
          (hT.smooth i _ (endTime_mem b)).continuousWithinAt)
    have hev : (fun u => (γ' (.inr i) u).proj) =ᶠ[𝓝[Icc 0 1] endTime b]
        fun u => (γ (.inr i) u).proj := by
      filter_upwards [eventually_all.2 fun k => hc.preimage_mem_nhdsWithin
        ((D k).isClosed_region.isOpen_compl.mem_nhds (x := (γ (.inr i) (endTime b)).proj.1)
          fun hk => absurd (hin (.inr i) _ (endTime_mem b) k hk)
            (by cases b <;> simp [innerTimes, endTime]))] with u hu
      exact congrArg TotalSpace.proj (slideStrand_of_notMem hu)
    unfold arcVelocity
    rw [hev.mfderivWithin_eq_of_mem (endTime_mem b)]
    rfl
  refine ⟨⟨fun i => contMDiffOn_univ.1 (hsmooth (.inl i)), fun i u => ?_, fun i i' s t e => ?_,
    fun i t => independent_slide hD hT hgood (c := .inl i) trivial⟩,
    fun i => hsmooth (.inr i), fun i i' s hs t ht e => ?_, fun i i' s t ht e => ?_,
    fun i t => hheight (.inl i) t trivial, fun i t ht => hheight (.inr i) t ht,
    fun i t => hinterior (.inl i) t trivial (hT.loop_interior i t),
    fun i t ht => hinterior (.inr i) t (Ioo_subset_Icc_self ht) (hT.arc_interior i t ht),
    fun i b => by rw [hend i b]; exact hT.end_boundary i b,
    fun i b => by rw [hvel i b]; exact hT.transverse i b,
    fun i t ht => ?_, fun i b => by rw [hend i b]; exact hT.vertical i b,
    fun p q hpq h => ?_⟩
  · show slideStrand D l (γ (.inl i)) (u + 1) = slideStrand D l (γ (.inl i)) u
    conv_rhs => rw [← show (fun x => γ (.inl i) (x + 1)) = γ (.inl i) from
      funext (hT.loops.periodic i)]
    exact (slideStrand_comp_add _ _).symm
  · obtain ⟨h, k, hk, -⟩ := hinj (.inl i) (.inl i') s trivial t trivial e
    exact ⟨Sum.inl_injective h, k, hk⟩
  · obtain ⟨h, k, hk, hk'⟩ := hinj (.inr i) (.inr i') s hs t ht e
    exact ⟨Sum.inr_injective h, by simp [hk, hk' rfl]⟩
  · exact absurd (hinj (.inl i) (.inr i') s trivial t ht e).1 (by simp)
  · by_cases hi : t ∈ Ioo (0 : ℝ) 1
    · rw [arcVelocity, mfderivWithin_of_mem_nhds (Icc_mem_nhds hi.1 hi.2)]
      exact independent_slide hD hT hgood (c := .inr i) hi
    · obtain ⟨b, rfl⟩ : ∃ b, t = endTime b := by
        rcases eq_endpoints_or_mem_Ioo_of_mem_Icc ht with rfl | rfl | h
        exacts [⟨false, rfl⟩, ⟨true, rfl⟩, absurd h hi]
      show LinearIndependent ℝ ![_, (γ' (.inr i) (endTime b)).vector]
      rw [hvel i b, hend i b]
      exact IsTangleBand.independent hT i _ ht
  · rw [hend, hend] at h
    rw [hend, hend]
    exact hT.heights_ne p q hpq h

end Canon.Skein
