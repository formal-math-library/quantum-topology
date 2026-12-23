import Canon.Other.Proofs.Lemmas.Skein.GoodPosition.SlideTangle

/-!
# Admissibility of slid strands

Sliding changes nothing near a point that lies in no strip with a non-zero fraction, so it keeps
admissibility at lines away from those strips. With the fraction one it makes the strands
admissible at the middle line of a slab.
-/

noncomputable section

open Set Filter Bundle Function
open scoped Manifold ContDiff Topology

namespace Canon.Skein

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F] {n m : ℕ} {κ : Type*} [Finite κ] {D : κ → Slab F}
  {γ : Strands F n m} {l : κ → ℝ}

variable (hD : Pairwise (Disjoint on fun k => (D k).region))
include hD

omit [Finite κ] in
/-- Strips with the fraction zero leave their points. -/
lemma slide_eq_self (hgood : ∀ k, (D k).IsGood γ) {c : Fin n ⊕ Fin m} {s : ℝ}
    (hs : s ∈ times c) (h : ∀ k, (γ c s).proj.1 ∈ (D k).region → l k = 0) :
    slideStrands D l γ c s = γ c s := by
  rcases slide_cases hD (l := l) hgood hs with ⟨-, he⟩ | ⟨k, j, hk, hj, he⟩
  · exact he
  · rw [he]
    have hr := (D k).band.strip_subset_range _ _ hk
    exact (D k).slidBy_eq_self hr (fun e => Complex.slitPlane_ne_zero hj.2.2 (by simp [e]))
      (by simp [h k hk])

/-- Near a point of strips with the fraction zero the strand is unchanged. -/
lemma eventually_slide_eq_self (hT : IsTangle γ) (hgood : ∀ k, (D k).IsGood γ) {c : Fin n ⊕ Fin m}
    {s : ℝ} (hs : s ∈ innerTimes c) (h : ∀ k, (γ c s).proj.1 ∈ (D k).region → l k = 0) :
    ∀ᶠ u in 𝓝 s, slideStrands D l γ c u = γ c u := by
  have hc : ContinuousAt (fun u => (γ c u).proj.1) s :=
    continuous_fst.continuousAt.comp (contMDiffAt_proj_comp (hT.contMDiffAt hs)).continuousAt
  have hev : ∀ᶠ u in 𝓝 s, ∀ k, (γ c u).proj.1 ∈ (D k).region → l k = 0 :=
    eventually_all.2 fun k => by
      by_cases hk : (γ c s).proj.1 ∈ (D k).region
      · exact .of_forall fun _ _ => h k hk
      · exact (hc.eventually_mem ((D k).isClosed_region.isOpen_compl.mem_nhds hk)).mono
          fun u hu hu' => absurd hu' hu
  filter_upwards [hev, (isOpen_innerTimes c).mem_nhds hs] with u hu hui
  exact slide_eq_self hD hgood (innerTimes_subset_times c hui) hu

omit [Finite κ] in
/-- Points slid onto a set away from the moving strips were there. -/
lemma slide_eq_self_of_mem (hgood : ∀ k, (D k).IsGood γ) {A : Set F}
    (hA : ∀ k, l k ≠ 0 → Disjoint A (D k).region) {c : Fin n ⊕ Fin m} {s : ℝ} (hs : s ∈ times c)
    (h : (slideStrands D l γ c s).proj.1 ∈ A) :
    slideStrands D l γ c s = γ c s ∧ ∀ k, (γ c s).proj.1 ∈ (D k).region → l k = 0 := by
  have hk : ∀ k, (γ c s).proj.1 ∈ (D k).region → l k = 0 := fun k hk => by_contra fun hl =>
    (hA k hl).notMem_of_mem_left h ((slide_mem_region_iff hD hgood hs k).2 hk)
  exact ⟨slide_eq_self hD hgood hs hk, hk⟩

/-- Sliding keeps admissibility at a line away from the moving strips. -/
theorem IsAdmissibleAt.slide {b : LevelBand F} {r : ℝ} (h : IsAdmissibleAt b r γ) (hT : IsTangle γ)
    (hgood : ∀ k, (D k).IsGood γ) (hA : ∀ k, l k ≠ 0 → Disjoint (b.strip r r) (D k).region) :
    IsAdmissibleAt b r (slideStrands D l γ) := by
  refine ⟨fun c s hs hm => ?_, fun c s hs hm => ?_, fun c c' s hs s' hs' hm hm' e => ?_⟩
  · obtain ⟨he, hk⟩ := slide_eq_self_of_mem hD hgood hA hs hm
    rw [he] at hm
    have hi := hT.mem_innerTimes hs (b.isInteriorPoint (b.strip_subset_range _ _ hm))
    have hev := eventually_slide_eq_self hD hT hgood hi hk
    unfold coordVelocity
    rw [(show (fun u => (b.coords (slideStrands D l γ c u)).1) =ᶠ[𝓝 s] _ from
      hev.mono fun u hu => congrArg (fun p => (b.coords p).1) hu).deriv_eq]
    exact h.transverse c s hs hm
  · obtain ⟨he, -⟩ := slide_eq_self_of_mem hD hgood hA hs hm
    rw [he] at hm ⊢
    exact h.upright c s hs hm
  · obtain ⟨he, -⟩ := slide_eq_self_of_mem hD hgood hA hs hm
    obtain ⟨he', -⟩ := slide_eq_self_of_mem hD hgood hA hs' hm'
    rw [he] at hm e
    rw [he'] at hm' e
    exact h.heights c c' s hs s' hs' hm hm' e

/-- With the fraction one the middle line is crossed at the targets, upright. -/
theorem isAdmissibleAt_slide (hT : IsTangle γ) (hgood : ∀ k, (D k).IsGood γ) {k : κ}
    (hl : l k = 1) : IsAdmissibleAt (D k).band (D k).centre (slideStrands D l γ) := by
  have key : ∀ c, ∀ s ∈ times c,
      (slideStrands D l γ c s).proj.1 ∈ (D k).band.strip (D k).centre (D k).centre →
      ∃ j, (γ c s).proj.1 ∈ (D k).region ∧ s ∈ innerTimes c ∧
        (D k).Passes j ((D k).band.coords (γ c s)) (coordVelocity (D k).band (γ c) s) ∧
        (D k).band.level (γ c s).proj.1 = (D k).centre ∧
        slideStrands D l γ c s = (D k).slidBy 1 j (γ c) s := by
    intro c s hs hm
    have hk := (slide_mem_region_iff hD hgood hs k).1 ((D k).line_subset_region hm)
    obtain ⟨j, hj⟩ := (hgood k).covered c s hs hk
    have he : slideStrands D l γ c s = (D k).slidBy 1 j (γ c) s :=
      hl ▸ slideStrand_of_mem hD hk hj.1
    refine ⟨j, hk, hT.mem_innerTimes hs
      ((D k).band.isInteriorPoint ((D k).band.strip_subset_range _ _ hk)), hj, ?_, he⟩
    rw [← ((D k).level_slidBy 1 j (γ c) s).2, ← he]
    obtain ⟨h₁, h₂⟩ := ((D k).band.mem_strip.1 hm).2
    exact le_antisymm h₂ h₁
  refine ⟨fun c s hs hm => ?_, fun c s hs hm => ?_, fun c c' s hs s' hs' hm hm' e => ?_⟩
  · obtain ⟨j, hk, hi, hj, -, -⟩ := key c s hs hm
    have hev := eventually_slideStrands_eq_slidBy hD (l := l) hT hi hk hj
    have hd := (D k).band.contDiffAt_coords_comp (hT.contMDiffAt hi)
      ((D k).band.strip_subset_range _ _ hk)
    have h₁ : HasDerivAt (fun u => ((D k).band.coords (γ c u)).1.1)
        (coordVelocity (D k).band (γ c) s).1 s :=
      (ContinuousLinearMap.fst ℝ ℝ ℂ).hasFDerivAt.comp_hasDerivAt s
        (hd.fst.differentiableAt (by simp)).hasDerivAt
    have hd' := (D k).band.contDiffAt_coords_comp
      ((contMDiffOn_slideStrands hD (l := l) hT hgood c).contMDiffAt
        (mem_of_superset ((isOpen_innerTimes c).mem_nhds hi) (innerTimes_subset_times c)))
      ((D k).band.strip_subset_range _ _ hm)
    have h₂ : HasDerivAt (fun u => ((D k).band.coords (slideStrands D l γ c u)).1.1)
        (coordVelocity (D k).band (slideStrands D l γ c) s).1 s :=
      (ContinuousLinearMap.fst ℝ ℝ ℂ).hasFDerivAt.comp_hasDerivAt s
        (hd'.fst.differentiableAt (by simp)).hasDerivAt
    rw [h₂.unique (h₁.congr_of_eventuallyEq (hev.mono fun u hu => by
      simp only [hu, Slab.coords_slidBy, Slab.slidCoords]))]
    exact hj.2.1
  · obtain ⟨j, -, -, hj, hx, he⟩ := key c s hs hm
    rw [he]
    refine ((D k).band.vertical_point_iff _ _).2 ?_
    have hβ : (1 : ℝ) * (D k).cutoff ((D k).band.coords (γ c s)).1.1 = 1 := by
      rw [show ((D k).band.coords (γ c s)).1.1 = (D k).centre from hx, Slab.cutoff_centre, one_mul]
    simp only [hβ, slideVector_one]
    simp
  · obtain ⟨j, hk, -, hj, hx, he⟩ := key c s hs hm
    obtain ⟨j', hk', -, hj', hx', he'⟩ := key c' s' hs' hm'
    have hh : ∀ c s j, (D k).band.level (γ c s).proj.1 = (D k).centre →
        ((D k).slidBy 1 j (γ c) s).proj.2 = ((D k).target j).im := fun c s j hx => by
      show (slidePlace (1 * (D k).cutoff ((D k).band.coords (γ c s)).1.1) _ _).im = _
      rw [show ((D k).band.coords (γ c s)).1.1 = (D k).centre from hx, Slab.cutoff_centre, one_mul,
        slidePlace_one]
    rw [he, he', hh c s j hx, hh c' s' j' hx'] at e
    obtain rfl := (D k).target_injective e
    exact (hgood k).separated c c' s hs s' hs' j hk hk' hj.1 hj'.1 (hx.trans hx'.symm)

omit [Finite κ] in
/-- Slabs with the fraction zero may be left out. -/
theorem slideStrands_comp (hgood : ∀ k, (D k).IsGood γ) {κ' : Type*} {g : κ' → κ}
    (hg : Injective g) (hl : ∀ k ∉ range g, l k = 0) {c : Fin n ⊕ Fin m} {s : ℝ}
    (hs : s ∈ times c) :
    slideStrands D l γ c s = slideStrands (D ∘ g) (l ∘ g) γ c s := by
  have hD' : Pairwise (Disjoint on fun k => ((D ∘ g) k).region) := fun i j h => hD (hg.ne h)
  by_cases h : ∃ k, (γ c s).proj.1 ∈ (D (g k)).region
  · obtain ⟨k, hk⟩ := h
    obtain ⟨j, hj⟩ := (hgood (g k)).covered c s hs hk
    rw [show slideStrands D l γ c s = _ from slideStrand_of_mem hD hk hj.1,
      show slideStrands (D ∘ g) (l ∘ g) γ c s = _ from slideStrand_of_mem hD' (k := k) hk hj.1]
    rfl
  · rw [slide_eq_self hD hgood hs fun k hk => hl k fun ⟨k', hk'⟩ => h ⟨k', hk' ▸ hk⟩,
      show slideStrands (D ∘ g) (l ∘ g) γ c s = γ c s from
        slideStrand_of_notMem (not_exists.1 h)]

end Canon.Skein
