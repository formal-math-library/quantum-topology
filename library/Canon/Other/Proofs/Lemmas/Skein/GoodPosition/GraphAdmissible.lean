import Canon.Other.Proofs.Lemmas.Skein.GoodPosition.Reshape

/-!
# Admissibility of reshaped graphs

At a level of its strip a strand graph is admissible exactly when the data there have vertical
vectors and different heights. Reshaping keeps admissibility at lines away from the moved strip, so
a family of data admissible at the levels in the strip gives an admissible step.
-/

noncomputable section

open Set Filter Bundle Function
open scoped Manifold ContDiff Topology

namespace Canon.Skein

/-- At the level `y` the vectors are vertical upwards and the heights differ. -/
structure GraphData.IsAdmissibleLevel {N : ℕ} (G : GraphData N) (y : ℝ) : Prop where
  upright : ∀ j, (G.vector j y).1 = 0 ∧ (G.vector j y).2.re = 0 ∧ 0 < (G.vector j y).2.im
  heights : Injective fun j => (G.place j y).im

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F] {n m N : ℕ} {b : LevelBand F} {a c a' c' : ℝ} {G G' : GraphData N}
  {γ : Strands F n m}

/-- A strand graph with admissible data at a level is admissible there. -/
theorem IsGraphOn.isAdmissibleAt (hγ : IsGraphOn b a c γ G)
    (hT : IsTangle γ) {y : ℝ} (hy : y ∈ Icc a c) (h : G.IsAdmissibleLevel y) :
    IsAdmissibleAt b y γ := by
  have key : ∀ k, ∀ s ∈ times k, (γ k s).proj.1 ∈ b.strip y y →
      (coordVelocity b (γ k) s).1 ≠ 0 ∧ ∃ j, b.coords (γ k s) = G.coordsAt j y := by
    intro k s hs hm
    obtain ⟨hr, hy₁, hy₂⟩ := b.mem_strip.1 hm
    obtain ⟨hv, j, hj⟩ := hγ.covered k s hs (b.strip_mono hy.1 hy.2 hm)
    rw [le_antisymm hy₂ hy₁] at hj
    exact ⟨hv, j, hj⟩
  refine ⟨fun k s hs hm => (key k s hs hm).1, fun k s hs hm => ?_,
    fun k k' s hs s' hs' hm hm' e => ?_⟩
  · obtain ⟨-, j, hj⟩ := key k s hs hm
    rw [← b.point_coords (b.strip_subset_range _ _ hm), hj]
    exact (b.vertical_point_iff _ _).2 (h.upright j)
  · obtain ⟨-, j, hj⟩ := key k s hs hm
    obtain ⟨-, i, hi⟩ := key k' s' hs' hm'
    have him : (G.place j y).im = (G.place i y).im :=
      ((congrArg (fun q => q.1.2.im) hj).symm.trans e).trans (congrArg (fun q => q.1.2.im) hi)
    obtain rfl := h.heights him
    refine hT.sameTime_of_proj_eq hs hs' ?_
    rw [← b.thick_thickInv (b.strip_subset_range _ _ hm),
      ← b.thick_thickInv (b.strip_subset_range _ _ hm')]
    exact congrArg (fun q => b.thick q.1) (hj.trans hi.symm)

/-- The data of admissible strands at a level of the strip are admissible there. -/
theorem IsGraphOn.isAdmissibleLevel (hγ : IsGraphOn b a c γ G) (hG : G.IsProper a c)
    (hT : IsTangle γ) {y : ℝ} (hy : y ∈ Icc a c) (h : IsAdmissibleAt b y γ) :
    G.IsAdmissibleLevel y := by
  have key : ∀ j, ∃ k, ∃ s ∈ times k,
      (γ k s).proj.1 ∈ b.strip y y ∧ b.coords (γ k s) = G.coordsAt j y := fun j => by
    obtain ⟨k, s, hs, hr, hj⟩ := hγ.hit j y hy
    have hl : b.level (γ k s).proj.1 = y := congrArg (fun q => q.1.1) hj
    exact ⟨k, s, hs, b.mem_strip.2 ⟨hr, by simp [hl]⟩, hj⟩
  refine ⟨fun j => ?_, fun j i e => ?_⟩
  · obtain ⟨k, s, hs, hm, hj⟩ := key j
    have hu := h.upright k s hs hm
    rw [← b.point_coords (b.strip_subset_range _ _ hm), hj] at hu
    exact (b.vertical_point_iff _ _).1 hu
  · obtain ⟨k, s, hs, hm, hj⟩ := key j
    obtain ⟨k', s', hs', hm', hi⟩ := key i
    have hh : (γ k s).proj.2 = (γ k' s').proj.2 :=
      ((congrArg (fun q => q.1.2.im) hj).trans e).trans (congrArg (fun q => q.1.2.im) hi).symm
    have he := hT.eq_of_sameTime (h.heights k k' s hs s' hs' hm hm' hh)
    refine hG.injective y hy ?_
    rw [he] at hi
    exact congrArg (fun q => q.1.2) (hj.symm.trans hi)

variable (hγ : IsGraphOn b a c γ G) (hG : G.IsProper a c) (hT : IsTangle γ) (ha : a < a')
  (hc : c' < c) (hG' : G'.IsProper a c) (hGG' : G.AgreeOutside G' a' c')
include hγ hG hT hG' hGG'

omit hG' in
/-- Away from the moved strip the velocities in a band are unchanged. -/
lemma coordVelocity_reshape (b' : LevelBand F) {k : Fin n ⊕ Fin m} {s : ℝ} (hs : s ∈ innerTimes k)
    (hm : (γ k s).proj.1 ∉ b.strip a' c') :
    coordVelocity b' (reshapeStrands b a c G G' γ k) s = coordVelocity b' (γ k) s := by
  have hev := eventually_reshape_eq_self hγ hG hT hGG' (innerTimes_subset_times k hs) hm
  rw [nhdsWithin_eq_nhds.2 (mem_of_superset ((isOpen_innerTimes k).mem_nhds hs)
    (innerTimes_subset_times k))] at hev
  unfold coordVelocity
  exact (show (fun u => (b'.coords (reshapeStrands b a c G G' γ k u)).1) =ᶠ[𝓝 s] _ from
    hev.mono fun u hu => congrArg (fun p => (b'.coords p).1) hu).deriv_eq

include ha hc in
/-- Over the strip the reshaped strands are the graphs of the new data. -/
theorem IsGraphOn.reshape : IsGraphOn b a c (reshapeStrands b a c G G' γ) G' := by
  refine ⟨fun k s hs hm => ?_, fun j x hx => ?_⟩
  · have hm₀ : (γ k s).proj.1 ∈ b.strip a c := (hγ.reshape_mem_strip_iff hG hs).1 hm
    obtain ⟨j, hj, he, hjc⟩ := hγ.coords_reshape hG (G' := G') hs hm₀
    obtain ⟨hr, hlev⟩ := b.mem_strip.1 hm₀
    refine ⟨?_, j, ?_⟩
    · by_cases h : b.level (γ k s).proj.1 ∈ Ioo a c
      · obtain ⟨i, -, -, hne, hv⟩ := eventually_coords_reshape hγ hG hT hG' hs hr h
        rw [hv]
        exact hne
      · rw [coordVelocity_reshape hγ hG hT hGG' b
          (hT.mem_innerTimes hs (b.isInteriorPoint hr)) fun hm' => h
            ⟨ha.trans_le (b.mem_strip.1 hm').2.1, (b.mem_strip.1 hm').2.2.trans_lt hc⟩]
        exact (hγ.covered k s hs hm₀).1
    · rw [show reshapeStrands b a c G G' γ k s = _ from he, b.coords_point, b.proj_point]
      simp [GraphData.coordsAt, LevelBand.thick, LevelBand.level_toFun]
  · obtain ⟨k, s, hs, hr, hj⟩ := hγ.hit j x hx
    have hl : b.level (γ k s).proj.1 = x := congrArg (fun q => q.1.1) hj
    have hm : (γ k s).proj.1 ∈ b.strip a c := b.mem_strip.2 ⟨hr, hl ▸ hx⟩
    have he := reshape_of_mem (G' := G') hG hm (j := j)
      (by rw [hl]; exact congrArg (fun q => q.1.2) hj)
    refine ⟨k, s, hs, by rw [show reshapeStrands b a c G G' γ k s = _ from he]; exact ⟨_, rfl⟩, ?_⟩
    rw [show reshapeStrands b a c G G' γ k s = _ from he, b.coords_point, hl]

omit hG' in
/-- Reshaping keeps admissibility at a line away from the moved strip. -/
theorem IsAdmissibleAt.reshape {b' : LevelBand F} {r : ℝ} (h : IsAdmissibleAt b' r γ)
    (hd : Disjoint (b'.strip r r) (b.strip a' c')) :
    IsAdmissibleAt b' r (reshapeStrands b a c G G' γ) := by
  have key : ∀ k, ∀ s ∈ times k, (reshapeStrands b a c G G' γ k s).proj.1 ∈ b'.strip r r →
      reshapeStrands b a c G G' γ k s = γ k s ∧ (γ k s).proj.1 ∉ b.strip a' c' :=
    fun k s hs hm => by
    have hn : (γ k s).proj.1 ∉ b.strip a' c' := fun h' =>
      hd.notMem_of_mem_left hm ((hγ.reshape_mem_strip_iff hG hs).2 h')
    exact ⟨hγ.reshape_eq_self hG hGG' hs hn, hn⟩
  refine ⟨fun k s hs hm => ?_, fun k s hs hm => ?_, fun k k' s hs s' hs' hm hm' e => ?_⟩
  · obtain ⟨he, hn⟩ := key k s hs hm
    rw [he] at hm
    rw [coordVelocity_reshape hγ hG hT hGG' b'
      (hT.mem_innerTimes hs (b'.isInteriorPoint (b'.strip_subset_range _ _ hm))) hn]
    exact h.transverse k s hs hm
  · obtain ⟨he, -⟩ := key k s hs hm
    rw [he] at hm ⊢
    exact h.upright k s hs hm
  · obtain ⟨he, -⟩ := key k s hs hm
    obtain ⟨he', -⟩ := key k' s' hs' hm'
    rw [he] at hm e
    rw [he'] at hm' e
    exact h.heights k k' s hs s' hs' hm hm' e

end Canon.Skein
