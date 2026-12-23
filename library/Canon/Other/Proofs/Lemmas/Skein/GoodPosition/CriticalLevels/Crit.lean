import Canon.Other.Proofs.Lemmas.Skein.GoodPosition.CriticalLevels.Strip

/-!
# Critical times of the level over a strip

A critical time of a strand over a strip of a band is one at which the velocity of its level
vanishes. Where all of them are non-degenerate there are finitely many in the unit interval.
-/

noncomputable section

open Set Filter Bundle Function
open scoped Manifold ContDiff Topology

namespace Canon.Skein

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F] {n m : ℕ} {γ δ : Strands F n m} {b : LevelBand F} {a c : ℝ}
  {k : Fin n ⊕ Fin m} {s : ℝ}

/-- The level of a strand over a band as a function of the time. -/
def strandLevel (b : LevelBand F) (γ : ℝ → FramedPoint F) (s : ℝ) : ℝ := (b.coords (γ s)).1.1

/-- The critical times in the unit interval of the level over a strip. -/
def critTimes (b : LevelBand F) (a c : ℝ) (γ : Strands F n m) :
    Set ((Fin n ⊕ Fin m) × ℝ) :=
  {z | z.2 ∈ Ico (0 : ℝ) 1 ∧ (γ z.1 z.2).proj.1 ∈ b.strip a c ∧
    deriv (strandLevel b (γ z.1)) z.2 = 0}

/-- All critical times of the level over the strip are non-degenerate. -/
def IsMorseOn (b : LevelBand F) (a c : ℝ) (γ : Strands F n m) : Prop :=
  ∀ z ∈ critTimes b a c γ, deriv (deriv (strandLevel b (γ z.1))) z.2 ≠ 0

namespace IsTangle

variable (hT : IsTangle γ)
include hT

/-- The coordinates are smooth in the time over the band. -/
lemma contDiffAt_coords (hs : s ∈ times k) (hr : (γ k s).proj.1 ∈ b.range) :
    ContDiffAt ℝ ∞ (fun u => b.coords (γ k u)) s :=
  b.contDiffAt_coords_comp (hT.contMDiffAt (hT.mem_innerTimes hs (b.isInteriorPoint hr))) hr

/-- The first velocity in the coordinates is that of the level. -/
lemma coordVelocity_fst (hs : s ∈ times k) (hr : (γ k s).proj.1 ∈ b.range) :
    (coordVelocity b (γ k) s).1 = deriv (strandLevel b (γ k)) s :=
  (((ContinuousLinearMap.fst ℝ ℝ ℂ).hasFDerivAt.comp_hasDerivAt s
    ((hT.contDiffAt_coords hs hr).fst.differentiableAt (by simp)).hasDerivAt).deriv).symm

/-- A strand in a strip has a time in the half open unit interval there. -/
lemma exists_sameTime_mem_Ico (hs : s ∈ times k) (hr : (γ k s).proj.1 ∈ b.range) :
    ∃ s₀ ∈ Ico (0 : ℝ) 1, SameTime k s₀ k s := by
  rcases k with i | i
  · exact ⟨Int.fract s, ⟨Int.fract_nonneg s, Int.fract_lt_one s⟩, rfl, ⌊s⌋,
      (Int.fract_add_floor s).symm, fun h => by simp at h⟩
  · have := hT.mem_innerTimes hs (b.isInteriorPoint hr)
    exact ⟨s, Ioo_subset_Ico_self this, .refl _ _⟩

/-- The level functions of equal points differ by a shift of the time. -/
lemma strandLevel_add {k' : Fin n ⊕ Fin m} {s' : ℝ} (h : SameTime k s k' s') :
    strandLevel b (γ k') = fun u => strandLevel b (γ k) (u - (s' - s)) := by
  obtain ⟨rfl, j, rfl, hj⟩ := h
  funext u
  rcases k with i | i
  · refine congrArg (fun p => (b.coords p).1.1) ?_
    simpa using ((hT.loops.periodic i).sub_int_mul_eq (x := u) j).symm
  · simp [hj rfl]

/-- Off the critical times the level is transversal. -/
theorem isTransverseAt_of_critTimes {y : ℝ} (hy : y ∈ Icc a c)
    (h : ∀ z ∈ critTimes b a c γ, strandLevel b (γ z.1) z.2 ≠ y) : IsTransverseAt b y γ := by
  intro k s hs hm e
  have hr := b.strip_subset_range _ _ hm
  obtain ⟨s₀, hs₀, hst⟩ := hT.exists_sameTime_mem_Ico hs hr
  have he := hT.eq_of_sameTime hst
  have hv := hT.coordVelocity_eq b hst
  have hs₀' : s₀ ∈ times k := Icc_subset_times k (Ico_subset_Icc_self hs₀)
  obtain ⟨h₁, h₂⟩ := (b.mem_strip.1 hm).2
  refine h (k, s₀) ⟨hs₀, he ▸ b.strip_mono hy.1 hy.2 hm, ?_⟩ ?_
  · rw [← hT.coordVelocity_fst hs₀' (he ▸ hr), ← hv]
    exact e
  · show strandLevel b (γ k) s₀ = y
    rw [strandLevel, ← he]
    exact le_antisymm h₂ h₁

/-- The critical times of a transversal level are not there. -/
lemma strandLevel_ne_of_isTransverseAt {y : ℝ} (hy : IsTransverseAt b y γ)
    {z : (Fin n ⊕ Fin m) × ℝ} (hz : z ∈ critTimes b a c γ) : strandLevel b (γ z.1) z.2 ≠ y := by
  obtain ⟨hI, hm, hd⟩ := hz
  intro e
  have hs := Icc_subset_times z.1 (Ico_subset_Icc_self hI)
  have hr := b.strip_subset_range _ _ hm
  refine hy _ _ hs (b.mem_strip.2 ⟨hr, ?_⟩) ((hT.coordVelocity_fst hs hr).trans hd)
  exact ⟨e.ge, e.le⟩

/-- Non-degenerate critical times are finitely many. -/
theorem finite_critTimes (hM : IsMorseOn b a c γ) : (critTimes b a c γ).Finite := by
  suffices h : ∀ k, {s | (k, s) ∈ critTimes b a c γ}.Finite by
    exact ((finite_univ (α := Fin n ⊕ Fin m)).biUnion fun k _ =>
      (h k).image (Prod.mk k)).subset fun z hz => mem_biUnion (mem_univ z.1) ⟨z.2, hz, rfl⟩
  intro k
  set S := {s | s ∈ Icc (0 : ℝ) 1 ∧ (γ k s).proj.1 ∈ b.strip a c}
  have hS : IsCompact S := isCompact_Icc.of_isClosed_subset
    (ContinuousOn.preimage_isClosed_of_isClosed (f := fun u => (γ k u).proj.1) (fun s hs =>
      (hT.continuousWithinAt_base (Icc_subset_times k hs)).mono (Icc_subset_times k))
        isClosed_Icc (b.isClosed_strip a c)) inter_subset_left
  have hd : ∀ s ∈ S, ContDiffAt ℝ ∞ (deriv (strandLevel b (γ k))) s := fun s hs => by
    have := (hT.contDiffAt_coords (Icc_subset_times k hs.1)
      (b.strip_subset_range _ _ hs.2)).fst.fst
    exact ((this.fderiv_right (m := ∞) le_rfl).clm_apply contDiffAt_const).congr_of_eventuallyEq
      (.of_forall fun u => fderiv_apply_one_eq_deriv.symm)
  set Z := {s | s ∈ S ∧ deriv (strandLevel b (γ k)) s = 0}
  have hZ : IsCompact Z := hS.of_isClosed_subset
    (ContinuousOn.preimage_isClosed_of_isClosed (f := deriv (strandLevel b (γ k)))
      (fun s hs => (hd s hs).continuousAt.continuousWithinAt) hS.isClosed isClosed_singleton)
    inter_subset_left
  have hiso : ∀ s ∈ Z, {u | u ∈ Z → u = s} ∈ 𝓝 s := by
    rintro s ⟨hs, he⟩
    obtain ⟨s₀, hs₀, hst⟩ := hT.exists_sameTime_mem_Ico (Icc_subset_times k hs.1)
      (b.strip_subset_range _ _ hs.2)
    have hne : deriv (deriv (strandLevel b (γ k))) s ≠ 0 := by
      have hf := hT.strandLevel_add (b := b) hst
      have hd₁ : ∀ u, deriv (strandLevel b (γ k)) u = deriv (strandLevel b (γ k)) (u - (s - s₀)) :=
        fun u => by
          conv_lhs => rw [hf]
          exact deriv_comp_sub_const _ _ _
      rw [show deriv (strandLevel b (γ k)) =
        fun u => deriv (strandLevel b (γ k)) (u - (s - s₀)) from funext hd₁, deriv_comp_sub_const,
        sub_sub_cancel]
      refine hM (k, s₀) ⟨hs₀, hT.eq_of_sameTime hst ▸ hs.2, ?_⟩
      have := hd₁ s
      rw [sub_sub_cancel] at this
      exact this.symm.trans he
    filter_upwards [eventually_nhdsWithin_iff.1
      (((hd s hs).differentiableAt (by simp)).hasDerivAt.eventually_ne (c := (0 : ℝ)) hne)]
      with u hu hu'
    by_contra h
    exact hu h hu'.2
  obtain ⟨t, -, ht⟩ := hZ.elim_nhds_subcover _ hiso
  refine t.finite_toSet.subset fun s hs => ?_
  obtain ⟨hI, hm, he⟩ := hs
  have hsZ : s ∈ Z := ⟨⟨Ico_subset_Icc_self hI, hm⟩, he⟩
  obtain ⟨i, hi, hi'⟩ := mem_iUnion₂.1 (ht hsZ)
  exact hi' hsZ ▸ hi

end IsTangle

end Canon.Skein
