import Canon.Other.Proofs.Lemmas.Skein.GoodPosition.CriticalLevels.Keeps
import Canon.Other.Proofs.Lemmas.Skein.GoodPosition.SlideSteps

/-!
# Slides between two lines

A slide in a slab between two lines keeps these lines and the levels of all points, so also the
critical times. It makes the strands admissible at the middle of the slab.
-/

noncomputable section

open Set Filter Bundle Function
open scoped Manifold ContDiff Topology

namespace Canon.Skein

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F] {n m : ℕ} {γ δ : Strands F n m} {b : LevelBand F} {a c a' c' : ℝ}

/-- The strands slid fully in one slab. -/
def slidStrands (D : Slab F) (γ : Strands F n m) : Strands F n m :=
  slideStrands (fun _ : Unit => D) (fun _ => 1) γ

omit [IsManifold (𝓡∂ 2) ∞ F] in
/-- The critical times of a smaller strip are those with their level in it. -/
lemma critTimes_sub (ha : a ≤ a') (hc : c' ≤ c) : critTimes b a' c' γ =
    {z ∈ critTimes b a c γ | strandLevel b (γ z.1) z.2 ∈ Icc a' c'} := by
  ext z
  constructor
  · rintro ⟨hI, hm, hd⟩
    exact ⟨⟨hI, b.strip_mono ha hc hm, hd⟩, (b.mem_strip.1 hm).2⟩
  · rintro ⟨⟨hI, hm, hd⟩, hl⟩
    exact ⟨hI, b.mem_strip.2 ⟨b.strip_subset_range _ _ hm, hl⟩, hd⟩

omit [IsManifold (𝓡∂ 2) ∞ F] in
/-- Non-degeneracy passes to a smaller strip. -/
lemma IsMorseOn.mono (h : IsMorseOn b a c γ) (ha : a ≤ a') (hc : c' ≤ c) :
    IsMorseOn b a' c' γ := fun z hz => by
  rw [critTimes_sub ha hc] at hz
  exact h z hz.1

/-- Strands over the band at the same times and levels have the same critical times. -/
lemma critTimes_eq_of_levels (hT : IsTangle γ)
    (hr : ∀ k, ∀ s ∈ times k, ((δ k s).proj.1 ∈ b.range ↔ (γ k s).proj.1 ∈ b.range))
    (hl : ∀ k, ∀ s ∈ times k, strandLevel b (δ k) s = strandLevel b (γ k) s) :
    critTimes b a c δ = critTimes b a c γ ∧ (IsMorseOn b a c γ → IsMorseOn b a c δ) := by
  have hev : ∀ k, ∀ s ∈ times k, (γ k s).proj.1 ∈ b.range →
      strandLevel b (δ k) =ᶠ[𝓝 s] strandLevel b (γ k) := fun k s hs hrs =>
    ((isOpen_innerTimes k).eventually_mem (hT.mem_innerTimes hs (b.isInteriorPoint hrs))).mono
      fun u hu => hl k u (innerTimes_subset_times k hu)
  have hstrip : ∀ k, ∀ s ∈ times k,
      ((δ k s).proj.1 ∈ b.strip a c ↔ (γ k s).proj.1 ∈ b.strip a c) := fun k s hs => by
    rw [b.mem_strip, b.mem_strip, hr k s hs]
    refine and_congr_right fun _ => ?_
    rw [show b.level (δ k s).proj.1 = b.level (γ k s).proj.1 from hl k s hs]
  have key : critTimes b a c δ = critTimes b a c γ := by
    ext ⟨k, s⟩
    refine and_congr_right fun hI => ?_
    have hs := Icc_subset_times k (Ico_subset_Icc_self hI)
    rw [hstrip k s hs]
    exact and_congr_right fun hm => by
      rw [(hev k s hs (b.strip_subset_range _ _ hm)).deriv_eq]
  refine ⟨key, fun hM z hz => ?_⟩
  rw [key] at hz
  rw [(hev z.1 z.2 (Icc_subset_times _ (Ico_subset_Icc_self hz.1))
    (b.strip_subset_range _ _ hz.2.1)).deriv.deriv_eq]
  exact hM z hz

section Slab

variable {D : Slab F} (hgood : D.IsGood γ)
include hgood

omit [IsManifold (𝓡∂ 2) ∞ F] in
/-- A slide keeps the band and the level of every point. -/
lemma slidStrands_level {k : Fin n ⊕ Fin m} {s : ℝ} (hs : s ∈ times k) :
    ((slidStrands D γ k s).proj.1 ∈ D.band.range ↔ (γ k s).proj.1 ∈ D.band.range) ∧
      strandLevel D.band (slidStrands D γ k) s = strandLevel D.band (γ k) s := by
  have hD : Pairwise (Disjoint on fun _ : Unit => D.region) :=
    fun i j h => absurd (Subsingleton.elim i j) h
  rcases slide_cases hD (l := fun _ => (1 : ℝ)) (fun _ => hgood) hs with
    ⟨-, he⟩ | ⟨-, j, hk, -, he⟩
  · rw [strandLevel, strandLevel, show slidStrands D γ k s = γ k s from he]
    exact ⟨Iff.rfl, rfl⟩
  · rw [strandLevel, strandLevel, show slidStrands D γ k s = _ from he]
    exact ⟨iff_of_true (D.level_slidBy _ _ _ _).1 (D.band.strip_subset_range _ _ hk),
      (D.level_slidBy _ _ _ _).2⟩

/-- Near a time out of the slab a slid strand stays. -/
lemma eventually_slidStrands_eq (hT : IsTangle γ) {k : Fin n ⊕ Fin m} {s : ℝ}
    (hs : s ∈ innerTimes k) (hn : (γ k s).proj.1 ∉ D.region) :
    ∀ᶠ u in 𝓝 s, slidStrands D γ k u = γ k u :=
  eventually_slide_eq_self (D := fun _ : Unit => D) (l := fun _ => 1)
    (fun i j h => absurd (Subsingleton.elim i j) h) hT (fun _ => hgood) hs
    fun _ hk => absurd hk hn

end Slab

variable {ι : Type*} [Finite ι] [DecidableEq ι] {B : ι → LevelBand F} {V : Type*}
  {hb : Pairwise (Disjoint on fun e => (B e).range)} {v : StatedTangle F → V} {e : ι} {y y' : ℝ}
  {σ : Fin m × Bool → ℤˣ}

/-- **Slides keep the lines**: a slide in a slab between two lines keeps them and makes the strands
admissible at the middle line. -/
theorem keepsLines_slidStrands (hP : IsStepInvariant B v) (hT : IsTangle γ)
    (hA : IsAdmissible B (lineLevels e y) γ) (hA' : IsAdmissible B (lineLevels e y') γ) {D : Slab F}
    (hband : D.band = B e) (hgood : D.IsGood γ) (hy : y < D.centre - D.width)
    (hy' : D.centre + D.width < y') :
    KeepsLines hb v e y y' σ hT (slidStrands D γ) ∧
      IsAdmissible B (lineLevels e D.centre) (slidStrands D γ) := by
  have hD : Pairwise (Disjoint on fun _ : Unit => D.region) :=
    fun i j h => absurd (Subsingleton.elim i j) h
  have h0 : ∀ _ : Unit, (0 : ℝ) ∈ Icc (0 : ℝ) 1 := fun _ => ⟨le_rfl, zero_le_one⟩
  have h1 : ∀ _ : Unit, (1 : ℝ) ∈ Icc (0 : ℝ) 1 := fun _ => ⟨zero_le_one, le_rfl⟩
  have hn : ∀ {z}, z < D.centre - D.width ∨ D.centre + D.width < z →
      z ∉ Icc (D.centre - D.width) (D.centre + D.width) := fun hz hm => by
    rcases hz with hz | hz <;> linarith [hm.1, hm.2]
  have hdis : ∀ {z}, z ∉ Icc (D.centre - D.width) (D.centre + D.width) → ∀ i,
      Disjoint ((B i).strip (lineLevels e z i) (lineLevels e z i)) D.region := fun hz i => by
    rw [Slab.region, hband]
    exact disjoint_line_strip hb hz i
  have hadm : ∀ {z}, z ∉ Icc (D.centre - D.width) (D.centre + D.width) →
      IsAdmissible B (lineLevels e z) γ → ∀ l : Unit → ℝ,
        IsAdmissible B (lineLevels e z) (slideStrands (fun _ => D) l γ) := fun hz h l i =>
    (h i).slide hD hT (fun _ => hgood) fun _ _ => hdis hz i
  have hTδ : IsTangle (slidStrands D γ) := isTangle_slide hD hT (fun _ => hgood) h1
  have hval : ∀ {z}, z ∉ Icc (D.centre - D.width) (D.centre + D.width) →
      IsAdmissible B (lineLevels e z) γ →
      lineValue hb v e z hT σ = lineValue hb v e z hTδ σ := fun hz h =>
    (levelValue_eq_of_step hP (StatedTangle.isAdmissibleStep_ofStrands hT
      (isTangle_slide hD hT (fun _ => hgood) h0)
      (fun k s hs => slide_eq_self hD (fun _ => hgood) hs fun _ _ => rfl) h)).trans
    (levelValue_eq_of_step hP (isAdmissibleStep_slide hD hT (fun _ => hgood) h0 h1
      fun τ _ => hadm hz h _))
  obtain ⟨hc, hM⟩ := critTimes_eq_of_levels (b := B e) (a := y) (c := y') hT
    (δ := slidStrands D γ) (fun k s hs => hband ▸ (slidStrands_level hgood hs).1)
    fun k s hs => hband ▸ (slidStrands_level hgood hs).2
  refine ⟨⟨hTδ, hadm (hn (.inl hy)) hA _, hadm (hn (.inr hy')) hA' _, hval (hn (.inl hy)) hA,
    hval (hn (.inr hy')) hA', hc, hM⟩, isAdmissible_lineLevels.2 ⟨fun i hi => ?_, ?_⟩⟩
  · refine ((isAdmissible_lineLevels.1 hA).1 i hi).slide hD hT (fun _ => hgood) fun _ _ => ?_
    exact Disjoint.mono ((B i).strip_subset_range _ _)
      ((D.band.strip_subset_range _ _).trans (by rw [hband])) (hb hi)
  · exact hband ▸ isAdmissibleAt_slide hD hT (fun _ => hgood) (k := ()) rfl

end Canon.Skein
