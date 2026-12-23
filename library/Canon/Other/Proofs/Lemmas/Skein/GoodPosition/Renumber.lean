import Canon.Other.Proofs.Lemmas.Skein.GoodPosition.SlideAdmissible

/-!
# Renumbered and reversed strands

Strands that differ by a renumbering of the components and reversals of some of them are good for
the same slabs, and their slid strands differ in the same way.
-/

noncomputable section

open Set Filter Bundle Function
open scoped Manifold ContDiff Topology

namespace Canon.Skein

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F] {n m n' m' : ℕ}

/-- The reversal of a strand sends `s` to this number less `s`. -/
def turnSum : Fin n ⊕ Fin m → ℝ := Sum.elim (fun _ => 0) fun _ => 1

/-- The time of a strand, reversed where `r` says so. -/
def turnTime (r : Fin n ⊕ Fin m → Bool) (c : Fin n ⊕ Fin m) (s : ℝ) : ℝ :=
  if r c then turnSum c - s else s

/-- Turning a time twice gives it back. -/
lemma turnTime_turnTime (r : Fin n ⊕ Fin m → Bool) (c : Fin n ⊕ Fin m) (s : ℝ) :
    turnTime r c (turnTime r c s) = s := by
  unfold turnTime
  split_ifs <;> ring

/-- A turned time is a time. -/
lemma turnTime_mem_times (r : Fin n ⊕ Fin m → Bool) {c : Fin n ⊕ Fin m} {s : ℝ}
    (hs : s ∈ times c) : turnTime r c s ∈ times c := by
  rcases c with i | i
  · trivial
  · obtain ⟨h₁, h₂⟩ : (0 : ℝ) ≤ s ∧ s ≤ 1 := hs
    show turnTime r (.inr i) s ∈ Icc (0 : ℝ) 1
    unfold turnTime
    simp only [turnSum, Sum.elim_inr]
    split_ifs <;> constructor <;> linarith

/-- The strands `δ` are the strands `γ` renumbered by `a` and `a'` and turned where `r` says. -/
def IsRenumbering (a : Fin n ≃ Fin n') (a' : Fin m ≃ Fin m') (r : Fin n ⊕ Fin m → Bool)
    (γ : Strands F n m) (δ : Strands F n' m') : Prop :=
  ∀ c, ∀ s ∈ times c, δ (Equiv.sumCongr a a' c) (turnTime r c s) = γ c s

variable {a : Fin n ≃ Fin n'} {a' : Fin m ≃ Fin m'} {r : Fin n ⊕ Fin m → Bool}
  {γ : Strands F n m} {δ : Strands F n' m'}

omit [IsManifold (𝓡∂ 2) ∞ F] in
/-- Times correspond under a renumbering. -/
lemma times_sumCongr (a : Fin n ≃ Fin n') (a' : Fin m ≃ Fin m') (c : Fin n ⊕ Fin m) :
    times (Equiv.sumCongr a a' c) = times c ∧
      innerTimes (Equiv.sumCongr a a' c) = innerTimes c := by
  cases c <;> exact ⟨rfl, rfl⟩

omit [IsManifold (𝓡∂ 2) ∞ F] in
/-- Every parameter of the renumbered strands comes from one of the strands. -/
lemma IsRenumbering.exists_eq (h : IsRenumbering a a' r γ δ) {c' : Fin n' ⊕ Fin m'} {s' : ℝ}
    (hs : s' ∈ times c') : ∃ c, ∃ s ∈ times c, Equiv.sumCongr a a' c = c' ∧ turnTime r c s = s' ∧
      δ c' s' = γ c s := by
  set c := (Equiv.sumCongr a a').symm c'
  have hc : Equiv.sumCongr a a' c = c' := Equiv.apply_symm_apply _ _
  have hs' : s' ∈ times c := by
    rw [← (times_sumCongr a a' c).1, hc]
    exact hs
  refine ⟨c, turnTime r c s', turnTime_mem_times r hs', hc, turnTime_turnTime r c s', ?_⟩
  have := h c _ (turnTime_mem_times r hs')
  rwa [turnTime_turnTime, hc] at this

omit [IsManifold (𝓡∂ 2) ∞ F] in
/-- One point of the strands gives one point of the renumbered strands. -/
lemma SameTime.turn {c d : Fin n ⊕ Fin m} {s t : ℝ} (h : SameTime c s d t) :
    SameTime (Equiv.sumCongr a a' c) (turnTime r c s) (Equiv.sumCongr a a' d) (turnTime r d t) := by
  obtain ⟨rfl, k, rfl, hk⟩ := h
  refine ⟨rfl, if r c then -k else k, ?_, fun h => ?_⟩
  · unfold turnTime
    split_ifs <;> push_cast <;> ring
  · have : c.isRight := by
      rcases c with i | i
      · simp at h
      · rfl
    split_ifs <;> simp [hk this]

omit [IsManifold (𝓡∂ 2) ∞ F] in
/-- The velocities in the coordinates agree up to sign at inner times. -/
lemma IsRenumbering.coordVelocity (h : IsRenumbering a a' r γ δ) (b : LevelBand F)
    {c : Fin n ⊕ Fin m} {s : ℝ} (hs : s ∈ innerTimes c) :
    coordVelocity b (δ (Equiv.sumCongr a a' c)) (turnTime r c s) =
      if r c then -coordVelocity b (γ c) s else coordVelocity b (γ c) s := by
  have hev : (fun u => (b.coords (γ c u)).1) =ᶠ[𝓝 s]
      fun u => (b.coords (δ (Equiv.sumCongr a a' c) (turnTime r c u))).1 := by
    filter_upwards [(isOpen_innerTimes c).mem_nhds hs] with u hu
    rw [h c u (innerTimes_subset_times c hu)]
  set g := fun u => (b.coords (δ (Equiv.sumCongr a a' c) u)).1
  show deriv g (turnTime r c s) = if r c then -deriv (fun u => (b.coords (γ c u)).1) s
    else deriv (fun u => (b.coords (γ c u)).1) s
  rw [hev.deriv_eq]
  by_cases hr : r c
  · simp only [hr, ↓reduceIte, turnTime]
    rw [deriv_comp_const_sub (f := g), neg_neg]
  · simp [hr, turnTime, g]

omit [IsManifold (𝓡∂ 2) ∞ F] in
/-- The condition to pass a gate does not see the direction of the strand. -/
lemma Slab.passes_neg {D : Slab F} {j : Fin D.numGates} {e : (ℝ × ℂ) × (ℝ × ℂ)} {v : ℝ × ℂ}
    (h : D.Passes j e v) : D.Passes j e (-v) := by
  obtain ⟨h₁, h₂, h₃⟩ := h
  refine ⟨h₁, by simpa using h₂, ?_⟩
  have : residual (-v).1 (-v).2 e.2 = residual v.1 v.2 e.2 := by
    simp only [residual, Prod.fst_neg, Prod.snd_neg, div_neg]
    module
  rwa [this]

/-- Goodness for a slab does not see numbering or direction. -/
lemma IsRenumbering.isGood (h : IsRenumbering a a' r γ δ) (hT : IsTangle γ) {D : Slab F}
    (hD : D.IsGood γ) : D.IsGood δ := by
  refine ⟨fun c' s' hs' hm => ?_, fun c' d' s' hs' t' ht' j hm hm' hj hj' hl => ?_⟩
  · obtain ⟨c, s, hs, rfl, rfl, he⟩ := h.exists_eq hs'
    rw [he] at hm ⊢
    obtain ⟨j, hj⟩ := hD.covered c s hs hm
    refine ⟨j, ?_⟩
    rw [h.coordVelocity D.band
      (hT.mem_innerTimes hs (D.band.isInteriorPoint (D.band.strip_subset_range _ _ hm)))]
    split_ifs
    exacts [D.passes_neg hj, hj]
  · obtain ⟨c, s, hs, rfl, rfl, he⟩ := h.exists_eq hs'
    obtain ⟨d, t, ht, rfl, rfl, he'⟩ := h.exists_eq ht'
    rw [he] at hm hj hl
    rw [he'] at hm' hj' hl
    exact (hD.separated c d s hs t ht j hm hm' hj hj' hl).turn

/-- Sliding commutes with renumbering and turning. -/
lemma IsRenumbering.slide (h : IsRenumbering a a' r γ δ) (hT : IsTangle γ) {κ : Type*}
    {D : κ → Slab F} (hD : Pairwise (Disjoint on fun k => (D k).region))
    (hgood : ∀ k, (D k).IsGood γ) (l : κ → ℝ) :
    IsRenumbering a a' r (slideStrands D l γ) (slideStrands D l δ) := by
  intro c s hs
  rcases slide_cases hD (l := l) hgood hs with ⟨hn, he⟩ | ⟨k, j, hk, hj, he⟩
  · rw [he, show slideStrands D l δ (Equiv.sumCongr a a' c) (turnTime r c s) =
        δ (Equiv.sumCongr a a' c) (turnTime r c s) from
      slideStrand_of_notMem (by rwa [h c s hs]), h c s hs]
  · have hi := hT.mem_innerTimes hs
      ((D k).band.isInteriorPoint ((D k).band.strip_subset_range _ _ hk))
    rw [he, show slideStrands D l δ (Equiv.sumCongr a a' c) (turnTime r c s) =
        (D k).slidBy (l k) j (δ (Equiv.sumCongr a a' c)) (turnTime r c s) from
      slideStrand_of_mem hD (by rwa [h c s hs]) (by rw [h c s hs]; exact hj.1)]
    simp only [Slab.slidBy, h c s hs, h.coordVelocity (D k).band hi]
    split_ifs
    · rw [Slab.slidCoords_neg]
    · rfl

end Canon.Skein
