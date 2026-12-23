import Canon.Other.Proofs.Lemmas.Skein.GoodPosition.GatedLevels
import Canon.Other.Proofs.Lemmas.Skein.GoodPosition.SlideSteps

/-!
# Intervals of regular levels

A tangle admissible at two levels of a band and transverse to all levels between takes one value at
them: short intervals are gated, and sliding in thin slabs makes the levels between them admissible
without leaving the gates or changing the values at the two levels.
-/

noncomputable section

open Set Filter Bundle Function
open scoped Manifold ContDiff Topology

namespace Canon.Skein

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F] {n m N : ℕ} {b : LevelBand F} {a c : ℝ} {gate : Fin N → Set ℂ}
  {γ : Strands F n m}

omit [IsManifold (𝓡∂ 2) ∞ F] in
/-- Gates also serve a smaller interval. -/
lemma IsGatedOn.mono (h : IsGatedOn b a c gate γ) {a' c' : ℝ} (ha : a ≤ a') (hc : c' ≤ c) :
    IsGatedOn b a' c' gate γ :=
  ⟨h.isOpen_gate, h.convex_gate, h.disjoint_gate, h.height_mem,
    fun k s hs hm => h.covered k s hs (b.strip_mono ha hc hm),
    fun k k' s hs s' hs' j hm hm' =>
      h.separated k k' s hs s' hs' j (b.strip_mono ha hc hm) (b.strip_mono ha hc hm')⟩

omit [IsManifold (𝓡∂ 2) ∞ F] in
/-- A good slab gates its strip. -/
lemma Slab.IsGood.isGatedOn {D : Slab F} (h : D.IsGood γ) :
    IsGatedOn D.band (D.centre - D.width) (D.centre + D.width) D.gate γ :=
  ⟨D.isOpen_gate, D.convex_gate, D.disjoint_gate, D.height_mem,
    fun k s hs hm => let ⟨j, hj, hv, _⟩ := h.covered k s hs hm; ⟨hv, j, hj⟩, h.separated⟩

/-- Sliding in a slab whose gates lie in gates keeps the strands in those. -/
theorem IsGatedOn.slide (h : IsGatedOn b a c gate γ) (hT : IsTangle γ) {D : Slab F}
    (hD : D.band = b) (hgood : D.IsGood γ) (hsub : ∀ j, ∃ g, D.gate j ⊆ gate g) (l : Unit → ℝ)
    (hl : ∀ u, l u ∈ Icc (0 : ℝ) 1) :
    IsGatedOn b a c gate (slideStrands (fun _ : Unit => D) l γ) := by
  subst hD
  have hd : Pairwise (Disjoint on fun _ : Unit => D.region) :=
    fun i j hij => absurd (Subsingleton.elim i j) hij
  have key : ∀ k, ∀ s ∈ times k,
      (slideStrands (fun _ : Unit => D) l γ k s).proj.1 ∈ D.band.strip a c →
      (γ k s).proj.1 ∈ D.band.strip a c ∧
      D.band.level (slideStrands (fun _ : Unit => D) l γ k s).proj.1 =
        D.band.level (γ k s).proj.1 ∧
      (coordVelocity D.band (slideStrands (fun _ : Unit => D) l γ k) s).1 =
        (coordVelocity D.band (γ k) s).1 ∧
      ∀ g, (D.band.coords (slideStrands (fun _ : Unit => D) l γ k s)).1.2 ∈ gate g ↔
        (D.band.coords (γ k s)).1.2 ∈ gate g := by
    intro k s hs hm
    rcases slide_cases hd (l := l) (fun _ => hgood) hs with ⟨hn, he⟩ | ⟨⟨⟩, j, hk, hj, he⟩
    · rw [he] at hm
      refine ⟨hm, by rw [he], ?_, fun g => by rw [he]⟩
      have hi := hT.mem_innerTimes hs (D.band.isInteriorPoint (D.band.strip_subset_range _ _ hm))
      have hev := eventually_slide_eq_self hd (l := l) hT (fun _ => hgood) hi
        fun u hu => absurd hu (hn u)
      unfold coordVelocity
      rw [(show (fun u => (D.band.coords (slideStrands (fun _ : Unit => D) l γ k u)).1) =ᶠ[𝓝 s] _
        from hev.mono fun u hu => congrArg (fun p => (D.band.coords p).1) hu).deriv_eq]
    · have hlev := (D.level_slidBy (l ()) j (γ k) s).2
      obtain ⟨hr, -⟩ := D.band.mem_strip.1 hk
      have hm' : (γ k s).proj.1 ∈ D.band.strip a c :=
        D.band.mem_strip.2 ⟨hr, hlev ▸ he ▸ (D.band.mem_strip.1 hm).2⟩
      have hi := hT.mem_innerTimes hs (D.band.isInteriorPoint hr)
      have hev := eventually_slideStrands_eq_slidBy hd (l := l) hT hi (k := ()) hk hj
      refine ⟨hm', by rw [he]; exact hlev, ?_, fun g => ?_⟩
      · have hd₁ := D.band.contDiffAt_coords_comp (hT.contMDiffAt hi) hr
        have h₁ : HasDerivAt (fun u => (D.band.coords (γ k u)).1.1)
            (coordVelocity D.band (γ k) s).1 s :=
          (ContinuousLinearMap.fst ℝ ℝ ℂ).hasFDerivAt.comp_hasDerivAt s
            (hd₁.fst.differentiableAt (by simp)).hasDerivAt
        have hd₂ := D.band.contDiffAt_coords_comp
          ((contMDiffOn_slideStrands hd (l := l) hT (fun _ => hgood) k).contMDiffAt
            (mem_of_superset ((isOpen_innerTimes k).mem_nhds hi) (innerTimes_subset_times k)))
          (D.band.strip_subset_range _ _ hm)
        have h₂ : HasDerivAt
            (fun u => (D.band.coords (slideStrands (fun _ : Unit => D) l γ k u)).1.1)
            (coordVelocity D.band (slideStrands (fun _ : Unit => D) l γ k) s).1 s :=
          (ContinuousLinearMap.fst ℝ ℝ ℂ).hasFDerivAt.comp_hasDerivAt s
            (hd₂.fst.differentiableAt (by simp)).hasDerivAt
        exact h₂.unique (h₁.congr_of_eventuallyEq (hev.mono fun u hu => by
          simp only [hu, Slab.coords_slidBy, Slab.slidCoords]))
      · obtain ⟨g₀, hg₀⟩ := hsub j
        have hnew : (D.band.coords (slideStrands (fun _ : Unit => D) l γ k s)).1.2 ∈ D.gate j := by
          rw [he, Slab.coords_slidBy]
          exact slidePlace_mem (D.convex_gate j) (D.cutoff_mul_mem (hl ()) _) (D.target_mem j) hj.1
        constructor <;> intro hmem
        · obtain rfl : g = g₀ := by_contra fun hne =>
            (h.disjoint_gate hne).notMem_of_mem_left hmem (hg₀ hnew)
          exact hg₀ hj.1
        · obtain rfl : g = g₀ := by_contra fun hne =>
            (h.disjoint_gate hne).notMem_of_mem_left hmem (hg₀ hj.1)
          exact hg₀ hnew
  refine ⟨h.isOpen_gate, h.convex_gate, h.disjoint_gate, h.height_mem, fun k s hs hm => ?_,
    fun k k' s hs s' hs' g hm hm' hg hg' e => ?_⟩
  · obtain ⟨h₁, -, h₃, h₄⟩ := key k s hs hm
    obtain ⟨hv, g, hg⟩ := h.covered k s hs h₁
    exact ⟨by rwa [h₃], g, (h₄ g).2 hg⟩
  · obtain ⟨h₁, h₂, -, h₄⟩ := key k s hs hm
    obtain ⟨h₁', h₂', -, h₄'⟩ := key k' s' hs' hm'
    exact h.separated k k' s hs s' hs' g h₁ h₁' ((h₄ g).1 hg) ((h₄' g).1 hg')
      (h₂.symm.trans (e.trans h₂'))

variable {ι : Type*} [Finite ι] [DecidableEq ι] {b : ι → LevelBand F} {V : Type*}
  {hb : Pairwise (Disjoint on fun e => (b e).range)} {v : StatedTangle F → V}
  (hP : IsStepInvariant b v)
include hP

omit [DecidableEq ι] in
/-- Sliding in a slab off the lines of some levels keeps their value. -/
lemma levelValue_slide (hT : IsTangle γ) {D : Slab F}
    (hd : Pairwise (Disjoint on fun _ : Unit => D.region)) (hgood : D.IsGood γ)
    {σ : Fin m × Bool → ℤˣ} {r : ι → ℝ} (hA : IsAdmissible b r γ)
    (hr : ∀ i, Disjoint ((b i).strip (r i) (r i)) D.region) :
    IsAdmissible b r (slideStrands (fun _ : Unit => D) (fun _ => 1) γ) ∧
      levelValue hb v r (StatedTangle.ofStrands γ hT σ) = levelValue hb v r
        (slideTangle hd hT (fun _ => hgood) (fun _ => 1) (fun _ => ⟨zero_le_one, le_rfl⟩) σ) := by
  have hall : ∀ l : Unit → ℝ, IsAdmissible b r (slideStrands (fun _ : Unit => D) l γ) := fun l i =>
    (hA i).slide hd hT (fun _ => hgood) fun _ _ => hr i
  refine ⟨hall _, (levelValue_eq_of_step hP ?_).trans (levelValue_eq_of_step hP
    (isAdmissibleStep_slide hd hT (fun _ => hgood) (l := fun _ => (0 : ℝ)) (l' := fun _ => (1 : ℝ))
      (σ := σ) (fun _ => ⟨le_rfl, zero_le_one⟩) (fun _ => ⟨zero_le_one, le_rfl⟩)
      fun τ _ => hall _))⟩
  refine StatedTangle.isAdmissibleStep_of_isRenumbering (a := Equiv.refl (Fin n))
    (a' := Equiv.refl (Fin m)) (t := fun _ => false) ?_
    (fun i u => congrArg (fun u => σ (i, u)) (Bool.false_xor u)) ?_
  · unfold slideTangle
    rw [StatedTangle.strands_ofStrands, StatedTangle.strands_ofStrands]
    exact IsRenumbering.of_eqOn fun k s hs => slide_eq_self hd (fun _ => hgood) hs fun _ _ => rfl
  · rw [StatedTangle.strands_ofStrands]
    exact hA

variable (hS : IsSliceInvariant b v)
include hS

/-- A chain of gated intervals gives one value at its ends. -/
lemma levelValue_eq_of_chain {e : ι} : ∀ (M : ℕ) (t : ℕ → ℝ) (α : StatedTangle F),
    (∀ i ≤ M, t i < t (i + 1)) →
    (∀ i ≤ M, ∃ (N : ℕ) (gate : Fin N → Set ℂ) (a c : ℝ), a < t i ∧ t (i + 1) < c ∧
      IsGatedOn (b e) a c gate α.strands) →
    IsAdmissible b (update (fun _ => 0) e (t 0)) α.strands →
    IsAdmissible b (update (fun _ => 0) e (t (M + 1))) α.strands →
    levelValue hb v (update (fun _ => 0) e (t 0)) α =
      levelValue hb v (update (fun _ => 0) e (t (M + 1))) α := by
  intro M
  induction M with
  | zero =>
    intro t α ht hg h h'
    obtain ⟨N, gate, a, c, ha, hc, hg⟩ := hg 0 le_rfl
    exact levelValue_eq_of_isGatedOn hP hS hg (ht 0 le_rfl) ha hc h h'
  | succ M ih =>
    intro t α ht hg h h'
    obtain ⟨N₀, g₀, a₀, c₀, ha₀, hc₀, hg₀⟩ := hg 0 (Nat.zero_le _)
    obtain ⟨N₁, g₁, a₁, c₁, ha₁, hc₁, hg₁⟩ := hg 1 (by omega)
    set r := t 1
    have ht0 : t 0 < r := ht 0 (Nat.zero_le _)
    have ht1 : r < t 2 := ht 1 (by omega)
    have hmono : ∀ j, j ≤ M + 2 → ∀ i, i ≤ j → t i ≤ t j := fun j => by
      induction j with
      | zero => intro _ i hi; obtain rfl := Nat.le_zero.1 hi; exact le_rfl
      | succ j ihj =>
        intro hj i hi
        rcases Nat.lt_or_ge i (j + 1) with hij | hij
        · exact (ihj (by omega) i (by omega)).trans (ht j (by omega)).le
        · obtain rfl : i = j + 1 := by omega
          exact le_rfl
    set γ := α.strands
    have hT := α.isTangle_strands
    have hr₀ : r ∈ Icc a₀ c₀ := ⟨(ha₀.trans ht0).le, hc₀.le⟩
    have hr₁ : r ∈ Icc a₁ c₁ := ⟨ha₁.le, (ht1.trans hc₁).le⟩
    have hline : ∀ {a c : ℝ}, r ∈ Icc a c → (b e).strip r r ⊆ (b e).strip a c := fun hr =>
      (b e).strip_mono hr.1 hr.2
    have htr : IsTransverseAt (b e) r γ := fun k s hs hm => (hg₀.covered k s hs (hline hr₀ hm)).1
    set W : ℂ → Set ℂ := fun P => (⋃ g ∈ {g | P ∈ g₀ g}, g₀ g) ∩ ⋃ g ∈ {g | P ∈ g₁ g}, g₁ g
    obtain ⟨η, hη, hη0, hη1⟩ : ∃ η > (0 : ℝ), t 0 + η < r ∧ r + 2 * η < t 2 :=
      ⟨min (r - t 0) (t 2 - r) / 3, by
        have := lt_min (sub_pos.2 ht0) (sub_pos.2 ht1); positivity,
        by linarith [min_le_left (r - t 0) (t 2 - r), sub_pos.2 ht0],
        by linarith [min_le_right (r - t 0) (t 2 - r), sub_pos.2 ht1]⟩
    obtain ⟨D, hband, hcentre, hwidth, hsub, hgoodev⟩ := exists_slab_subset (U := (univ : Set ℝ))
      isOpen_univ (G := fun k (q : ℝ × ℝ) => γ k q.2) hT.contMDiffOn_family (fun _ _ => hT)
      (x₀ := 0) (mem_univ _) htr hη (W := W) fun k s hs hm => by
        obtain ⟨-, g, hgm⟩ := hg₀.covered k s hs (hline hr₀ hm)
        obtain ⟨-, g', hgm'⟩ := hg₁.covered k s hs (hline hr₁ hm)
        exact inter_mem
          (mem_of_superset ((hg₀.isOpen_gate g).mem_nhds hgm) (subset_biUnion_of_mem hgm))
          (mem_of_superset ((hg₁.isOpen_gate g').mem_nhds hgm') (subset_biUnion_of_mem hgm'))
    have hgood : D.IsGood γ := hgoodev.self_of_nhds
    have hd : Pairwise (Disjoint on fun _ : Unit => D.region) :=
      fun i j hij => absurd (Subsingleton.elim i j) hij
    have hsub₀ : ∀ j, ∃ g, D.gate j ⊆ g₀ g := fun j => by
      obtain ⟨k, s, hs, hm, hj⟩ := hsub j
      obtain ⟨-, g, hgm⟩ := hg₀.covered k s hs (hline hr₀ hm)
      refine ⟨g, fun P hP => ?_⟩
      obtain ⟨g', hg', hP'⟩ := mem_iUnion₂.1 (hj hP).1
      obtain rfl : g' = g := by_contra fun hne =>
        (hg₀.disjoint_gate hne).notMem_of_mem_left hg' hgm
      exact hP'
    have hsub₁ : ∀ j, ∃ g, D.gate j ⊆ g₁ g := fun j => by
      obtain ⟨k, s, hs, hm, hj⟩ := hsub j
      obtain ⟨-, g, hgm⟩ := hg₁.covered k s hs (hline hr₁ hm)
      refine ⟨g, fun P hP => ?_⟩
      obtain ⟨g', hg', hP'⟩ := mem_iUnion₂.1 (hj hP).2
      obtain rfl : g' = g := by_contra fun hne =>
        (hg₁.disjoint_gate hne).notMem_of_mem_left hg' hgm
      exact hP'
    set α₁ := slideTangle hd hT (fun _ => hgood) (fun _ => 1) (fun _ => ⟨zero_le_one, le_rfl⟩)
      α.state
    have hstr : α₁.strands = slideStrands (fun _ : Unit => D) (fun _ => 1) γ :=
      StatedTangle.strands_ofStrands _ _ _
    have hreg : ∀ z, (z < r - η ∨ r + η < z) → ∀ i,
        Disjoint ((b i).strip (update (fun _ => (0 : ℝ)) e z i) (update (fun _ => (0 : ℝ)) e z i))
          D.region := fun z hz i => by
      rw [Slab.region, hband, hcentre]
      by_cases hi : i = e
      · subst hi
        rw [update_self]
        refine disjoint_left.2 fun x hx hx' => ?_
        obtain ⟨h₁, h₂⟩ := ((b i).mem_strip.1 hx).2
        obtain ⟨h₃, h₄⟩ := ((b i).mem_strip.1 hx').2
        rcases hz with hz | hz <;> linarith
      · exact Disjoint.mono ((b i).strip_subset_range _ _) ((b e).strip_subset_range _ _) (hb hi)
    have hkeep : ∀ z, (z < r - η ∨ r + η < z) →
        IsAdmissible b (update (fun _ => 0) e z) γ →
        IsAdmissible b (update (fun _ => 0) e z) α₁.strands ∧
          levelValue hb v (update (fun _ => 0) e z) α =
            levelValue hb v (update (fun _ => 0) e z) α₁ := fun z hz hzadm =>
      let h := levelValue_slide hP hT hd hgood (σ := α.state) hzadm (hreg z hz)
      ⟨hstr ▸ h.1, h.2⟩
    obtain ⟨hA₀, hV₀⟩ := hkeep (t 0) (.inl (by linarith)) h
    obtain ⟨hA₂, hV₂⟩ := hkeep (t (M + 1 + 1))
      (.inr (by linarith [hmono (M + 1 + 1) le_rfl 2 (by omega)])) h'
    have hAr : IsAdmissible b (update (fun _ => 0) e r) α₁.strands := fun i => by
      by_cases hi : i = e
      · subst hi
        rw [update_self, hstr, ← hband, ← hcentre]
        exact isAdmissibleAt_slide hd hT (fun _ => hgood) (k := ()) rfl
      · have := hA₀ i
        rwa [update_of_ne hi] at this ⊢
    rw [hV₀, hV₂, levelValue_eq_of_isGatedOn hP hS (hg := hstr ▸ hg₀.slide hT hband hgood hsub₀ _
      fun _ => ⟨zero_le_one, le_rfl⟩) ht0 ha₀ hc₀ hA₀ hAr]
    refine ih (fun i => t (i + 1)) α₁ (fun i hi => ht (i + 1) (by omega)) (fun i hi => ?_) hAr hA₂
    rcases Nat.eq_zero_or_pos i with rfl | hi0
    · exact ⟨N₁, g₁, a₁, c₁, ha₁, hc₁, hstr ▸ hg₁.slide hT hband hgood hsub₁ _
        fun _ => ⟨zero_le_one, le_rfl⟩⟩
    obtain ⟨N', g', a', c', ha', hc', hg'⟩ := hg (i + 1) (by omega)
    have h2 : t 2 ≤ t (i + 1) := hmono (i + 1) (by omega) 2 (by omega)
    have hsum : r + η < t (i + 1) := by linarith
    obtain ⟨a'', ha''₁, ha''₂⟩ := exists_between (max_lt ha' hsum)
    refine ⟨N', g', a'', c', ha''₂, hc', ?_⟩
    have hg'' := hg'.mono (a' := a'') (le_of_max_le_left ha''₁.le) le_rfl
    have hout : ∀ k, ∀ s ∈ times k, (slideStrands (fun _ : Unit => D) (fun _ => 1) γ k s).proj.1 ∈
        (b e).strip a'' c' → (γ k s).proj.1 ∉ D.region ∧
          slideStrands (fun _ : Unit => D) (fun _ => 1) γ k s = γ k s := fun k s hs hm => by
      rcases slide_cases hd (l := fun _ => (1 : ℝ)) (fun _ => hgood) hs with
        ⟨hn, he⟩ | ⟨⟨⟩, j, hk, -, he⟩
      · exact ⟨hn (), he⟩
      · exfalso
        have hl := (D.level_slidBy 1 j (γ k) s).2
        rw [← he, hband] at hl
        rw [Slab.region, hband, hcentre] at hk
        have h₁ := ((b e).mem_strip.1 hk).2.2
        have h₂ := ((b e).mem_strip.1 hm).2.1
        linarith [le_max_right a' (r + η)]
    rw [hstr]
    refine ⟨hg''.isOpen_gate, hg''.convex_gate, hg''.disjoint_gate, hg''.height_mem,
      fun k s hs hm => ?_, fun k k' s hs s' hs' g hm hm' => ?_⟩
    · obtain ⟨hn, he⟩ := hout k s hs hm
      rw [he] at hm ⊢
      have hi := hT.mem_innerTimes hs ((b e).isInteriorPoint ((b e).strip_subset_range _ _ hm))
      have hev := eventually_slide_eq_self hd (l := fun _ => (1 : ℝ)) hT (fun _ => hgood) hi
        fun _ hu => absurd hu hn
      obtain ⟨hv, hj⟩ := hg''.covered k s hs hm
      refine ⟨?_, hj⟩
      unfold coordVelocity at hv ⊢
      rwa [(show (fun u => ((b e).coords (slideStrands (fun _ : Unit => D) (fun _ => 1) γ k u)).1)
        =ᶠ[𝓝 s] _ from hev.mono fun u hu => congrArg (fun p => ((b e).coords p).1) hu).deriv_eq]
    · obtain ⟨-, he⟩ := hout k s hs hm
      obtain ⟨-, he'⟩ := hout k' s' hs' hm'
      rw [he] at hm ⊢
      rw [he'] at hm' ⊢
      exact hg''.separated k k' s hs s' hs' g hm hm'

/-- **Regular levels**: levels of a band between which a tangle is transverse give one value. -/
theorem levelValue_eq_of_isTransverseAt {e : ι} {α : StatedTangle F} {y y' : ℝ} (hyy : y < y')
    (h : IsAdmissible b (update (fun _ => 0) e y) α.strands)
    (h' : IsAdmissible b (update (fun _ => 0) e y') α.strands)
    (hreg : ∀ z ∈ Icc y y', IsTransverseAt (b e) z α.strands) :
    levelValue hb v (update (fun _ => 0) e y) α = levelValue hb v (update (fun _ => 0) e y') α := by
  have hloc : ∀ z ∈ Icc y y', ∃ (N : ℕ) (gate : Fin N → Set ℂ) (w : ℝ), 0 < w ∧
      IsGatedOn (b e) (z - w) (z + w) gate α.strands := fun z hz => by
    obtain ⟨D, hband, hcentre, -, hgood⟩ := exists_slab (U := (univ : Set ℝ)) isOpen_univ
      (G := fun k (q : ℝ × ℝ) => α.strands k q.2) α.isTangle_strands.contMDiffOn_family
      (fun _ _ => α.isTangle_strands) (x₀ := 0) (mem_univ _) (hreg z hz) one_pos
    refine ⟨D.numGates, D.gate, D.width, D.width_pos, ?_⟩
    rw [← hcentre, ← hband]
    exact hgood.self_of_nhds.isGatedOn
  choose! N gate w hw hgated using hloc
  obtain ⟨δ, hδ, hcover⟩ := lebesgue_number_lemma_of_metric isCompact_Icc
    (c := fun z : Icc y y' => Ioo (z.1 - w z.1) (z.1 + w z.1)) (fun _ => isOpen_Ioo)
    fun z hz => mem_iUnion.2 ⟨⟨z, hz⟩, by linarith [hw z hz], by linarith [hw z hz]⟩
  obtain ⟨M, hM⟩ := exists_nat_gt ((y' - y) / δ)
  set d := (y' - y) / (M + 1)
  have hd : 0 < d := div_pos (sub_pos.2 hyy) (by positivity)
  have hdδ : d < δ := by
    rw [div_lt_iff₀ (by positivity)]
    rw [div_lt_iff₀ hδ] at hM
    nlinarith
  set t : ℕ → ℝ := fun i => y + i * d
  have hlast : t (M + 1) = y' := by
    simp only [t, d]; push_cast; field_simp; ring
  have hfirst : t 0 = y := by simp [t]
  rw [← hfirst, ← hlast]
  refine levelValue_eq_of_chain hP hS M t α (fun i _ => by simp only [t]; push_cast; linarith)
    (fun i hi => ?_) (by rwa [hfirst]) (by rwa [hlast])
  have hiM : (i : ℝ) ≤ M := Nat.cast_le.2 hi
  have hi0 : (0 : ℝ) ≤ i := Nat.cast_nonneg i
  have hmem : t i ∈ Icc y y' := by
    rw [← hlast]
    simp only [t]
    push_cast
    constructor <;> nlinarith
  obtain ⟨⟨z, hz⟩, hball⟩ := hcover (t i) hmem
  have h₁ := hball (Metric.mem_ball_self hδ)
  have h₂ := hball (show t (i + 1) ∈ Metric.ball (t i) δ by
    rw [Metric.mem_ball, Real.dist_eq, show t (i + 1) - t i = d by simp only [t]; push_cast; ring,
      abs_of_pos hd]
    exact hdδ)
  exact ⟨N z, gate z, z - w z, z + w z, h₁.1, h₂.2, hgated z hz⟩

end Canon.Skein
