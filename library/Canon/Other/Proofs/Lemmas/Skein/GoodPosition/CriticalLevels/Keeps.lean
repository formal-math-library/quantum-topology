import Canon.Other.Proofs.Lemmas.Skein.GoodPosition.CriticalLevels.Window

/-!
# Moves that keep two lines and the critical times between them

A move of strands keeps the values and admissibility at two lines of a band and the critical times
of the level between them. Changes in a window inside the strip are such moves when the old and the
new level have their only critical time in the window at its centre.
-/

noncomputable section

open Set Filter Bundle Function
open scoped Manifold ContDiff Topology

namespace Canon.Skein

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F] {ι : Type*} [Finite ι] [DecidableEq ι] {B : ι → LevelBand F}
  {V : Type*} {hb : Pairwise (Disjoint on fun e => (B e).range)} {v : StatedTangle F → V}
  {n m : ℕ} {γ δ ζ : Strands F n m} {e : ι} {y y' : ℝ} {σ : Fin m × Bool → ℤˣ}

variable (hb) in
/-- The strands `δ` have the values of `γ` at the two lines, are admissible there if `γ` is, and
have the same critical times between them, still non-degenerate. -/
structure KeepsLines (v : StatedTangle F → V) (e : ι) (y y' : ℝ) (σ : Fin m × Bool → ℤˣ)
    {γ : Strands F n m} (hT : IsTangle γ) (δ : Strands F n m) : Prop where
  isTangle : IsTangle δ
  lower_adm : IsAdmissible B (lineLevels e y) δ
  upper_adm : IsAdmissible B (lineLevels e y') δ
  lower_value : lineValue hb v e y hT σ = lineValue hb v e y isTangle σ
  upper_value : lineValue hb v e y' hT σ = lineValue hb v e y' isTangle σ
  crit : critTimes (B e) y y' δ = critTimes (B e) y y' γ
  morse : IsMorseOn (B e) y y' γ → IsMorseOn (B e) y y' δ

/-- Two moves in succession are a move. -/
lemma KeepsLines.trans {hT : IsTangle γ} (h : KeepsLines hb v e y y' σ hT δ)
    (h' : KeepsLines hb v e y y' σ h.isTangle ζ) : KeepsLines hb v e y y' σ hT ζ :=
  ⟨h'.isTangle, h'.lower_adm, h'.upper_adm, h.lower_value.trans h'.lower_value,
    h.upper_value.trans h'.upper_value, h'.crit.trans h.crit, h'.morse ∘ h.morse⟩

variable {k₀ : Fin n ⊕ Fin m} {s₀ η η' R : ℝ} {q : ℝ × ℂ} {f : ℝ → (ℝ × ℂ) × (ℝ × ℂ)}
  {b : LevelBand F} {a c : ℝ}

omit [Finite ι] [DecidableEq ι] [IsManifold (𝓡∂ 2) ∞ F] in
/-- The level at a window time is the first coordinate of the curve. -/
lemma deriv_strandLevel_window (u : ℝ) :
    deriv (strandLevel b (γ k₀)) (s₀ + u) =
      deriv (fun x => (windowCurve b γ k₀ s₀ x).1.1) u :=
  (deriv_comp_const_add (f := strandLevel b (γ k₀)) s₀ u).symm

omit [Finite ι] [DecidableEq ι] in
/-- A time in a window that is critical in the unit interval is the centre, if no other time of
the window is critical. -/
lemma eq_centre_of_critical (hT : IsTangle γ)
    (hs₀ : s₀ ∈ Ico (0 : ℝ) 1) {k : Fin n ⊕ Fin m} {s : ℝ}
    (hzero : ∀ u ∈ Ioo (-η) η, u ≠ 0 → deriv (fun x => (windowCurve b γ k₀ s₀ x).1.1) u ≠ 0)
    (hs : s ∈ Ico (0 : ℝ) 1) (hw : InWindow k₀ s₀ η k s)
    (hd : deriv (strandLevel b (γ k)) s = 0) : (k, s) = (k₀, s₀) := by
  obtain ⟨u, hu, hst⟩ := hw
  have hu0 : u = 0 := by
    by_contra hu0
    refine hzero u hu hu0 ?_
    rw [← deriv_strandLevel_window]
    rw [hT.strandLevel_add (b := b) hst, deriv_comp_sub_const] at hd
    simpa using hd
  obtain ⟨rfl, j, rfl, -⟩ := hst
  rw [hu0, add_zero] at hs ⊢
  have h1 : (j : ℝ) < ((1 : ℤ) : ℝ) := by push_cast; linarith [hs₀.1, hs.2]
  have h2 : ((-1 : ℤ) : ℝ) < (j : ℝ) := by push_cast; linarith [hs₀.2, hs.1]
  have h1' := Int.cast_lt.1 h1
  have h2' := Int.cast_lt.1 h2
  obtain rfl : j = 0 := by omega
  simp

omit [Finite ι] [DecidableEq ι] in
/-- The levels near a critical time outside the window stay. -/
lemma eventually_strandLevel_window (W : IsWindowAt b γ k₀ s₀ η q R) (hT : IsTangle γ)
    (Hd : IsWindowData b γ k₀ s₀ η η' q R f) {k : Fin n ⊕ Fin m} {s : ℝ} (hs : s ∈ times k)
    (hr : (γ k s).proj.1 ∈ b.range) (h : ¬InWindow k₀ s₀ η k s) :
    strandLevel b (windowStrands b γ k₀ s₀ η q R f k) =ᶠ[𝓝 s] strandLevel b (γ k) :=
  (Hd.eventually_eq_self W hT (hT.mem_innerTimes hs (b.isInteriorPoint hr)) hr h).mono
    fun _ hx => congrArg (fun p => (b.coords p).1.1) hx

omit [Finite ι] [DecidableEq ι] in
/-- A change in a window with the same critical time keeps the critical times of a strip. -/
theorem critTimes_windowStrands (W : IsWindowAt b γ k₀ s₀ η q R) (hT : IsTangle γ)
    (Hd : IsWindowData b γ k₀ s₀ η η' q R f) (hac : Icc (q.1 - R) (q.1 + R) ⊆ Icc a c)
    (hs₀ : (k₀, s₀) ∈ critTimes b a c γ)
    (hzero : ∀ u ∈ Ioo (-η) η, u ≠ 0 → deriv (fun x => (windowCurve b γ k₀ s₀ x).1.1) u ≠ 0)
    (hzero' : ∀ u ∈ Ioo (-η) η, u ≠ 0 → deriv (fun x => (f x).1.1) u ≠ 0)
    (hf0 : deriv (fun x => (f x).1.1) 0 = 0) :
    critTimes b a c (windowStrands b γ k₀ s₀ η q R f) = critTimes b a c γ ∧
      (deriv (deriv fun x => (f x).1.1) 0 ≠ 0 → IsMorseOn b a c γ →
        IsMorseOn b a c (windowStrands b γ k₀ s₀ η q R f)) := by
  set δ := windowStrands b γ k₀ s₀ η q R f
  have hT' : IsTangle δ := Hd.isTangle W hT
  have W' := Hd.isWindowAt W hT
  have hlev : ∀ u ∈ Ioo (-η) η, (fun x => (windowCurve b δ k₀ s₀ x).1.1) =ᶠ[𝓝 u]
      fun x => (f x).1.1 := fun u hu =>
    (isOpen_Ioo.eventually_mem hu).mono fun x hx =>
      congrArg (fun p => p.1.1) (Hd.coords_eq W hT hx)
  have h0 : (0 : ℝ) ∈ Ioo (-η) η := ⟨neg_lt_zero.2 W.pos, W.pos⟩
  have hzδ : ∀ u ∈ Ioo (-η) η, u ≠ 0 → deriv (fun x => (windowCurve b δ k₀ s₀ x).1.1) u ≠ 0 :=
    fun u hu hu0 => by rw [(hlev u hu).deriv_eq]; exact hzero' u hu hu0
  have hstrip : ∀ k, ∀ s ∈ times k,
      ((δ k s).proj.1 ∈ b.strip a c ↔ (γ k s).proj.1 ∈ b.strip a c) := fun k s hs => by
    have H := Hd.isStripData W hT
    refine Iff.trans (H.mem_strip_iff hs) ?_
    rw [b.mem_strip]
    refine and_congr_right fun hr => ?_
    by_cases hm : (γ k s).proj.1 ∈ b.strip (q.1 - R) (q.1 + R)
    · exact iff_of_true (hac (H.level_mem k s hs hm)) (hac (b.mem_strip.1 hm).2)
    · rw [H.eq_coords k s hs hr hm]
      rfl
  have hc₀ : (k₀, s₀) ∈ critTimes b a c δ := by
    obtain ⟨hI, hm, -⟩ := hs₀
    refine ⟨hI, (hstrip _ _ (Icc_subset_times _ (Ico_subset_Icc_self hI))).2 hm, ?_⟩
    show deriv (strandLevel b (δ k₀)) s₀ = 0
    rw [← add_zero s₀, deriv_strandLevel_window, (hlev 0 h0).deriv_eq, hf0]
  have key : critTimes b a c δ = critTimes b a c γ := by
    ext ⟨k, s⟩
    constructor
    · intro hz
      by_cases hw : InWindow k₀ s₀ η k s
      · rw [eq_centre_of_critical hT' hs₀.1 hzδ hz.1 hw hz.2.2]
        exact hs₀
      · obtain ⟨hI, hm, hd⟩ := hz
        have hs := Icc_subset_times k (Ico_subset_Icc_self hI)
        have hm' := (hstrip k s hs).1 hm
        exact ⟨hI, hm', (eventually_strandLevel_window W hT Hd hs
          (b.strip_subset_range _ _ hm') hw).deriv_eq ▸ hd⟩
    · intro hz
      by_cases hw : InWindow k₀ s₀ η k s
      · rw [eq_centre_of_critical hT hs₀.1 hzero hz.1 hw hz.2.2]
        exact hc₀
      · obtain ⟨hI, hm, hd⟩ := hz
        have hs := Icc_subset_times k (Ico_subset_Icc_self hI)
        exact ⟨hI, (hstrip k s hs).2 hm, (eventually_strandLevel_window W hT Hd hs
          (b.strip_subset_range _ _ hm) hw).deriv_eq.trans hd⟩
  refine ⟨key, fun hf2 hM => ?_⟩
  rintro ⟨k, s⟩ hz
  by_cases hw : InWindow k₀ s₀ η k s
  · rw [eq_centre_of_critical hT' hs₀.1 hzδ hz.1 hw hz.2.2]
    have he : deriv (strandLevel b (δ k₀)) =
        fun x => deriv (fun y => (windowCurve b δ k₀ s₀ y).1.1) (x - s₀) := funext fun x => by
      rw [← deriv_strandLevel_window (b := b) (γ := δ)]
      ring_nf
    show deriv (deriv (strandLevel b (δ k₀))) s₀ ≠ 0
    rw [he, deriv_comp_sub_const, sub_self, (hlev 0 h0).deriv.deriv_eq]
    exact hf2
  · rw [key] at hz
    obtain ⟨hI, hm, -⟩ := id hz
    show deriv (deriv (strandLevel b (δ k))) s ≠ 0
    rw [(eventually_strandLevel_window W hT Hd (Icc_subset_times k (Ico_subset_Icc_self hI))
      (b.strip_subset_range _ _ hm) hw).deriv.deriv_eq]
    exact hM _ hz

/-- **Moves in a window**: mixtures that may be put into a window inside the strip, with the same
critical time, keep the lines. -/
theorem keepsLines_windowStrands (hP : IsStepInvariant B v) (hT : IsTangle γ)
    (hA : IsAdmissible B (lineLevels e y) γ) (hA' : IsAdmissible B (lineLevels e y') γ)
    (W : IsWindowAt (B e) γ k₀ s₀ η q R) (hy : y < q.1 - R) (hy' : q.1 + R < y')
    (Hd : ∀ l ∈ Icc (0 : ℝ) 1, IsWindowData (B e) γ k₀ s₀ η η' q R
      fun u => (1 - l) • windowCurve (B e) γ k₀ s₀ u + l • f u)
    (hs₀ : (k₀, s₀) ∈ critTimes (B e) y y' γ)
    (hzero : ∀ u ∈ Ioo (-η) η, u ≠ 0 → deriv (fun x => (windowCurve (B e) γ k₀ s₀ x).1.1) u ≠ 0)
    (hzero' : ∀ u ∈ Ioo (-η) η, u ≠ 0 → deriv (fun x => (f x).1.1) u ≠ 0)
    (hf0 : deriv (fun x => (f x).1.1) 0 = 0)
    (hf2 : IsMorseOn (B e) y y' γ → deriv (deriv fun x => (f x).1.1) 0 ≠ 0) :
    IsWindowData (B e) γ k₀ s₀ η η' q R f ∧
      KeepsLines hb v e y y' σ hT (windowStrands (B e) γ k₀ s₀ η q R f) := by
  have H : IsWindowData (B e) γ k₀ s₀ η η' q R f := by simpa using Hd 1 ⟨zero_le_one, le_rfl⟩
  have hmix : ∀ l ∈ Icc (0 : ℝ) 1, IsStripData (B e) (q.1 - R) (q.1 + R) γ
      (mixCoords (B e) γ (windowCoords (B e) γ k₀ s₀ η f) l) := fun l hl => by
    rw [mixCoords_windowCoords hT]
    exact (Hd l hl).isStripData W hT
  have hn : y ∉ Icc (q.1 - R) (q.1 + R) := fun h => hy.not_ge h.1
  have hn' : y' ∉ Icc (q.1 - R) (q.1 + R) := fun h => hy'.not_ge h.2
  obtain ⟨hc, hM⟩ := critTimes_windowStrands W hT H
    (Icc_subset_Icc hy.le hy'.le) hs₀ hzero hzero' hf0
  have hs := H.isStripData W hT
  exact ⟨H, H.isTangle W hT,
    fun i => hs.isAdmissibleAt hT (hA i) (disjoint_line_strip hb hn i),
    fun i => hs.isAdmissibleAt hT (hA' i) (disjoint_line_strip hb hn' i),
    lineValue_strip hP hn hT hmix hA hs σ, lineValue_strip hP hn' hT hmix hA' hs σ, hc,
    fun h => hM (hf2 h) h⟩

end Canon.Skein
