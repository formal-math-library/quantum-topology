import Canon.Other.Proofs.Lemmas.Skein.IntervalBundle.DoubleSmoothing
import Mathlib.Tactic.Module

/-!
# The bracket of a diagram

A function of crossingless links that changes by the factor of each change in discs inside an open
set of the surface extends to all links with regular shadows whose crossings lie in that set, by
resolving the crossings in windows inside it. The value does not depend on the resolutions chosen,
satisfies the crossing relation in every resolution in a window there and changes by the same
factors. The bracket itself is the case of the whole surface.
-/

noncomputable section

open Set Filter Function Bundle Topology Module
open scoped Manifold ContDiff

namespace Canon

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold J ∞ M]
  {o : ManifoldOrientation J M} {p : M → F}
  {R : Type*} [CommRing R] {G : Type*} [AddCommGroup G] [Module R G]
  {A : Rˣ} {w : Skein.TurnForms o}

namespace FramedLink

variable (I A w) in
/-- The value of a link with `n` crossings: the crossings are resolved one after the other by
chosen resolutions in windows inside the given set and the given function is applied to the
results. -/
def bracketStep (p : M → F) (U : Set F) (b : FramedLink J M → G) : ℕ → FramedLink J M → G
  | 0, L => b L
  | n + 1, L =>
    open Classical in
    if h : ∃ (W : FibreWindow I o p) (LA LB : FramedLink J M),
        range W.base ⊆ U ∧ W.IsResolution w L LA LB then
      (A : R) • bracketStep p U b n h.choose_spec.choose +
        (↑A⁻¹ : R) • bracketStep p U b n h.choose_spec.choose_spec.choose
    else 0

variable (I A w) in
/-- The extension of a function of crossingless links to all links with crossings in the given set
by resolving crossings there. -/
def bracketOn (p : M → F) (U : Set F) (b : FramedLink J M → G) (L : FramedLink J M) : G :=
  bracketStep I A w p U b (L.shadowCrossings p).ncard L

variable (I A w) in
/-- The extension of a function of crossingless links to all links by resolving crossings. -/
abbrev bracket (p : M → F) (b : FramedLink J M → G) (L : FramedLink J M) : G :=
  bracketOn I A w p univ b L

omit [FiniteDimensional ℝ E] [IsManifold I ∞ F] in
/-- A link without crossing has the given value. -/
lemma bracketOn_of_shadowCrossings_eq_empty {U : Set F} {b : FramedLink J M → G}
    {L : FramedLink J M} (h : L.shadowCrossings p = ∅) : bracketOn I A w p U b L = b L := by
  simp [bracketOn, h, bracketStep]

omit [FiniteDimensional ℝ E] [IsManifold I ∞ F] in
/-- A link without crossing has the given value. -/
lemma bracket_of_shadowCrossings_eq_empty {b : FramedLink J M → G} {L : FramedLink J M}
    (h : L.shadowCrossings p = ∅) : bracket I A w p b L = b L :=
  bracketOn_of_shadowCrossings_eq_empty h

variable [T2Space F] [T2Space M] {s : F → M} {b : FramedLink J M → G}
  {L L' LA LB LA' LB' : FramedLink J M}

/-- Two links with the same points differ by a change in no disc. -/
theorem isDiscChange_of_image_eq (w : Skein.TurnForms o) (hE : finrank ℝ E = 2)
    (hps : IsIntervalBundleWithZeroSection I J p s) (hr : L.IsRegularShadow I p)
    (h : L'.image = L.image) (W : Fin 0 → FibreWindow I o p) : IsDiscChange W L L' := by
  refine ⟨fun a => a.elim0, ⟨0, by norm_num, by simp [h]⟩, by simp only [shadowCrossings, h],
    fun x hx => ?_, fun j => j.elim0⟩
  obtain ⟨R₀, SA, SB, hR0, -, hR⟩ :=
    FibreWindow.exists_isResolution hE hps w hr hx univ_mem
  obtain ⟨U, hU0, -, hU, -⟩ := hR.exists_crossingWindow
  refine ⟨U, hU0.trans hR0, hU, ?_⟩
  obtain ⟨h₁, h₂, hc₁, hc₂, hlt, e⟩ := hU
  exact ⟨h₁, h₂, hc₁, hc₂, hlt, by rw [h]; exact e⟩

omit [FiniteDimensional ℝ E] [IsManifold I ∞ F] [T2Space F] [T2Space M] in
/-- The factor of no change is one. -/
lemma changeFactor_zero {W : Fin 0 → FibreWindow I o p}
    (h : Skein.halfTurns I w p L' = Skein.halfTurns I w p L) :
    changeFactor I A w W L L' = 1 := by
  simp [changeFactor, h]

variable (hE : finrank ℝ E = 2) (hps : IsIntervalBundleWithZeroSection I J p s) {O : Set F}
include hE hps

omit hE in
/-- Resolutions at one crossing of two links that differ by a change in discs away from it, with
both core squares in one disc of a common crossing window, give links that differ by a change in
one more disc. -/
theorem IsDiscChange.bracket_smoothing {n : ℕ}
    (hinv : ∀ ⦃k : ℕ⦄ (W : Fin k → FibreWindow I o p) (T T' : FramedLink J M),
      (∀ j, (W j).closedDisc 1 ⊆ O) → T.IsRegularShadow I p → T'.IsRegularShadow I p →
      T.shadowCrossings p ⊆ O → (T.shadowCrossings p).ncard = n → IsDiscChange W T T' →
      bracketOn I A w p O b T = changeFactor I A w W T T' • bracketOn I A w p O b T')
    {k : ℕ} {W : Fin k → FibreWindow I o p} (h : IsDiscChange W L L')
    (hr : L.IsRegularShadow I p) (hr' : L'.IsRegularShadow I p)
    (hLO : L.shadowCrossings p ⊆ O) (hWO : ∀ a, (W a).closedDisc 1 ⊆ O)
    (hn : (L.shadowCrossings p).ncard = n + 1) {V V' U : FibreWindow I o p}
    (hUO : U.closedDisc 1 ⊆ O)
    (hV : V.IsResolution w L LA LB) (hV' : V'.IsResolution w L' LA' LB')
    (h0 : U.base 0 = V.base 0) (h0' : U.base 0 = V'.base 0)
    (hU : U.IsCrossingWindow L) (hU' : U.IsCrossingWindow L')
    (hWU : ∀ a, Disjoint ((W a).closedDisc 1) (U.closedDisc 1)) {r : ℝ} (hr1 : r ^ 2 < 1)
    (hc : V.base '' coreSquare ⊆ U.closedDisc r) (hc' : V'.base '' coreSquare ⊆ U.closedDisc r) :
    bracketOn I A w p O b LA = changeFactor I A w W L L' • bracketOn I A w p O b LA' ∧
      bracketOn I A w p O b LB = changeFactor I A w W L L' • bracketOn I A w p O b LB' := by
  have hp := hps.1
  obtain ⟨eA, eB⟩ := hV.image_diff_eq
  obtain ⟨eA', eB'⟩ := hV'.image_diff_eq
  obtain ⟨⟨rA, cA⟩, rB, cB⟩ := hV.isRegularShadow hp hr
  obtain ⟨⟨rA', cA'⟩, rB', cB'⟩ := hV'.isRegularShadow hp hr'
  obtain ⟨sA, sB⟩ := hV.isSmoothedOver hp hr hU h0 hr1 hc
  obtain ⟨sA', sB'⟩ := hV'.isSmoothedOver hp hr' hU' h0' hr1 hc'
  obtain ⟨tA, tB⟩ := hV.halfTurns_eq hps.isLineFibred hr
  obtain ⟨tA', tB'⟩ := hV'.halfTurns_eq hps.isLineFibred hr'
  have hcard : ∀ {T : FramedLink J M}, T.shadowCrossings p = L.shadowCrossings p \ {V.base 0} →
      (T.shadowCrossings p).ncard = n := fun {T} e => by
    rw [e, ncard_sdiff_singleton_of_mem hV.centre_mem, hn, Nat.add_sub_cancel]
  have hmono : ∀ {S : FramedLink J M} {T : FramedLink J M} {C : Set F}, C ⊆ U.closedDisc r →
      S.image \ p ⁻¹' C = T.image \ p ⁻¹' C →
      S.image \ p ⁻¹' (⋃ _ : Fin 1, U.closedDisc r) =
        T.image \ p ⁻¹' (⋃ _ : Fin 1, U.closedDisc r) :=
    fun hC e => image_diff_mono (hC.trans (subset_iUnion (fun _ : Fin 1 => U.closedDisc r) 0)) e
  have key : ∀ {ε : ℝ} {T T' : FramedLink J M}, T.IsRegularShadow I p → T'.IsRegularShadow I p →
      T.shadowCrossings p = L.shadowCrossings p \ {V.base 0} →
      T'.shadowCrossings p = L'.shadowCrossings p \ {V'.base 0} →
      L.image \ p ⁻¹' (V.base '' coreSquare) = T.image \ p ⁻¹' (V.base '' coreSquare) →
      L'.image \ p ⁻¹' (V'.base '' coreSquare) = T'.image \ p ⁻¹' (V'.base '' coreSquare) →
      U.IsSmoothedOver ε T → U.IsSmoothedOver ε T' →
      Skein.halfTurns I w p T = Skein.halfTurns I w p L →
      Skein.halfTurns I w p T' = Skein.halfTurns I w p L' →
      bracketOn I A w p O b T = changeFactor I A w W L L' • bracketOn I A w p O b T' := by
    intro ε T T' hT hT' hcT hcT' e e' s s' t t'
    rw [← changeFactor_smoothings (U := fun _ : Fin 1 => U) (ε := fun _ => ε) (T := T) (T' := T')
      (fun a _ => hWU a) hr1 (hmono hc e) (fun _ => s) t t']
    refine hinv _ T T' (fun j => ?_) hT hT' (by rw [hcT]; exact sdiff_subset.trans hLO)
      (hcard hcT) ?_
    · induction j using Fin.addCases with
      | left a => simpa using hWO a
      | right a => simpa using hUO
    refine h.smoothings hp.continuous (fun a b hab => absurd (Subsingleton.elim a b) hab)
      (fun a _ => hWU a) hr1 (hmono hc e) (hmono hc' e') ?_ ?_ (fun _ => s) (fun _ => s')
    · rw [hcT, range_const, h0]
    · rw [hcT', range_const, h0']
  exact ⟨key rA rA' cA cA' eA eA' sA sA' tA tA', key rB rB' cB cB' eB eB' sB sB' tB tB'⟩

/-- Resolutions at one crossing of two links that differ by a change in discs have values that
differ by the factor of the change. -/
theorem IsDiscChange.bracket_resolution (hO : IsOpen O) {n : ℕ}
    (hinv : ∀ ⦃k : ℕ⦄ (W : Fin k → FibreWindow I o p) (T T' : FramedLink J M),
      (∀ j, (W j).closedDisc 1 ⊆ O) → T.IsRegularShadow I p → T'.IsRegularShadow I p →
      T.shadowCrossings p ⊆ O → (T.shadowCrossings p).ncard = n → IsDiscChange W T T' →
      bracketOn I A w p O b T = changeFactor I A w W T T' • bracketOn I A w p O b T')
    {k : ℕ} {W : Fin k → FibreWindow I o p} (h : IsDiscChange W L L')
    (hr : L.IsRegularShadow I p) (hr' : L'.IsRegularShadow I p)
    (hLO : L.shadowCrossings p ⊆ O) (hWO : ∀ a, (W a).closedDisc 1 ⊆ O)
    (hn : (L.shadowCrossings p).ncard = n + 1) {V V' : FibreWindow I o p}
    (hVO : range V.base ⊆ O) (hV'O : range V'.base ⊆ O)
    (hV : V.IsResolution w L LA LB) (hV' : V'.IsResolution w L' LA' LB')
    (h0 : V.base 0 = V'.base 0) :
    bracketOn I A w p O b LA = changeFactor I A w W L L' • bracketOn I A w p O b LA' ∧
      bracketOn I A w p O b LB = changeFactor I A w W L L' • bracketOn I A w p O b LB' := by
  obtain ⟨U₁, hU₁0, hU₁V, hU₁, hc₁⟩ := hV.exists_crossingWindow
  obtain ⟨U₃, hU₃0, hU₃V, hU₃, hc₃⟩ := hV'.exists_crossingWindow
  have hx := hV.centre_mem
  obtain ⟨U₀, hU₀0, hU₀, hU₀'⟩ := h.order _ hx
  have hxW : U₀.base 0 ∈ (⋃ a, (W a).closedDisc 1)ᶜ := fun hm => by
    obtain ⟨a, ha⟩ := mem_iUnion.1 hm
    exact FibreWindow.notMem_closedDisc_of_mem_shadowCrossings (h.tangle a).simple
      (hU₀0 ▸ hx) ha
  obtain ⟨c, hc, hU0, hUN', hUL, hkey⟩ := hU₀.exists_shrink U₀ (inter_mem
    ((isClosed_iUnion_of_finite fun a => ((W a).isCompact_closedDisc 1).isClosed).isOpen_compl
      |>.mem_nhds hxW) (hO.mem_nhds (hU₀0 ▸ hLO hx)))
  have hUN := hUN'.trans inter_subset_left
  set U := U₀.reparam (Skein.isCoordChange_intervalSqueeze hc one_pos)
  have hWU : ∀ a, Disjoint ((W a).closedDisc 1) (U.closedDisc 1) := fun a =>
    disjoint_left.2 fun z hz hzU => hUN (U.closedDisc_subset_range 1 hzU) (mem_iUnion.2 ⟨a, hz⟩)
  have hne : (3 / 4 : ℝ) ≠ 0 := by norm_num
  have hlt : (3 / 4 : ℝ) ^ 2 < 1 := by norm_num
  have eU : U.base 0 = V.base 0 := hU0.trans hU₀0
  have hN : U.closedDisc (3 / 4) ∩ U₁.closedDisc (3 / 4) ∩ U₃.closedDisc (3 / 4) ∈
      𝓝 (V.base 0) :=
    inter_mem (inter_mem (eU ▸ U.closedDisc_mem_nhds hE hne)
      (hU₁0 ▸ U₁.closedDisc_mem_nhds hE hne))
      (h0 ▸ hU₃0 ▸ U₃.closedDisc_mem_nhds hE hne)
  obtain ⟨V₀, SA, SB, hV₀0, hV₀N, hV₀⟩ := FibreWindow.exists_isResolution hE hps w hr hx hN
  obtain ⟨V₂, SA', SB', hV₂0, hV₂N, hV₂⟩ := FibreWindow.exists_isResolution hE hps w hr'
    (h.crossings ▸ hx : V.base 0 ∈ L'.shadowCrossings p) hN
  have sub : ∀ {X : FibreWindow I o p},
      range X.base ⊆ U.closedDisc (3 / 4) ∩ U₁.closedDisc (3 / 4) ∩ U₃.closedDisc (3 / 4) →
      X.base '' coreSquare ⊆ U.closedDisc (3 / 4) ∧ X.base '' coreSquare ⊆ U₁.closedDisc (3 / 4) ∧
        X.base '' coreSquare ⊆ U₃.closedDisc (3 / 4) := fun hX =>
    ⟨fun z hz => (hX (image_subset_range _ _ hz)).1.1,
      fun z hz => (hX (image_subset_range _ _ hz)).1.2,
      fun z hz => (hX (image_subset_range _ _ hz)).2⟩
  have hn' : (L'.shadowCrossings p).ncard = n + 1 := h.crossings ▸ hn
  have hL'O : L'.shadowCrossings p ⊆ O := h.crossings ▸ hLO
  have hUO : U.closedDisc 1 ⊆ O :=
    (U.closedDisc_subset_range 1).trans (hUN'.trans inter_subset_right)
  have i₁ := (isDiscChange_of_image_eq w hE hps hr rfl Fin.elim0).bracket_smoothing hps hinv hr hr
    hLO (fun a => a.elim0) hn ((U₁.closedDisc_subset_range 1).trans
      (hU₁V.trans hVO)) hV hV₀ hU₁0 (hU₁0.trans hV₀0.symm) hU₁ hU₁
      (fun a => a.elim0) hlt hc₁ (sub hV₀N).2.1
  have i₂ := h.bracket_smoothing hps hinv hr hr' hLO hWO hn hUO hV₀ hV₂ (eU.trans hV₀0.symm)
    (eU.trans hV₂0.symm) hUL (hkey L' hU₀') hWU hlt (sub hV₀N).1 (sub hV₂N).1
  have i₃ := (isDiscChange_of_image_eq w hE hps hr' rfl Fin.elim0).bracket_smoothing hps hinv
    hr' hr' hL'O (fun a => a.elim0) hn' ((U₃.closedDisc_subset_range 1).trans
      (hU₃V.trans hV'O)) hV₂ hV' ((hU₃0.trans h0.symm).trans hV₂0.symm) hU₃0 hU₃ hU₃
      (fun a => a.elim0)
    hlt (sub hV₂N).2.2 hc₃
  simp only [changeFactor_zero rfl, one_smul] at i₁ i₃
  exact ⟨by rw [i₁.1, i₂.1, i₃.1], by rw [i₁.2, i₂.2, i₃.2]⟩

/-- Two links smoothed alike at two crossings of a link have the same value. -/
theorem bracketOn_eq_of_isDoubleSmoothing {n : ℕ}
    (hinv : ∀ m, m ≤ n → ∀ ⦃k : ℕ⦄ (W : Fin k → FibreWindow I o p) (T T' : FramedLink J M),
      (∀ j, (W j).closedDisc 1 ⊆ O) → T.IsRegularShadow I p → T'.IsRegularShadow I p →
      T.shadowCrossings p ⊆ O → (T.shadowCrossings p).ncard = m → IsDiscChange W T T' →
      bracketOn I A w p O b T = changeFactor I A w W T T' • bracketOn I A w p O b T')
    (hr : L.IsRegularShadow I p) (hLO : L.shadowCrossings p ⊆ O)
    (hn : (L.shadowCrossings p).ncard = n + 1) {X Y : FibreWindow I o p}
    (hXO : range X.base ⊆ O) (hYO : range Y.base ⊆ O)
    (hXY : Disjoint (X.closedDisc 1) (Y.closedDisc 1)) (hx : X.base 0 ∈ L.shadowCrossings p)
    (hy : Y.base 0 ∈ L.shadowCrossings p) (hxy : X.base 0 ≠ Y.base 0) {ε η : ℝ}
    {S S' : FramedLink J M} (d : FibreWindow.IsDoubleSmoothing w X Y ε η L S)
    (d' : FibreWindow.IsDoubleSmoothing w X Y ε η L S') :
    bracketOn I A w p O b S = bracketOn I A w p O b S' := by
  have hu : ∀ a : ℝ, (⋃ j : Fin 2, (![X, Y] j).closedDisc a) = X.closedDisc a ∪ Y.closedDisc a :=
    fun a => by ext z; simp [Fin.exists_fin_two]
  have hrange : (range fun j : Fin 2 => (![X, Y] j).base 0) = {X.base 0, Y.base 0} := by
    ext z; simp [Fin.exists_fin_two, eq_comm]
  have hs : ∀ {T : FramedLink J M}, FibreWindow.IsDoubleSmoothing w X Y ε η L T →
      ∀ j, (![X, Y] j).IsSmoothedOver (![ε, η] j) T := fun h => Fin.forall_fin_two.2 ⟨h.fst, h.snd⟩
  have hU : Pairwise (Disjoint on fun j => (![X, Y] j).closedDisc 1) := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> first | exact absurd rfl hab | exact hXY | exact hXY.symm
  have hlt : (3 / 4 : ℝ) ^ 2 < 1 := by norm_num
  have e := d.image_diff
  have e' := d'.image_diff
  have c := d.crossings
  have c' := d'.crossings
  rw [← hu] at e e'
  rw [← hrange] at c c'
  have hrefl : IsDiscChange (Fin.elim0 : Fin 0 → FibreWindow I o p) L L :=
    isDiscChange_of_image_eq w hE hps hr rfl _
  have hch := hrefl.smoothings hps.1.continuous hU (fun a => a.elim0) hlt e e' c c' (hs d) (hs d')
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := by
    have h2 := ncard_le_ncard (insert_subset hx (singleton_subset_iff.2 hy))
      (finite_shadowCrossings hps.1 hE hr)
    rw [ncard_pair hxy, hn] at h2
    exact ⟨n - 1, by omega⟩
  have hcard : (S.shadowCrossings p).ncard = m := by
    rw [d.crossings, ncard_sdiff (insert_subset hx (singleton_subset_iff.2 hy)), ncard_pair hxy, hn]
    omega
  have hWO : ∀ j, (Fin.append (Fin.elim0 : Fin 0 → FibreWindow I o p) ![X, Y] j).closedDisc 1 ⊆
      O := fun j => by
    induction j using Fin.addCases with
    | left a => exact a.elim0
    | right a =>
      rw [Fin.append_right]
      revert a
      exact Fin.forall_fin_two.2 ⟨(X.closedDisc_subset_range 1).trans hXO,
        (Y.closedDisc_subset_range 1).trans hYO⟩
  have hz := hinv m (Nat.le_succ m) _ S S' hWO d.isRegularShadow d'.isRegularShadow
    (by rw [d.crossings]; exact sdiff_subset.trans hLO) hcard hch
  rwa [changeFactor_smoothings (fun a => a.elim0) hlt e (hs d) d.halfTurns d'.halfTurns,
    changeFactor_zero rfl, one_smul] at hz

/-- Resolutions at two crossings give the same value. -/
theorem bracket_resolution_eq (hO : IsOpen O) {n : ℕ}
    (hinv : ∀ m, m ≤ n → ∀ ⦃k : ℕ⦄ (W : Fin k → FibreWindow I o p) (T T' : FramedLink J M),
      (∀ j, (W j).closedDisc 1 ⊆ O) → T.IsRegularShadow I p → T'.IsRegularShadow I p →
      T.shadowCrossings p ⊆ O → (T.shadowCrossings p).ncard = m → IsDiscChange W T T' →
      bracketOn I A w p O b T = changeFactor I A w W T T' • bracketOn I A w p O b T')
    (hlaw : ∀ (T TA TB : FramedLink J M) (V : FibreWindow I o p), T.IsRegularShadow I p →
      T.shadowCrossings p ⊆ O → (T.shadowCrossings p).ncard = n → range V.base ⊆ O →
      V.IsResolution w T TA TB →
      bracketOn I A w p O b T =
        (A : R) • bracketOn I A w p O b TA + (↑A⁻¹ : R) • bracketOn I A w p O b TB)
    (hr : L.IsRegularShadow I p) (hLO : L.shadowCrossings p ⊆ O)
    (hn : (L.shadowCrossings p).ncard = n + 1)
    {V V' : FibreWindow I o p} (hVO : range V.base ⊆ O) (hV'O : range V'.base ⊆ O)
    (hV : V.IsResolution w L LA LB) (hV' : V'.IsResolution w L LA' LB') :
    (A : R) • bracketOn I A w p O b LA + (↑A⁻¹ : R) • bracketOn I A w p O b LB =
      (A : R) • bracketOn I A w p O b LA' + (↑A⁻¹ : R) • bracketOn I A w p O b LB' := by
  have hp := hps.1
  have hrefl : IsDiscChange (Fin.elim0 : Fin 0 → FibreWindow I o p) L L :=
    isDiscChange_of_image_eq w hE hps hr rfl _
  rcases eq_or_ne (V.base 0) (V'.base 0) with h0 | hne
  · obtain ⟨e1, e2⟩ := hrefl.bracket_resolution hE hps hO (hinv n le_rfl) hr hr hLO
      (fun a => a.elim0) hn hVO hV'O hV hV' h0
    rw [changeFactor_zero rfl, one_smul] at e1 e2
    rw [e1, e2]
  obtain ⟨U₁, hU₁0, hU₁V, hU₁, -⟩ := hV.exists_crossingWindow
  obtain ⟨U₂, hU₂0, hU₂V, hU₂, -⟩ := hV'.exists_crossingWindow
  obtain ⟨N₁, N₂, hN₁, hN₂, hxN₁, hxN₂, hNN⟩ := t2_separation hne
  obtain ⟨c₁, hc₁, hX0, hXN', hXL, -⟩ := hU₁.exists_shrink U₁
    (inter_mem (hN₁.mem_nhds (hU₁0 ▸ hxN₁)) (hO.mem_nhds (hU₁0 ▸ hLO hV.centre_mem)))
  have hXN := hXN'.trans inter_subset_left
  obtain ⟨c₂, hc₂, hY0, hYN', hYL, -⟩ := hU₂.exists_shrink U₂
    (inter_mem (hN₂.mem_nhds (hU₂0 ▸ hxN₂)) (hO.mem_nhds (hU₂0 ▸ hLO hV'.centre_mem)))
  have hYN := hYN'.trans inter_subset_left
  set X := U₁.reparam (Skein.isCoordChange_intervalSqueeze hc₁ one_pos)
  set Y := U₂.reparam (Skein.isCoordChange_intervalSqueeze hc₂ one_pos)
  have hXO : range X.base ⊆ O := hXN'.trans inter_subset_right
  have hYO : range Y.base ⊆ O := hYN'.trans inter_subset_right
  have hXY : ∀ a b, Disjoint (X.closedDisc a) (Y.closedDisc b) := fun a b =>
    hNN.mono ((X.closedDisc_subset_range a).trans hXN) ((Y.closedDisc_subset_range b).trans hYN)
  have hne' : (3 / 4 : ℝ) ≠ 0 := by norm_num
  have hlt : (3 / 4 : ℝ) ^ 2 < 1 := by norm_num
  have hx : V.base 0 = X.base 0 := (hX0.trans hU₁0).symm
  have hy : V'.base 0 = Y.base 0 := (hY0.trans hU₂0).symm
  have hxy : X.base 0 ≠ Y.base 0 := by rwa [← hx, ← hy]
  -- small resolutions of both crossings
  obtain ⟨P, PA, PB, hP0, hPN, hP⟩ := FibreWindow.exists_isResolution hE hps w hr
    (hx ▸ hV.centre_mem) (X.closedDisc_mem_nhds hE hne')
  obtain ⟨Q, QA, QB, hQ0, hQN, hQ⟩ := FibreWindow.exists_isResolution hE hps w hr
    (hy ▸ hV'.centre_mem) (Y.closedDisc_mem_nhds hE hne')
  obtain ⟨eP, eP'⟩ := hrefl.bracket_resolution hE hps hO (hinv n le_rfl) hr hr hLO
    (fun a => a.elim0) hn hVO (hPN.trans ((X.closedDisc_subset_range _).trans hXO)) hV hP
    (hx.trans hP0.symm)
  obtain ⟨eQ, eQ'⟩ := hrefl.bracket_resolution hE hps hO (hinv n le_rfl) hr hr hLO
    (fun a => a.elim0) hn hV'O (hQN.trans ((Y.closedDisc_subset_range _).trans hYO)) hV' hQ
    (hy.trans hQ0.symm)
  rw [changeFactor_zero rfl, one_smul] at eP eP' eQ eQ'
  rw [eP, eP', eQ, eQ']
  -- resolve each smoothing at the other crossing
  have hdXY : Disjoint (range X.base) (range Y.base) := hNN.mono hXN hYN
  obtain ⟨⟨rA, cA⟩, rB, cB⟩ := hP.isRegularShadow hp hr
  obtain ⟨⟨rA', cA'⟩, rB', cB'⟩ := hQ.isRegularShadow hp hr
  have hsplit : ∀ {T TA TB : FramedLink J M} {Z : FibreWindow I o p} {x : F},
      x ∈ L.shadowCrossings p → T.IsRegularShadow I p →
      T.shadowCrossings p = L.shadowCrossings p \ {x} → range Z.base ⊆ O →
      Z.IsResolution w T TA TB → bracketOn I A w p O b T =
        (A : R) • bracketOn I A w p O b TA + (↑A⁻¹ : R) • bracketOn I A w p O b TB :=
    fun hxL hT hc hZO hZ => hlaw _ _ _ _ hT (by rw [hc]; exact sdiff_subset.trans hLO)
      (by rw [hc, ncard_sdiff_singleton_of_mem hxL, hn, Nat.add_sub_cancel]) hZO hZ
  obtain ⟨Z₁, AA, AB, hZ₁, hres₁, dAA, dAB⟩ :=
    hP.exists_isDoubleSmoothing hE hps hr hXL hYL hdXY hP0 hPN (T := PA) (.inl ⟨rfl, rfl⟩)
  obtain ⟨Z₂, BA, BB, hZ₂, hres₂, dBA, dBB⟩ :=
    hP.exists_isDoubleSmoothing hE hps hr hXL hYL hdXY hP0 hPN (T := PB) (.inr ⟨rfl, rfl⟩)
  obtain ⟨Z₃, AA', AB', hZ₃, hres₃, dAA', dAB'⟩ :=
    hQ.exists_isDoubleSmoothing hE hps hr hYL hXL hdXY.symm hQ0 hQN (T := QA) (.inl ⟨rfl, rfl⟩)
  obtain ⟨Z₄, BA', BB', hZ₄, hres₄, dBA', dBB'⟩ :=
    hQ.exists_isDoubleSmoothing hE hps hr hYL hXL hdXY.symm hQ0 hQN (T := QB) (.inr ⟨rfl, rfl⟩)
  have same : ∀ {S S' : FramedLink J M} {ε η : ℝ},
      FibreWindow.IsDoubleSmoothing w X Y ε η L S →
      FibreWindow.IsDoubleSmoothing w Y X η ε L S' →
      bracketOn I A w p O b S = bracketOn I A w p O b S' := fun d d' =>
    bracketOn_eq_of_isDoubleSmoothing hE hps hinv hr hLO hn hXO hYO (hXY 1 1)
      (hx ▸ hV.centre_mem) (hy ▸ hV'.centre_mem) hxy d d'.symm
  rw [hsplit hP.centre_mem rA cA (hZ₁.trans hYO) hres₁,
    hsplit hP.centre_mem rB cB (hZ₂.trans hYO) hres₂,
    hsplit hQ.centre_mem rA' cA' (hZ₃.trans hXO) hres₃,
    hsplit hQ.centre_mem rB' cB' (hZ₄.trans hXO) hres₄,
    same dAA dAA', same dAB dBA', same dBA dAB', same dBB dBB']
  module

/-- The bracket of a base on an open set satisfies the crossing relation in every resolution
there and changes by the factor of each change in discs there. -/
theorem IsBracketBaseOn.bracketOn_spec (hb : IsBracketBaseOn I A w p O b) (hO : IsOpen O) (n : ℕ) :
    (∀ (T TA TB : FramedLink J M) (V : FibreWindow I o p), T.IsRegularShadow I p →
      T.shadowCrossings p ⊆ O → (T.shadowCrossings p).ncard = n → range V.base ⊆ O →
      V.IsResolution w T TA TB →
      bracketOn I A w p O b T =
        (A : R) • bracketOn I A w p O b TA + (↑A⁻¹ : R) • bracketOn I A w p O b TB) ∧
    ∀ ⦃k : ℕ⦄ (W : Fin k → FibreWindow I o p) (T T' : FramedLink J M),
      (∀ j, (W j).closedDisc 1 ⊆ O) → T.IsRegularShadow I p → T'.IsRegularShadow I p →
      T.shadowCrossings p ⊆ O → (T.shadowCrossings p).ncard = n → IsDiscChange W T T' →
      bracketOn I A w p O b T = changeFactor I A w W T T' • bracketOn I A w p O b T' := by
  have hfin : ∀ {T : FramedLink J M}, T.IsRegularShadow I p → (T.shadowCrossings p).Finite :=
    fun h => finite_shadowCrossings hps.1 hE h
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  rcases n with - | n
  · refine ⟨fun T TA TB V hT _ hn _ hV => ?_, fun k W T T' hW hT hT' _ hn hc => ?_⟩
    · exact absurd (((ncard_eq_zero (hfin hT)).1 hn).subset hV.centre_mem) (notMem_empty _)
    · have h0 : T.shadowCrossings p = ∅ := (ncard_eq_zero (hfin hT)).1 hn
      rw [bracketOn_of_shadowCrossings_eq_empty h0,
        bracketOn_of_shadowCrossings_eq_empty (hc.crossings ▸ h0)]
      exact hb W T T' hW hT hT' h0 hc
  have hinv : ∀ m, m ≤ n → _ := fun m hm => (ih m (Nat.lt_succ_of_le hm)).2
  have hlaw : ∀ (T TA TB : FramedLink J M) (V : FibreWindow I o p), T.IsRegularShadow I p →
      T.shadowCrossings p ⊆ O → (T.shadowCrossings p).ncard = n + 1 → range V.base ⊆ O →
      V.IsResolution w T TA TB →
      bracketOn I A w p O b T =
        (A : R) • bracketOn I A w p O b TA + (↑A⁻¹ : R) • bracketOn I A w p O b TB := by
    intro T TA TB V hT hTO hn hVO hV
    have hex : ∃ (W : FibreWindow I o p) (LA LB : FramedLink J M),
        range W.base ⊆ O ∧ W.IsResolution w T LA LB := ⟨V, TA, TB, hVO, hV⟩
    obtain ⟨hsub, hspec⟩ := hex.choose_spec.choose_spec.choose_spec
    obtain ⟨⟨-, cA⟩, -, cB⟩ := hspec.isRegularShadow hps.1 hT
    have hdef : bracketOn I A w p O b T =
        (A : R) • bracketOn I A w p O b hex.choose_spec.choose +
          (↑A⁻¹ : R) • bracketOn I A w p O b hex.choose_spec.choose_spec.choose := by
      simp only [bracketOn, cA, cB, ncard_sdiff_singleton_of_mem hspec.centre_mem, hn,
        Nat.add_sub_cancel, bracketStep, dif_pos hex]
    rw [hdef]
    exact bracket_resolution_eq hE hps hO hinv (ih n n.lt_succ_self).1 hT hTO hn hsub hVO
      hspec hV
  refine ⟨hlaw, fun k W T T' hW hT hT' hTO hn hc => ?_⟩
  obtain ⟨x, hx⟩ := nonempty_of_ncard_ne_zero (hn.trans_ne (Nat.succ_ne_zero n))
  obtain ⟨V, TA, TB, hV0, hVO, hV⟩ := FibreWindow.exists_isResolution hE hps w hT hx
    (hO.mem_nhds (hTO hx))
  obtain ⟨V', TA', TB', hV'0, hV'O, hV'⟩ := FibreWindow.exists_isResolution hE hps w hT'
    (hc.crossings ▸ hx) (hO.mem_nhds (hTO hx))
  obtain ⟨eA, eB⟩ := hc.bracket_resolution hE hps hO (hinv n le_rfl) hT hT' hTO hW hn hVO hV'O
    hV hV' (hV0.trans hV'0.symm)
  rw [hlaw T TA TB V hT hTO hn hVO hV,
    hlaw T' TA' TB' V' hT' (hc.crossings ▸ hTO) (hc.crossings ▸ hn) hV'O hV', eA, eB]
  module

/-- On an open set the bracket satisfies the crossing relation in every resolution there. -/
theorem IsBracketBaseOn.bracketOn_crossing (hb : IsBracketBaseOn I A w p O b) (hO : IsOpen O)
    {V : FibreWindow I o p} (hVO : range V.base ⊆ O) (hr : L.IsRegularShadow I p)
    (hLO : L.shadowCrossings p ⊆ O) (hV : V.IsResolution w L LA LB) :
    bracketOn I A w p O b L =
      (A : R) • bracketOn I A w p O b LA + (↑A⁻¹ : R) • bracketOn I A w p O b LB :=
  (hb.bracketOn_spec hE hps hO _).1 L LA LB V hr hLO rfl hVO hV

/-- On an open set the bracket changes by the factor of each change in discs there. -/
theorem IsBracketBaseOn.bracketOn_discChange (hb : IsBracketBaseOn I A w p O b) (hO : IsOpen O)
    {k : ℕ} {W : Fin k → FibreWindow I o p} (hWO : ∀ j, (W j).closedDisc 1 ⊆ O)
    (hr : L.IsRegularShadow I p) (hr' : L'.IsRegularShadow I p)
    (hLO : L.shadowCrossings p ⊆ O) (h : IsDiscChange W L L') :
    bracketOn I A w p O b L = changeFactor I A w W L L' • bracketOn I A w p O b L' :=
  (hb.bracketOn_spec hE hps hO _).2 W L L' hWO hr hr' hLO rfl h

/-- On an open set the bracket depends only on the points and the half turns. -/
theorem IsBracketBaseOn.bracketOn_eq_of_image_eq (hb : IsBracketBaseOn I A w p O b)
    (hO : IsOpen O) (hr : L.IsRegularShadow I p) (hLO : L.shadowCrossings p ⊆ O)
    (h : L'.image = L.image) (ht : Skein.halfTurns I w p L' = Skein.halfTurns I w p L) :
    bracketOn I A w p O b L' = bracketOn I A w p O b L := by
  have e := hb.bracketOn_discChange hE hps hO (W := Fin.elim0) (fun j => j.elim0) hr
    (hr.of_image_eq hps.1 h) hLO (isDiscChange_of_image_eq w hE hps hr h Fin.elim0)
  rw [changeFactor_zero ht, one_smul] at e
  exact e.symm

end FramedLink

end Canon

end
