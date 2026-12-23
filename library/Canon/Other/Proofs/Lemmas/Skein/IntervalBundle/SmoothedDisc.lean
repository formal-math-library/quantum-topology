import Canon.Other.Proofs.Lemmas.Skein.IntervalBundle.DiscChangeBasic

/-!
# Smoothed crossings as changes in discs

A link is smoothed over a disc with sign `ε` when it has no crossing and no circle there and
joins the points of the rim in which the sums of the first coordinate and `ε` times the second
agree. Smoothing the same crossings of two links that differ by a change in discs gives links that
differ by a change in more discs, with the same factor.
-/

noncomputable section

open Set Filter Function Bundle Topology
open scoped Manifold ContDiff

namespace Canon

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F] [ChartedSpace H F]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold J ∞ M]
  {o : ManifoldOrientation J M} {p : M → F}

namespace FibreWindow

/-- The link is smoothed over the unit disc with sign `ε`. -/
structure IsSmoothedOver (U : FibreWindow I o p) (ε : ℝ) (T : FramedLink J M) : Prop where
  simple : U.IsSimpleOverDisc T
  transverse : U.IsTransverseToRim T
  circles : U.discCircles T = 0
  joined : ∀ y ∈ U.rim T, ∀ z ∈ U.rim T, ∀ a b : ℝ × ℝ, p y = U.base a → p z = U.base b →
    (U.IsJoined T y z ↔ a.1 + ε * a.2 = b.1 + ε * b.2)

/-- Two links smoothed alike over a disc differ by a change there. -/
lemma IsSmoothedOver.isTangleChange {U : FibreWindow I o p} {ε : ℝ} {T T' : FramedLink J M}
    (h : U.IsSmoothedOver ε T) (h' : U.IsSmoothedOver ε T') : U.IsTangleChange T T' := by
  refine ⟨h.simple, h'.simple, h.transverse, h'.transverse, ?_, h'.circles⟩
  intro y hy z hz y' hy' z' hz' ey ez
  obtain ⟨a, ha⟩ := U.proj_mem_range_of_mem_tube (U.rim_subset T hy).2
  obtain ⟨b, hb⟩ := U.proj_mem_range_of_mem_tube (U.rim_subset T hz).2
  rw [h.joined y hy z hz a b ha.symm hb.symm,
    h'.joined y' hy' z' hz' a b (ey.symm.trans ha.symm) (ez.symm.trans hb.symm)]

/-- Over a disc without crossing there is none in it. -/
lemma notMem_closedDisc_of_mem_shadowCrossings {U : FibreWindow I o p} {T : FramedLink J M}
    (h : U.IsSimpleOverDisc T) {x : F} (hx : x ∈ T.shadowCrossings p) : x ∉ U.closedDisc 1 := by
  obtain ⟨y, hy, z, hz, hne, rfl, e⟩ := hx
  intro hmem
  refine hne (h ⟨hy, ?_⟩ ⟨hz, ?_⟩ e.symm)
  · rw [tube_eq_preimage]; exact hmem
  · rw [tube_eq_preimage, mem_preimage, e]; exact hmem

end FibreWindow

namespace FramedLink

variable [T2Space F] [T2Space M] {R : Type*} [CommRing R] {A : Rˣ} {w : Skein.TurnForms o}
  {k m : ℕ} {W : Fin k → FibreWindow I o p} {U : Fin m → FibreWindow I o p} {ε : Fin m → ℝ}
  {L L' T T' : FramedLink J M}

/-- The discs of smoothed crossings are added to those of a change. -/
theorem IsDiscChange.smoothings (hp : Continuous p) (h : IsDiscChange W L L')
    (hU : Pairwise (Disjoint on fun b => (U b).closedDisc 1))
    (hWU : ∀ a b, Disjoint ((W a).closedDisc 1) ((U b).closedDisc 1)) {r : ℝ} (hr : r ^ 2 < 1)
    (hT : L.image \ p ⁻¹' (⋃ b, (U b).closedDisc r) = T.image \ p ⁻¹' (⋃ b, (U b).closedDisc r))
    (hT' : L'.image \ p ⁻¹' (⋃ b, (U b).closedDisc r) =
      T'.image \ p ⁻¹' (⋃ b, (U b).closedDisc r))
    (hc : T.shadowCrossings p = L.shadowCrossings p \ range fun b => (U b).base 0)
    (hc' : T'.shadowCrossings p = L'.shadowCrossings p \ range fun b => (U b).base 0)
    (hs : ∀ b, (U b).IsSmoothedOver (ε b) T) (hs' : ∀ b, (U b).IsSmoothedOver (ε b) T') :
    IsDiscChange (Fin.append W U) T T' := by
  set D := ⋃ b, (U b).closedDisc r with hDdef
  have hD : IsClosed D := isClosed_iUnion_of_finite fun b =>
    ((U b).isCompact_closedDisc r).isClosed
  have hD1 : D ⊆ ⋃ b, (U b).closedDisc 1 := iUnion_mono fun b =>
    (U b).closedDisc_mono (by nlinarith)
  have hWD : ∀ a, Disjoint ((W a).closedDisc 1) D := fun a =>
    (disjoint_iUnion_right.2 fun b => hWU a b).mono_right hD1
  refine ⟨fun a b hab => ?_, ?_, by rw [hc, hc', h.crossings], fun x hx => ?_, fun a => ?_⟩
  · show Disjoint ((Fin.append W U a).closedDisc 1) ((Fin.append W U b).closedDisc 1)
    induction a using Fin.addCases with
    | left a =>
      induction b using Fin.addCases with
      | left b => simpa using h.disjoint fun e => hab (congrArg _ e)
      | right b => simpa using hWU a b
    | right a =>
      induction b using Fin.addCases with
      | left b => simpa using (hWU b a).symm
      | right b => simpa using hU fun e => hab (congrArg _ e)
  · obtain ⟨r₀, hr₀, hsh⟩ := h.shadow
    refine ⟨max |r| |r₀|, by
      rcases max_choice |r| |r₀| with e | e <;> rw [e, sq_abs] <;> assumption, ?_⟩
    have hsub : (⋃ a, (W a).closedDisc r₀) ∪ D ⊆
        ⋃ j, (Fin.append W U j).closedDisc (max |r| |r₀|) := by
      have hle : ∀ {x : ℝ}, |x| ≤ max |r| |r₀| → x ^ 2 ≤ max |r| |r₀| ^ 2 := fun hx =>
        sq_le_sq.2 (hx.trans (le_abs_self _))
      refine union_subset (iUnion_subset fun a => ?_) (iUnion_subset fun b => ?_)
      · refine ((W a).closedDisc_mono (hle (le_max_right _ _))).trans
          (subset_iUnion_of_subset (Fin.castAdd m a) ?_)
        simp
      · refine ((U b).closedDisc_mono (hle (le_max_left _ _))).trans
          (subset_iUnion_of_subset (Fin.natAdd k b) ?_)
        simp
    have key : ∀ {L T : FramedLink J M}, L.image \ p ⁻¹' D = T.image \ p ⁻¹' D →
        ∀ x ∉ D, (x ∈ p '' T.image ↔ x ∈ p '' L.image) := by
      intro L T e x hx
      constructor
      · rintro ⟨y, hy, rfl⟩
        exact ⟨y, (e.symm.subset ⟨hy, hx⟩).1, rfl⟩
      · rintro ⟨y, hy, rfl⟩
        exact ⟨y, (e.subset ⟨hy, hx⟩).1, rfl⟩
    ext x
    simp only [Set.mem_sdiff]
    refine and_congr_left fun hx => ?_
    have hx' := fun hm => hx (hsub hm)
    have := Set.ext_iff.1 hsh x
    simp only [Set.mem_sdiff, show x ∉ ⋃ a, (W a).closedDisc r₀ from fun hm => hx' (.inl hm),
      not_false_eq_true, and_true] at this
    rw [key hT x fun hm => hx' (.inr hm), key hT' x fun hm => hx' (.inr hm), this]
  · have hxD : x ∉ D := fun hm => by
      obtain ⟨b, hb⟩ := mem_iUnion.1 (hD1 hm)
      exact FibreWindow.notMem_closedDisc_of_mem_shadowCrossings (hs b).simple hx hb
    rw [hc] at hx
    obtain ⟨V, hV0, hV, hV'⟩ := h.order x hx.1
    obtain ⟨c, hc0, hb0, hbN, hcV, hkey⟩ := FibreWindow.IsCrossingWindow.exists_shrink V hV
      (hD.isOpen_compl.mem_nhds (by rw [hV0]; exact hxD))
    exact ⟨_, hb0.trans hV0, hcV.congr hT (disjoint_left.2 fun z hz => hbN hz),
      (hkey L' hV').congr hT' (disjoint_left.2 fun z hz => hbN hz)⟩
  · induction a using Fin.addCases with
    | left a =>
      rw [Fin.append_left]
      exact (h.tangle a).congr hp hD hT hT' (hWD a)
    | right b =>
      rw [Fin.append_right]
      exact (hs b).isTangleChange (hs' b)

omit [T2Space F] in
/-- The factor of a change does not see crossings smoothed alike. -/
theorem changeFactor_smoothings
    (hWU : ∀ a b, Disjoint ((W a).closedDisc 1) ((U b).closedDisc 1)) {r : ℝ} (hr : r ^ 2 < 1)
    (hT : L.image \ p ⁻¹' (⋃ b, (U b).closedDisc r) = T.image \ p ⁻¹' (⋃ b, (U b).closedDisc r))
    (hs : ∀ b, (U b).IsSmoothedOver (ε b) T)
    (hh : Skein.halfTurns I w p T = Skein.halfTurns I w p L)
    (hh' : Skein.halfTurns I w p T' = Skein.halfTurns I w p L') :
    changeFactor I A w (Fin.append W U) T T' = changeFactor I A w W L L' := by
  have e : ∀ a, (W a).discCircles T = (W a).discCircles L := fun a =>
    (FibreWindow.discCircles_congr (FibreWindow.image_inter_tube_congr hT
      (disjoint_iUnion_right.2 fun b => (hWU a b).mono_right
        ((U b).closedDisc_mono (by nlinarith))))).symm
  simp [changeFactor, Fin.sum_univ_add, e, fun b => (hs b).circles, hh, hh']

end FramedLink

end Canon
