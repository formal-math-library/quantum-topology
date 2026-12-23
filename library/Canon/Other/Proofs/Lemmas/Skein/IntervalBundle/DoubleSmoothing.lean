import Canon.Other.Proofs.Lemmas.Skein.IntervalBundle.BoxTurns
import Canon.Other.Proofs.Lemmas.Skein.IntervalBundle.CrossingSmoothing

/-!
# Links smoothed at two crossings

Resolving one crossing in the disc of a crossing window and then another one in the disc of a
second, disjoint, window gives links that are smoothed over both discs. Up to a change in the two
discs such a link does not depend on the order of the two resolutions.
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
  {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace H' M] [IsManifold J ∞ M]
  {o : ManifoldOrientation J M} {p : M → F} {w : Skein.TurnForms o}

omit [FiniteDimensional ℝ E] [IsManifold I ∞ F] [T2Space M] [FiniteDimensional ℝ E']
  [ChartedSpace H F] [TopologicalSpace F] in
/-- Links with the same points outside a set have the same outside a larger one. -/
lemma FramedLink.image_diff_mono {L T : FramedLink J M} {C D : Set F} (hC : C ⊆ D)
    (e : L.image \ p ⁻¹' C = T.image \ p ⁻¹' C) : L.image \ p ⁻¹' D = T.image \ p ⁻¹' D := by
  ext y
  constructor <;> rintro ⟨hy, hyn⟩
  exacts [⟨(e.subset ⟨hy, fun h => hyn (hC h)⟩).1, hyn⟩,
    ⟨(e.symm.subset ⟨hy, fun h => hyn (hC h)⟩).1, hyn⟩]

namespace FibreWindow

/-- The smoothings of a crossing make as many half turns as the link. -/
theorem IsResolution.halfTurns_eq (hp : Skein.IsLineFibred I J p) {W : FibreWindow I o p}
    {L LA LB : FramedLink J M} (h : W.IsResolution w L LA LB) (hr : L.IsRegularShadow I p) :
    Skein.halfTurns I w p LA = Skein.halfTurns I w p L ∧
      Skein.halfTurns I w p LB = Skein.halfTurns I w p L := by
  obtain ⟨⟨rA, -⟩, rB, -⟩ := h.isRegularShadow hp.contMDiff hr
  obtain ⟨K, L₁, himg, ht, h₁, hA, hB⟩ := h.agrees
  rw [← ht]
  exact W.halfTurns_eq_of_smoothing hp h₁ hA hB (hr.of_image_eq hp.contMDiff himg) rA rB

omit [FiniteDimensional ℝ E] [IsManifold I ∞ F] in
/-- Being smoothed over a disc depends only on the points of the link near it. -/
theorem IsSmoothedOver.congr {U : FibreWindow I o p} {ε : ℝ} {T T' : FramedLink J M}
    (h : U.IsSmoothedOver ε T) (hp : Continuous p) {D : Set F} (hDc : IsClosed D)
    (hD : T.image \ p ⁻¹' D = T'.image \ p ⁻¹' D) (hdisj : Disjoint (U.closedDisc 1) D) :
    U.IsSmoothedOver ε T' := by
  have e := image_inter_tube_congr hD hdisj
  have hr : U.rim T = U.rim T' := by rw [U.rim_eq, U.rim_eq, e]
  refine ⟨show InjOn p _ from e ▸ h.simple,
    h.transverse.congr hp hD hDc (notMem_of_disjoint hdisj),
    (discCircles_congr e).symm.trans h.circles, ?_⟩
  intro y hy z hz a b ha hb
  simp only [IsJoined, ← e]
  exact h.joined y (hr ▸ hy) z (hr ▸ hz) a b ha hb

omit [IsManifold I ∞ F] [T2Space M] in
/-- A disc of positive radius is a neighbourhood of the centre. -/
lemma closedDisc_mem_nhds (hE : finrank ℝ E = 2) (U : FibreWindow I o p) {r : ℝ} (hr : r ≠ 0) :
    U.closedDisc r ∈ 𝓝 (U.base 0) := by
  refine (U.isSurfaceWindow.isOpenEmbedding hE).isOpenMap.image_mem_nhds ?_
  exact mem_of_superset ((isOpen_lt (f := fun z : ℝ × ℝ => z.1 ^ 2 + z.2 ^ 2) (by fun_prop)
    continuous_const).mem_nhds (show _ < r ^ 2 by simpa using pow_pos (abs_pos.2 hr) 2))
    fun _ hz => le_of_lt (α := ℝ) hz

variable (w) in
/-- The link `S` is `L` smoothed with signs `ε` and `η` at the centres of the two windows and
unchanged outside their discs of radius three quarters. -/
structure IsDoubleSmoothing (X Y : FibreWindow I o p) (ε η : ℝ) (L S : FramedLink J M) : Prop where
  isRegularShadow : S.IsRegularShadow I p
  fst : X.IsSmoothedOver ε S
  snd : Y.IsSmoothedOver η S
  crossings : S.shadowCrossings p = L.shadowCrossings p \ {X.base 0, Y.base 0}
  halfTurns : Skein.halfTurns I w p S = Skein.halfTurns I w p L
  image_diff : L.image \ p ⁻¹' (X.closedDisc (3 / 4) ∪ Y.closedDisc (3 / 4)) =
    S.image \ p ⁻¹' (X.closedDisc (3 / 4) ∪ Y.closedDisc (3 / 4))

omit [FiniteDimensional ℝ E] [IsManifold I ∞ F] [T2Space M] in
/-- The order of the two windows does not matter. -/
lemma IsDoubleSmoothing.symm {X Y : FibreWindow I o p} {ε η : ℝ} {L S : FramedLink J M}
    (h : IsDoubleSmoothing w X Y ε η L S) : IsDoubleSmoothing w Y X η ε L S :=
  ⟨h.isRegularShadow, h.snd, h.fst, by rw [h.crossings, pair_comm], h.halfTurns,
    by rw [union_comm]; exact h.image_diff⟩

variable [T2Space F] {s : F → M}

/-- A smoothing at the centre of one window is resolved at that of another into two links
smoothed over both. -/
theorem IsResolution.exists_isDoubleSmoothing (hE : finrank ℝ E = 2)
    (hps : IsIntervalBundleWithZeroSection I J p s) {X Y P : FibreWindow I o p}
    {L PA PB : FramedLink J M} (hr : L.IsRegularShadow I p) (hX : X.IsCrossingWindow L)
    (hY : Y.IsCrossingWindow L) (hd : Disjoint (range X.base) (range Y.base))
    (hP0 : P.base 0 = X.base 0) (hPX : range P.base ⊆ X.closedDisc (3 / 4))
    (hP : P.IsResolution w L PA PB) {ε : ℝ} {T : FramedLink J M}
    (hT : (ε = -1 ∧ T = PA) ∨ (ε = 1 ∧ T = PB)) :
    ∃ (Q : FibreWindow I o p) (TA TB : FramedLink J M), range Q.base ⊆ range Y.base ∧
      Q.IsResolution w T TA TB ∧ IsDoubleSmoothing w X Y ε (-1) L TA ∧
      IsDoubleSmoothing w X Y ε 1 L TB := by
  have hp := hps.1
  have hlt : (3 / 4 : ℝ) ^ 2 < 1 := by norm_num
  obtain ⟨eA, eB⟩ := hP.image_diff_eq
  obtain ⟨⟨rA, cA⟩, rB, cB⟩ := hP.isRegularShadow hp hr
  obtain ⟨sA, sB⟩ := hP.isSmoothedOver hp hr hX hP0.symm hlt ((image_subset_range _ _).trans hPX)
  obtain ⟨tA, tB⟩ := hP.halfTurns_eq hps.isLineFibred hr
  obtain ⟨hTr, hTc, hTs, hTt, hTe⟩ : T.IsRegularShadow I p ∧
      T.shadowCrossings p = L.shadowCrossings p \ {P.base 0} ∧ X.IsSmoothedOver ε T ∧
      Skein.halfTurns I w p T = Skein.halfTurns I w p L ∧
      L.image \ p ⁻¹' (P.base '' coreSquare) = T.image \ p ⁻¹' (P.base '' coreSquare) := by
    rcases hT with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [⟨rA, cA, sA, tA, eA⟩, ⟨rB, cB, sB, tB, eB⟩]
  have hcore : P.base '' coreSquare ⊆ X.closedDisc (3 / 4) := (image_subset_range _ _).trans hPX
  have hYT : Y.IsCrossingWindow T := hY.congr hTe
    (hd.symm.mono_right (hcore.trans (X.closedDisc_subset_range _)))
  have hy : Y.base 0 ∈ T.shadowCrossings p := by
    rw [hTc]
    refine ⟨?_, fun e => disjoint_left.1 hd (mem_range_self 0)
      ⟨0, (e.trans hP0 : Y.base 0 = X.base 0)⟩⟩
    obtain ⟨h₁, h₂, -, -, hlt', hYL⟩ := hY
    refine ⟨_, (hYL.symm.subset ⟨!₂[0, 0, h₁ 0], .inl ⟨by simp, by simp⟩, rfl⟩).1,
      _, (hYL.symm.subset ⟨!₂[0, 0, h₂ 0], .inr ⟨by simp, by simp⟩, rfl⟩).1, fun e => ?_,
      ?_, ?_⟩
    · exact hlt'.ne' (by simpa using congrArg (· 2) (Y.isPositiveEmbedding.1.injective e))
    all_goals rw [Y.proj_space]; exact congrArg _ (by simp [planeProj, Prod.mk_zero_zero])
  obtain ⟨Q, TA, TB, hQ0, hQY, hQ⟩ := exists_isResolution hE hps w hTr hy
    (Y.closedDisc_mem_nhds hE (by norm_num : (3 / 4 : ℝ) ≠ 0))
  have hcore' : Q.base '' coreSquare ⊆ Y.closedDisc (3 / 4) := (image_subset_range _ _).trans hQY
  obtain ⟨fA, fB⟩ := hQ.image_diff_eq
  obtain ⟨⟨qA, dA⟩, qB, dB⟩ := hQ.isRegularShadow hp hTr
  obtain ⟨uA, uB⟩ := hQ.isSmoothedOver hp hTr hYT hQ0.symm hlt hcore'
  obtain ⟨vA, vB⟩ := hQ.halfTurns_eq hps.isLineFibred hTr
  have key : ∀ {η : ℝ} {S : FramedLink J M}, S.IsRegularShadow I p →
      S.shadowCrossings p = T.shadowCrossings p \ {Q.base 0} → Y.IsSmoothedOver η S →
      Skein.halfTurns I w p S = Skein.halfTurns I w p T →
      T.image \ p ⁻¹' (Q.base '' coreSquare) = S.image \ p ⁻¹' (Q.base '' coreSquare) →
      IsDoubleSmoothing w X Y ε η L S := fun {η S} hSr hSc hSs hSt hSe =>
    ⟨hSr, hTs.congr hp.continuous (Y.isCompact_closedDisc _).isClosed
      (FramedLink.image_diff_mono hcore' hSe)
      (hd.mono (X.closedDisc_subset_range _) (Y.closedDisc_subset_range _)), hSs,
      by rw [hSc, hTc, hP0, hQ0, sdiff_sdiff]; rfl, hSt.trans hTt,
      (FramedLink.image_diff_mono (hcore.trans subset_union_left) hTe).trans
        (FramedLink.image_diff_mono (hcore'.trans subset_union_right) hSe)⟩
  exact ⟨Q, TA, TB, hQY.trans (Y.closedDisc_subset_range _), hQ, key qA dA uA vA fA,
    key qB dB uB vB fB⟩

end FibreWindow

end Canon

end
