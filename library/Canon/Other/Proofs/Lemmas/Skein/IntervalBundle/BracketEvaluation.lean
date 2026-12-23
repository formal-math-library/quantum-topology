import Canon.Other.Proofs.Lemmas.Skein.IntervalBundle.BracketInvariance
import Canon.Other.Proofs.Lemmas.Skein.IntervalBundle.DiscResolution
import Canon.Other.Proofs.Lemmas.Skein.IntervalBundle.WindowMove

/-!
# The bracket on the states over a disc

Two states over a disc without crossings there and with the same pairing differ by a change in
that one disc. So the bracket of a base has the laws of an evaluation of the states over every
disc through whose annulus the reference link runs monotonely.
-/

noncomputable section

open Set Filter Function Bundle Topology Module
open scoped Manifold ContDiff

namespace Canon.FramedLink

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F] [T2Space F]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace H' M] [IsManifold J ∞ M]
  {o : ManifoldOrientation J M} {p : M → F} {s : F → M}
  {R : Type*} [CommRing R] {G : Type*} [AddCommGroup G] [Module R G]
  {A : Rˣ} {w : Skein.TurnForms o} {b : FramedLink J M → G}
  {W : FibreWindow I o p} {r : ℝ} {L₀ S S₀ : FramedLink J M}

/-- Two simple states with the same pairing, the second without circles, differ by a change in
the disc. -/
theorem isDiscChange_of_isState (w : Skein.TurnForms o) (hE : finrank ℝ E = 2)
    (hps : IsIntervalBundleWithZeroSection I J p s) (hr : r ^ 2 < 1)
    (hc : W.IsCollared r L₀) (hS : W.IsState r L₀ S) (hS₀ : W.IsState r L₀ S₀)
    (hs : W.IsSimpleOverDisc S) (hs₀ : W.IsSimpleOverDisc S₀) (hp₀ : W.HasSamePairing S S₀)
    (h0 : W.discCircles S₀ = 0) : IsDiscChange (fun _ : Fin 1 => W) S S₀ := by
  have hp := hps.1.continuous
  have ha : W.AgreesOutside r S S₀ := hS.agreesOutside.symm.trans hS₀.agreesOutside
  have himg : S.image \ p ⁻¹' W.closedDisc r = S₀.image \ p ⁻¹' W.closedDisc r := by
    rw [← W.tube_eq_preimage r]
    ext y
    constructor <;> rintro ⟨⟨z, hz, rfl⟩, hy⟩
    exacts [⟨⟨z, (ha.subset ⟨hz, hy⟩).1, rfl⟩, hy⟩, ⟨⟨z, (ha.symm.subset ⟨hz, hy⟩).1, rfl⟩, hy⟩]
  have hmono : W.closedDisc r ⊆ W.closedDisc 1 := W.closedDisc_mono (by linarith)
  have hrim : W.rim S = W.rim S₀ := FibreWindow.AgreesOutside.rim_eq W hr ha
  have hcross : ∀ {T T' : FramedLink J M}, W.IsSimpleOverDisc T →
      T.image \ p ⁻¹' W.closedDisc r = T'.image \ p ⁻¹' W.closedDisc r →
      T.shadowCrossings p ⊆ T'.shadowCrossings p := by
    intro T T' hT e x hx
    have hn := FibreWindow.notMem_closedDisc_of_mem_shadowCrossings hT hx
    obtain ⟨y, hy, z, hz, hne, rfl, ez⟩ := hx
    exact ⟨y, (e.subset ⟨hy, fun h => hn (hmono h)⟩).1, z,
      (e.subset ⟨hz, fun h => hn (hmono (ez ▸ h))⟩).1, hne, rfl, ez⟩
  refine ⟨fun a b hab => absurd (Subsingleton.elim a b) hab, ⟨r, hr, ?_⟩,
    (hcross hs himg).antisymm (hcross hs₀ himg.symm), fun x hx => ?_, fun _ => ?_⟩
  · rw [iUnion_const]
    ext x
    constructor <;> rintro ⟨⟨y, hy, rfl⟩, hx⟩
    exacts [⟨⟨y, (himg.subset ⟨hy, hx⟩).1, rfl⟩, hx⟩,
      ⟨⟨y, (himg.symm.subset ⟨hy, hx⟩).1, rfl⟩, hx⟩]
  · have hn : x ∉ W.closedDisc r := fun h =>
      FibreWindow.notMem_closedDisc_of_mem_shadowCrossings hs hx (hmono h)
    obtain ⟨V, TA, TB, hV0, -, hV⟩ :=
      FibreWindow.exists_isResolution hE hps w hS.isRegularShadow hx univ_mem
    obtain ⟨U, hU0, -, hU, -⟩ := hV.exists_crossingWindow
    obtain ⟨c, hc', hb0, hbN, hUc, -⟩ := hU.exists_shrink U
      ((W.isCompact_closedDisc r).isClosed.isOpen_compl.mem_nhds
        (by rwa [hU0, hV0] : U.base 0 ∈ (W.closedDisc r)ᶜ))
    exact ⟨_, hb0.trans (hU0.trans hV0), hUc,
      hUc.congr himg (disjoint_left.2 fun z hz => hbN hz)⟩
  · refine ⟨hs, hs₀, (hS.isCollared hp hc).isTransverseToRim hr,
      (hS₀.isCollared hp hc).isTransverseToRim hr, ?_, h0⟩
    intro y hy z hz y' hy' z' hz' ey ez
    obtain rfl : y = y' := hs₀ (W.rim_subset S₀ (hrim ▸ hy)) (W.rim_subset S₀ hy') ey
    obtain rfl : z = z' := hs₀ (W.rim_subset S₀ (hrim ▸ hz)) (W.rim_subset S₀ hz') ez
    exact hp₀ y hy z hz

omit [FiniteDimensional ℝ E] [IsManifold I ∞ F] [T2Space F] [T2Space M] in
/-- A crossing of a state lies over the window or is one of the reference link. -/
lemma shadowCrossings_subset_of_isState (hS : W.IsState r L₀ S) :
    S.shadowCrossings p ⊆ range W.base ∪ L₀.shadowCrossings p := by
  rintro x ⟨y, hy, z, hz, hne, ey, ez⟩
  by_cases hx : x ∈ range W.base
  · exact .inl hx
  · have key : ∀ y ∈ S.image, p y = x → y ∈ L₀.image := by
      rintro _ ⟨a, ha, rfl⟩ e
      exact ⟨a, (hS.agreesOutside.symm.subset
        ⟨ha, fun h => hx (e ▸ W.proj_mem_range_of_mem_tube h)⟩).1, rfl⟩
    exact .inr ⟨y, key y hy ey, z, key z hz ez, hne, ey, ez⟩

/-- The bracket of a base on an open set evaluates the states over a disc of a window inside that
set by the laws of the bracket, when the crossings of the reference link lie there. -/
theorem IsBracketBaseOn.isDiscEvaluation {O : Set F} (hb : IsBracketBaseOn I A w p O b)
    (hO : IsOpen O) (hE : finrank ℝ E = 2) (hps : IsIntervalBundleWithZeroSection I J p s)
    (hr : r ^ 2 < 1) (hc : W.IsCollared r L₀) (hWO : range W.base ⊆ O)
    (hLO : L₀.shadowCrossings p ⊆ O) :
    W.IsDiscEvaluation r L₀ w A (bracketOn I A w p O b) := by
  have hcross : ∀ {T : FramedLink J M}, W.IsState r L₀ T → T.shadowCrossings p ⊆ O := fun hT =>
    (shadowCrossings_subset_of_isState hT).trans (union_subset hWO hLO)
  refine ⟨fun W' K T TA TB hT _ _ hsub hX hA hB hover => ?_, fun T Ψ hΨ hT _ hzero hproj _ => ?_,
    fun S S₀ hS hS₀ hs hs₀ hp₀ h0 => ?_⟩
  · exact hb.bracketOn_crossing hE hps hO (hsub.trans ((image_subset_range _ _).trans hWO))
      hT.isRegularShadow (hcross hT) ⟨⟨K, T, rfl, rfl, hX, hA, hB⟩, hover⟩
  · have himg : ∀ u, (hΨ.member u).image = T.image := fun u => by
      ext y
      simp only [mem_image_iff]
      exact exists_congr fun i => exists_congr fun t => by
        rw [show (hΨ.member u).curve i t = T.curve i t from hproj i (u, t)]
    refine hb.bracketOn_eq_of_image_eq hE hps hO hT.isRegularShadow (hcross hT) (himg 1) ?_
    symm
    refine Skein.halfTurns_eq_of_family hps.isLineFibred (Equiv.refl _) (fun _ => false) hΨ.1 hΨ.2
      (fun u _ i t => ?_) hzero fun i t => rfl
    exact (hT.isRegularShadow.of_image_eq hps.1 (himg u)).immersed i t
  · rw [hb.bracketOn_discChange hE hps hO (fun _ => (W.closedDisc_subset_range 1).trans hWO)
      hS.isRegularShadow hS₀.isRegularShadow (hcross hS)
      (isDiscChange_of_isState w hE hps hr hc hS hS₀ hs hs₀ hp₀ h0)]
    simp [changeFactor]

end Canon.FramedLink

end
