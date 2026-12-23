import Canon.Other.Proofs.Lemmas.Skein.IntervalBundle.DiscTangle
import Canon.Other.Proofs.Lemmas.Skein.IntervalBundle.HalfTurns
import Canon.Other.Proofs.Lemmas.Skein.IntervalBundle.Resolution

/-!
# Resolving the part of a link over a disc

The links that agree with a given one outside a disc are reduced, by any function with the laws of
the bracket there, to finitely many of them: one without crossings and without circles over the
disc for each pairing of the points of the rim.
-/

noncomputable section

open Set Filter Function Bundle Topology Module
open scoped Manifold ContDiff

namespace Canon.FibreWindow

open Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold J ∞ M]
  {o : ManifoldOrientation J M} {p : M → F}

/-- The points of the window over the open disc of radius `r`. -/
def openDisc (W : FibreWindow I o p) (r : ℝ) : Set F :=
  W.base '' {z | z.1 ^ 2 + z.2 ^ 2 < r ^ 2}

/-- A state over a disc: a link with regular shadow that agrees with the reference link outside
the smaller disc and whose crossings over the unit disc lie over the smaller one. -/
structure IsState (W : FibreWindow I o p) (r : ℝ) (L₀ T : FramedLink J M) : Prop where
  isRegularShadow : T.IsRegularShadow I p
  agreesOutside : W.AgreesOutside r L₀ T
  crossing_mem : ∀ x ∈ T.shadowCrossings p,
    x ∈ W.base '' {z | z.1 ^ 2 + z.2 ^ 2 ≤ 1} → x ∈ W.openDisc r

/-- The reference link runs monotonely through the annulus of radii `r` and `1`. -/
def IsCollared (W : FibreWindow I o p) (r : ℝ) (L₀ : FramedLink J M) : Prop :=
  ∀ i t, L₀.curve i t ∈ W.tube 1 → L₀.curve i t ∉ W.tube r →
    deriv (fun u => axisDistSq (W.coord L₀ i u)) t ≠ 0

variable {R : Type*} [CommRing R] {G : Type*} [AddCommGroup G] [Module R G]

/-- The laws of the bracket for a function of the states over a disc. -/
structure IsDiscEvaluation (W : FibreWindow I o p) (r : ℝ) (L₀ : FramedLink J M) (w : TurnForms o)
    (A : Rˣ) (f : FramedLink J M → G) : Prop where
  crossing : ∀ (W' : FibreWindow I o p) (K : Set (TangentBundle J M)) (T TA TB : FramedLink J M),
    W.IsState r L₀ T → W.IsState r L₀ TA → W.IsState r L₀ TB → range W'.base ⊆ W.openDisc r →
    AgreesWith W'.space K crossingModel T → AgreesWith W'.space K smoothingModelA TA →
    AgreesWith W'.space K smoothingModelB TB →
    (∀ y ∈ T.image, p y ∈ range W'.base → y ∈ W'.space '' crossingModel) →
    f T = (A : R) • f TA + (↑A⁻¹ : R) • f TB
  reframe : ∀ (T : FramedLink J M) (Ψ : Fin T.numComponents → ℝ × ℝ → TangentBundle J M)
    (hΨ : FramedLink.IsSmoothFamily Ψ), W.IsState r L₀ T → W.IsState r L₀ (hΨ.member 1) →
    (∀ i t, Ψ i (0, t) = T.band i t) → (∀ i q, (Ψ i q).proj = T.curve i q.2) →
    (∀ i q, T.curve i q.2 ∉ W.openTube r → Ψ i q = T.band i q.2) →
    f (hΨ.member 1) = f T
  simple : ∀ S S₀ : FramedLink J M, W.IsState r L₀ S → W.IsState r L₀ S₀ → W.IsSimpleOverDisc S →
    W.IsSimpleOverDisc S₀ → W.HasSamePairing S S₀ → W.discCircles S₀ = 0 →
    f S = ((-(A : R) ^ 2 - (↑A⁻¹ : R) ^ 2) ^ W.discCircles S *
      ((-(A ^ 3)) ^ ((halfTurns I w p S - halfTurns I w p S₀) / 2) : Rˣ)) • f S₀

/-- The pairings of the rim realised by states without crossings and without circles. -/
abbrev DiscPairing (W : FibreWindow I o p) (r : ℝ) (L₀ : FramedLink J M) : Type _ :=
  {pr : W.rim L₀ → M // ∃ S : FramedLink J M, W.IsState r L₀ S ∧ W.IsSimpleOverDisc S ∧
    W.discCircles S = 0 ∧ ∀ y : W.rim L₀, pr y = W.rimPartner S y}

/-- A chosen state without crossings and without circles for each pairing. -/
def DiscPairing.state {W : FibreWindow I o p} {r : ℝ} {L₀ : FramedLink J M}
    (pr : W.DiscPairing r L₀) : FramedLink J M :=
  pr.2.choose

variable {W : FibreWindow I o p} {r : ℝ} {L₀ T : FramedLink J M}

omit [FiniteDimensional ℝ E] [IsManifold I ∞ F] in
/-- The chosen state of a pairing is a state. -/
lemma DiscPairing.isState (pr : W.DiscPairing r L₀) : W.IsState r L₀ pr.state :=
  pr.2.choose_spec.1

omit [FiniteDimensional ℝ E] [IsManifold I ∞ F] in
/-- A point over the open disc lies in the open cylinder. -/
lemma mem_openTube_of_mem_openDisc {y : M} (h : p y ∈ W.openDisc r) : y ∈ W.openTube r := by
  obtain ⟨z, hz, e⟩ := h
  obtain ⟨q, rfl, -⟩ := W.exists_space_eq ⟨z, e⟩
  exact ⟨q, by rw [← W.planeProj_eq e.symm] at hz; exact hz, rfl⟩

omit [FiniteDimensional ℝ E] [IsManifold I ∞ F] in
/-- A point of a cylinder lies over its closed disc. -/
lemma proj_mem_of_mem_tube {y : M} {a : ℝ} (h : y ∈ W.tube a) :
    p y ∈ W.base '' {z | z.1 ^ 2 + z.2 ^ 2 ≤ a ^ 2} := by
  obtain ⟨q, hq, rfl⟩ := h
  exact ⟨planeProj q, hq, (W.proj_space q).symm⟩

omit [FiniteDimensional ℝ E] [IsManifold I ∞ F] in
/-- Cylinders grow with the radius. -/
lemma tube_mono {a b : ℝ} (h : a ^ 2 ≤ b ^ 2) : W.tube a ⊆ W.tube b :=
  image_mono fun _ hq => le_trans hq h

variable [T2Space F] [T2Space M]

omit [FiniteDimensional ℝ E] [IsManifold I ∞ F] in
/-- A state runs monotonely through the annulus, as the reference link does. -/
theorem IsState.isCollared (hp : Continuous p) (hc : W.IsCollared r L₀) (hT : W.IsState r L₀ T) :
    W.IsCollared r T := by
  intro i t ht htr
  have hev : ∀ᶠ u in 𝓝 t, T.curve i u ∈ L₀.image :=
    ((T.continuous_curve i).continuousAt.eventually_mem
      ((W.isClosed_tube hp r).isOpen_compl.mem_nhds htr)).mono fun u hu =>
        ⟨T.band i u, (hT.agreesOutside.symm.subset ⟨mem_iUnion.2 ⟨i, u, rfl⟩, hu⟩).1, rfl⟩
  obtain ⟨j, v, hv, hv', he⟩ :=
    L₀.exists_local_reparam ((T.contMDiff_curve i) t) (T.curveVelocity_ne_zero i t) hev
  have hval : T.curve i t = L₀.curve j (v t) := he.self_of_nhds.symm
  have hd : DifferentiableAt ℝ (fun u => axisDistSq (W.coord L₀ j u)) (v t) :=
    (contDiff_axisDistSq.contDiffAt.comp _ (W.contDiffAt_coord L₀
      (W.proj_mem_range_of_mem_tube (hval ▸ ht)))).differentiableAt (by simp)
  have heq : (fun u => axisDistSq (W.coord T i u)) =ᶠ[𝓝 t]
      (fun u => axisDistSq (W.coord L₀ j u)) ∘ v := he.mono fun u hu => by
    simp only [comp_apply, coord, hu]
  rw [heq.deriv_eq, deriv_comp t hd (hv.differentiableAt (by simp))]
  exact mul_ne_zero (hc j (v t) (hval ▸ ht) (hval ▸ htr)) hv'

omit [FiniteDimensional ℝ E] [IsManifold I ∞ F] [T2Space F] [T2Space M] in
/-- A link that runs monotonely through the annulus crosses the rim transversally. -/
lemma IsCollared.isTransverseToRim (hr : r ^ 2 < 1) (hc : W.IsCollared r T) :
    W.IsTransverseToRim T := by
  intro i t ht
  refine hc i t ((W.rim_eq T).subset ht).1.2 ?_
  rintro ⟨q, hq, e⟩
  obtain ⟨-, q', hq', e'⟩ := ht
  rw [W.isPositiveEmbedding.1.injective (e.trans e'.symm)] at hq
  exact absurd ((hq'.symm.le).trans hq) (not_le.2 hr)

omit [FiniteDimensional ℝ E] [IsManifold I ∞ F] [T2Space F] [T2Space M] in
/-- A component in the open cylinder of radius one stays over the smaller disc. -/
lemma IsCollared.range_subset_tube (hc : W.IsCollared r T) {i : Fin T.numComponents}
    (h : range (T.curve i) ⊆ W.openTube 1) : range (T.curve i) ⊆ W.tube r := by
  set g := fun u => axisDistSq (W.coord T i u)
  have hmem : ∀ u, p (T.curve i u) ∈ range W.base := fun u =>
    W.proj_mem_range_of_mem_tube (W.openTube_subset_tube 1 (h ⟨u, rfl⟩))
  have hg : Continuous g := continuous_iff_continuousAt.2 fun u =>
    contDiff_axisDistSq.continuous.continuousAt.comp (W.contDiffAt_coord T (hmem u)).continuousAt
  have hper : Periodic g 1 := fun u => congrArg axisDistSq (W.periodic_coord T i u)
  obtain ⟨u₀, -, hu₀⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 (zero_le_one' ℝ))
    hg.continuousOn
  have hmax : ∀ u, g u ≤ g u₀ := fun u => by
    obtain ⟨v, hv, e⟩ := hper.exists_mem_Ico₀ one_pos u
    exact e ▸ hu₀ (Ico_subset_Icc_self hv)
  rintro _ ⟨u, rfl⟩
  by_contra hu
  have hiff : ∀ v, (T.curve i v ∈ W.tube r ↔ g v ≤ r ^ 2) := fun v => by
    rw [← W.space_coord T (hmem v)]
    exact W.isPositiveEmbedding.1.injective.mem_set_image
  have hout : T.curve i u₀ ∉ W.tube r := fun hm =>
    hu ((hiff u).2 ((hmax u).trans ((hiff u₀).1 hm)))
  exact hc i u₀ (W.openTube_subset_tube 1 (h ⟨u₀, rfl⟩)) hout
    (IsLocalMax.deriv_eq_zero (.of_forall hmax))

omit [FiniteDimensional ℝ E] [IsManifold I ∞ F] in
/-- The pairings of the rim are finite in number. -/
lemma finite_discPairing (hp : Continuous p) (hr : r ^ 2 < 1) (hc : W.IsCollared r L₀) :
    Finite (W.DiscPairing r L₀) := by
  have hfin := W.finite_rim hp (hc.isTransverseToRim hr)
  have : Finite (W.rim L₀) := hfin.to_subtype
  have hmem : ∀ (pr : W.DiscPairing r L₀) (y : W.rim L₀), pr.1 y ∈ W.rim L₀ := fun pr y => by
    obtain ⟨hS, -, -, he⟩ := pr.2.choose_spec
    have hrim := AgreesOutside.rim_eq W hr hS.agreesOutside
    rw [he y]
    exact hrim.symm.subset (W.rimPartner_spec hp ((hS.isCollared hp hc).isTransverseToRim hr)
      (hrim.subset y.2)).1
  exact Finite.of_injective (fun pr y => (⟨pr.1 y, hmem pr y⟩ : W.rim L₀)) fun pr pr' e =>
    Subtype.ext (funext fun y => congrArg Subtype.val (congrFun e y))

omit [FiniteDimensional ℝ E] [IsManifold I ∞ F] in
/-- Removing the components over the disc from a state without crossings gives one among its
framed points with the same pairing and without circles. -/
theorem exists_state_without_circles (hp : ContMDiff J I ∞ p)
    (hc : W.IsCollared r L₀) (hS : W.IsState r L₀ T) (hsimple : W.IsSimpleOverDisc T) :
    ∃ S : FramedLink J M, W.IsState r L₀ S ∧ W.IsSimpleOverDisc S ∧ W.discCircles S = 0 ∧
      W.HasSamePairing T S ∧ S.support ⊆ T.support := by
  classical
  set keep := {i : Fin T.numComponents // ¬range (T.curve i) ⊆ W.openTube 1}
  let e : Fin (Fintype.card keep) ≃ keep := (Fintype.equivFin keep).symm
  let S : FramedLink J M :=
    { numComponents := Fintype.card keep
      band := fun k => T.band (e k).1
      isFramedLinkBand :=
        ⟨fun k => T.isFramedLinkBand.smooth _, fun k => T.isFramedLinkBand.periodic _,
          fun a b u v h => ⟨e.injective (Subtype.ext (T.isFramedLinkBand.injective _ _ u v h).1),
            (T.isFramedLinkBand.injective _ _ u v h).2⟩,
          fun k => T.isFramedLinkBand.independent _⟩ }
  have hsub : S.image ⊆ T.image := by
    intro y hy
    obtain ⟨k, t, rfl⟩ := FramedLink.mem_image_iff.1 hy
    exact FramedLink.mem_image_iff.2 ⟨_, t, rfl⟩
  have hkeep : ∀ {i t}, T.curve i t ∉ S.image → range (T.curve i) ⊆ W.openTube 1 :=
    fun {i t} h => by
    by_contra hn
    refine h (FramedLink.mem_image_iff.2 ⟨e.symm ⟨i, hn⟩, t, ?_⟩)
    show T.curve (e (e.symm ⟨i, hn⟩)).1 t = _
    rw [e.apply_symm_apply]
  have hagree : W.AgreesOutside r L₀ S := by
    refine hS.agreesOutside.trans (Subset.antisymm ?_ ?_)
    · rintro z ⟨hz, hzr⟩
      obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hz
      by_cases hn : range (T.curve i) ⊆ W.openTube 1
      · exact absurd ((hS.isCollared hp.continuous hc).range_subset_tube hn ⟨t, rfl⟩) hzr
      · refine ⟨mem_iUnion.2 ⟨e.symm ⟨i, hn⟩, t, ?_⟩, hzr⟩
        show T.band (e (e.symm ⟨i, hn⟩)).1 t = _
        rw [e.apply_symm_apply]
    · rintro z ⟨hz, hzr⟩
      obtain ⟨k, t, rfl⟩ := mem_iUnion.1 hz
      exact ⟨mem_iUnion.2 ⟨_, t, rfl⟩, hzr⟩
  refine ⟨S, ⟨hS.isRegularShadow.of_image_subset hp hsub, hagree, ?_⟩,
    hsimple.mono (inter_subset_inter_left _ hsub), ?_, fun y hy z hz => ?_,
    iUnion_subset fun k => range_subset_iff.2 fun t => mem_iUnion.2 ⟨(e k).1, t, rfl⟩⟩
  · rintro x ⟨y, hy, z, hz, hne, hpy, hpz⟩
    exact hS.crossing_mem x ⟨y, hsub hy, z, hsub hz, hne, hpy, hpz⟩
  · rw [discCircles, ncard_eq_zero, eq_empty_iff_forall_notMem]
    exact fun k hk => (e k).2 hk
  -- the components over the disc are apart from the arcs
  set D := T.image ∩ W.tube 1
  have hD' : S.image ∩ W.tube 1 ⊆ D := inter_subset_inter_left _ hsub
  have hyS : y ∈ S.image := by
    by_contra hn
    obtain ⟨i, t, rfl⟩ := FramedLink.mem_image_iff.1 hy.1
    exact ((W.rim_eq T).subset hy).2 (hkeep hn ⟨t, rfl⟩)
  refine ⟨fun h => ?_, fun h => connectedComponentIn_mono _ hD' h⟩
  have hcomp : connectedComponentIn D y ⊆ S.image := by
    have hclS : IsClosed S.image := (FramedLink.isCompact_image S).isClosed
    have hclR : IsClosed (⋃ i ∈ {i | range (T.curve i) ⊆ W.openTube 1}, range (T.curve i)) :=
      (Set.toFinite _).isClosed_biUnion fun i _ => T.isClosed_range_curve i
    intro w hw
    by_contra hwS
    obtain ⟨v, hv, hvS, hvR⟩ := isPreconnected_closed_iff.1
      (isPreconnected_connectedComponentIn (x := y) (F := D)) _ _
      hclS hclR
      (fun v hv => by
        obtain ⟨i, t, rfl⟩ := FramedLink.mem_image_iff.1 (connectedComponentIn_subset _ _ hv).1
        by_cases hvS : T.curve i t ∈ S.image
        exacts [.inl hvS, .inr (mem_iUnion₂.2 ⟨i, hkeep hvS, t, rfl⟩)])
      ⟨y, mem_connectedComponentIn ⟨hy.1, ((W.rim_eq T).subset hy).1.2⟩, hyS⟩
      ⟨w, hw, by
        obtain ⟨i, t, rfl⟩ := FramedLink.mem_image_iff.1 (connectedComponentIn_subset _ _ hw).1
        exact mem_iUnion₂.2 ⟨i, hkeep hwS, t, rfl⟩⟩
    obtain ⟨i, hi, t, rfl⟩ := mem_iUnion₂.1 hvR
    obtain ⟨k, u, hk⟩ := FramedLink.mem_image_iff.1 hvS
    obtain ⟨he, -⟩ := T.isFramedLinkBand.injective (e k).1 i u t hk
    exact (e k).2 (he ▸ hi)
  exact (isPreconnected_connectedComponentIn (x := y) (F := D)).subset_connectedComponentIn
    (mem_connectedComponentIn ⟨hy.1, ((W.rim_eq T).subset hy).1.2⟩)
    (F := S.image ∩ W.tube 1) (fun v hv => ⟨hcomp hv, (connectedComponentIn_subset _ _ hv).2⟩) h

variable {w : TurnForms o} {A : Rˣ} {f : FramedLink J M → G}

/-- Every state is a combination of the chosen ones under a function with the bracket laws. -/
theorem IsDiscEvaluation.exists_coefficients (hE : finrank ℝ E = 2) {s : F → M}
    (hps : IsIntervalBundleWithZeroSection I J p s) (hr : r ^ 2 < 1) (hc : W.IsCollared r L₀)
    [Fintype (W.DiscPairing r L₀)] (hf : W.IsDiscEvaluation r L₀ w A f) (hT : W.IsState r L₀ T) :
    ∃ c : W.DiscPairing r L₀ → R, f T = ∑ pr, c pr • f pr.state := by
  classical
  have hp := hps.1
  obtain ⟨n, hn⟩ : ∃ n,
      (T.shadowCrossings p ∩ W.base '' {z | z.1 ^ 2 + z.2 ^ 2 ≤ 1}).ncard = n := ⟨_, rfl⟩
  induction n using Nat.strong_induction_on generalizing T with
  | _ n ih =>
  rcases eq_empty_or_nonempty
    (T.shadowCrossings p ∩ W.base '' {z | z.1 ^ 2 + z.2 ^ 2 ≤ 1}) with h0 | ⟨x, hx, hxd⟩
  · have hsimple : W.IsSimpleOverDisc T := fun y hy z hz e => by
      by_contra hne
      refine eq_empty_iff_forall_notMem.1 h0 (p y) ⟨⟨y, hy.1, z, hz.1, hne, rfl, e.symm⟩, ?_⟩
      simpa using proj_mem_of_mem_tube hy.2
    obtain ⟨S, hS, hSs, hS0, hST, -⟩ := exists_state_without_circles hp hc hT hsimple
    have hrim := fun {U : FramedLink J M} (hU : W.IsState r L₀ U) =>
      AgreesOutside.rim_eq W hr hU.agreesOutside
    have htr := fun {U : FramedLink J M} (hU : W.IsState r L₀ U) =>
      (hU.isCollared hp.continuous hc).isTransverseToRim hr
    let pr : W.DiscPairing r L₀ := ⟨fun y => W.rimPartner S y, S, hS, hSs, hS0, fun _ => rfl⟩
    obtain ⟨hR, hRs, hR0, hRe⟩ := pr.2.choose_spec
    have hpair : W.HasSamePairing T pr.state := fun y hy z hz => by
      have hyS : y ∈ W.rim S := by rwa [← hrim hS, hrim hT]
      have hzS : z ∈ W.rim S := by rwa [← hrim hS, hrim hT]
      have hyR : y ∈ W.rim pr.state := by rwa [← hrim pr.isState, hrim hT]
      have hzR : z ∈ W.rim pr.state := by rwa [← hrim pr.isState, hrim hT]
      rw [hST y hy z hz, (W.rimPartner_spec hp.continuous (htr hS) hyS).2.2 z hzS,
        (W.rimPartner_spec hp.continuous (htr pr.isState) hyR).2.2 z hzR]
      rw [show W.rimPartner pr.state y = W.rimPartner S y from
        (hRe ⟨y, by rwa [hrim hT]⟩).symm]
    exact ⟨Pi.single pr ((-(A : R) ^ 2 - (↑A⁻¹ : R) ^ 2) ^ W.discCircles T *
        ((-(A ^ 3)) ^ ((halfTurns I w p T - halfTurns I w p pr.state) / 2) : Rˣ)), by
      simp [Pi.single_apply, ite_smul, hf.simple T pr.state hT pr.isState hsimple hRs hpair hR0]⟩
  have hxr := hT.crossing_mem x hx hxd
  have hN : W.openDisc r ∈ 𝓝 x :=
    ((W.isSurfaceWindow.isOpenEmbedding hE).isOpenMap _
      (isOpen_lt (by fun_prop) continuous_const)).mem_nhds hxr
  obtain ⟨W', Ψ, hΨ, K, hW0, hWN, -, hproj, hzero, hfix, hbox, hiso⟩ :=
    FramedLink.exists_crossing_box hE o hps hT.isRegularShadow hx hN
  set T₁ := hΨ.member 1
  have hcurve : ∀ i t, T₁.curve i t = T.curve i t := fun i t => hproj i (1, t)
  have himg : T₁.image = T.image := by
    ext y
    simp only [FramedLink.mem_image_iff, hcurve]
    rfl
  have hT₁ : W.IsState r L₀ T₁ := by
    refine ⟨hT.isRegularShadow.of_image_subset hp himg.subset, hT.agreesOutside.trans ?_,
      fun y hy => hT.crossing_mem y ?_⟩
    · have hband : ∀ i t, T.curve i t ∉ W.tube r → T₁.band i t = T.band i t := fun i t h =>
        hfix i (1, t) fun hm => h (W.openTube_subset_tube r (mem_openTube_of_mem_openDisc hm))
      refine Subset.antisymm ?_ ?_
      · rintro z ⟨hz, hzr⟩
        obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hz
        exact ⟨mem_iUnion.2 ⟨i, t, hband i t hzr⟩, hzr⟩
      · rintro z ⟨hz, hzr⟩
        obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hz
        have hzr' : T.curve i t ∉ W.tube r := hcurve i t ▸ hzr
        exact ⟨mem_iUnion.2 ⟨i, t, (hband i t hzr').symm⟩, hzr⟩
    · simpa only [FramedLink.shadowCrossings, himg] using hy
  obtain ⟨TA, TB, hA, hB⟩ := exists_kauffmanTriple W'.isPositiveEmbedding hbox
  have hiso₁ : ∀ y ∈ T₁.image, p y ∈ range W'.base → y ∈ W'.space '' crossingModel := himg ▸ hiso
  have hbox_r : ∀ z : TangentBundle J M, z.proj ∉ W.tube r → ∀ S', z ∉ localPiece W'.space S' := by
    rintro z hz S' ⟨q, -, rfl⟩
    exact hz (W.openTube_subset_tube r
      (mem_openTube_of_mem_openDisc (hWN ⟨planeProj q, (W'.proj_space q).symm⟩)))
  have hsmooth : ∀ {S' : Set (EuclideanSpace ℝ (Fin 3))} {U : FramedLink J M},
      AgreesWith W'.space K S' U →
      U.IsRegularShadow I p ∧ U.shadowCrossings p ⊆ T₁.shadowCrossings p \ {W'.base 0} →
      W.IsState r L₀ U ∧
        (U.shadowCrossings p ∩ W.base '' {z | z.1 ^ 2 + z.2 ^ 2 ≤ 1}).ncard < n := by
    intro S' U hU ⟨hreg, hcr⟩
    have hout : U.support \ TotalSpace.proj ⁻¹' W.tube r =
        T₁.support \ TotalSpace.proj ⁻¹' W.tube r := by
      ext z
      simp only [hU.2, hbox.2, Set.mem_sdiff, mem_union, mem_preimage]
      exact and_congr_left fun hz => by simp [hbox_r z hz]
    refine ⟨⟨hreg, hT₁.agreesOutside.trans hout.symm, fun y hy =>
      hT₁.crossing_mem y (hcr hy).1⟩, hn ▸ ?_⟩
    have hcT : T₁.shadowCrossings p = T.shadowCrossings p := by
      simp only [FramedLink.shadowCrossings, himg]
    refine Set.ncard_lt_ncard (ssubset_iff_subset_ne.2
      ⟨fun y hy => ⟨hcT ▸ (hcr hy.1).1, hy.2⟩, fun h => ?_⟩)
      ((FramedLink.finite_shadowCrossings hp hE hT.isRegularShadow).inter_of_left _)
    exact (hcr (h.symm.subset ⟨hx, hxd⟩).1).2 hW0.symm
  obtain ⟨hSA, hnA⟩ := hsmooth hA <| FramedLink.isRegularShadow_of_agreesWith hp
    (fun q hq => hq.2)
    (fun q hq hc => ((crossingModel_diff_core.symm.subset ⟨hq, hc⟩).1).1)
    hT₁.isRegularShadow hbox hiso₁ hA
  obtain ⟨hSB, hnB⟩ := hsmooth hB <| FramedLink.isRegularShadow_of_agreesWith hp
    (fun q hq => hq.2) smoothingModelB_subset_crossingModel
    hT₁.isRegularShadow hbox hiso₁ hB
  obtain ⟨ca, hca⟩ := ih _ hnA hSA rfl
  obtain ⟨cb, hcb⟩ := ih _ hnB hSB rfl
  refine ⟨fun pr => (A : R) * ca pr + (↑A⁻¹ : R) * cb pr, ?_⟩
  rw [← hf.reframe T Ψ hΨ hT hT₁ hzero hproj
    (fun i q h => hfix i q fun hm => h (mem_openTube_of_mem_openDisc hm)),
    hf.crossing W' K T₁ TA TB hT₁ hSA hSB hWN hbox hA hB hiso₁, hca, hcb]
  simp only [Finset.smul_sum, ← Finset.sum_add_distrib, smul_smul, ← add_smul]

end Canon.FibreWindow
