import Canon.Other.Proofs.Lemmas.Manifold.PlaneCurves.DiscArcs
import Canon.Other.Proofs.Lemmas.Skein.IntervalBundle.BaseValue.DiscPieces

/-!
# Two links over a disc as two systems of arcs with the same ends

Over the unit disc of a window two links without crossing that join the same rim points alike give
two systems of smooth disjoint arcs across the plane disc with the same ends, up to the circles of
each.
-/

noncomputable section

open Set Filter Function Bundle Topology
open scoped Manifold ContDiff

namespace Canon

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [T2Space F]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold J ∞ M] [T2Space M]
  {o : ManifoldOrientation J M} {p : M → F}

namespace FibreWindow

variable (W : FibreWindow I o p) {L L' : FramedLink J M}

/-- The components of a link inside the open cylinder of a window. -/
def circleSet (L : FramedLink J M) : Set (Fin L.numComponents) :=
  {i | range (L.curve i) ⊆ W.openTube 1}

omit [FiniteDimensional ℝ E] [T2Space F] [T2Space M] in
/-- The number of circles over the disc counts them. -/
lemma discCircles_eq (L : FramedLink J M) : W.discCircles L = (W.circleSet L).ncard := rfl

variable (hp : Continuous p) (hE : Module.finrank ℝ E = 2)
include hp hE

/-- The arc of a rim point in plane coordinates. -/
theorem exists_shadowArc (hr : L.IsRegularShadow I p) (hc : L.shadowCrossings p = ∅)
    (hT : W.IsTransverseToRim L) {y : M} (hy : y ∈ W.rim L) :
    ∃ u : ℝ → ℂ, PlaneCurves.IsSmoothDiscArc u ∧
      W.base (Complex.equivRealProdCLM (u 0)) = p y ∧
      W.base (Complex.equivRealProdCLM (u 1)) = p (W.rimPartner L y) ∧
      (fun z => W.base (Complex.equivRealProdCLM z)) '' (u '' Icc 0 1) =
        p '' connectedComponentIn (L.image ∩ W.tube 1) y := by
  obtain ⟨i, t₀, σ, u₁, hσ, hu₁, hu₁', rfl, hrim₁, hin, hcomp⟩ := W.exists_rimArc hp hT hy
  set θ : ℝ → ℝ := fun s => t₀ + σ * u₁ * s
  have hθ : ∀ s, HasDerivAt θ (σ * u₁) s := fun s => by
    show HasDerivAt (fun s => t₀ + σ * u₁ * s) _ s
    exact (((hasDerivAt_id s).const_mul (σ * u₁)).const_add t₀).congr_deriv (mul_one _)
  have hne : σ * u₁ ≠ 0 := mul_ne_zero (by rcases hσ with rfl | rfl <;> norm_num) hu₁.ne'
  have hγ : ∀ s ∈ Icc (0 : ℝ) 1, L.curve i (θ s) ∈ W.tube 1 := fun s hs => by
    have h : L.curve i (t₀ + σ * (u₁ * s)) ∈
        connectedComponentIn (L.image ∩ W.tube 1) (L.curve i t₀) :=
      hcomp ▸ ⟨u₁ * s, ⟨mul_nonneg hu₁.le hs.1, mul_le_of_le_one_right hu₁.le hs.2⟩, rfl⟩
    rw [← mul_assoc] at h
    exact (connectedComponentIn_subset _ _ h).2
  have hW : ∀ s ∈ Icc (0 : ℝ) 1, p (L.curve i (θ s)) ∈ range W.base := fun s hs =>
    W.proj_mem_range_of_mem_tube (hγ s hs)
  have he₀ : θ 0 = t₀ := by simp [θ]
  have he₁ : θ 1 = t₀ + σ * u₁ := by simp [θ]
  refine ⟨fun s => W.shadowCoord L i (θ s), ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · exact continuousOn_of_forall_continuousAt fun s hs =>
      ((W.contDiffAt_shadowCoord (hW s hs)).continuousAt).comp (hθ s).continuousAt
  · intro s hs t ht e
    obtain ⟨-, k, hk⟩ := L.isFramedLinkBand.injective i i (θ s) (θ t)
      (FramedLink.injOn_of_shadowCrossings_eq_empty hc
        (FramedLink.mem_image_iff.2 ⟨i, _, rfl⟩) (FramedLink.mem_image_iff.2 ⟨i, _, rfl⟩)
        ((W.shadowCoord_eq_iff (hW s hs) (hW t ht)).1 e))
    have hk' : σ * u₁ * (t - s) = k := by simp only [θ] at hk; linarith
    have hk1 : |(k : ℝ)| < 1 := by
      rw [← hk', abs_mul, abs_mul, show |σ| = 1 by rcases hσ with rfl | rfl <;> norm_num,
        abs_of_pos hu₁, one_mul]
      exact (mul_le_of_le_one_right hu₁.le
        (abs_le.2 ⟨by linarith [hs.2, ht.1], by linarith [hs.1, ht.2]⟩)).trans_lt hu₁'
    obtain rfl : k = 0 := by
      have : |k| < 1 := by exact_mod_cast hk1
      simpa [Int.abs_lt_one_iff] using this
    have := (mul_eq_zero.1 (hk'.trans Int.cast_zero)).resolve_left hne
    linarith
  · show ‖W.shadowCoord L i (θ 0)‖ = 1
    rw [he₀]; exact W.norm_shadowCoord_rim hy
  · show ‖W.shadowCoord L i (θ 1)‖ = 1
    rw [he₁]; exact W.norm_shadowCoord_rim hrim₁
  · intro s hs
    rw [mem_ball_zero_iff]
    refine W.norm_shadowCoord_lt ?_
    have := hin (u₁ * s) ⟨mul_pos hu₁ hs.1, mul_lt_of_lt_one_right hu₁ hs.2⟩
    rwa [← mul_assoc] at this
  · exact ⟨θ ⁻¹' (L.curve i ⁻¹' (p ⁻¹' range W.base)),
      ((((W.isSurfaceWindow.isOpen_range hE).preimage hp).preimage (L.continuous_curve i)).preimage
        (continuous_const.add (continuous_const.mul continuous_id))), hW,
      fun s hs => ((W.contDiffAt_shadowCoord hs).comp s
        (contDiff_const.add (contDiff_const.mul contDiff_id)).contDiffAt).contDiffWithinAt⟩
  · intro s hs
    rw [show deriv (fun s => W.shadowCoord L i (θ s)) s = _ from
      (((W.contDiffAt_shadowCoord (hW s hs)).differentiableAt (by simp)).hasDerivAt.scomp s
        (hθ s)).deriv]
    exact smul_ne_zero hne (W.deriv_shadowCoord_ne_zero hp hE (hW s hs) (hr.immersed i _))
  · intro s hs
    have hs' : s ∈ Icc (0 : ℝ) 1 := by rcases hs with rfl | rfl <;> simp
    have hrim : L.curve i (θ s) ∈ W.rim L := by
      rcases hs with rfl | rfl
      exacts [he₀.symm ▸ hy, he₁.symm ▸ hrim₁]
    have hd : DifferentiableAt ℝ (fun x => axisDistSq (W.coord L i x)) (θ s) :=
      (contDiff_axisDistSq.contDiffAt.comp _
        (W.contDiffAt_coord L (hW s hs'))).differentiableAt (by simp)
    simp only [Complex.normSq_eq_norm_sq, W.normSq_shadowCoord]
    rw [show deriv (fun s => axisDistSq (W.coord L i (θ s))) s = _ from
      (hd.hasDerivAt.comp s (hθ s)).deriv]
    exact mul_ne_zero (hT i _ hrim) hne
  · rw [W.base_shadowCoord (hW 0 (by simp)), he₀]
  · rw [W.base_shadowCoord (hW 1 (by simp)), he₁]
    refine congrArg p ?_
    obtain ⟨-, -, hall⟩ := W.rimPartner_spec hp hT hy
    have hj : W.IsJoined L (L.curve i t₀) (L.curve i (t₀ + σ * u₁)) := by
      rw [IsJoined, hcomp]
      exact ⟨u₁, ⟨hu₁.le, le_rfl⟩, rfl⟩
    refine ((hall _ hrim₁).1 hj).resolve_left fun e => ?_
    obtain ⟨-, k, hk⟩ := L.isFramedLinkBand.injective i i _ _ e
    have hk1 : |(k : ℝ)| < 1 := by
      rcases hσ with rfl | rfl <;> rw [abs_lt] <;> constructor <;> linarith
    obtain rfl : k = 0 := by
      have : |k| < 1 := by exact_mod_cast hk1
      simpa [Int.abs_lt_one_iff] using this
    rcases hσ with rfl | rfl <;> simp at hk <;> linarith
  · rw [hcomp, image_image, image_image]
    ext x
    constructor
    · rintro ⟨s, hs, rfl⟩
      refine ⟨u₁ * s, ⟨mul_nonneg hu₁.le hs.1, mul_le_of_le_one_right hu₁.le hs.2⟩, ?_⟩
      simp only [W.base_shadowCoord (hW s hs), ← mul_assoc, θ]
    · rintro ⟨v, hv, rfl⟩
      have hs : v / u₁ ∈ Icc (0 : ℝ) 1 :=
        ⟨div_nonneg hv.1 hu₁.le, (div_le_one hu₁).2 hv.2⟩
      refine ⟨v / u₁, hs, ?_⟩
      show W.base (Complex.equivRealProdCLM (W.shadowCoord L i (θ (v / u₁)))) = _
      rw [W.base_shadowCoord (hW _ hs)]
      simp only [θ, mul_assoc, mul_div_cancel₀ _ hu₁.ne']

/-- Two links without crossing with the same rim shadow and the same pairing give two arc systems
with the same ends, which cover their shadows over the disc up to circles. -/
theorem exists_discArcs (hr : L.IsRegularShadow I p) (hc : L.shadowCrossings p = ∅)
    (hr' : L'.IsRegularShadow I p) (hc' : L'.shadowCrossings p = ∅)
    (h : W.IsTangleChange L L') (hrim : p '' W.rim L = p '' W.rim L') :
    ∃ (n : ℕ) (u v : Fin n → ℝ → ℂ), (∀ k, PlaneCurves.IsSmoothDiscArc (u k)) ∧
      (∀ k, PlaneCurves.IsSmoothDiscArc (v k)) ∧
      Pairwise (Disjoint on fun k => u k '' Icc 0 1) ∧
      Pairwise (Disjoint on fun k => v k '' Icc 0 1) ∧
      (∀ k, u k 0 = v k 0 ∧ u k 1 = v k 1) ∧
      (fun z => W.base (Complex.equivRealProdCLM z)) '' (⋃ k, u k '' Icc 0 1) =
        p '' ((⋃ i ∈ (W.circleSet L)ᶜ, range (L.curve i)) ∩ W.tube 1) ∧
      (fun z => W.base (Complex.equivRealProdCLM z)) '' (⋃ k, v k '' Icc 0 1) =
        p '' (L'.image ∩ W.tube 1) := by
  classical
  set ψ : ℂ → F := fun z => W.base (Complex.equivRealProdCLM z)
  have hψ : Injective ψ := W.isSurfaceWindow.2.1.comp Complex.equivRealProdCLM.injective
  -- the partner over the same point
  have hover : ∀ y ∈ W.rim L, ∃ y' ∈ W.rim L', p y' = p y := fun y hy => by
    obtain ⟨y', hy', e⟩ := hrim.subset ⟨y, hy, rfl⟩
    exact ⟨y', hy', e⟩
  choose φ hφ hφp using hover
  have hpart : ∀ y (hy : y ∈ W.rim L),
      p (W.rimPartner L' (φ y hy)) = p (W.rimPartner L y) := fun y hy => by
    obtain ⟨hz, hzy, hall⟩ := W.rimPartner_spec hp h.transverse hy
    obtain ⟨-, -, hall'⟩ := W.rimPartner_spec hp h.transverse' (hφ y hy)
    have hj := (h.pairing y hy _ hz _ (hφ y hy) _ (hφ _ hz) (hφp y hy).symm (hφp _ hz).symm).1
      ((hall _ hz).2 (.inr rfl))
    rcases (hall' _ (hφ _ hz)).1 hj with e | e
    · exact absurd (FramedLink.injOn_of_shadowCrossings_eq_empty hc hz.1 hy.1
        ((hφp _ hz).symm.trans ((congrArg p e).trans (hφp y hy)))) hzy
    · rw [← e, hφp]
  -- one rim point on each arc
  set K := L.image ∩ W.tube 1
  set S := connectedComponentIn K '' W.rim L
  have hfin : S.Finite := (W.finite_rim hp h.transverse).image _
  obtain ⟨n, g, hg, hgS⟩ : ∃ (n : ℕ) (g : Fin n → S), Injective g ∧ Surjective g :=
    have := hfin.fintype
    ⟨_, (Fintype.equivFin S).symm, Equiv.injective _, Equiv.surjective _⟩
  choose y hy hyC using fun k => (g k).2
  choose u hu hu0 hu1 huC using fun k =>
    W.exists_shadowArc hp hE hr hc h.transverse (hy k)
  choose v hv hv0 hv1 hvC using fun k =>
    W.exists_shadowArc hp hE hr' hc' h.transverse' (hφ _ (hy k))
  have hsub : ∀ {T : FramedLink J M} {x : M},
      connectedComponentIn (T.image ∩ W.tube 1) x ⊆ T.image ∩ W.tube 1 :=
    fun {T x} => connectedComponentIn_subset _ _
  have hinjK := FramedLink.injOn_of_shadowCrossings_eq_empty hc
  have hinjK' := FramedLink.injOn_of_shadowCrossings_eq_empty hc'
  have hcomp' : ∀ {z : M}, z ∈ K → ∀ {k l}, z ∈ connectedComponentIn K (y k) →
      z ∈ connectedComponentIn K (y l) → k = l := fun {z} _ {k l} h1 h2 => hg <| Subtype.ext <| by
    rw [← hyC k, ← hyC l, connectedComponentIn_eq h1, connectedComponentIn_eq h2]
  refine ⟨n, u, v, hu, hv, fun k l hkl => ?_, fun k l hkl => ?_,
    fun k => ⟨hψ ((hu0 k).trans ((hφp _ (hy k)).symm.trans (hv0 k).symm)),
      hψ ((hu1 k).trans ((hpart _ (hy k)).symm.trans (hv1 k).symm))⟩, ?_, ?_⟩
  · show Disjoint (u k '' _) (u l '' _)
    rw [← disjoint_image_iff hψ, huC, huC, Set.disjoint_left]
    rintro _ ⟨z, hz, rfl⟩ ⟨z', hz', e⟩
    obtain rfl := hinjK (hsub hz').1 (hsub hz).1 e
    exact hkl (hcomp' (hsub hz) hz hz')
  · show Disjoint (v k '' _) (v l '' _)
    rw [← disjoint_image_iff hψ, hvC, hvC, Set.disjoint_left]
    rintro _ ⟨z, hz, rfl⟩ ⟨z', hz', e⟩
    obtain rfl := hinjK' (hsub hz').1 (hsub hz).1 e
    refine hkl (hcomp' ((W.rim_eq L).subset (hy k)).1
      (mem_connectedComponentIn ((W.rim_eq L).subset (hy k)).1) ?_)
    have hj : W.IsJoined L' (φ _ (hy l)) (φ _ (hy k)) := by
      rw [IsJoined, connectedComponentIn_eq hz', ← connectedComponentIn_eq hz]
      exact mem_connectedComponentIn ((W.rim_eq L').subset (hφ _ (hy k))).1
    exact (h.pairing _ (hy l) _ (hy k) _ (hφ _ (hy l)) _ (hφ _ (hy k)) (hφp _ _).symm
      (hφp _ _).symm).2 hj
  · rw [image_iUnion, show (⋃ k, ψ '' (u k '' Icc 0 1)) =
      ⋃ k, p '' connectedComponentIn K (y k) from iUnion_congr huC]
    ext x
    simp only [mem_iUnion]
    constructor
    · rintro ⟨k, z, hz, rfl⟩
      refine ⟨z, ⟨?_, (hsub hz).2⟩, rfl⟩
      obtain ⟨i, t, rfl⟩ := FramedLink.mem_image_iff.1 (hsub hz).1
      refine mem_iUnion₂.2 ⟨i, fun hi => ?_, t, rfl⟩
      have hset : connectedComponentIn K (y k) ⊆ range (L.curve i) := by
        rw [connectedComponentIn_eq hz, ← L.connectedComponentIn_image i t]
        exact connectedComponentIn_mono _ inter_subset_left
      exact ((W.rim_eq L).subset (hy k)).2
        (hi (hset (mem_connectedComponentIn ((W.rim_eq L).subset (hy k)).1)))
    · rintro ⟨z, ⟨hzu, hzt⟩, rfl⟩
      obtain ⟨i, hi, t, rfl⟩ := mem_iUnion₂.1 hzu
      obtain ⟨w, hw, hj⟩ := W.exists_isJoined_rim hp hzt hi
      obtain ⟨k, hk⟩ := hgS ⟨_, mem_image_of_mem _ hw⟩
      refine ⟨k, L.curve i t, ?_, rfl⟩
      rw [hyC k, hk]
      exact hj
  · rw [image_iUnion, show (⋃ k, ψ '' (v k '' Icc 0 1)) =
      ⋃ k, p '' connectedComponentIn (L'.image ∩ W.tube 1) (φ (y k) (hy k)) from iUnion_congr hvC]
    ext x
    simp only [mem_iUnion]
    constructor
    · rintro ⟨k, z, hz, rfl⟩
      exact ⟨z, hsub hz, rfl⟩
    · rintro ⟨z, hz, rfl⟩
      obtain ⟨i, t, rfl⟩ := FramedLink.mem_image_iff.1 hz.1
      have hi : i ∉ W.circleSet L' := by
        have := (Set.ncard_eq_zero (toFinite _)).1 ((W.discCircles_eq L').symm.trans h.circles)
        simp [this]
      obtain ⟨w', hw', hj⟩ := W.exists_isJoined_rim hp hz.2 hi
      obtain ⟨w, hw, e⟩ := hrim.symm.subset ⟨w', hw', rfl⟩
      obtain ⟨k, hk⟩ := hgS ⟨_, mem_image_of_mem _ hw⟩
      refine ⟨k, L'.curve i t, ?_, rfl⟩
      have hjk : W.IsJoined L (y k) w := by
        show w ∈ connectedComponentIn K (y k)
        rw [hyC k, hk]
        exact mem_connectedComponentIn ((W.rim_eq L).subset hw).1
      have hj' := (h.pairing _ (hy k) _ hw _ (hφ _ (hy k)) _ hw' (hφp _ _).symm e).1 hjk
      exact connectedComponentIn_eq hj' ▸ hj

end FibreWindow

end Canon
