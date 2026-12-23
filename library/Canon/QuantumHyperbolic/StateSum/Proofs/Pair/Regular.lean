/-
A homeomorphism carrying a straight link onto the cores of smooth tubes is isotopic to a
diffeomorphism doing so.
-/
import Canon.Bridge.Proofs.Knot.CoreStraightening.Side
import Canon.Other.Proofs.Lemmas.Manifold.Smoothing.IsotopicRegular
import Canon.Other.Proofs.Lemmas.Manifold.Waldhausen.IsotopicGluing
import Canon.QuantumHyperbolic.StateSum.Proofs.Pair.SolidTorus
import Canon.QuantumHyperbolic.StateSum.Proofs.Pair.StraightCircle

/-!
# Smoothing a homeomorphism that keeps a link

A homeomorphism of closed smooth 3-manifolds that carries a straight link onto the cores of
smooth tubes is isotopic to a diffeomorphism that carries the link onto the same cores.

Route: a small isotopy makes the map regular along the link; in each tube the image of the link is
then a straight circle, carried back to the core by the straightening of
`Canon.CoreStraightening.exists_straightening`, which is isotopic to the identity relative to the
boundary of the tube; the map is smoothed away from the link relative to a neighbourhood of it.

## Main result

* `SpineCalculus.exists_diffeomorph_image_of_isStraightLink`
-/

noncomputable section

open Set Function Topology Metric Filter
open scoped Manifold ContDiff

namespace SpineCalculus

open Canon QuantumHyperbolic

/-- Euclidean 3-space. -/
private abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

/-- An isotopy fixing the complement of a disjoint union of open sets keeps each of them. -/
theorem mem_iff_apply_mem_of_isIsotopicToIdRel {X ι : Type*} [TopologicalSpace X] {U : ι → Set X}
    (hU : ∀ i, IsOpen (U i)) (hd : Pairwise fun i j => Disjoint (U i) (U j)) {Ψ : X ≃ₜ X}
    (hΨ : IsIsotopicToIdRel (⋃ i, U i)ᶜ Ψ) (i : ι) (y : X) : y ∈ U i ↔ Ψ y ∈ U i := by
  suffices H : ∀ Φ : X ≃ₜ X, IsIsotopicToIdRel (⋃ i, U i)ᶜ Φ → ∀ z ∈ U i, Φ z ∈ U i from
    ⟨H Ψ hΨ y, fun h => by simpa using H Ψ.symm hΨ.symm _ h⟩
  intro Φ ⟨F, hF, hF0, hF1, hFA⟩ z hz
  have hin : range (fun s : unitInterval => (F (s, z)).2) ⊆ U i ∪ ⋃ j ∈ ({i}ᶜ : Set ι), U j := by
    rintro _ ⟨s, rfl⟩
    by_cases h : (F (s, z)).2 ∈ ⋃ j, U j
    · obtain ⟨j, hj⟩ := mem_iUnion.1 h
      rcases eq_or_ne j i with rfl | hne
      exacts [.inl hj, .inr (mem_biUnion hne hj)]
    · have e : (F (s, z)).2 = z := congrArg Prod.snd
        (F.injective ((hFA s _ h).trans (Prod.ext (hF (s, z)).symm rfl)))
      exact .inl (show (F (s, z)).2 ∈ U i from e.symm ▸ hz)
  have h0 : (F (0, z)).2 ∈ U i := by rw [hF0]; exact hz
  have hsub := IsPreconnected.subset_left_of_subset_union (hU i)
    (isOpen_biUnion fun j _ => hU j)
    (disjoint_iUnion₂_right.2 fun j hj => hd (Ne.symm hj)) hin ⟨_, mem_range_self 0, h0⟩
    (isPreconnected_range (by fun_prop))
  have h1 := hsub (mem_range_self 1)
  simpa only [hF1] using h1

variable {M N : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M] [TopologicalSpace N]
  [T2Space N] [ChartedSpace E3 M] [IsManifold (𝓡 3) ∞ M] [ChartedSpace E3 N]
  [IsManifold (𝓡 3) ∞ N]

/-- **A homeomorphism carrying a straight link onto the cores of smooth tubes is isotopic to a
diffeomorphism carrying the link onto the same set.** -/
theorem exists_diffeomorph_image_of_isStraightLink (f : M ≃ₜ N) {L : Set M}
    (hL : IsStraightLink L) {k : ℕ} {σ : Fin k → Circle × ℂ → N}
    (hσ : ∀ i, IsOpenEmbedding (σ i))
    (hσl : ∀ i, IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ (σ i))
    (hd : Pairwise fun i j => Disjoint (range (σ i)) (range (σ j)))
    (hfL : f '' L = ⋃ i, σ i '' {p | p.2 = 0}) :
    ∃ D : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ N,
      D '' L = f '' L ∧ IsIsotopicToIdRel ∅ (D.toHomeomorph.trans f.symm) := by
  classical
  have hcore : ∀ i, IsCompact (σ i '' {p : Circle × ℂ | p.2 = 0}) := fun i =>
    isCompact_solidTorusCore.image (hσ i).continuous
  have hLc : IsCompact L := by
    rw [← f.preimage_image L, hfL]
    exact f.isCompact_preimage.2 (isCompact_iUnion hcore)
  -- regular along the link
  set W : Fin k → Set N := fun i => σ i '' (univ ×ˢ ball 0 1)
  obtain ⟨T, hT, ⟨S, hS, hSU, hTS⟩, hreg⟩ :=
    Smoothing.exists_isIsotopicToIdRel_regular f hLc isClosed_empty (empty_subset _)
      ((isOpen_iUnion fun i => (hσ i).isOpenMap _ (isOpen_univ.prod isOpen_ball)).preimage
        f.continuous) fun x hx => by
      obtain ⟨i, p, hp, e⟩ := mem_iUnion.1 (hfL.le (mem_image_of_mem f hx))
      exact mem_iUnion.2 ⟨i, p, ⟨mem_univ _, mem_ball_zero_iff.2 (by
        rw [show p.2 = 0 from hp, norm_zero]; exact one_pos)⟩, e⟩
  rw [union_empty] at hreg hT
  rw [sdiff_empty] at hSU
  set h₀ : M ≃ₜ N := T.trans f
  set Ψ : N ≃ₜ N := f.symm.trans h₀
  have hout : (⋃ i, range (σ i))ᶜ ⊆ f '' (f ⁻¹' ⋃ i, W i)ᶜ := fun y hy =>
    ⟨f.symm y, fun h => hy (by
      obtain ⟨i, hi⟩ := mem_iUnion.1 (show f (f.symm y) ∈ ⋃ i, W i from h)
      exact mem_iUnion.2 ⟨i, f.apply_symm_apply y ▸ image_subset_range _ _ hi⟩),
      f.apply_symm_apply y⟩
  have hΨ : IsIsotopicToIdRel (⋃ i, range (σ i))ᶜ Ψ := (hT.conj f).mono hout
  have hkeep := mem_iff_apply_mem_of_isIsotopicToIdRel (fun i => (hσ i).isOpen_range) hd hΨ
  have hconj : ∀ i, ∃ ψ : Circle × ℂ ≃ₜ Circle × ℂ, ∀ p, σ i (ψ p) = Ψ (σ i p) := fun i => by
    let e := (hσ i).isEmbedding.toHomeomorph
    exact ⟨e.trans ((Ψ.subtype (hkeep i)).trans e.symm), fun p =>
      congrArg Subtype.val (e.apply_symm_apply (Ψ.subtype (hkeep i) (e p)))⟩
  choose ψ hψ using hconj
  have hΨid : ∀ y ∉ f '' S, Ψ y = y := fun y hy => by
    show f (T (f.symm y)) = y
    rw [hTS fun h => hy ⟨_, h, f.apply_symm_apply y⟩, id, f.apply_symm_apply]
  -- the link near a tube
  have hnear : ∀ i x, x ∈ L ∩ f ⁻¹' range (σ i) ↔ ∃ z, f x = σ i (z, 0) := fun i x => by
    refine ⟨fun ⟨hx, hxi⟩ => ?_, fun ⟨z, hz⟩ => ⟨?_, ⟨_, hz.symm⟩⟩⟩
    · obtain ⟨j, ⟨z, w⟩, rfl : w = 0, e⟩ := mem_iUnion.1 (hfL.le (mem_image_of_mem f hx))
      obtain rfl : j = i := by
        by_contra hne
        exact disjoint_left.1 (hd hne) ⟨_, e⟩ hxi
      exact ⟨z, e.symm⟩
    · exact f.injective.mem_set_image.1 (hfL.ge (mem_iUnion.2 ⟨i, _, rfl, hz.symm⟩))
  have hh₀ : ∀ i x z, f x = σ i (z, 0) → h₀ x = σ i (ψ i (z, 0)) := fun i x z h => by
    rw [hψ, ← h]
    exact congrArg h₀ (f.symm_apply_apply x).symm
  -- the straightening in one tube
  have hstraight : ∀ i, ∃ φ : Circle × ℂ ≃ₜ Circle × ℂ,
      IsIsotopicToIdRel {p | 1 ≤ ‖p.2‖} φ ∧
      range (fun z => φ (ψ i (z, 0))) = range (fun z : Circle => (z, (0 : ℂ))) ∧
      ∀ z, IsLocalDiffeomorphAt ((𝓡 1).prod 𝓘(ℝ, ℂ)) ((𝓡 1).prod 𝓘(ℝ, ℂ)) ∞ φ
        (ψ i (z, 0)) := by
    intro i
    have hSW : ∀ p, σ i p ∈ f '' S → ‖p.2‖ < 1 := fun p hp => by
      obtain ⟨x, hx, e⟩ := hp
      obtain ⟨j, r, hr, e'⟩ := mem_iUnion.1 (hSU hx)
      obtain rfl : j = i := by
        by_contra hne
        exact disjoint_left.1 (hd hne) ⟨r, e'⟩ ⟨p, e.symm⟩
      exact (hσ j).injective (e'.trans e) ▸ mem_ball_zero_iff.1 hr.2
    have hpre : IsCompact (σ i ⁻¹' (f '' S)) := by
      rw [(hσ i).isInducing.isCompact_iff, image_preimage_eq_inter_range,
        show f '' S ∩ range (σ i) = f '' S \ ⋃ j ∈ ({i}ᶜ : Set (Fin k)), range (σ j) from
          Subset.antisymm (fun y hy => ⟨hy.1, fun h => by
            obtain ⟨j, hj, hj'⟩ := mem_iUnion₂.1 h
            exact disjoint_left.1 (hd hj) hj' hy.2⟩) fun y hy => ⟨hy.1, by
            obtain ⟨x, hx, rfl⟩ := hy.1
            obtain ⟨j, hj⟩ := mem_iUnion.1 (hSU hx)
            by_contra h
            exact hy.2 (mem_biUnion (fun e : j = i => h (e ▸ image_subset_range _ _ hj))
              (image_subset_range _ _ hj))⟩]
      exact (hS.image f.continuous).diff (isOpen_biUnion fun j _ => (hσ j).isOpen_range)
    obtain ⟨ρ, hρ, hρS⟩ : ∃ ρ < (1 : ℝ), ∀ p, σ i p ∈ f '' S → ‖p.2‖ < ρ := by
      rcases (σ i ⁻¹' (f '' S)).eq_empty_or_nonempty with h | h
      · exact ⟨0, one_pos, fun p hp => absurd hp (eq_empty_iff_forall_notMem.1 h p)⟩
      · obtain ⟨p, hp, hmax⟩ := hpre.exists_isMaxOn h continuous_snd.norm.continuousOn
        exact ⟨(‖p.2‖ + 1) / 2, by linarith [hSW p hp], fun r hr =>
          (isMaxOn_iff.1 hmax r hr).trans_lt (by linarith [hSW p hp])⟩
    have hψid : ∀ p, ρ ≤ ‖p.2‖ → ψ i p = p := fun p hp => (hσ i).injective (by
      rw [hψ, hΨid _ fun h => not_lt.2 hp (hρS p h)])
    -- the image of the link in the model solid torus
    set O : Set M := f ⁻¹' range (σ i)
    set g : M → E3 := CoreStraightening.axisTube ∘ invFun (σ i) ∘ h₀
    have hh₀O : ∀ x ∈ O, h₀ x ∈ range (σ i) := fun x hx => by
      have h := (hkeep i (f x)).1 hx
      rwa [show Ψ (f x) = h₀ x from congrArg h₀ (f.symm_apply_apply x)] at h
    have hg : InjOn g O := fun x hx y hy h => h₀.injective (by
      rw [← invFun_eq (hh₀O x hx), ← invFun_eq (hh₀O y hy)]
      exact congrArg (σ i) (CoreStraightening.isOpenEmbedding_axisTube.injective h))
    have hgx : ∀ x z, f x = σ i (z, 0) → g x = CoreStraightening.axisTube (ψ i (z, 0)) :=
      fun x z h => by
        show CoreStraightening.axisTube (invFun (σ i) (h₀ x)) = _
        rw [hh₀ i x z h, leftInverse_invFun (hσ i).injective]
    have hOo : IsOpen O := (hσ i).isOpen_range.preimage f.continuous
    have hgl : ∀ x ∈ L ∩ O, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ g x := fun x hx => by
      have he : σ i ∘ (invFun (σ i) ∘ h₀) =ᶠ[𝓝 x] h₀ :=
        eventually_of_mem (hOo.mem_nhds hx.2) fun y hy => invFun_eq (hh₀O y hy)
      exact ((hσl i _).of_comp ((hσ i).isInducing.continuousAt_iff.2
        ((h₀.continuous.continuousAt).congr he.symm))
        (Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq (hreg hx.1) he.symm)).comp (𝓡 3) E3
          (g := CoreStraightening.axisTube) (CoreStraightening.isLocalDiffeomorph_axisTube _)
    have himage : g '' (L ∩ O) =
        range fun z => CoreStraightening.axisTube (ψ i (z, 0)) := by
      ext y
      constructor
      · rintro ⟨x, hx, rfl⟩
        obtain ⟨z, hz⟩ := (hnear i x).1 hx
        exact ⟨z, (hgx x z hz).symm⟩
      · rintro ⟨z, rfl⟩
        have hz : f (f.symm (σ i (z, 0))) = σ i (z, 0) := f.apply_symm_apply _
        exact ⟨_, (hnear i _).2 ⟨z, hz⟩, hgx _ z hz⟩
    have hΓ : IsStraightLink (g '' (L ∩ O)) :=
      (hL.inter_isOpen hOo).image hOo inter_subset_right hg hgl
    have hc : Continuous fun z => CoreStraightening.axisTube (ψ i (z, 0)) :=
      CoreStraightening.continuous_axisTube.comp ((ψ i).continuous.comp (by fun_prop))
    have : ConnectedSpace Circle := Circle.exp_surjective.connectedSpace Circle.exp.continuous
    rw [himage] at hΓ
    obtain ⟨q, hq, hql, hqU, hqc⟩ := hΓ.exists_openTube (isCompact_range hc)
      (isConnected_range hc)
      (U := CoreStraightening.axisTube '' (univ ×ˢ ball (0 : ℂ) 1))
      (CoreStraightening.isOpenEmbedding_axisTube.isOpenMap _ (isOpen_univ.prod isOpen_ball))
      (by
        rintro _ ⟨z, rfl⟩
        refine mem_image_of_mem _ ⟨mem_univ _, mem_ball_zero_iff.2 (not_le.1 fun h => ?_)⟩
        rw [(ψ i).injective (hψid _ (hρ.le.trans h))] at h
        simp only [norm_zero] at h
        linarith)
    obtain ⟨φ, hφ, hφc, hφl⟩ :=
      CoreStraightening.exists_straightening hρ hψid hq hql hqU hqc
    exact ⟨φ, isIsotopicToIdRel_solidTorus φ hφ, hφc, hφl⟩
  choose φ hφ hφc hφl using hstraight
  -- the straightenings of all the tubes
  set C : Fin k → Set N := fun i => σ i '' (univ ×ˢ closedBall 0 1)
  have hall : ∀ s : Finset (Fin k), ∃ H : N ≃ₜ N, IsIsotopicToIdRel ∅ H ∧
      (∀ i ∈ s, ∀ p, H (σ i p) = σ i (φ i p)) ∧ ∀ y, (∀ i ∈ s, y ∉ C i) → H y = y := by
    intro s
    induction s using Finset.induction with
    | empty => exact ⟨.refl N, isIsotopicToIdRel_refl _, by simp, fun y _ => rfl⟩
    | insert a s ha ih =>
      obtain ⟨H, hH, hHσ, hHid⟩ := ih
      obtain ⟨E, hE, hEσ, hEid⟩ := (hφ a).exists_extend (hσ a)
        (isCompact_univ.prod (isCompact_closedBall (0 : ℂ) 1)) fun p hp =>
          le_of_lt (not_le.1 fun h => hp ⟨mem_univ _, mem_closedBall_zero_iff.2 h⟩)
      have hfar : ∀ i, i ≠ a → ∀ p, σ i p ∉ C a := fun i hi p h =>
        disjoint_left.1 (hd hi) (mem_range_self p) (image_subset_range _ _ h)
      refine ⟨H.trans E, hH.trans (hE.mono (empty_subset _)), fun i hi p => ?_, fun y hy => ?_⟩
      · show E (H (σ i p)) = σ i (φ i p)
        rcases Finset.mem_insert.1 hi with rfl | hi
        · rw [hHid _ fun j hj h => disjoint_left.1 (hd (ne_of_mem_of_not_mem hj ha))
            (image_subset_range _ _ h) (mem_range_self p), hEσ]
        · rw [hHσ i hi, hEid _ (hfar i (ne_of_mem_of_not_mem hi ha) _)]
      · show E (H y) = y
        rw [hHid y fun i hi => hy i (Finset.mem_insert_of_mem hi),
          hEid y (hy a (Finset.mem_insert_self a s))]
  obtain ⟨H, hH, hHσ, -⟩ := hall Finset.univ
  -- regular along the link, and keeping its image
  set G : M ≃ₜ N := h₀.trans H
  have hGz : ∀ i x z, f x = σ i (z, 0) → G x = σ i (φ i (ψ i (z, 0))) := fun i x z h =>
    (congrArg H (hh₀ i x z h)).trans (hHσ i (Finset.mem_univ i) _)
  have hGL : G '' L = f '' L := by
    rw [hfL]
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨i, ⟨z, w⟩, rfl : w = 0, e⟩ := mem_iUnion.1 (hfL.le (mem_image_of_mem f hx))
      rw [hGz i x z e.symm]
      obtain ⟨z', hz'⟩ := (hφc i).le ⟨z, rfl⟩
      exact mem_iUnion.2 ⟨i, _, rfl, congrArg (σ i) hz'⟩
    · intro hy
      obtain ⟨i, ⟨z, w⟩, rfl : w = 0, rfl⟩ := mem_iUnion.1 hy
      obtain ⟨z', hz'⟩ := (hφc i).ge ⟨z, rfl⟩
      have h := f.apply_symm_apply (σ i (z', 0))
      exact ⟨_, ((hnear i _).2 ⟨z', h⟩).1, (hGz i _ z' h).trans (congrArg (σ i) hz')⟩
  have hGr : L ⊆ Smoothing.regularSet G := fun x hx => by
    obtain ⟨i, ⟨z, w⟩, rfl : w = 0, e⟩ := mem_iUnion.1 (hfL.le (mem_image_of_mem f hx))
    refine (hreg hx).comp (𝓡 3) N (g := H) ?_
    rw [hh₀ i x z e.symm]
    exact Manifold.isLocalDiffeomorphAt_of_eventually_comp_eq (hσl i _)
      ((hφl i z).comp (𝓡 3) N (g := σ i) (hσl i _))
      (.of_forall fun p => hHσ i (Finset.mem_univ i) p)
  -- regular everywhere
  have := ChartedSpace.locallyCompactSpace E3 M
  obtain ⟨P, hP, hLP, hPr⟩ := exists_compact_between hLc (Smoothing.isOpen_regularSet G) hGr
  obtain ⟨χ, hχ, -, hall'⟩ := Smoothing.exists_isIsotopicToIdRel_regular G isCompact_univ
    hP.isClosed hPr isOpen_univ (subset_univ _)
  refine ⟨IsLocalDiffeomorph.diffeomorphOfBijective
    (fun x => hall' (.inl (mem_univ x))) (χ.trans G).bijective, ?_, ?_⟩
  · rw [← hGL]
    refine image_congr fun x hx => ?_
    show G (χ x) = G x
    obtain ⟨F, -, -, hF1, hFA⟩ := hχ
    exact congrArg G (congrArg Prod.snd ((hF1 x).symm.trans
      (hFA 1 x (.inr (interior_subset (hLP hx))))))
  · have hGiso : IsIsotopicToIdRel ∅ (G.trans f.symm) := by
      have h1 := (hH.conj f.symm).mono (B := ∅) (empty_subset _)
      convert (hT.mono (B := ∅) (empty_subset _)).trans h1 using 1
      exact Homeomorph.ext fun x => rfl
    convert (hχ.mono (B := ∅) (empty_subset _)).trans hGiso using 1
    exact Homeomorph.ext fun x => rfl

end SpineCalculus

end
