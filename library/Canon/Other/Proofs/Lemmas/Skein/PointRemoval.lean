import Canon.Other.Proofs.Lemmas.Manifold.InverseFunction
import Canon.Other.Proofs.Lemmas.Skein.Homotopy.CollisionTimes
import Canon.Other.Proofs.Lemmas.Skein.SkeinModule.OpenPiece
import Canon.Other.Proofs.Lemmas.Skein.PointRemoval.Move
import Canon.Other.Proofs.Lemmas.Skein.UnionIsotopy

/-!
# Removing a point does not change the skein module

Links and isotopies of links in a three-manifold are moved off a given point, and so are the balls
that carry skein relations. Hence the inclusion of the complement of an interior point induces an
isomorphism of Kauffman bracket skein modules.
-/

noncomputable section

open Set Function MeasureTheory Bundle Module
open scoped Manifold ContDiff Topology

namespace Canon

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [J.Boundaryless]
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N]
  {o : ManifoldOrientation J N} {o' : ManifoldOrientation I M} {j : N → M} {x : M}

namespace Skein

variable (hj : ContMDiff J I ∞ j) (hji : Injective j) (hjo : IsOrientationPreserving o o' j)
  (hjx : range j = {x}ᶜ)
include hj hji hjo hjx

omit [T2Space M] hjx in
/-- The inverse of the inclusion is smooth on its range. -/
lemma contMDiffAt_invFun_inclusion [Nonempty N] (p : N) :
    ContMDiffAt I J ∞ (invFun j) (j p) := by
  have he : invFun j = invFunOn j univ := funext fun z => by
    by_cases h : ∃ a, j a = z
    · refine hji ((invFun_eq h).trans (invFunOn_eq ?_).symm)
      exact h.imp fun a ha => ⟨mem_univ a, ha⟩
    · simp [invFun, invFunOn, h]
  rw [he]
  exact (map_nhds_and_contMDiffAt_invFunOn isOpen_univ hj.contMDiffOn hji.injOn (mem_univ p)
    (hjo p).bijective).2

/-- The differential of the inverse undoes that of the inclusion over its range. -/
lemma tangentMap_invFun_inclusion [Nonempty N] {p : TangentBundle I M} (hp : p.proj ≠ x) :
    tangentMap J I j (tangentMap I J (invFun j) p) = p := by
  obtain ⟨y, hy⟩ := hjx.ge (show p.proj ∈ ({x}ᶜ : Set M) from hp)
  have hinv : ContMDiffAt I J ∞ (invFun j) p.proj :=
    hy ▸ contMDiffAt_invFun_inclusion hj hji hjo y
  have he : j ∘ invFun j =ᶠ[𝓝 p.proj] id := by
    filter_upwards [isClosed_singleton.isOpen_compl.mem_nhds hp] with z hz
    exact invFun_eq (hjx.ge hz)
  rw [← tangentMap_comp_at p (hj.mdifferentiableAt (by simp))
    (hinv.mdifferentiableAt (by simp)), tangentMap, he.mfderiv_eq, he.self_of_nhds, mfderiv_id]
  rfl

/-- A smooth map into the framed points away from the removed point is smooth into the framed
points of the complement. -/
lemma contMDiff_tangentMap_invFun [Nonempty N] {P : Type*} [NormedAddCommGroup P]
    [NormedSpace ℝ P] {G : P → TangentBundle I M} (hG : ContMDiff 𝓘(ℝ, P) I.tangent ∞ G)
    (hx : ∀ q, (G q).proj ≠ x) :
    ContMDiff 𝓘(ℝ, P) J.tangent ∞ fun q => tangentMap I J (invFun j) (G q) := by
  intro q
  have hU : IsOpen ({x}ᶜ : Set M) := isClosed_singleton.isOpen_compl
  have hs : ContMDiffOn I J ∞ (invFun j) {x}ᶜ := fun z hz => by
    obtain ⟨y, rfl⟩ := hjx.ge hz
    exact (contMDiffAt_invFun_inclusion hj hji hjo y).contMDiffWithinAt
  have hw := hs.contMDiffOn_tangentMapWithin (m := ∞) (by simp) hU.uniqueMDiffOn
  have hV : IsOpen (Bundle.TotalSpace.proj ⁻¹' ({x}ᶜ : Set M) : Set (TangentBundle I M)) :=
    hU.preimage (FiberBundle.continuous_proj E (TangentSpace I : M → Type _))
  refine ((hw.contMDiffAt (hV.mem_nhds (hx q))).comp q (hG q)).congr_of_eventuallyEq
    (.of_forall fun r => ?_)
  simp only [comp_apply, tangentMap, tangentMapWithin, mfderivWithin_of_isOpen hU (hx r)]

/-- A link that misses the removed point is the image of a link in the complement. -/
lemma exists_map_eq_of_notMem (L : FramedLink I M) (hx : x ∉ L.image) :
    ∃ L' : FramedLink J N, L'.map hj hji hjo.injective_mfderiv = L := by
  rcases isEmpty_or_nonempty N with hN | hN
  · refine ⟨⟨0, fun i => i.elim0, FramedLink.isFramedLinkBand_elim0⟩, ?_⟩
    obtain ⟨n, b, hb⟩ := L
    obtain rfl : n = 0 := by
      by_contra h
      obtain ⟨y, -⟩ := hjx.ge (show (b ⟨0, Nat.pos_of_ne_zero h⟩ 0).proj ∈ ({x}ᶜ : Set M) from
        fun e => hx (FramedLink.mem_image.2 ⟨⟨0, Nat.pos_of_ne_zero h⟩, 0, e⟩))
      exact hN.false y
    simp only [FramedLink.map]
    congr 1
    exact funext fun i => i.elim0
  have hb : ∀ i t, (L.band i t).proj ≠ x := fun i t e =>
    hx (FramedLink.mem_image.2 ⟨i, t, e⟩)
  have hmap : ∀ i t, tangentMap J I j (tangentMap I J (invFun j) (L.band i t)) = L.band i t :=
    fun i t => tangentMap_invFun_inclusion hj hji hjo hjx (hb i t)
  refine ⟨⟨L.numComponents, fun i t => tangentMap I J (invFun j) (L.band i t),
    IsFramedLinkBand.of_map
      (fun i => contMDiff_tangentMap_invFun hj hji hjo hjx (L.isFramedLinkBand.smooth i) (hb i))
      hj hji hjo.injective_mfderiv ?_⟩, ?_⟩
  · simp only [hmap]
    exact L.isFramedLinkBand
  · obtain ⟨n, b, hb'⟩ := L
    simp only [FramedLink.map]
    congr 1
    funext i t
    exact hmap i t

/-- Every link is isotopic to one in the complement of the point. -/
lemma exists_map_isIsotopic (hE : finrank ℝ E = 3) (L : FramedLink I M) :
    ∃ L' : FramedLink J N, (L'.map hj hji hjo.injective_mfderiv).IsIsotopic L := by
  obtain ⟨L₁, h₁, -, hd⟩ := exists_isotopic_disjoint hE L (k := fun _ : Unit => fun _ : ℝ => x)
    (fun _ => contMDiff_const) (fun _ _ => rfl) isOpen_univ (subset_univ _)
  obtain ⟨L', hL'⟩ := exists_map_eq_of_notMem hj hji hjo hjx L₁
    fun h => (hd ()).le_bot ⟨h, 0, rfl⟩
  exact ⟨L', hL' ▸ .symm _ _ h₁⟩

/-- Links in the complement of the point which are isotopic in the manifold are isotopic in the
complement. -/
lemma isIsotopic_of_map (hE : finrank ℝ E = 3) {L L' : FramedLink J N}
    (h : (L.map hj hji hjo.injective_mfderiv).IsIsotopic
      (L'.map hj hji hjo.injective_mfderiv)) : L.IsIsotopic L' := by
  set L₁ := L.map hj hji hjo.injective_mfderiv
  set L₂ := L'.map hj hji hjo.injective_mfderiv
  obtain ⟨e, r, Φ, hΦ, hb, h0, h1⟩ := FramedLink.isIsotopic_iff_isotopyStep.1 h
  have hW : IsOpen (L₁.image ∪ L₂.image)ᶜ :=
    ((FramedLink.isCompact_image L₁).union (FramedLink.isCompact_image L₂)).isClosed.isOpen_compl
  have hxW : x ∈ (L₁.image ∪ L₂.image)ᶜ := by
    rintro (h | h) <;>
    · rw [FramedLink.image_map] at h
      obtain ⟨y, -, hy⟩ := h
      exact hjx.le ⟨y, hy⟩ rfl
  obtain ⟨φ, hφ, hφ0, hφW⟩ := exists_isPositiveEmbedding_centred hE o' hW hxW
  obtain ⟨w, -, hw⟩ := exists_mem_notMem_of_null volume isOpen_univ univ_nonempty
    (hφ.measure_preimage_range_eq_zero (f := fun i p => (Φ i p).proj) fun i =>
      (Bundle.contMDiff_proj (IB := I) (TangentSpace I : M → Type _)).comp (hΦ i))
  obtain ⟨g, hgs, hgi, hgo, hgw, hgfix, -⟩ := hφ.exists_move 0 w
  rw [hφ0] at hgw
  have hne : ∀ i p, (tangentMap I I g (Φ i p)).proj ≠ x := fun i p e' =>
    hw (mem_iUnion.2 ⟨i, p, hgi (e'.trans hgw.symm)⟩)
  have hfix : ∀ (K : FramedLink I M), K.image ⊆ L₁.image ∪ L₂.image →
      ∀ i t, tangentMap I I g (K.band i t) = K.band i t := fun K hK i t =>
    hgfix _ fun hr => hφW hr (hK (K.proj_band_mem_image i t))
  rcases isEmpty_or_nonempty N with hN | hN
  · refine FramedLink.isIsotopic_of_support_eq ?_
    have : IsEmpty (TangentBundle J N) := ⟨fun p => hN.false p.proj⟩
    exact Subsingleton.elim _ _
  have hinj := injective_tangentMap hji hjo.injective_mfderiv
  have hpull : ∀ p : TangentBundle J N,
      tangentMap I J (invFun j) (tangentMap J I j p) = p := fun p => hinj
    (tangentMap_invFun_inclusion hj hji hjo hjx fun e' => hjx.le ⟨p.proj, e'⟩ rfl)
  refine .rel _ _ ⟨e, r, fun i p => tangentMap I J (invFun j) (tangentMap I I g (Φ i p)),
    fun i => contMDiff_tangentMap_invFun hj hji hjo hjx
      ((hgs.contMDiff_tangentMap (by simp)).comp (hΦ i)) (hne i), fun s => ?_, fun i t => ?_,
    fun i t => ?_⟩
  · refine IsFramedLinkBand.of_map (fun i => ?_) hj hji hjo.injective_mfderiv ?_
    · exact (contMDiff_tangentMap_invFun hj hji hjo hjx
        ((hgs.contMDiff_tangentMap (by simp)).comp (hΦ i)) (hne i)).comp
          (contDiff_const.prodMk contDiff_id).contMDiff
    · have he : (fun i t => tangentMap J I j
          (tangentMap I J (invFun j) (tangentMap I I g (Φ i (s, t))))) =
          fun i t => tangentMap I I g (Φ i (s, t)) :=
        funext fun i => funext fun t => tangentMap_invFun_inclusion hj hji hjo hjx (hne i (s, t))
      exact he ▸ (hb s).map hgs hgi hgo.injective_mfderiv
  · show tangentMap I J (invFun j) (tangentMap I I g (Φ i (0, t))) = _
    refine (congrArg (fun p => tangentMap I J (invFun j) (tangentMap I I g p)) (h0 i t)).trans ?_
    exact (congrArg (tangentMap I J (invFun j)) (hfix L₁ subset_union_left _ _)).trans (hpull _)
  · show tangentMap I J (invFun j) (tangentMap I I g (Φ i (1, t))) = _
    refine (congrArg (fun p => tangentMap I J (invFun j) (tangentMap I I g p)) (h1 i t)).trans ?_
    exact (congrArg (tangentMap I J (invFun j)) (hfix L₂ subset_union_right _ _)).trans (hpull _)

omit [T2Space M] in
/-- A local model whose coordinates avoid the removed point comes from the complement. -/
lemma exists_pullback_agreesWith {φ : EuclideanSpace ℝ (Fin 3) → M}
    (hφ : IsPositiveEmbedding o' φ) (hx : x ∉ range φ) :
    ∃ ψ : EuclideanSpace ℝ (Fin 3) → N, IsPositiveEmbedding o ψ ∧
      ∀ {K : Set (TangentBundle I M)} {S : Set (EuclideanSpace ℝ (Fin 3))} {L : FramedLink J N},
        AgreesWith φ K S (L.map hj hji hjo.injective_mfderiv) →
          AgreesWith ψ (tangentMap J I j ⁻¹' K) S L := by
  obtain ⟨y, -⟩ := hjx.ge (show φ 0 ∈ ({x}ᶜ : Set M) from fun e => hx ⟨0, e⟩)
  have : Nonempty N := ⟨y⟩
  have he : j ∘ (invFun j ∘ φ) = φ := funext fun q =>
    invFun_eq (hjx.ge (show φ q ∈ ({x}ᶜ : Set M) from fun e => hx ⟨q, e⟩))
  have hsm : ContMDiff (𝓡 3) J ∞ (invFun j ∘ φ) := fun q => by
    refine ContMDiffAt.comp q ?_ (hφ.2.1 q)
    rw [← congrFun he q]
    exact contMDiffAt_invFun_inclusion hj hji hjo _
  refine ⟨invFun j ∘ φ, IsPositiveEmbedding.of_comp (by rwa [he]) hsm hj hji hjo,
    fun {K S L} h => AgreesWith.of_map (by rwa [he]) hsm hj hji hjo.injective_mfderiv
      (L.support_map hj hji hjo.injective_mfderiv)⟩

omit hj hji hjo hjx in
/-- A ball that carries a skein relation and finitely many links are moved off a point together. -/
lemma exists_move_off (hE : finrank ℝ E = 3) {φ : EuclideanSpace ℝ (Fin 3) → M}
    (hφ : IsPositiveEmbedding o' φ) (L : Fin 3 → FramedLink I M) (x : M) :
    ∃ (ψ : EuclideanSpace ℝ (Fin 3) → M) (g : M → M) (hs : ContMDiff I I ∞ g) (hi : Injective g)
      (ho : IsOrientationPreserving o' o' g),
      IsPositiveEmbedding o' ψ ∧ ψ '' modelBox = φ '' modelBox ∧
      (∀ S, localPiece (I := I) ψ S = localPiece φ S) ∧ x ∉ range (g ∘ ψ) ∧
      (∀ k, x ∉ ((L k).map hs hi ho.injective_mfderiv).image) ∧
      ∀ K : FramedLink I M, (K.map hs hi ho.injective_mfderiv).IsIsotopic K := by
  set B := φ '' Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 6
  have hB : IsClosed B := ((isCompact_closedBall _ _).image hφ.1.continuous).isClosed
  obtain ⟨χ, q₀, U, hχ, hq₀, hU, hne, hUB⟩ : ∃ (χ : EuclideanSpace ℝ (Fin 3) → M)
      (q₀ : EuclideanSpace ℝ (Fin 3)) (U : Set (EuclideanSpace ℝ (Fin 3))),
      IsPositiveEmbedding o' χ ∧ χ q₀ = x ∧ IsOpen U ∧ U.Nonempty ∧ ∀ q ∈ U, χ q ∉ B := by
    by_cases hxB : x ∈ B
    · obtain ⟨q₀, -, hq₀⟩ := hxB
      refine ⟨φ, q₀, (Metric.closedBall 0 6)ᶜ, hφ, hq₀, Metric.isClosed_closedBall.isOpen_compl,
        ⟨EuclideanSpace.single 0 7, by simp; norm_num⟩, fun q hq ⟨p, hp, e⟩ => hq (hφ.1.injective e ▸ hp)⟩
    · obtain ⟨χ, hχ, hχ0, hχB⟩ := exists_isPositiveEmbedding_centred hE o' hB.isOpen_compl hxB
      exact ⟨χ, 0, univ, hχ, hχ0, isOpen_univ, univ_nonempty, fun q _ => hχB ⟨q, rfl⟩⟩
  obtain ⟨w, hwU, hw⟩ := exists_mem_notMem_of_null volume hU hne
    (measure_iUnion_null fun k => hχ.measure_preimage_image_eq_zero (L k))
  obtain ⟨g, hgs, hgi, hgo, hgw, -, hgiso⟩ := hχ.exists_move q₀ w
  rw [hq₀] at hgw
  have hψ : IsPositiveEmbedding o' (φ ∘ boxMap 1 1) := by
    refine IsPositiveEmbedding.comp (o := standardOrientation 3) ?_ hφ.2.1 hφ.1.injective
      hφ.isOrientationPreserving
    refine isPositiveEmbedding_of_isOrientationPreserving (contDiff_boxMap 1 1).contMDiff
      (injective_boxMap one_ne_zero one_ne_zero) fun p => ?_
    refine PreservesOrientationAt.of_isPreconnected isPreconnected_univ
      (fun y _ => ((contDiff_boxMap 1 1).contMDiff y).of_le (by simp))
      (fun y _ => ?_) (mem_univ 0) (preservesOrientationAt_boxMap one_ne_zero one_pos) (mem_univ p)
    rw [show differential (𝓡 3) (𝓡 3) (boxMap 1 1) y = fderiv ℝ (boxMap 1 1) y from
      Closure.differential_eq_fderiv _ _]
    exact bijective_fderiv_boxMap one_ne_zero one_ne_zero y
  have hid : ∀ p ∈ modelBox, boxMap 1 1 p = p := fun p hp => by
    rw [boxMap_of_mem hp]; ext i; fin_cases i <;> simp
  refine ⟨φ ∘ boxMap 1 1, g, hgs, hgi, hgo, hψ, ?_, fun S => ?_, ?_, fun k h => ?_, hgiso⟩
  · rw [image_comp, (show boxMap 1 1 '' modelBox = modelBox from
      (image_congr hid).trans (image_id' _))]
  · refine image_congr fun p hp => ?_
    rw [tangentMap_comp (hφ.2.1.mdifferentiable (by simp))
      ((contDiff_boxMap 1 1).contMDiff.mdifferentiable (by simp)), comp_apply]
    congr 1
    refine Bundle.TotalSpace.ext (hid p hp.2) (heq_of_eq ?_)
    show differential (𝓡 3) (𝓡 3) (boxMap 1 1) p vertical = vertical
    rw [Closure.differential_eq_fderiv, fderiv_boxMap_apply]
    ext i
    fin_cases i <;> simp [vertical, Torus.deriv_squash_eq_one (hp.2 2)]
  · rintro ⟨p, hp⟩
    refine hUB w hwU ⟨boxMap 1 1 p, ?_, (hgi (hp.trans hgw.symm))⟩
    have hb := abs_boxMap_lt one_ne_zero one_ne_zero p
    rw [abs_one, mul_one] at hb
    have hsq : ∀ i, ‖boxMap 1 1 p i‖ ^ 2 < 3 ^ 2 := fun i => by
      rw [Real.norm_eq_abs, sq_lt_sq, abs_abs, abs_of_pos (three_pos (α := ℝ))]
      fin_cases i
      exacts [hb.1, hb.2.1, hb.2.2]
    have h2 := EuclideanSpace.norm_sq_eq (boxMap 1 1 p)
    rw [Fin.sum_univ_three] at h2
    rw [mem_closedBall_zero_iff]
    nlinarith [hsq 0, hsq 1, hsq 2, norm_nonneg (boxMap 1 1 p)]
  · rw [FramedLink.image_map] at h
    obtain ⟨z, hz, e⟩ := h
    refine hw (mem_iUnion.2 ⟨k, ?_⟩)
    show χ w ∈ (L k).image
    rwa [← hgi (e.trans hgw.symm)]

end Skein

namespace SkeinModule

variable {R : Type*} [CommRing R] {A : Rˣ}

open Skein in
/-- The inclusion of the complement of an interior point of a three-manifold induces an
isomorphism of Kauffman bracket skein modules. -/
theorem bijective_map_of_range_eq_compl_singleton (hE : finrank ℝ E = 3) (hj : ContMDiff J I ∞ j)
    (hji : Injective j) (hjo : IsOrientationPreserving o o' j) (hjx : range j = {x}ᶜ) :
    Bijective (map R A hj hji hjo) := by
  choose c hc using exists_map_isIsotopic hj hji hjo hjx hE
  have key : ∀ (L : FramedLink I M) (L' : FramedLink J N),
      (L'.map hj hji hjo.injective_mfderiv).IsIsotopic L →
        mk o R A (c L) = mk o R A L' := fun L L' h => mk_eq_mk_of_isIsotopic
    (isIsotopic_of_map hj hji hjo hjx hE (.trans _ _ _ (hc L) (.symm _ _ h)))
  let back : SkeinModule o' R A →ₗ[R] SkeinModule o R A :=
    lift (fun L => mk o R A (c L))
      (fun L L' h => key L (c L') (.trans _ _ _ (hc L') (.symm _ _ (.rel _ _ h))))
      (fun L LA LB h => by
        obtain ⟨φ, K, hφ, h₀, hA, hB⟩ := h
        obtain ⟨ψ, g, hgs, hgi, hgo, hψ, hbox, hloc, hxψ, hxL, hiso⟩ :=
          exists_move_off hE hφ ![L, LA, LB] x
        obtain ⟨χ, hχ, hχa⟩ := exists_pullback_agreesWith hj hji hjo hjx (hψ.comp hgs hgi hgo) hxψ
        have hmove : ∀ {K S} {L : FramedLink I M}, AgreesWith φ K S L →
            AgreesWith (g ∘ ψ) (tangentMap I I g '' K) S
              (L.map hgs hgi hgo.injective_mfderiv) := fun {K S L} h => by
          have := AgreesWith.map_union (f := g) (C := ∅)
            (show AgreesWith ψ K S L from ⟨by rw [hbox]; exact h.1, by rw [hloc]; exact h.2⟩)
            hψ.2.1 hgs hgi (by simp) (L' := L.map hgs hgi hgo.injective_mfderiv)
            (by rw [FramedLink.support_map, union_empty])
          rwa [union_empty] at this
        obtain ⟨P, hP⟩ := exists_map_eq_of_notMem hj hji hjo hjx _ (hxL 0)
        obtain ⟨PA, hPA⟩ := exists_map_eq_of_notMem hj hji hjo hjx _ (hxL 1)
        obtain ⟨PB, hPB⟩ := exists_map_eq_of_notMem hj hji hjo hjx _ (hxL 2)
        rw [key L P (hP ▸ hiso L), key LA PA (hPA ▸ hiso LA), key LB PB (hPB ▸ hiso LB)]
        exact mk_kauffmanTriple ⟨χ, _, hχ, hχa (hP ▸ hmove h₀), hχa (hPA ▸ hmove hA),
          hχa (hPB ▸ hmove hB)⟩)
      (fun L L₁ h => by
        obtain ⟨φ, hφ, h₁⟩ := h
        obtain ⟨ψ, g, hgs, hgi, hgo, hψ, hbox, hloc, hxψ, hxL, hiso⟩ :=
          exists_move_off hE hφ ![L, L₁, L₁] x
        obtain ⟨χ, hχ, hχa⟩ := exists_pullback_agreesWith hj hji hjo hjx (hψ.comp hgs hgi hgo) hxψ
        obtain ⟨P, hP⟩ := exists_map_eq_of_notMem hj hji hjo hjx _ (hxL 0)
        obtain ⟨P₁, hP₁⟩ := exists_map_eq_of_notMem hj hji hjo hjx _ (hxL 1)
        rw [key L P (hP ▸ hiso L), key L₁ P₁ (hP₁ ▸ hiso L₁)]
        refine mk_trivialCircleExtension ⟨χ, hχ, ?_⟩
        have hmove := AgreesWith.map_union (f := g) (C := ∅)
          (show AgreesWith ψ L.support unknotModel L₁ from
            ⟨by rw [hbox]; exact h₁.1, by rw [hloc]; exact h₁.2⟩)
          hψ.2.1 hgs hgi (by simp) (L' := L₁.map hgs hgi hgo.injective_mfderiv)
          (by rw [FramedLink.support_map, union_empty])
        rw [union_empty, ← FramedLink.support_map L hgs hgi hgo.injective_mfderiv,
          show L.map hgs hgi hgo.injective_mfderiv = _ from hP.symm,
          show L₁.map hgs hgi hgo.injective_mfderiv = _ from hP₁.symm] at hmove
        have := hχa hmove
        rwa [FramedLink.support_map, preimage_image_eq _
          (injective_tangentMap hji hjo.injective_mfderiv)] at this)
  refine bijective_iff_has_inverse.2 ⟨back, fun z => ?_, fun z => ?_⟩
  · have he : back ∘ₗ map R A hj hji hjo = LinearMap.id := hom_ext fun L => by
        rw [LinearMap.comp_apply, map_mk, lift_mk, LinearMap.id_apply]
        exact key _ L (.refl _)
    exact LinearMap.congr_fun he z
  · have he : map R A hj hji hjo ∘ₗ back = LinearMap.id := hom_ext fun L => by
        rw [LinearMap.comp_apply, lift_mk, map_mk, LinearMap.id_apply]
        exact mk_eq_mk_of_isIsotopic (hc L)
    exact LinearMap.congr_fun he z

end SkeinModule

end Canon
