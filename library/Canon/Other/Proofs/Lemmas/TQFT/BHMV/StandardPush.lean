import Canon.Other.Proofs.Lemmas.Analysis.IncreasingSqueeze
import Canon.Other.Proofs.Lemmas.Manifold.Interval.Orientation
import Canon.Other.Proofs.Lemmas.Manifold.Supported.Diffeomorph
import Canon.Other.Proofs.Lemmas.TQFT.Collar.Action
import Canon.Other.Proofs.Manifold.Oriented

/-!
# Pairings with links above a height

A class of the handlebodies in the radical of the bracket pairing also pairs to zero with the
links of space that only avoid the handlebodies below some height of a collar, provided the class
comes from below that height: stretching the collar and pushing out of the handlebodies moves
such a link outside them while the class stays inside.

## Main results

* `Canon.IsBoundaryCollar.exists_push_out`: the isotopy of space;
* `Canon.IsBoundaryCollar.unionMap_eq_zero_of_mem_pairingRadical`.
-/

noncomputable section

open Set Function Filter Topology
open scoped Manifold ContDiff

namespace Canon.IsBoundaryCollar

variable {S : ClosedOrientedManifold 2} {genera : List ℕ}
  {c : S.carrier × openUnitInterval → standardHandlebodyUnion genera}
  (hc : IsBoundaryCollar (Skein.thickeningOrientation S.orientation)
    (standardHandlebodyOrientation genera) c)

/-- The part of the handlebodies below a height, as a subset of space. -/
def lowerPart (c : S.carrier × openUnitInterval → standardHandlebodyUnion genera)
    (h : openUnitInterval) : Set (EuclideanSpace ℝ (Fin 3)) :=
  Subtype.val '' (c '' (univ ×ˢ Ioi h))ᶜ

include hc in
theorem isCompact_lowerPart (h : openUnitInterval) : IsCompact (lowerPart c h) :=
  (hc.isCompact_compl h).image continuous_subtype_val

include hc in
/-- A compact set of space that misses the handlebodies below a height misses them below a
greater height as well. -/
theorem exists_gap {h : openUnitInterval} {K : Set (EuclideanSpace ℝ (Fin 3))} (hK : IsCompact K)
    (hd : Disjoint K (lowerPart c h)) :
    ∃ a : openUnitInterval, h < a ∧ ∀ q : S.carrier × openUnitInterval,
      (c q : EuclideanSpace ℝ (Fin 3)) ∈ K → a < q.2 := by
  have hW : IsOpen ((fun q => (c q : EuclideanSpace ℝ (Fin 3))) ⁻¹' Kᶜ) :=
    hK.isClosed.isOpen_compl.preimage (continuous_subtype_val.comp hc.contMDiff.continuous)
  have hsub : (univ : Set S.carrier) ×ˢ ({h} : Set openUnitInterval) ⊆
      (fun q => (c q : EuclideanSpace ℝ (Fin 3))) ⁻¹' Kᶜ := by
    rintro ⟨x, u⟩ ⟨-, hu⟩ hq
    obtain rfl : u = h := hu
    exact disjoint_left.1 hd hq ⟨_, fun hh => by
      simp [hc.injective.mem_set_image] at hh, rfl⟩
  obtain ⟨O₁, V, -, hV, hO₁, hhV, hprod⟩ :=
    generalized_tube_lemma isCompact_univ isCompact_singleton hW hsub
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hV h (hhV rfl)
  set δ := min (ε / 2) ((1 - (h : ℝ)) / 2)
  have hδ : 0 < δ := lt_min (half_pos hε) (by linarith [h.2.2])
  have hlt : (h : ℝ) + δ < 1 := by
    linarith [min_le_right (ε / 2) ((1 - (h : ℝ)) / 2), h.2.2]
  refine ⟨⟨h + δ, by linarith [h.2.1], hlt⟩, show (h : ℝ) < h + δ by linarith, fun q hq => ?_⟩
  by_contra hle
  have hle' : (q.2 : ℝ) ≤ h + δ := not_lt.1 hle
  rcases le_or_gt q.2 h with hqh | hqh
  · exact disjoint_left.1 hd hq ⟨_, fun hh => by
      simp [hc.injective.mem_set_image, not_lt.2 hqh] at hh, rfl⟩
  · have hqh' : (h : ℝ) < q.2 := hqh
    have hmem : q.2 ∈ V := hball (by
      rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, abs_of_pos (by linarith)]
      linarith [min_le_left (ε / 2) ((1 - (h : ℝ)) / 2)])
    exact hprod (mk_mem_prod (hO₁ (mem_univ q.1)) hmem) hq

include hc in
/-- A compact set of space that misses the handlebodies below a height can be moved outside the
handlebodies by an isotopy of space that leaves what is below the height inside them. -/
theorem exists_push_out [Nonempty S.carrier] {h : openUnitInterval}
    {K : Set (EuclideanSpace ℝ (Fin 3))} (hK : IsCompact K) (hd : Disjoint K (lowerPart c h)) :
    ∃ G : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3),
      ContMDiff (𝓘(ℝ).prod (𝓡 3)) (𝓡 3) ∞ (fun p : ℝ × _ => G p.1 p.2) ∧
      (∀ s, Injective (G s)) ∧ (∀ s p, Injective (mfderiv (𝓡 3) (𝓡 3) (G s) p)) ∧ G 0 = id ∧
      (∀ s, ∀ p ∈ lowerPart c h, G s p ∈ standardHandlebodyUnion genera) ∧
      ∀ p ∈ K, G 1 p ∉ standardHandlebodyUnion genera := by
  obtain ⟨a, hha, ha⟩ := hc.exists_gap hK hd
  obtain ⟨e, D, he, heinj, heimm, he0, -, heC, hD, heD⟩ := exists_handlebodyPush genera
    (hc.isCompact_lowerPart h) (by rintro _ ⟨q, -, rfl⟩; exact q.2)
  obtain ⟨t, ht⟩ := hc.exists_disjoint D hD
  set m : ℝ := (max (t : ℝ) a + 1) / 2
  set r : ℝ := (m + 1) / 2
  have hta : max (t : ℝ) a < 1 := max_lt t.2.2 a.2.2
  have hha' : (h : ℝ) < a := hha
  have ham : (a : ℝ) < m := by
    show (a : ℝ) < (max (t : ℝ) a + 1) / 2
    linarith [le_max_right (t : ℝ) a, a.2.2]
  have htm : (t : ℝ) < m := by
    show (t : ℝ) < (max (t : ℝ) a + 1) / 2
    linarith [le_max_left (t : ℝ) a, t.2.2]
  have hm1 : m < 1 := by
    show (max (t : ℝ) a + 1) / 2 < 1
    linarith
  have hmr : m < r := by show m < (m + 1) / 2; linarith
  have hr1 : r < 1 := by show (m + 1) / 2 < 1; linarith
  obtain ⟨f, hf, hfd, hfix, hfm⟩ :=
    exists_increasing_squeeze (l := (h : ℝ)) (l' := (a : ℝ)) (m := m) (r' := m) (r := r)
      (δ := m - t) hha' ham.le le_rfl hmr (sub_pos.2 htm)
  let η : ℝ → ℝ → ℝ := fun s u => u + Real.smoothTransition s * (f u - u)
  have hηfix : ∀ s u, u ∉ Ioo (h : ℝ) r → η s u = u := fun s u hu => by simp [η, hfix u hu]
  have hηmono : ∀ s, StrictMono (η s) := fun s => (strictMono_squeeze_family hf hfd s).1
  have h0 : ∀ s, η s 0 = 0 := fun s => hηfix s 0 fun h' => by linarith [h'.1, h.2.1]
  have h1 : ∀ s, η s 1 = 1 := fun s => hηfix s 1 fun h' => by linarith [h'.2]
  have hη : ∀ s (u : openUnitInterval), η s u ∈ Ioo (0 : ℝ) 1 := fun s u =>
    ⟨(h0 s).symm.trans_lt (hηmono s u.2.1), (hηmono s u.2.2).trans_eq (h1 s)⟩
  have hηs : ContDiff ℝ ∞ fun q : ℝ × ℝ => η q.1 q.2 :=
    contDiff_snd.add ((Real.smoothTransition.contDiff.comp contDiff_fst).mul
      ((hf.comp contDiff_snd).sub contDiff_snd))
  let θ : ℝ → openUnitInterval → openUnitInterval := fun s u => ⟨η s u, hη s u⟩
  let g : ℝ → S.carrier × openUnitInterval → S.carrier × openUnitInterval := fun s q =>
    (q.1, θ s q.2)
  have hg : ContMDiff (𝓘(ℝ).prod ((𝓡 2).prod 𝓘(ℝ))) ((𝓡 2).prod 𝓘(ℝ)) ∞
      fun p : ℝ × (S.carrier × openUnitInterval) => g p.1 p.2 :=
    (contMDiff_fst.comp contMDiff_snd).prodMk (Skein.contMDiff_iff_val.2
      (hηs.contMDiff.comp (contMDiff_fst.prodMk_space
        (contMDiff_subtype_val.comp (contMDiff_snd.comp contMDiff_snd)))))
  have hgbij : ∀ s, Bijective (g s) := fun s => by
    refine ⟨fun q q' e => Prod.ext (congrArg Prod.fst e :) (Subtype.ext ?_), fun q => ?_⟩
    · exact (hηmono s).injective (congrArg (fun x : S.carrier × openUnitInterval => (x.2 : ℝ)) e)
    · obtain ⟨u, hu, hu'⟩ := intermediate_value_Icc zero_le_one
        ((hηs.continuous.comp (Continuous.prodMk_right s)).continuousOn)
        (show (q.2 : ℝ) ∈ Icc (η s 0) (η s 1) by rw [h0, h1]; exact ⟨q.2.2.1.le, q.2.2.2.le⟩)
      change η s u = q.2 at hu'
      have hu0 : 0 < u := hu.1.lt_of_ne fun e => by
        rw [← e, h0] at hu'; exact q.2.2.1.ne hu'
      have hu1 : u < 1 := hu.2.lt_of_ne fun e => by
        rw [e, h1] at hu'; exact q.2.2.2.ne hu'.symm
      exact ⟨(q.1, ⟨u, hu0, hu1⟩), Prod.ext rfl (Subtype.ext hu')⟩
  have hθo : ∀ s, IsOrientationPreserving Skein.heightOrientation Skein.heightOrientation (θ s) :=
    fun s u => by
    have hv := ManifoldOrientation.real.isOrientationPreserving_restrict openUnitInterval
    have hθs : ContMDiff 𝓘(ℝ) 𝓘(ℝ) ∞ (θ s) := Skein.contMDiff_iff_val.2
      ((hηs.comp (contDiff_const.prodMk contDiff_id)).contMDiff.comp contMDiff_subtype_val)
    exact PreservesOrientationAt.of_comp_left (g := (Subtype.val : openUnitInterval → ℝ)) (hv _)
      (PreservesOrientationAt.comp (g := η s) (f := (Subtype.val : openUnitInterval → ℝ))
        (preservesOrientationAt_line_of_deriv_pos ((strictMono_squeeze_family hf hfd s).2 u))
        (hv u)
        ((hηs.comp (contDiff_const.prodMk contDiff_id)).contMDiff.mdifferentiableAt
          (n := ∞) (by simp))
        (contMDiff_subtype_val.mdifferentiableAt (n := ∞) (by simp)))
      (contMDiff_subtype_val.mdifferentiableAt (n := ∞) (by simp))
      (hθs.mdifferentiableAt (by simp))
  have hgd : ∀ s q, Bijective (mfderiv ((𝓡 2).prod 𝓘(ℝ)) ((𝓡 2).prod 𝓘(ℝ)) (g s) q) := fun s q =>
    ((isOrientationPreserving_id S.orientation).prodMap (hθo s) mdifferentiable_id
      ((Skein.contMDiff_iff_val.2 ((hηs.comp (contDiff_const.prodMk contDiff_id)).contMDiff.comp
        contMDiff_subtype_val) : ContMDiff 𝓘(ℝ) 𝓘(ℝ) ∞ (θ s)).mdifferentiable (by simp))
      q).bijective
  have hI : IsCompact (Icc h ⟨r, by linarith [h.2.1], hr1⟩ : Set openUnitInterval) := by
    rw [Subtype.isCompact_iff]
    convert isCompact_Icc (a := (h : ℝ)) (b := r) using 1
    ext u
    exact ⟨by rintro ⟨v, hv, rfl⟩; exact hv, fun hu =>
      ⟨⟨u, h.2.1.trans_le hu.1, hu.2.trans_lt hr1⟩, hu, rfl⟩⟩
  have : Nonempty (S.carrier × openUnitInterval) := ⟨(Classical.arbitrary _, h)⟩
  obtain ⟨Φ, hΦ, hΦc, hΦid, hΦout⟩ := exists_diffeomorph_extend (P := ℝ)
    (ψ := fun q => (c q : EuclideanSpace ℝ (Fin 3)))
    ((standardHandlebodyUnion genera).isOpen.isOpenEmbedding_subtypeVal.comp hc.isOpenEmbedding)
    (contMDiff_subtype_val.comp hc.contMDiff) hc.bijective_mfderiv_val_comp hg hgbij hgd
    (isCompact_univ.prod hI) fun s q hq => Prod.ext rfl (Subtype.ext (hηfix s q.2 fun h' =>
      hq ⟨mem_univ _, show (h : ℝ) ≤ q.2 from h'.1.le, show (q.2 : ℝ) ≤ r from h'.2.le⟩))
  have hΦs : ∀ s, ContMDiff (𝓡 3) (𝓡 3) ∞ (Φ s) := fun s => (Φ s).contMDiff
  have hes : ∀ s, ContMDiff (𝓡 3) (𝓡 3) ∞ (e s) := fun s =>
    he.comp (contMDiff_const.prodMk contMDiff_id)
  have hΦlow : ∀ s, ∀ p ∈ lowerPart c h, Φ s p = p := by
    rintro s _ ⟨w, hw, rfl⟩
    by_cases hwc : w ∈ range c
    · obtain ⟨q, rfl⟩ := hwc
      have hq : q.2 ≤ h := not_lt.1 fun hlt => hw ⟨q, ⟨mem_univ _, hlt⟩, rfl⟩
      rw [hΦc, show g s q = q from Prod.ext rfl (Subtype.ext
        (hηfix s q.2 fun h' => h'.1.not_ge hq))]
    · exact hΦout s _ fun ⟨q, _, hq⟩ => hwc ⟨q, Subtype.ext hq⟩
  refine ⟨fun s => e s ∘ Φ s, he.comp (contMDiff_fst.prodMk hΦ),
    fun s => (heinj s).comp (Φ s).injective, fun s => ?_, ?_, fun s p hp => ?_, fun p hp hpU => ?_⟩
  · exact injective_mfderiv_comp (hes s) (hΦs s) (heimm s) fun p =>
      (bijective_differential ((Φ s).isLocalDiffeomorph p) (by simp)).injective
  · funext p
    have hg0 : g 0 = id := funext fun q => Prod.ext rfl (Subtype.ext
      (show η 0 q.2 = q.2 by simp [η, Real.smoothTransition.zero_of_nonpos le_rfl]))
    simp [hΦid 0 hg0 p, he0]
  · show e s (Φ s p) ∈ _
    rw [hΦlow s p hp]
    exact heC s p hp
  · obtain ⟨d, hdD, hde⟩ := heD _ hpU
    have hnot : (d : EuclideanSpace ℝ (Fin 3)) = Φ 1 p := hde
    by_cases hpc : p ∈ range fun q => (c q : EuclideanSpace ℝ (Fin 3))
    · obtain ⟨q, rfl⟩ := hpc
      rw [hΦc] at hnot
      refine disjoint_left.1 ht hdD ⟨g 1 q, ⟨mem_univ _, ?_⟩, Subtype.ext hnot.symm⟩
      show (t : ℝ) < η 1 q.2
      have haq : (a : ℝ) < q.2 := ha q hp
      simp only [η, Real.smoothTransition.one_of_one_le le_rfl, one_mul, add_sub_cancel]
      rcases le_or_gt (q.2 : ℝ) m with hqm | hqm
      · linarith [(abs_lt.1 (hfm q.2 ⟨haq.le, hqm⟩)).1]
      · have hfmono : StrictMono f := strictMono_of_deriv_pos hfd
        linarith [(abs_lt.1 (hfm m ⟨ham.le, le_rfl⟩)).1, hfmono hqm]
    · rw [hΦout 1 p fun ⟨q, _, hq⟩ => hpc ⟨q, hq⟩] at hnot
      refine disjoint_left.1 hd hp ⟨d, fun ⟨q, _, hq⟩ => hpc ⟨q, ?_⟩, hnot⟩
      rw [← hnot, ← hq]

variable {R : Type*} [CommRing R] {A : Rˣ}
  {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {o : ManifoldOrientation I M}

include hc in
/-- A class from below a height whose class in the handlebodies is in the radical pairs to zero
with every link of space that misses the handlebodies below that height. -/
theorem unionMap_eq_zero_of_mem_pairingRadical [Nonempty S.carrier] {h : openUnitInterval}
    {e : M → standardHandlebodyUnion genera} (he : ContMDiff I (𝓡 3) ∞ e) (heinj : Injective e)
    (heo : IsOrientationPreserving o (standardHandlebodyOrientation genera) e)
    (hlow : ∀ z, (e z : EuclideanSpace ℝ (Fin 3)) ∈ lowerPart c h) {x : SkeinModule o R A}
    (hx : SkeinModule.map R A he heinj heo x ∈ pairingRadical R A
      (contMDiff_subtype_val (I := 𝓡 3) (U := standardHandlebodyUnion genera))
      Subtype.val_injective (isOrientationPreserving_standardHandlebodyOrientation genera))
    (K : FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3))) (hK : Disjoint K.image (lowerPart c h))
    (hve : IsOrientationPreserving o (standardOrientation 3) (Subtype.val ∘ e))
    (hKe : Disjoint K.image (range (Subtype.val ∘ e))) :
    SkeinModule.unionMap R A (contMDiff_subtype_val.comp he) (Subtype.val_injective.comp heinj)
      hve K hKe x = 0 := by
  obtain ⟨G, hG, hGinj, hGimm, hG0, hGC, hGK⟩ := hc.exists_push_out K.isCompact_image hK
  have hGs : ∀ s, ContMDiff (𝓡 3) (𝓡 3) ∞ (G s) := fun s =>
    hG.comp (contMDiff_const.prodMk contMDiff_id)
  let g : ℝ → M → standardHandlebodyUnion genera := fun s z => ⟨G s (e z), hGC s _ (hlow z)⟩
  have hg : ContMDiff (𝓘(ℝ).prod I) (𝓡 3) ∞ fun p : ℝ × M => g p.1 p.2 := by
    rw [← ContMDiff.subtypeVal_comp_iff]
    exact hG.comp (contMDiff_fst.prodMk (contMDiff_subtype_val.comp (he.comp contMDiff_snd)))
  have hgs : ∀ s, ContMDiff I (𝓡 3) ∞ (g s) := fun s =>
    hg.comp (contMDiff_const.prodMk contMDiff_id)
  have hginj : ∀ s, Injective (g s) := fun s z z' hzz =>
    heinj (Subtype.ext (hGinj s (congrArg Subtype.val hzz)))
  have hvimm := fun s => injective_mfderiv_comp (hGs s)
    (contMDiff_subtype_val.comp he) (hGimm s) hve.injective_mfderiv
  have hgimm : ∀ s z, Injective (mfderiv I (𝓡 3) (g s) z) := fun s z => by
    have hh : Injective (mfderiv I (𝓡 3) (Subtype.val ∘ g s) z) := hvimm s z
    rw [mfderiv_comp z (contMDiff_subtype_val.mdifferentiableAt (n := ∞) (by simp))
      ((hgs s).mdifferentiableAt (by simp))] at hh
    exact Injective.of_comp hh
  have hg0 : g 0 = e := funext fun z => Subtype.ext (congrFun hG0 _)
  have hgo : IsOrientationPreserving o (standardHandlebodyOrientation genera) (g 1) := fun z => by
    have hd : ∀ s, Bijective (mfderiv I (𝓡 3) (g s) z) := fun s => by
      refine ⟨hgimm s z, ?_⟩
      have hdim := LinearEquiv.finrank_eq (LinearEquiv.ofBijective
        (differential I (𝓡 3) e z).toLinearMap (heo z).bijective)
      exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
        (f := (differential I (𝓡 3) (g s) z).toLinearMap) hdim).1 (hgimm s z)
    refine preservesOrientation_family (f := fun q : ℝ × M => g q.1 q.2)
      (fun s => (hg (s, z)).of_le (by simp)) hd _ _ ?_
    rw [show (fun q => g (0, q).1 (0, q).2) = e from hg0, show g (0 : ℝ) z = e z from
      congrFun hg0 z]
    exact heo z
  have hK₁ : Disjoint (K.map (hGs 1) (hGinj 1) (hGimm 1)).image
      (range (Subtype.val : standardHandlebodyUnion genera → EuclideanSpace ℝ (Fin 3))) := by
    rw [FramedLink.image_map, disjoint_left]
    rintro _ ⟨p, hp, rfl⟩ ⟨u, hu⟩
    exact hGK p hp (hu ▸ u.2)
  rw [SkeinModule.map_eq_of_family (R := R) (A := A) hg hginj hgimm hg0 rfl he (hgs 1) heinj
    (hginj 1) heo hgo] at hx
  have hzero := mem_pairingRadical.1 hx _ hK₁
  rw [SkeinModule.unionMap_map] at hzero
  refine Eq.trans ?_ hzero
  refine LinearMap.congr_fun (SkeinModule.hom_ext fun M' => ?_) x
  rw [SkeinModule.unionMap_mk, SkeinModule.unionMap_mk]
  have hid : ∀ p, Injective (mfderiv (𝓡 3) (𝓡 3)
      (id : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) p) := fun p => by
    rw [mfderiv_id]; exact injective_id
  have hM : (M'.map (contMDiff_subtype_val.comp he) (Subtype.val_injective.comp heinj)
      hve.injective_mfderiv).image = (Subtype.val ∘ e) '' M'.image := FramedLink.image_map ..
  have d₀ : Disjoint (M'.map (contMDiff_subtype_val.comp he) (Subtype.val_injective.comp heinj)
      hve.injective_mfderiv).image (K.map contMDiff_id injective_id hid).image := by
    rw [hM, FramedLink.map_id_eq]
    exact hKe.symm.mono_left (image_subset_range _ _)
  rw [FramedLink.union_congr rfl (FramedLink.map_id_eq K).symm _ d₀]
  refine SkeinModule.mk_eq_mk_of_isIsotopic (FramedLink.isIsotopic_union_families M' K
    (g := fun s => G s ∘ Subtype.val ∘ e) (g' := G)
    (hG.comp (contMDiff_fst.prodMk (contMDiff_subtype_val.comp (he.comp contMDiff_snd)))) hG
    (fun s => (hGinj s).comp (Subtype.val_injective.comp heinj)) hGinj hvimm hGimm
    (fun s => ?_) (by rw [hG0]; rfl) rfl hG0 rfl _ _)
  rw [image_comp (G s), disjoint_image_iff (hGinj s)]
  exact hKe.symm.mono_left (image_subset_range _ _)

end Canon.IsBoundaryCollar
